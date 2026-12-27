import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s26056 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136353669906516) (lf 90119) (lf 90119)) (node (lf 128104447385737) (lf 120955675049996) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376005711) (lf 6493992588950267789338) (lf 6376005711) (lf 6376005711)) (lf 13872528070710125199416)) (node (node (lf 9961593105864873598986) (lf 8412670146501176623132) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 864788446912544936) (lf 8707754992490189996044) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441811996) (lf 103365099356196) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8658034753)) (node (node (lf 103914386186381) (lf 1008922878186094676) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860077) (lf 8707655914397899292686) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280612) (lf 140750776959046) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260741)) (node (node (lf 11208532131) (lf 7305604282303086018568) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 1540156) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980484269) (lf 8781713136357328388164) (lf 16980484269) (lf 16980484269)) (lf 92369446043676))) (node (node (node (lf 882795696314450053) (lf 900818891721572376) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 59926672416781) (lf 87970325725196) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 8560172040397571784730) (lf 14295916691) (lf 14295916691)) (lf 2072701)) (node (node (lf 10268893331) (lf 9371909846634584522782) (lf 10268893331) (lf 10268893331)) (node (lf 1396149973103722518) (lf 9445795892225754628108) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 139653010940118) (lf 8117414159328276348964) (lf 139653010940118) (lf 139653010940118)) (lf 3195139)) (node (node (lf 88521357615255) (lf 9150548947436481200212) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399599773) (lf 8191345238716696985614) (lf 103916399599773) (lf 103916399599773)) (node (lf 9003056068993060733092) (lf 140753058660456) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342673)) (node (node (lf 99517413499043) (lf 127552476479496) (lf 99517413499043) (lf 99517413499043)) (node (lf 178127595151426) (lf 127555160834096) (lf 178127595151426) (lf 178127595151426)) (node (lf 7449976913) (lf 9445795924111591833670) (lf 7449976913) (lf 7449976913)) (lf 94569274638376))) (node (node (node (lf 13355835527) (lf 900812294920142876) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 8560027917512914272268) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 120957017227296) (lf 118211661586583) (lf 118211661586583)) (lf 139104664527037)) (node (node (lf 828750302635278472) (lf 9150620980841263448104) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639513) (lf 6051225688587089690638) (lf 8120639513) (lf 8120639513)) (node (lf 8657838173) (lf 8707863092075386617892) (lf 8657838173) (lf 8657838173)) (lf 3326223)) (node (node (lf 7010483411371519295630) (lf 76974940848136) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341791) (lf 108861986488346) (lf 4228341791) (lf 4228341791)) (node (lf 1071983720075411622) (lf 8191345257408394657840) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457381)) (node (node (lf 3154452519) (lf 9445615746041636225032) (lf 3154452519) (lf 3154452519)) (node (lf 126457260597382) (lf 122058944790596) (lf 126457260597382) (lf 126457260597382)) (node (lf 8657707057) (lf 9445777921807710224476) (lf 8657707057) (lf 8657707057)) (lf 123156845821996))) (node (node (node (lf 900812293645844612) (lf 8264952078723155656732) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176664227982) (lf 8560081960708442816524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549291054145634328) (lf 8707745996286051516448) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 1153061709118554334)) (node (node (lf 102265051635858) (lf 7084387492795500675124) (lf 102265051635858) (lf 102265051635858)) (node (lf 138001528627387) (lf 96766553096206) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345375905) (lf 127555966140476) (lf 141302345375905) (lf 141302345375905)) (lf 3522869)) (node (node (lf 88521357631641) (lf 8190993954647226564616) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862567457) (lf 129753110380576) (lf 70922862567457) (lf 70922862567457)) (node (lf 136904835670185) (lf 8781641074365243818044) (lf 136904835670185) (lf 136904835670185)) (lf 3391869)) (node (node (lf 57727112224777) (lf 7231763265011608305676) (lf 57727112224777) (lf 57727112224777)) (node (lf 745551) (lf 140751448047696) (lf 745551) (lf 745551)) (lf 8389566517) (lf 136351925076026)))) (node (node (node (node (lf 1106053) (lf 126458870415456) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 130851279847436) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449731143) (lf 127553684439066) (lf 7449731143) (lf 7449731143)) (lf 140754200461544)) (node (node (lf 10604372102) (lf 9298167905236374257692) (lf 10604372102) (lf 10604372102)) (node (lf 105564995944616) (lf 8560226075896518934540) (lf 105564995944616) (lf 105564995944616)) (node (lf 1135030266232471708) (lf 120957285662756) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304359002305)) (node (node (lf 990879889489084556) (lf 1135024767264325718) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311925) (lf 8117414147233648443406) (lf 68723839311925) (lf 68723839311925)) (node (lf 125909316706469) (lf 130855843250256) (lf 125909316706469) (lf 125909316706469)) (lf 3211591)) (node (node (lf 55528088969251) (lf 6493992579054663139336) (lf 55528088969251) (lf 55528088969251)) (node (lf 7121298999747529801888) (lf 1802332) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8523735147) (lf 8781587036667273412678) (lf 8523735147) (lf 8523735147)) (lf 105563585773596))) (node (node (node (lf 2617319431) (lf 1135017067461705752) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723149) (lf 7305631306099873546252) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995625029) (lf 8560289133987883630618) (lf 51132995625029) (lf 51132995625029)) (lf 68726792364093)) (node (node (lf 10671546515) (lf 1008916278968844328) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 90169483231246) (lf 1564839) (lf 1564839)) (node (lf 139652943757470) (lf 8117459195324550135844) (lf 139652943757470) (lf 139652943757470)) (lf 3211529)) (node (node (lf 88521357582479) (lf 9150611997831264501844) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557138589) (lf 9445723835731228196878) (lf 106115557138589) (lf 106115557138589)) (node (lf 61029942616135) (lf 8707709976285125509168) (lf 61029942616135) (lf 61029942616135)) (lf 3277145)) (node (node (lf 125905692598437) (lf 7305703361494888349704) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276696404100) (lf 107764756545596) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8657952849) (lf 8560289163674697580624) (lf 8657952849) (lf 8657952849)) (lf 13423149096))) (node (node (node (lf 145137145552902) (lf 9150341751067296202780) (lf 145137145552902) (lf 145137145552902)) (node (lf 97318524477583) (lf 107761535320076) (lf 97318524477583) (lf 97318524477583)) (node (lf 122060220711062) (lf 7231916398394055458848) (lf 122060220711062) (lf 122060220711062)) (lf 9335178535360133824700)) (node (node (lf 828750302635278472) (lf 7084387488397454164012) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 9445426598155821203470) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313249) (lf 9445795905419894161444) (lf 70925010313249) (lf 70925010313249)) (lf 3490079)) (node (node (lf 8191210140627843072142) (lf 7305541231908302716936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575599) (lf 130852219371546) (lf 12953575599) (lf 12953575599)) (node (lf 8121032807) (lf 8560289146082511536176) (lf 8121032807) (lf 8121032807)) (lf 3244397)) (node (node (lf 15503532199) (lf 8117504215927661133832) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035271) (lf 140750642741316) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007267) (lf 8707908159957497610334) (lf 2007267) (lf 2007267)) (lf 13423198254))) (node (node (node (lf 106507) (lf 8264979100320919928860) (lf 106507) (lf 106507)) (node (lf 3288719405) (lf 8560136003903971360780) (lf 3288719405) (lf 3288719405)) (node (lf 6241869851) (lf 8191246169420499304480) (lf 6241869851) (lf 6241869851)) (lf 1148555359906676926)) (node (node (lf 33537319477275) (lf 1008916279774150708) (lf 33537319477275) (lf 33537319477275)) (node (lf 137451705696443) (lf 114358739402766) (lf 137451705696443) (lf 137451705696443)) (node (lf 9445746397716005126304) (lf 114362363281476) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3473719)) (node (node (lf 123705863954585) (lf 90169080578056) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268288176160) (lf 96768029491236) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1117020815994978472) (lf 8191246189211708604484) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3539325)) (node (node (lf 89464347826477860678582280) (lf 8559928838321111941132) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12175328519692063621130) (lf 140752253354076) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16712114405) (lf 136352327729216)))) (node (node (node (node (lf 1335431) (lf 126459138850916) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123400) (lf 6936669403027247153164) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449731087) (lf 8117360110635189665818) (lf 7449731087) (lf 7449731087)) (lf 140754200363192)) (node (node (lf 1234031379621265427) (lf 9372062967922403770396) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 103916265447589) (lf 8707854071681992327180) (lf 103916265447589) (lf 103916265447589)) (node (lf 105785658228184424664186958) (lf 140748495257636) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224751841)) (node (node (lf 1302559) (lf 1144037464077221984) (lf 1302559) (lf 1302559)) (node (lf 33538661785629) (lf 8191237152325639897102) (lf 33538661785629) (lf 33538661785629)) (node (lf 134705812644005) (lf 129757136912476) (lf 134705812644005) (lf 134705812644005)) (lf 3162443)) (node (node (lf 55528894308389) (lf 9445471630853560107016) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933327044768) (lf 1949806) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140203773452463) (lf 8707854103567829532742) (lf 140203773452463) (lf 140203773452463)) (lf 123155772080156))) (node (node (node (lf 4764917767) (lf 9150539907251877609496) (lf 4764917767) (lf 4764917767)) (node (lf 103915728511117) (lf 8781370831999322030092) (lf 103915728511117) (lf 103915728511117)) (node (lf 134155184283858) (lf 7305649331493499338784) (lf 134155184283858) (lf 134155184283858)) (lf 114852675792886373586534460)) (node (node (lf 14429642887) (lf 7896161319033439420456) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 107761669537806) (lf 1515577) (lf 1515577)) (node (lf 70925010329693) (lf 9445624768634053771300) (lf 70925010329693) (lf 70925010329693)) (lf 3178765)) (node (node (lf 122608365609119) (lf 9371954913417183887446) (lf 122608365609119) (lf 122608365609119)) (node (lf 7084401006900703232156) (lf 8781695092272004923406) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407277777095) (lf 8560172052492199690288) (lf 131407277777095) (lf 131407277777095)) (lf 3342685)) (node (node (lf 125906229502117) (lf 8707655911099364409352) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736546106338197510) (lf 122058407919676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315726417) (lf 8781695128555888640080) (lf 7315726417) (lf 7315726417)) (lf 136350717116456))) (node (node (node (lf 92919001325703) (lf 900814493943431196) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403519221903) (lf 122055186694156) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120967255) (lf 7305757417884556427296) (lf 8120967255) (lf 8120967255)) (lf 141304358985967)) (node (node (lf 32437673631771) (lf 9371810775139363586092) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 90169483231246) (lf 16711688377) (lf 16711688377)) (node (lf 70925010214945) (lf 114361021104176) (lf 70925010214945) (lf 70925010214945)) (lf 3408169)) (node (node (lf 53328528793629) (lf 5903597689503081414664) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325087) (lf 96767761055776) (lf 12819325087) (lf 12819325087)) (node (lf 7047258153) (lf 8781695110963702595632) (lf 7047258153) (lf 7047258153)) (lf 3539315)) (node (node (lf 15503581351) (lf 8707854069482969071624) (lf 15503581351) (lf 15503581351)) (node (lf 114912455598217) (lf 127556637229126) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859795) (lf 9445795942803289505896) (lf 1859795) (lf 1859795)) (lf 105565196386356))) (node (node (node (lf 147336437276682) (lf 9150449837458353291292) (lf 147336437276682) (lf 147336437276682)) (node (lf 3288703017) (lf 8191237151226128269324) (lf 3288703017) (lf 3288703017)) (node (lf 68725718605853) (lf 8781587015776552484896) (lf 68725718605853) (lf 68725718605853)) (lf 8658083961)) (node (node (lf 51131384569883) (lf 1144024269400817728) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026805) (lf 129751902421006) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023779) (lf 130855037943876) (lf 15504023779) (lf 15504023779)) (lf 3522875)) (node (node (lf 123708011454621) (lf 107761266884616) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744817) (lf 114360215797796) (lf 141300197744817) (lf 141300197744817)) (node (lf 8389501035) (lf 9445624786226239815748) (lf 8389501035) (lf 8389501035)) (lf 85772107743256)) (node (node (lf 97318121824393) (lf 87970325725196) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712269) (lf 130857453863016) (lf 1712269) (lf 1712269)) (lf 16980549845) (lf 14362935382)))) (node (node (node (node (lf 11074084997) (lf 139654889193596) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 8191048000041778364428) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 8560136011600552755226) (lf 15101206729) (lf 15101206729)) (lf 17114833147)) (node (node (lf 115459056910483) (lf 900814494077648926) (lf 115459056910483) (lf 115459056910483)) (node (lf 134153036562613) (lf 9445732841830971326476) (lf 134153036562613) (lf 134153036562613)) (node (lf 140202833862871) (lf 8191147092427720228900) (lf 140202833862871) (lf 140202833862871)) (lf 1157564759124213952)) (node (node (lf 52228882915343) (lf 1135043458961997944) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187765) (lf 9445615749340171108366) (lf 106115557187765) (lf 106115557187765)) (node (lf 134705543946405) (lf 129757271130206) (lf 134705543946405) (lf 134705543946405)) (lf 3342667)) (node (node (lf 10773348927599370608674) (lf 108860778528776) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 680003) (lf 108863462883376) (lf 680003) (lf 680003)) (node (lf 139654017630382) (lf 8707863110767084290118) (lf 139654017630382) (lf 139654017630382)) (lf 138548935098396))) (node (node (node (lf 11208302727) (lf 9371954879332323426328) (lf 11208302727) (lf 11208302727)) (node (lf 1062946280693858444) (lf 7231862344203410636812) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 96767761055776) (lf 1761367) (lf 1761367)) (lf 141304224719085)) (node (node (lf 2214797321) (lf 9150548923247225389096) (lf 2214797321) (lf 2214797321)) (node (lf 4362543145) (lf 127552879132686) (lf 4362543145) (lf 4362543145)) (node (lf 6510338081) (lf 8191345250811324891172) (lf 6510338081) (lf 6510338081)) (lf 3326221)) (node (node (lf 122606218076303) (lf 9150621013826612281444) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298010295745849426076) (lf 1261594) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 131407143297191) (lf 8560181059691454447664) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 8412490009117514285188) (lf 8191237149027105013768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007083520135) (lf 140750105870396) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315529777) (lf 8781650099156684619868) (lf 7315529777) (lf 7315529777)) (lf 102266124582956))) (node (node (node (lf 110512261111941) (lf 7084333436405832597532) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176731410598) (lf 7231916387398939181068) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510256153) (lf 7305793446681575456800) (lf 6510256153) (lf 6510256153)) (lf 141304358756543)) (node (node (lf 102815008776339) (lf 1144024268058640428) (lf 102815008776339) (lf 102815008776339)) (node (lf 9150449853405299277976) (lf 8117306060842591354894) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345490641) (lf 129754184122416) (lf 141302345490641) (lf 141302345490641)) (lf 3457327)) (node (node (lf 53328528777241) (lf 6936615357632695353352) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325151) (lf 114359947362336) (lf 17114325151) (lf 17114325151)) (node (lf 128108608659657) (lf 8191246184813662093372) (lf 128108608659657) (lf 128108608659657)) (lf 3449251)) (node (node (lf 22542605918217) (lf 78074720927756) (lf 22542605918217) (lf 22542605918217)) (node (lf 936859236700815496) (lf 120960238452816) (lf 936859236700815496) (lf 936859236700815496)) (lf 8121131109) (lf 105565599039546))) (node (node (node (lf 1171471) (lf 1026930676673052700) (lf 1171471) (lf 1171471)) (node (lf 106114751783085) (lf 9445615748240659480588) (lf 106114751783085) (lf 106114751783085)) (node (lf 68725718556701) (lf 8707863089876363362336) (lf 68725718556701) (lf 68725718556701)) (lf 70926889590849)) (node (node (lf 51131384569869) (lf 9298167925027583557696) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504365) (lf 7305703364793423233038) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 122059079008326) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 8265006124671624773784) (lf 127552476479496) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197728441) (lf 129753378816036) (lf 141300197728441) (lf 141300197728441)) (node (lf 68726792429613) (lf 9445723865418042146884) (lf 68726792429613) (lf 68726792429613)) (lf 117657945423896)) (node (node (lf 97318121808009) (lf 103363488743436) (lf 97318121808009) (lf 97318121808009)) (node (lf 1941725) (lf 87971265249306) (lf 1941725) (lf 1941725)) (lf 16443416757) (lf 16913072252))))) (node (node (node (node (node (lf 155655) (lf 138552693194836) (lf 155655) (lf 155655)) (node (lf 101716705222793) (lf 122055186694156) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449747535) (lf 8781388854094412939290) (lf 7449747535) (lf 7449747535)) (lf 141303956283625)) (node (node (lf 81605370723245044522893318) (lf 9150539909450900865052) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318457409704) (lf 9445624755439914237964) (lf 97318457409704) (lf 97318457409704)) (node (lf 15101305045) (lf 107763145932836) (lf 15101305045) (lf 15101305045)) (lf 8657838145)) (node (node (lf 121508719730843) (lf 1026937276695609428) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 8781442890692871716878) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132963) (lf 120960238452816) (lf 130307766132963) (lf 130307766132963)) (lf 3293509)) (node (node (lf 15235063971) (lf 87970057289736) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 1605700) (lf 141300197695665) (lf 141300197695665)) (node (lf 138554371768492) (lf 9445795923012080205892) (lf 138554371768492) (lf 138554371768492)) (lf 94568469331996))) (node (node (node (lf 1105927) (lf 8265006119719660945432) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 6493974566855176880140) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134419) (lf 8707755000186771390490) (lf 14430134419) (lf 14430134419)) (lf 70926889492573)) (node (node (lf 10671562903) (lf 8412724190796216795166) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 9445804899425009385484) (lf 1564857) (lf 1564857)) (node (lf 123160269340830) (lf 8560136017098110894116) (lf 123160269340830) (lf 123160269340830)) (lf 3252619)) (node (node (lf 88521357615247) (lf 8412724220483030745172) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021037) (lf 8560280120191559106574) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074083391570215076) (lf 140753461313646) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162451)) (node (node (lf 125906229436579) (lf 129751499767816) (lf 125906229436579) (lf 125906229436579)) (node (lf 14295834821) (lf 129754184122416) (lf 14295834821) (lf 14295834821)) (node (lf 7449976881) (lf 8191345275000580702288) (lf 7449976881) (lf 7449976881)) (lf 95668786282536))) (node (node (node (lf 13355901063) (lf 7822176177757792567324) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060943) (lf 8707601870102859120652) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976533143) (lf 127554087092256) (lf 122609976533143) (lf 122609976533143)) (lf 9445872513900345131228)) (node (node (lf 87971199107208) (lf 6862999537914772619308) (lf 87971199107208) (lf 87971199107208)) (node (lf 94300641436780481642561560) (lf 6493947546356924235790) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 6510321697) (lf 8781650068370359042084) (lf 6510321697) (lf 6510321697)) (lf 3391763)) (node (node (lf 8191075032088930599054) (lf 6493884492663606050824) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228243487) (lf 120956614574106) (lf 4228243487) (lf 4228243487)) (node (lf 1908841) (lf 8560280138883256778800) (lf 1908841) (lf 1908841)) (lf 3359079)) (node (node (lf 6912548903) (lf 8117459179931387346952) (lf 6912548903) (lf 6912548903)) (node (lf 126458200121478) (lf 127556503011396) (lf 126458200121478) (lf 126458200121478)) (node (lf 1007733) (lf 8781713149551467921500) (lf 1007733) (lf 1007733)) (lf 125355869110316))) (node (node (node (lf 7379454317793297612932) (lf 9297969746852769595420) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1450033) (lf 8707655913298387664908) (lf 1450033) (lf 1450033)) (node (lf 1549304248956272664) (lf 8781532972581023940640) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 1153061709118554302)) (node (node (lf 102265185853586) (lf 9297996781644673400884) (lf 102265185853586) (lf 102265185853586)) (node (lf 138001394393243) (lf 103363622961166) (lf 138001394393243) (lf 138001394393243)) (node (lf 1153045214564942032) (lf 129754989428796) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359031)) (node (node (lf 106113677910173) (lf 8781289765007005958152) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862469153) (lf 130852622024736) (lf 70922862469153) (lf 70922862469153)) (node (lf 1117020816129425576) (lf 8781650081564498575420) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3416479)) (node (node (lf 57727649128457) (lf 7305550241306580729868) (lf 57727649128457) (lf 57727649128457)) (node (lf 876623) (lf 127558113624156) (lf 876623) (lf 876623)) (lf 7852564565) (lf 138550948364346)))) (node (node (node (node (lf 1204357) (lf 136354475212896) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 140746884644876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302181903) (lf 129752707727386) (lf 5302181903) (lf 5302181903)) (lf 1153058410180968632)) (node (node (lf 11678113926) (lf 9371954881531346681884) (lf 11678113926) (lf 11678113926)) (node (lf 1482805) (lf 9445669791436188024844) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 127554355527716) (lf 1826911) (lf 1826911)) (lf 141304358969569)) (node (node (lf 8117414157133615939724) (lf 1026943873765376096) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221912093) (lf 8560136005003482988558) (lf 35738221912093) (lf 35738221912093)) (node (lf 134706081112293) (lf 140751448047696) (lf 134706081112293) (lf 134706081112293)) (lf 3227975)) (node (node (lf 29140078338083) (lf 8117306057544056471560) (lf 29140078338083) (lf 29140078338083)) (node (lf 9445602264933595545776) (lf 1818718) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449960495) (lf 9445669823322025230406) (lf 7449960495) (lf 7449960495)) (lf 13423050780))) (node (node (node (lf 4764803079) (lf 7896161310237346398232) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511141) (lf 8117288045344570212364) (lf 103915728511141) (lf 103915728511141)) (node (lf 6241820741) (lf 9445732849527552720922) (lf 6241820741) (lf 6241820741)) (lf 114852675792889672658419772)) (node (node (lf 14429642899) (lf 1026930677478359080) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 1163278) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 8191246171619522560036) (lf 1843297) (lf 1843297)) (lf 3227913)) (node (node (lf 122606352326807) (lf 9298185950421209350228) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472885) (lf 8560289127390813863950) (lf 139101174472885) (lf 139101174472885)) (node (lf 57731273252903) (lf 7305793455477668479024) (lf 57731273252903) (lf 57731273252903)) (lf 3195229)) (node (node (lf 125906229469349) (lf 8117360100739585015816) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 108864268189756) (lf 1630279) (lf 1630279)) (node (lf 8657952817) (lf 8781650092559614853200) (lf 8657952817) (lf 8657952817)) (lf 123156577386536))) (node (node (node (lf 145138219294726) (lf 6641602571436743295004) (lf 145138219294726) (lf 145138219294726)) (node (lf 131403519221927) (lf 108861046964236) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510272597) (lf 7305703374689027883040) (lf 6510272597) (lf 6510272597)) (lf 9445872510601273245884)) (node (node (lf 101165808427144) (lf 9297996777246626889772) (lf 101165808427144) (lf 101165808427144)) (node (lf 16711622837) (lf 87970459942926) (lf 16711622837) (lf 16711622837)) (node (lf 8657838161) (lf 103365904662576) (lf 8657838161) (lf 8657838161)) (lf 3277089)) (node (node (lf 8191210140077751713934) (lf 8559919828922833928200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 140747824168986) (lf 12953575583) (lf 12953575583)) (node (lf 7047274537) (lf 8707863098672456384560) (lf 7047274537) (lf 7047274537)) (lf 3309933)) (node (node (lf 11745419427) (lf 9445669789237164769288) (lf 11745419427) (lf 11745419427)) (node (lf 114912455614601) (lf 114362497499206) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007251) (lf 9445777922907221852254) (lf 2007251) (lf 2007251)) (lf 116559910174766))) (node (node (node (lf 122891) (lf 9297996768450533867548) (lf 122891) (lf 122891)) (node (lf 3288719401) (lf 8707709956493916209164) (lf 3288719401) (lf 3288719401)) (node (lf 6376087579) (lf 8707755003485306273824) (lf 6376087579) (lf 6376087579)) (lf 2105473)) (node (node (lf 51129505521691) (lf 9298023806540972556346) (lf 51129505521691) (lf 51129505521691)) (node (lf 137451571470490) (lf 120955809267726) (lf 137451571470490) (lf 137451571470490)) (node (lf 1153045214430625952) (lf 120959433146436) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3522871)) (node (node (lf 123708011454623) (lf 1114120) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228420168508112928) (lf 103365099356196) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7449976939) (lf 8560181070686570725444) (lf 7449976939) (lf 7449976939)) (lf 3383707)) (node (node (lf 97318121824421) (lf 8707502790911056789516) (lf 97318121824421) (lf 97318121824421)) (node (lf 1712325) (lf 129757271130206) (lf 1712325) (lf 1712325)) (lf 16712114389) (lf 138551351017536)))) (node (node (node (node (lf 1335443) (lf 136354743648356) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034107016) (lf 7231817308207136849932) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1712209) (lf 8560081968405024210970) (lf 1712209) (lf 1712209)) (lf 8523849851)) (node (node (lf 10403111059) (lf 7822176178857304195102) (lf 10403111059) (lf 10403111059)) (node (lf 134702859460773) (lf 9445723834631716569100) (lf 134702859460773) (lf 134702859460773)) (node (lf 105784551419033653416149022) (lf 7231916400593078714404) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224751809)) (node (node (lf 18144022454287) (lf 1035953272043389028) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810925) (lf 8560172033800502018062) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108474179749) (lf 130856648556636) (lf 128108474179749) (lf 128108474179749)) (lf 3195211)) (node (node (lf 55528894341157) (lf 96766150443016) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602263833815416992) (lf 2097280) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17047609574) (lf 8781641079862801956934) (lf 17047609574) (lf 17047609574)) (lf 125354795368476))) (node (node (node (lf 4765048839) (lf 8265105198911463276568) (lf 4765048839) (lf 4765048839)) (node (lf 130304812916909) (lf 90169349013516) (lf 130304812916909) (lf 130304812916909)) (node (lf 134154714497220) (lf 8117306070738196004896) (lf 134154714497220) (lf 134154714497220)) (lf 141304224768237)) (node (node (lf 7895918115861830975622) (lf 8265096200508301541416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 108861181181966) (lf 4362543157) (lf 4362543157)) (node (lf 53332690051105) (lf 8117504231320823922724) (lf 53332690051105) (lf 53332690051105)) (lf 3195149)) (node (node (lf 87421577519247) (lf 9150611998930776129622) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697964) (lf 9445777878926756741134) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407277777063) (lf 8707746005082144538672) (lf 131407277777063) (lf 131407277777063)) (lf 3162463)) (node (node (lf 125906229436549) (lf 7305757404690416893960) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504384708614) (lf 127555966140476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726385) (lf 9445777915210640457808) (lf 7315726385) (lf 7315726385)) (lf 138549740404776))) (node (node (node (lf 110511187370119) (lf 8264916049926136627228) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384938639) (lf 129751768203276) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510272537) (lf 8117414157129253093408) (lf 6510272537) (lf 6510272537)) (lf 141304358985951)) (node (node (lf 85232590831888008332066826) (lf 954873083708735532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416524441) (lf 6493992582353198022670) (lf 12416524441) (lf 12416524441)) (node (lf 123710025212113) (lf 120958090969136) (lf 123710025212113) (lf 123710025212113)) (lf 3457321)) (node (node (lf 53328528793625) (lf 6051171642093026263048) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325179) (lf 103364830920736) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 7305793462074738245692) (lf 66527500738601) (lf 66527500738601)) (lf 3252619)) (node (node (lf 15503515783) (lf 8781641045777941495816) (lf 15503515783) (lf 15503515783)) (node (lf 128106595131529) (lf 129755660517446) (lf 128106595131529) (lf 128106595131529)) (node (lf 137455329886418) (lf 9445804950002544263272) (lf 137455329886418) (lf 137455329886418)) (lf 13423247412))) (node (node (node (lf 147337511018506) (lf 9298023790048298139676) (lf 147337511018506) (lf 147337511018506)) (node (lf 4362477613) (lf 8560172032700990390284) (lf 4362477613) (lf 4362477613)) (node (lf 68725987057749) (lf 8191345248612301635616) (lf 68725987057749) (lf 68725987057749)) (lf 8658083937)) (node (node (lf 33537319477261) (lf 9298113881832055013440) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026797) (lf 130851414065166) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369789603) (lf 140750642741316) (lf 15369789603) (lf 15369789603)) (lf 3350935)) (node (node (lf 123708011454617) (lf 108860778528776) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744801) (lf 120957285662756) (lf 141300197744801) (lf 141300197744801)) (node (lf 8389501029) (lf 8560226106682844512324) (lf 8389501029) (lf 8389501029)) (lf 94568200896536)) (node (node (lf 128104984289447) (lf 90169349013516) (lf 128104984289447) (lf 128104984289447)) (node (lf 1810629) (lf 140753058660456) (lf 1810629) (lf 1810629)) (lf 16980549813) (lf 15034024032)))) (node (node (node (node (lf 13221568645) (lf 8264843990133075312664) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 8559982881516640485388) (lf 59926672416805) (lf 59926672416805)) (node (lf 15034097864) (lf 8781496940485470027802) (lf 15034097864) (lf 15034097864)) (lf 16980598971)) (node (node (lf 2080579607) (lf 8486276979910565527582) (lf 2080579607) (lf 2080579607)) (node (lf 134152768102564) (lf 8707908114877520871436) (lf 134152768102564) (lf 134152768102564)) (node (lf 123710025162911) (lf 8707655926492527198244) (lf 123710025162911) (lf 123710025162911)) (lf 1157564758855778496)) (node (node (lf 52228882882575) (lf 1144050658216755320) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557187741) (lf 8117459183229922230286) (lf 106115557187741) (lf 106115557187741)) (node (lf 9003074085041039229124) (lf 130856782774366) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178833)) (node (node (lf 95119098552483) (lf 114358336749576) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 114361021104176) (lf 1613893) (lf 1613893)) (node (lf 139654017630382) (lf 8781650087062056714310) (lf 139654017630382) (lf 139654017630382)) (lf 139648446742556))) (node (node (node (lf 13355786375) (lf 6346436651858344083484) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877965025420) (lf 7674584201973245181964) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6376054855) (lf 103364830920736) (lf 6376054855) (lf 6376054855)) (lf 141304224653533)) (node (node (lf 3825410057) (lf 9150593959243499175976) (lf 3825410057) (lf 3825410057)) (node (lf 8120705081) (lf 129751902421006) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329681) (lf 8707854084876131860516) (lf 70925010329681) (lf 70925010329681)) (lf 3162383)) (node (node (lf 122608365592731) (lf 9372081032898448162936) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808193998979228) (lf 96767358402586) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1071984270166999206) (lf 8707755012281399296048) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3342687)) (node (node (lf 8412526037914533249156) (lf 8560172030501967134728) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 108864805060676) (lf 127008023044231) (lf 127008023044231)) (node (lf 8657903697) (lf 9445732885811436437596) (lf 8657903697) (lf 8657903697)) (lf 105564659515436))) (node (node (node (lf 110512261243017) (lf 6862999529118679597084) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071953480082833550) (lf 7305703363693911605260) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8120868889) (lf 8117450185926272122912) (lf 8120868889) (lf 8120868889)) (lf 140204578824415)) (node (node (lf 837756402579759250) (lf 8412670155297269645356) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1414197357364871227) (lf 8191093037137563779086) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 123710025113761) (lf 107764756545596) (lf 123710025113761) (lf 123710025113761)) (lf 3506479)) (node (node (lf 10625612834976808796184) (lf 7231763262812585050120) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1581121) (lf 120957017227296) (lf 1581121) (lf 1581121)) (node (lf 128108608659625) (lf 8560181066288524214332) (lf 128108608659625) (lf 128108608659625)) (lf 3187075)) (node (node (lf 26940786663433) (lf 5903597691702104670220) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044945627757707400) (lf 127557308317776) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8121131093) (lf 13423296570))) (node (node (node (lf 9961448981879698046982) (lf 1117002669220626460) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751783081) (lf 8117459182130410602508) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492374438441861204) (lf 9445732852826087604256) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658067553)) (node (node (lf 88521223397517) (lf 9371954901322555981888) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064504349) (lf 8117360104038119899150) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930430971973) (lf 127556637229126) (lf 59930430971973) (lf 59930430971973)) (lf 3178821)) (node (node (lf 1008911880453079196) (lf 129751499767816) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557105825) (lf 130852890460196) (lf 106115557105825) (lf 106115557105825)) (node (lf 13429788191944845590572) (lf 8707863109667572662340) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 123155503644696)) (node (node (lf 128104984289445) (lf 107761535320076) (lf 128104984289445) (lf 128104984289445)) (node (lf 1810573) (lf 6936696432321592819738) (lf 1810573) (lf 1810573)) (lf 9298276040562678857908) (lf 17047289982))))) (node (node (node (node (node (lf 286727) (lf 123159664394326) (lf 286727) (lf 286727)) (node (lf 128105521225897) (lf 127552744914956) (lf 128105521225897) (lf 128105521225897)) (node (lf 5436465167) (lf 96767358402586) (lf 5436465167) (lf 5436465167)) (lf 136905641238713)) (node (node (lf 96217938911367) (lf 8265105201110486532124) (lf 96217938911367) (lf 96217938911367)) (node (lf 105564995961004) (lf 8117504218126684389388) (lf 105564995961004) (lf 105564995961004)) (node (lf 139103322218709) (lf 108862657576996) (lf 139103322218709) (lf 139103322218709)) (lf 141304359002361)) (node (node (lf 103914654638221) (lf 1035944475950366804) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977645) (lf 7231970431693979353102) (lf 35738221977645) (lf 35738221977645)) (node (lf 128108474425541) (lf 122059750096976) (lf 128108474425541) (lf 128108474425541)) (lf 3342661)) (node (node (lf 124255955353763) (lf 6936696422425988169736) (lf 124255955353763) (lf 124255955353763)) (node (lf 141300197695649) (lf 1622086) (lf 141300197695649) (lf 141300197695649)) (node (lf 1957999) (lf 9445804930211334963268) (lf 1957999) (lf 1957999)) (lf 98966515908636))) (node (node (node (lf 1006706695) (lf 954873082366558232) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723173) (lf 6936696424625011425292) (lf 59927477723173) (lf 59927477723173)) (node (lf 117661972979858) (lf 8560280126788628873242) (lf 117661972979858) (lf 117661972979858)) (lf 70926889492541)) (node (node (lf 10268893319) (lf 7822257249148155150376) (lf 10268893319) (lf 10268893319)) (node (lf 1515687) (lf 84671925010446) (lf 1515687) (lf 1515687)) (node (lf 139653010940062) (lf 8707709969688055742500) (lf 139653010940062) (lf 139653010940062)) (lf 3547567)) (node (node (lf 105014166282395) (lf 9150593983432754987092) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021021) (lf 8707854072781503954958) (lf 139100906021021) (lf 139100906021021)) (node (lf 9003074085041038983332) (lf 7231970450385677025328) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211609)) (node (node (lf 99517413531813) (lf 140746616209416) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377215173) (lf 130853695766576) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944145) (lf 8560280156475442823248) (lf 7449944145) (lf 7449944145)) (lf 102265856147496))) (node (node (node (lf 13356032135) (lf 8264898035527627112476) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 96766418878476) (lf 61026049777679) (lf 61026049777679)) (node (lf 122060220809366) (lf 130852622024736) (lf 122060220809366) (lf 122060220809366)) (lf 9445872513900345000124)) (node (node (lf 101165808427158) (lf 7084360466799689891884) (lf 101165808427158) (lf 101165808427158)) (node (lf 12953526453) (lf 6936669404126758780942) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313297) (lf 8781695104366632828964) (lf 70925010313297) (lf 70925010313297)) (lf 3162395)) (node (node (lf 8191210140627843104918) (lf 6936606350433440595976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 122056126218266) (lf 8523341855) (lf 8523341855)) (node (lf 7047274597) (lf 8707854091473201627184) (lf 7047274597) (lf 7047274597)) (lf 3408231)) (node (node (lf 6912598055) (lf 8191246156226359771144) (lf 6912598055) (lf 6912598055)) (node (lf 128106595147973) (lf 129755526299716) (lf 128106595147973) (lf 128106595147973)) (node (lf 1666398940121808978) (lf 9445795936206219739228) (lf 1666398940121808978) (lf 1666398940121808978)) (lf 136350985551916))) (node (node (node (lf 900812294652502150) (lf 7084387479601361141788) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941189365801) (lf 7231970430594467725324) (lf 26941189365801) (lf 26941189365801)) (node (lf 1549304248956256280) (lf 9445615759235775758368) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 1153061709118423230)) (node (node (lf 1286173) (lf 9298023803242437673012) (lf 1286173) (lf 1286173)) (node (lf 138001528610971) (lf 107761669537806) (lf 138001528610971) (lf 138001528610971)) (node (lf 1013431976714698912) (lf 130854501072956) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408183)) (node (node (lf 123705863954589) (lf 84671522357256) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268288241712) (lf 140748226822176) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1049465172316979368) (lf 8781695117560772362300) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3441021)) (node (node (lf 89464347826477860678582308) (lf 8117206980551277395980) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 876635) (lf 129757136912476) (lf 876635) (lf 876635)) (lf 7852564533) (lf 13423345728)))) (node (node (node (node (lf 1335429) (lf 138553498501216) (lf 1335429) (lf 1335429)) (node (lf 8560081976655523119240) (lf 5903651734897633214476) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7449862223) (lf 130852219371546) (lf 7449862223) (lf 7449862223)) (lf 140754200461496)) (node (node (lf 11678236815) (lf 9150611967044938924060) (lf 11678236815) (lf 11678236815)) (node (lf 11363716799950966136868) (lf 8191345237617185357836) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 53332690034719) (lf 129753378816036) (lf 53332690034719) (lf 53332690034719)) (lf 141304358969537)) (node (node (lf 990895282651873420) (lf 1117015866312949856) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311917) (lf 7305793436785970806798) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307766132901) (lf 122060555403356) (lf 130307766132901) (lf 130307766132901)) (lf 3260743)) (node (node (lf 29140078370853) (lf 8560027915313891016712) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933595545760) (lf 1900648) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449927727) (lf 8191345269503022563398) (lf 7449927727) (lf 7449927727)) (lf 116558702215196))) (node (node (node (lf 2617368583) (lf 8265096191712208519192) (lf 2617368583) (lf 2617368583)) (node (lf 97318390243469) (lf 8191075021639542636556) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098999269653364932) (lf 90170691190816) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 114852675792889672658288700)) (node (node (lf 10671546503) (lf 1035937876733116456) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 96766553096206) (lf 1368215) (lf 1368215)) (node (lf 6510338141) (lf 8560181053094384680996) (lf 6510338141) (lf 6510338141)) (lf 3293449)) (node (node (lf 105014166282383) (lf 9372081013107238862932) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971869) (lf 8781650056275731136526) (lf 139100905971869) (lf 139100905971869)) (node (lf 13208364209916567371814) (lf 8117450194722365145136) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3244381)) (node (node (lf 125905424130181) (lf 8191147077034557440008) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736550504854511682) (lf 114361826410556) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449747505) (lf 9445732879214366670928) (lf 7449747505) (lf 7449747505)) (lf 125355600674856))) (node (node (node (lf 1188972293469052934) (lf 6862963500321660567580) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 105015240155279) (lf 114358605185036) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120885333) (lf 8117360113933724549152) (lf 8120885333) (lf 8120885333)) (lf 2089087)) (node (node (lf 1269787) (lf 9150449846254446313516) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 6936696425724523053070) (lf 12953526441) (lf 12953526441)) (node (lf 6510223393) (lf 107763951239216) (lf 6510223393) (lf 6510223393)) (lf 3309861)) (node (node (lf 1318945) (lf 8707493781512778776584) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 90170691190816) (lf 17114341567) (lf 17114341567)) (node (lf 66527500754985) (lf 8781650074967428808752) (lf 66527500754985) (lf 66527500754985)) (lf 3285391)) (node (node (lf 15503515811) (lf 8191345235418162102280) (lf 15503515811) (lf 15503515811)) (node (lf 128106595147913) (lf 120959567364166) (lf 128106595147913) (lf 128106595147913)) (node (lf 2056419) (lf 8781713150650979549278) (lf 2056419) (lf 2056419)) (lf 123156980039726))) (node (node (node (lf 221195) (lf 900825489059872796) (lf 221195) (lf 221195)) (node (lf 4362477615) (lf 7305793435686459179020) (lf 4362477615) (lf 4362477615)) (node (lf 1810525) (lf 8781541979780278698016) (lf 1810525) (lf 1810525)) (lf 8658083965)) (node (node (lf 33537051025421) (lf 9150539925943575281722) (lf 33537051025421) (lf 33537051025421)) (node (lf 137451705688218) (lf 122055320911886) (lf 137451705688218) (lf 137451705688218)) (node (lf 6913040483) (lf 122058944790596) (lf 6913040483) (lf 6913040483)) (lf 3309881)) (node (node (lf 106113677893785) (lf 96766150443016) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691421857) (lf 107763145932836) (lf 106115691421857) (lf 106115691421857)) (node (lf 1941613) (lf 8707755023276515573828) (lf 1941613) (lf 1941613)) (lf 14362001475)) (node (node (lf 92919941079177) (lf 9445372553860781031436) (lf 92919941079177) (lf 92919941079177)) (node (lf 1810641) (lf 140752387571806) (lf 1810641) (lf 1810641)) (lf 16712114357) (lf 139650862661696)))) (node (node (node (node (lf 89070240841860) (lf 138555109113976) (lf 89070240841860) (lf 89070240841860)) (node (lf 1417261) (lf 7305604284502109274124) (lf 1417261) (lf 1417261)) (node (lf 6510223439) (lf 8707655920994969059354) (lf 6510223439) (lf 6510223439)) (lf 8389615707)) (node (node (lf 14161207443) (lf 8264898036627138740254) (lf 14161207443) (lf 14161207443)) (node (lf 103366442524836) (lf 8560289126291302236172) (lf 103366442524836) (lf 103366442524836)) (node (lf 105785658228184424664121374) (lf 7305703376888051138596) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1157564759124410592)) (node (node (lf 52229017165851) (lf 1117018065336205412) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570810909) (lf 8707745986390446866446) (lf 68723570810909) (lf 68723570810909)) (node (lf 134706081079461) (lf 140752253354076) (lf 134706081079461) (lf 134706081079461)) (lf 3244363)) (node (node (lf 10773348923201055662114) (lf 103363220307976) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 565315) (lf 103365904662576) (lf 565315) (lf 565315)) (node (lf 16040902830) (lf 9445723866517553774662) (lf 16040902830) (lf 16040902830)) (lf 126454307012636))) (node (node (node (lf 9597689991) (lf 9150548914451132366872) (lf 9597689991) (lf 9597689991)) (node (lf 103915460010125) (lf 6493992581253686394892) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269653364932) (lf 8191093047033168429088) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141304224768189)) (node (node (lf 1253401) (lf 9150539916047970631720) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 114358739402766) (lf 3825639465) (lf 3825639465)) (node (lf 6510338129) (lf 8560226089090658467876) (lf 6510338129) (lf 6510338129)) (lf 3244301)) (node (node (lf 122606218076311) (lf 9298276029010826690656) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697948) (lf 9445804900524521013262) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108608413863) (lf 8781532981377116962864) (lf 128108608413863) (lf 128108608413863)) (lf 3211615)) (node (node (lf 6641602578041397330052) (lf 8117414143935113560072) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768159698950) (lf 129754989428796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8657936465) (lf 8560289170271767347292) (lf 8657936465) (lf 8657936465)) (lf 95669054717996))) (node (node (node (lf 92919001325701) (lf 9150359765465805717532) (lf 92919001325701) (lf 92919001325701)) (node (lf 131404458745999) (lf 130851279847436) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120885273) (lf 8191201133424225517600) (lf 8120885273) (lf 8120885273)) (lf 141304358887647)) (node (node (lf 102815008792731) (lf 1008916279237279788) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622825) (lf 7231862345302922264590) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490653) (lf 122057602613296) (lf 141302345490653) (lf 141302345490653)) (lf 3359023)) (node (node (lf 53330676293663) (lf 78074452492296) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819226783) (lf 107762877497376) (lf 12819226783) (lf 12819226783)) (node (lf 8121032745) (lf 8560172059089269456956) (lf 8121032745) (lf 8121032745)) (lf 3408249)) (node (node (lf 8486285992611741450374) (lf 9445723832432693313544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035209) (lf 130855172161606) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007157) (lf 9445804952201567518828) (lf 2007157) (lf 2007157)) (lf 123157382692916))) (node (node (node (lf 1206988891270258698) (lf 954873082634993692) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 4362477609) (lf 8707745985290935238668) (lf 4362477609) (lf 4362477609)) (node (lf 53332555767837) (lf 8560280130087163756576) (lf 53332555767837) (lf 53332555767837)) (lf 8658083905)) (node (node (lf 51129505521677) (lf 9371900858127027437632) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738222026781) (lf 140747018862606) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504007331) (lf 114362497499206) (lf 15504007331) (lf 15504007331)) (lf 3375425)) (node (node (lf 864779649745649816) (lf 114358336749576) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557171377) (lf 122056797306916) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315693613) (lf 8191345268403510935620) (lf 7315693613) (lf 7315693613)) (lf 13423018008)) (node (node (lf 128104447402121) (lf 1146892) (lf 128104447402121) (lf 128104447402121)) (node (lf 1941701) (lf 130857722298476) (lf 1941701) (lf 1941701)) (lf 16443547861) (lf 15302459492)))) (node (node (node (node (lf 11074117765) (lf 900812294651707416) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350157) (lf 8707556834106585333772) (lf 33538393350157) (lf 33538393350157)) (node (lf 102157552558725185994768402) (lf 7305793443383040573466) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 17114816699)) (node (node (lf 5838675991) (lf 9371720695450234617886) (lf 5838675991) (lf 5838675991)) (node (lf 134153036538020) (lf 8781695091172493295628) (lf 134153036538020) (lf 134153036538020)) (node (lf 140202833862815) (lf 8781442902787499622436) (lf 140202833862815) (lf 140202833862815)) (lf 1157563659344150720)) (node (node (lf 52231030431759) (lf 8265105231896812109908) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472891) (lf 8191246159524894654478) (lf 139101174472891) (lf 139101174472891)) (node (lf 9003074085041039229092) (lf 129757942218856) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211601)) (node (node (lf 99517145063587) (lf 120955406614536) (lf 99517145063587) (lf 99517145063587)) (node (lf 1459221260487139394) (lf 120958090969136) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449976937) (lf 9445777909713082318918) (lf 7449976937) (lf 7449976937)) (lf 13423067166))) (node (node (node (lf 10134610055) (lf 6420223628153316507676) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763625100) (lf 8117306059743079727116) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839052823) (lf 107762877497376) (lf 5839052823) (lf 5839052823)) (lf 141304224653501)) (node (node (lf 88520954929289) (lf 8486529186987256873000) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825541145) (lf 130851414065166) (lf 3825541145) (lf 3825541145)) (node (lf 53332689952801) (lf 8781641061171104284708) (lf 53332689952801) (lf 53332689952801)) (lf 3211535)) (node (node (lf 122606218043535) (lf 5239505895649074839560) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 103364428267546) (lf 4362592315) (lf 4362592315)) (node (lf 1044962122311188646) (lf 8117504237917893689392) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3514795)) (node (node (lf 8412526040113556504708) (lf 8707745983091911983112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200129735) (lf 114362363281476) (lf 126458200129735) (lf 126458200129735)) (node (lf 8657903665) (lf 8707908158857985982556) (lf 8657903665) (lf 8657903665)) (lf 13423181868))) (node (node (node (lf 756688309476966532) (lf 7084360458003596869660) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176731410574) (lf 7674638245168773726220) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120967193) (lf 8191237162221244547104) (lf 8120967193) (lf 8120967193)) (lf 140204578824383)) (node (node (lf 86871888846994) (lf 8412724198492798189612) (lf 86871888846994) (lf 86871888846994)) (node (lf 11585104751533025091610) (lf 8781388847497343172622) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 141302345490593) (lf 108864268189756) (lf 141302345490593) (lf 141302345490593)) (lf 3391797)) (node (node (lf 10625756950164884652056) (lf 7305550239107557474312) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738356260897) (lf 122056528871456) (lf 35738356260897) (lf 35738356260897)) (node (lf 136904835915977) (lf 8781541995173441486908) (lf 136904835915977) (lf 136904835915977)) (lf 3219847)) (node (node (lf 26940786647049) (lf 78074720927756) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249747592) (lf 129756331606096) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 8121131061) (lf 116560715481146))) (node (node (node (lf 9961593097067773902854) (lf 1135017067730141212) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 106114751766697) (lf 8191246158425383026700) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839366271999406669852) (lf 8781713116566119088160) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658067521)) (node (node (lf 103914654638235) (lf 9298276011418640646208) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860085) (lf 8191147080333092323342) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731139018789) (lf 129755660517446) (lf 57731139018789) (lf 57731139018789)) (lf 3195205)) (node (node (lf 1008911880453079192) (lf 130851011411976) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728433) (lf 140748495257636) (lf 141300197728433) (lf 141300197728433)) (node (lf 16980484325) (lf 8781695121958818873412) (lf 16980484325) (lf 16980484325)) (lf 136349643374616)) (node (node (lf 101716168319113) (lf 108861046964236) (lf 101716168319113) (lf 101716168319113)) (node (lf 1941645) (lf 8117288053041151606810) (lf 1941645) (lf 1941645)) (lf 2039929) (lf 123159530176596))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 125359358771296) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 128104984289417) (lf 129751768203276) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989319) (lf 114359544709146) (lf 6375989319) (lf 6375989319)) (lf 141303956185273)) (node (node (lf 95668115988614) (lf 9150593952646429409308) (lf 95668115988614) (lf 95668115988614)) (node (lf 105564995961000) (lf 8191291194421656813580) (lf 105564995961000) (lf 105564995961000)) (node (lf 15101304989) (lf 114360215797796) (lf 15101304989) (lf 15101304989)) (lf 141304359002337)) (node (node (lf 121508719763613) (lf 1117009269243183188) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977629) (lf 7305757407988951777294) (lf 35738221977629) (lf 35738221977629)) (node (lf 130307497681061) (lf 127557308317776) (lf 130307497681061) (lf 130307497681061)) (lf 3162439)) (node (node (lf 1351717) (lf 90169080578056) (lf 1351717) (lf 1351717)) (node (lf 141300197630113) (lf 1704016) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449960551) (lf 8191291226307494019142) (lf 7449960551) (lf 7449960551)) (lf 102265050841116))) (node (node (node (lf 1543577607) (lf 1026930676404617240) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 7231844329804901122060) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 8781641055673546145818) (lf 1744981) (lf 1744981)) (lf 70926889361469)) (node (node (lf 14429659287) (lf 954873083440300072) (lf 14429659287) (lf 14429659287)) (node (lf 1515671) (lf 87970459942926) (lf 1515671) (lf 1515671)) (node (lf 1144037465621446814) (lf 8707745998485074772004) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3178761)) (node (node (lf 122606352326811) (lf 9298167936022699835476) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557138605) (lf 8781641049076476379150) (lf 106115557138605) (lf 106115557138605)) (node (lf 1892455) (lf 7305757426680649449520) (lf 1892455) (lf 1892455)) (lf 3227993)) (node (node (lf 95119098552453) (lf 7231916385199915925512) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369674949) (lf 140749300564016) (lf 15369674949) (lf 15369674949)) (node (lf 7449944113) (lf 9445723872015111913552) (lf 7449944113) (lf 7449944113)) (lf 105564391079976))) (node (node (node (lf 1122313) (lf 8412471988117571960860) (lf 1122313) (lf 1122313)) (node (lf 11142328850567662002214) (lf 103363488743436) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 118211594469526) (lf 140748226822176) (lf 118211594469526) (lf 118211594469526)) (lf 9445872513899808129212)) (node (node (lf 101165338640520) (lf 9297969755648862617644) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416622761) (lf 8117261024846317568014) (lf 12416622761) (lf 12416622761)) (node (lf 53332555735073) (lf 9445777891021384646692) (lf 53332555735073) (lf 53332555735073)) (lf 3440927)) (node (node (lf 8191210140627843104910) (lf 7231754255613330292744) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 129752707727386) (lf 12953575611) (lf 12953575611)) (node (lf 66527500755045) (lf 8781641067768174051376) (lf 66527500755045) (lf 66527500755045)) (lf 3539303)) (node (node (lf 11745435815) (lf 9445624753240890982408) (lf 11745435815) (lf 11745435815)) (node (lf 110514274869385) (lf 130855037943876) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056437) (lf 9445804943405474496604) (lf 2056437) (lf 2056437)) (lf 138550008840236))) (node (node (node (lf 900812294652502148) (lf 900822190524940316) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 35737416622125) (lf 8117414146134136815628) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376104027) (lf 8117459193125526880288) (lf 6376104027) (lf 6376104027)) (lf 1153061708313116862)) (node (node (lf 18143888236557) (lf 954873084245606452) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466222637210) (lf 108861181181966) (lf 104466222637210) (lf 104466222637210)) (node (lf 1153045214564941984) (lf 108864805060676) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3424567)) (node (node (lf 106113677910169) (lf 87970057289736) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288241696) (lf 1343524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117020816129196200) (lf 8117459212916736180292) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3473789)) (node (node (lf 89464347790445215167578120) (lf 8190993956846249820172) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 876555) (lf 130856648556636) (lf 876555) (lf 876555)) (lf 16980582645) (lf 123158187999296)))) (node (node (node (node (lf 1204359) (lf 139653010145376) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 84671790792716) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6375989263) (lf 6936768489915630878746) (lf 6375989263) (lf 6375989263)) (lf 136905574121656)) (node (node (lf 95668115988614) (lf 9298275991627431346204) (lf 95668115988614) (lf 95668115988614)) (node (lf 1387172460663054372) (lf 8560280119092047478796) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 53332690001951) (lf 130852890460196) (lf 53332690001951) (lf 53332690001951)) (lf 141304358772929)) (node (node (lf 990895282853224588) (lf 1135030264822464608) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723839311901) (lf 8117450176030667472910) (lf 68723839311901) (lf 68723839311901)) (node (lf 134705812644037) (lf 127558113624156) (lf 134705812644037) (lf 134705812644037)) (lf 3342663)) (node (node (lf 55528357437477) (lf 8781388844198808289288) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602264933595480224) (lf 1933420) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8523735087) (lf 8560280150977884684358) (lf 8523735087) (lf 8523735087)) (lf 117658213859356))) (node (node (node (lf 4764852231) (lf 8412670144302153367576) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577765) (lf 8560009903114404757516) (lf 130304007577765) (lf 130304007577765)) (node (lf 120960574963908) (lf 6493992592248802672672) (lf 120960574963908) (lf 120960574963908)) (lf 114852675792889672121417788)) (node (node (lf 14429708439) (lf 1117002670025932840) (lf 14429708439) (lf 14429708439)) (node (lf 104465954029718) (lf 103363622961166) (lf 104465954029718) (lf 104465954029718)) (node (lf 53332690051153) (lf 8781541981979301953572) (lf 53332690051153) (lf 53332690051153)) (lf 3326217)) (node (node (lf 122606352326799) (lf 9150593984532266614870) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905906333) (lf 8707908115977032499214) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108608643271) (lf 8191237171017337569328) (lf 128108608643271) (lf 128108608643271)) (lf 3277149)) (node (node (lf 99517413499013) (lf 8560081958509419560968) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664488512300269574) (lf 120958896275516) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8657936489) (lf 8707908152260916215888) (lf 8657936489) (lf 8657936489)) (lf 126455112319016))) (node (node (node (lf 145138219417609) (lf 7084324429206577840156) (lf 145138219417609) (lf 145138219417609)) (node (lf 131404458762415) (lf 120955675049996) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167513) (lf 8560081971703559094304) (lf 5839167513) (lf 5839167513)) (lf 70927023726687)) (node (node (lf 17044376608787) (lf 9298023798844391161900) (lf 17044376608787) (lf 17044376608787)) (node (lf 12953526425) (lf 7231844330904412749838) (lf 12953526425) (lf 12953526425)) (node (lf 8657838113) (lf 108863462883376) (lf 8657838113) (lf 8657838113)) (lf 3375401)) (node (node (lf 18144022470681) (lf 78074452492296) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325103) (lf 1310752) (lf 12819325103) (lf 12819325103)) (node (lf 8121032805) (lf 8707908134668730171440) (lf 8121032805) (lf 8121032805)) (lf 3482023)) (node (node (lf 11745419399) (lf 8560280116893024223240) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035269) (lf 122059079008326) (lf 128107132035269) (lf 128107132035269)) (node (lf 2056403) (lf 8781713156148537688168) (lf 2056403) (lf 2056403)) (lf 102266661453876))) (node (node (node (lf 1155085) (lf 8265006121918684200988) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 8117450174931155845132) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332555817045) (lf 8560226086891635212320) (lf 53332555817045) (lf 53332555817045)) (lf 70927023841345)) (node (node (lf 51129237069837) (lf 1117002671636545600) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548349) (lf 127552879132686) (lf 1548349) (lf 1548349)) (node (lf 7181492323) (lf 127556503011396) (lf 7181492323) (lf 7181492323)) (lf 3359035)) (node (node (lf 123705863938201) (lf 103363220307976) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691323553) (lf 108862657576996) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315742821) (lf 8781541999571487998020) (lf 7315742821) (lf 7315742821)) (lf 16643981379)) (node (node (lf 128104447402149) (lf 84671790792716) (lf 128104447402149) (lf 128104447402149)) (node (lf 1941713) (lf 129757942218856) (lf 1941713) (lf 1941713)) (lf 16980549861) (lf 14228717652)))) (node (node (node (node (lf 9463472261) (lf 139654620758136) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350181) (lf 8117261023746805940236) (lf 33538393350181) (lf 33538393350181)) (node (lf 184724396580942) (lf 8117414153830718210074) (lf 184724396580942) (lf 184724396580942)) (lf 8389615675)) (node (node (lf 14161240211) (lf 7084324430306089467934) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520925860) (lf 8707863078881247084556) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 105785658228184424395685918) (lf 8117360116132747804708) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1157564759124410560)) (node (node (lf 52229017165839) (lf 1117019164847833190) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570745373) (lf 8781532962685419290638) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307497435301) (lf 127558247841886) (lf 130307497435301) (lf 130307497435301)) (lf 3260747)) (node (node (lf 10773348927599102173218) (lf 107761266884616) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 581699) (lf 107763951239216) (lf 581699) (lf 581699)) (node (lf 17047609518) (lf 8560289158177139441734) (lf 17047609518) (lf 17047609518)) (lf 136349911810076))) (node (node (node (lf 10134560903) (lf 9150593950447406153752) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884133) (lf 6936714439023520940044) (lf 130304812884133) (lf 130304812884133)) (node (lf 134155184283844) (lf 8781388857392947822624) (lf 134155184283844) (lf 134155184283844)) (lf 139105067180221)) (node (node (lf 1677910025) (lf 8265105207707556298792) (lf 1677910025) (lf 1677910025)) (node (lf 8120639541) (lf 120955809267726) (lf 8120639541) (lf 8120639541)) (node (lf 8657838175) (lf 9445669804630327558180) (lf 8657838175) (lf 8657838175)) (lf 3260685)) (node (node (lf 105014032031887) (lf 9372063005305799114848) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401632412) (lf 87971265249306) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407143526599) (lf 8117459201921619902512) (lf 131407143526599) (lf 131407143526599)) (lf 3277151)) (node (node (lf 8412526040113757855906) (lf 8117450172732132589576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023060679) (lf 130854501072956) (lf 127008023060679) (lf 127008023060679)) (node (lf 8657936433) (lf 8707863122861712195676) (lf 8657936433) (lf 8657936433)) (lf 98967589650476))) (node (node (node (lf 110511187370117) (lf 9297933718055750565916) (lf 110511187370117) (lf 110511187370117)) (node (lf 855780697969049742) (lf 140746884644876) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120967253) (lf 8560136014899087638560) (lf 8120967253) (lf 8120967253)) (lf 141304358887615)) (node (node (lf 102814874558611) (lf 1117002670294368300) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622809) (lf 7305649321597894688782) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212065) (lf 127555160834096) (lf 123710025212065) (lf 123710025212065)) (lf 3440943)) (node (node (lf 35736342732825) (lf 6493893499862860808200) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325167) (lf 108862389141536) (lf 17114325167) (lf 17114325167)) (node (lf 136904835916005) (lf 8117459208518689669180) (lf 136904835916005) (lf 136904835916005)) (lf 3424633)) (node (node (lf 1384489) (lf 8560289124092278980616) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747652) (lf 140750776959046) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 8389599349) (lf 138550545711156))) (node (node (node (lf 94568470126724) (lf 1008916278163537948) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318524526761) (lf 8781532961585907662860) (lf 97318524526761) (lf 97318524526761)) (node (lf 68725987057693) (lf 9445723845626832846880) (lf 68725987057693) (lf 68725987057693)) (lf 8658067577)) (node (node (lf 51131384602653) (lf 9150593972437638709312) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311931) (lf 7231916388498450808846) (lf 68723839311931) (lf 68723839311931)) (node (lf 126459139874978) (lf 120959567364166) (lf 126459139874978) (lf 126459139874978)) (lf 3522881)) (node (node (lf 1008894837821505688) (lf 120955406614536) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557171361) (lf 127554355527716) (lf 106115557171361) (lf 106115557171361)) (node (lf 8389500973) (lf 8560280149878373056580) (lf 8389500973) (lf 8389500973)) (lf 116558433779736)) (node (node (lf 101716705222821) (lf 96766418878476) (lf 101716705222821) (lf 101716705222821)) (node (lf 1613965) (lf 140753461313646) (lf 1613965) (lf 1613965)) (lf 16443547829) (lf 16644636792)))) (node (node (node (node (lf 13221798021) (lf 900814493674995736) (lf 13221798021) (lf 13221798021)) (node (lf 59927477755949) (lf 9445426597056309575692) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430150867) (lf 8117450182627737239578) (lf 14430150867) (lf 14430150867)) (lf 139654890217658)) (node (node (lf 5838725143) (lf 9150539910550412492830) (lf 5838725143) (lf 5838725143)) (node (lf 516153) (lf 9445777877827245113356) (lf 516153) (lf 516153)) (node (lf 140202699579551) (lf 7231970443788607258660) (lf 140202699579551) (lf 140202699579551)) (lf 3162371)) (node (node (lf 86441664369572614550798358) (lf 8412679184486756958292) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021045) (lf 9445624756539425865742) (lf 139100906021045) (lf 139100906021045)) (node (lf 8707908163813707907236) (lf 130857453863016) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244369)) (node (node (lf 125905424130211) (lf 122054918258696) (lf 125905424130211) (lf 125905424130211)) (node (lf 178126521409602) (lf 122057602613296) (lf 178126521409602) (lf 178126521409602)) (node (lf 8657952877) (lf 8781713137456840015942) (lf 8657952877) (lf 8657952877)) (lf 136350046027806))) (node (node (node (lf 11208351879) (lf 7084306414808068325404) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488437388) (lf 8191093036038052151308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609976631495) (lf 114359947362336) (lf 122609976631495) (lf 122609976631495)) (lf 141304224522429)) (node (node (lf 101715631349897) (lf 9150611973642008690728) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639529) (lf 140747018862606) (lf 8120639529) (lf 8120639529)) (node (lf 6510321745) (lf 9445723847825856102436) (lf 6510321745) (lf 6510321745)) (lf 3244303)) (node (node (lf 122608365592719) (lf 76974940848136) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523358271) (lf 107762474844186) (lf 8523358271) (lf 8523358271)) (node (lf 1071984270166769830) (lf 8560226095687728234544) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3391845)) (node (node (lf 8412526040113757855876) (lf 8781532959386884407304) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 117661167575174) (lf 120959433146436) (lf 117661167575174) (lf 117661167575174)) (node (lf 7047094321) (lf 8781695135152958406748) (lf 7047094321) (lf 7047094321)) (lf 116559775957036))) (node (node (node (lf 900803497552822404) (lf 900818891990007836) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959783715618958) (lf 8191147079233580695564) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1549304248956272724) (lf 8560172043696106668064) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 140203773386943)) (node (node (lf 102265185861787) (lf 9150611975841031946284) (lf 102265185861787) (lf 102265185861787)) (node (lf 105016045559963) (lf 9445471634152094990350) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345474209) (lf 120958896275516) (lf 141302345474209) (lf 141302345474209)) (lf 3473717)) (node (node (lf 10625756967207516209176) (lf 8117206978352254140424) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221944865) (lf 127554087092256) (lf 35738221944865) (lf 35738221944865)) (node (lf 136904835899561) (lf 8560280145480326545468) (lf 136904835899561) (lf 136904835899561)) (lf 3375485)) (node (node (lf 31338833158153) (lf 6936615359831718608908) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044949476249731208) (lf 130855843250256) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 8389566549) (lf 123157785346106))) (node (node (node (lf 9961593105863866925062) (lf 8265096193911231774748) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 864788446912544936) (lf 8560181039900245147660) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441861148) (lf 96768029491236) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658034785)) (node (node (lf 121506840682651) (lf 9372062987713613070400) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064438813) (lf 8560081961807954444302) (lf 33539064438813) (lf 33539064438813)) (node (lf 59930162274341) (lf 130855172161606) (lf 59930162274341) (lf 59930162274341)) (lf 3227973)) (node (node (lf 1008911880453062808) (lf 140746616209416) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197728417) (lf 1441840) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906676909) (lf 9445777908613570691140) (lf 15906676909) (lf 15906676909)) (lf 86871887822876)) (node (node (lf 128105521160357) (lf 114358605185036) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465223) (lf 8560009910810986151962) (lf 5436465223) (lf 5436465223)) (lf 8658034793) (lf 125358553464916))))))
set_option maxRecDepth 524288 in
private def p26056 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c049836f0702021c287c249055d1416282850f0ba53cc626b8da6813b0e04793407f805e01ac1cb86a90d7a1c24024804b00fa01fc1d7809d06863cbe0e08f248d47089c27f86a29e5b01ac35486bd009201f4795c0b5022205da793c0371e4d3ca61b7824f050d3c9e01c82ae9e4b012c02482bd0dc53c8e26b84a284bb09740f246af8de61aba790c2271901019e103806580ca00240334f1f8056285a0dfc1ff055d06de0df800d036d3c7601f8253011536ae09982ae9b0f361c20384091b553c6e10482ae8dd70a8437c86ea9dc31a64770869a9e2f15a42b384f10a81305e09c8f169423305c5128a1101d6299a60bcf1b01ce03d460b4f1b98a603bc5fd4f198d521ace3ae86b286c70d8c5dc472f8e5e1d343804f1781ba3c5600780889e27195c12a859697fb1acc3ae86a9142f02e40244a0d941a03cc07480f7142d28365fe80f901e228325feca2b01da2ff2788c4c908fd3b2e26c8eca9e1f27fc07c8bd89e1b05ec0bb82cf07153c2e167805c9e1314cc783c607055d1cf600881b88d931cf43644f0589f61a8a781c4c308f93c0605c804e9dff045477ec4b91df702e40ae472b8e561c7277cc2cf1def0e2415580c68d571d4c355804e9cfb10ac73e4ef585560e22779c6b70d96057a778c2d7055d3bbe01a808a9ddb04bc7744d899d820abc303869c9b0f366c6c4840d1b0d366e20184011b353bae21584c108f53ba626e8eca9dcf197c2524ee5803202fc0fe80669dc719542cb4ee18bce192276fc61b05d13b7616783889db712c423f46b98de61ae2365c74d0d951cae3ae872a8dcf1b9c1504ed99c3611fa76bc65509aa129244dc0350111226644c83b711353b5629885948d8b01c435886b30eb61d7436286a901a6000c0254ed380823b12768c04101113b3e25f84cd18b53b3609784a49d9719542524ec980760f1c1e04ec78a62164a762c12f01113b0e115827e9d830dcc1c282ae9d7f12fc2668c729d7b14c41e283c09d7712fc5874eb9899635e275bc6550d29369e09784a29b47368c6d384b5097e36ea6d3cda31b4e12b46d64da3896e132c2608da29d6b37bc1e04eb380c2017c16980c49d6304a409682ae9d5f070c6ec474b8e721d2a00fc01f07513ab616980c89d5702ac2224e4f86a6393a754c2d504213a9e16482989d4b012435dc6bb0eb61a9a511ca2301de3132751c2a70546052a750c02500e61acc3ae86a900911c6638c83e89d3f0e5420b839f1d3b1bf438e4e9b80e6105c74cc6b90de61c8274bc35105cd3a561a6838a9d2701cc35a804b1d231d4c3554e8f85ae382a746c0a30189304607a8c109d17034416e4e89854e0a8c0a04e8785aa182a742c46b0232034a741c2ab07213a0673b80729cff1af437ec75d0df939f61ca8e799cf201c273dc39500e639e61cf8e778d721bcc3824e758e161d4c35f4e738e661d6c38d46f78dee1be43b446ef8ed61bba738c35504ad2cfe0778b3e9cd70d247354e6f97822cfc08c8ab08a07140c2e94e6d85aa3932735c1c704f6095a734c55f0c15399e1ab85948dc7079415086e30d9d39962f9829a9cc714440dd46e181f22eca352c6a50dc1398619582c51cbf17cc14c4e5d82322cda369c74f0da5283e5108a4f01d6283a3abc7590ead396e1628298828f1b743aa414382860aac0a34e59967a03bc5d74e578be6191272acc25151e039c63a4e538bda0b2c3054e5189e214f236ec7630db9393e30e86648e871dac3a14e4d8bce182a725c0f5166d39262fb829a9c8f0d5c3338e4584960aba721c0ef01ce2d6a720c61d0ba538fe66c8227148938f61148cca9bdb18746f6425d8e861dac367425b84b60aa412e4e3b85a638da71cc0a1018d38de05380c69c6b06040ea464b824a048415746478c96171c32342eb8c360baa719c0a71c63107c2224e2f8bd220ca716c5cd0a3914960e684f50a75147e2e385cf08610e4e28f85c90a49032e2158ab68187032c15380c2871f0e4c151838e9c570d3433248bb85a608421b8c38306e20aba3a4c7490dff1d4c37f48b9859a084445bc2a90715184616886108e4b1bf43ae8724906b0b54308421384260aac3334437859a0b4c0be442f885e172c21b46d98e9e1b62330c0a91bdd084e22285cf0cc1083610682a5042520ce16a860e906320cc4188835089620da45ac2d70c2122ce16b860e916322c445c88bb089622d2458c8b1116e113445948b188a2115c4584833905620cc226882c9057114422b882a9c5313c429d4e278bd21822712c0af093e0d64711c4450b9e1992710c0890116018402f80af06aa0b4c6f74e1f872a13ec1d046a380e61ad435186ff0741387635b8e1b8e9a1cba70cc39509fe0e8270bc1e10095385638186cd8e721b32709c02f1c23090c704407380d201ca707c1dd1c1b00ac0254e0b8bce1832704c06b00fd381e008800d1c0b081c0304e03859e0e42383c75b0e0d1b8e3b586e29c030d241304dff84820a0a6fec1f900c137ee017807e9bf308040304df186b218646f84df78eb61aea6fac0bd055d37ce3ad86c49be3127434386649bdf07241574ded86a60bb26f5c19f035a00526f4c2cf02da03126f3c1d10a8137962c681c5048d23062a285511181378e0e4853a9bc3151427685009bbf029c2224ddd840a07cc1574ddb80860f0a6ecc4ed0a59375e0cd81a70029) (q (ReplayFast.packedGroup 6 0x1241a1809b04ca3cba822c02b075d410e25f904188563a7a81fc0ef00e140f62b08832839700540e582aea0770b5c0645039801200440de503784aa40d6096808ca0670f3401d8752a0631a6c34c85e7106540be30c86870c8540b6020808a867f19bc19f8366a0570cb47534e739ce6124276dc6190cc91c562338eda84bb1ad435986ff1c3209741d046d1844e01ca280c3590cd1097601586a90e12012402583b1057a09720f2c1e50da2140207fc12f02f9021e07f80868da31c543685029807a0dc2813c4d51ecd1c863908416a04b408c74c86a0a04703d4038502187fe133478f901f8122105a7b0cf610d4d0fa61f48e1b08f540760fd822f0511406e1c39019825e05ea80bc073202b1acc80a871d082d405601586b10d6a1c1c748804908a60eba809c387051140462029011082d1c863608720a0231c6c6fb8d9a8d43131c20b40918d5e1c82003c00701221a826acc3ff1ab13e9e76f80e2960f10145834d2787fe3e9c6934d5d8e161c7a693c02b0d521c24693472b8e5612026acc02b00e21ac435a87071d22349e1d8854b1c19314623486e4960f0ffc200840318a235746938b071ab2403e097882aa01b20ac1288eb1070207dc13f500b85920312804cdf71ff939fe73f83a0832b0e8438187050d9a1abc0ca80050095401e21d84929c2b38540ca500588563fea801c1d7050540062878fff827a02227fec02f081601f27fdcf030e5a1bfc1cf4ff9892610e41df4fc981c23f2406e473f80760f0439f83be9c23104470844c98c4613242404ff7856e18027fac61d06a6198a7f9c13911353fc622583ae9e0710ac78144f5839a13d40c24fef815e1122392c39f0e4a118278dc1f51e353fb620686c28a1f0224287808a9f573eac03a4fb581ea3ed27f5c25304aa0aba7f4c0351d793f9e09e813f055d143e1aa850e9fcb006401a8dfc9fc7108c2234fe19fbe3c7a7accf1f0056101c21d8f589fbf1aa435980709fbb10fc2124fdb834600527ecc2a302893cee01e803f055d3abe2048f3a9b5704dc6d5425d838609747574bfd804a2ff27dac3971f693f5e00881ba9fab11042124fd38032017a7e8c045055d3f362078fcc9f9f030c3b84fcd822e01f27e5c35105d13f261a88ede9f8f07847064fc5859203227e1c0b91e093f0627d8fbf9f5601c27dec5310ac93eee10c80729f3b17b47ce4fb99f5237ea7b5c0191ed53ede2f682989f6b10ac39c4fb3825e226a7d8cf1d1d62226a7d7c21909fa3eb60398fab9cee0e827d4c6bd1f4f1acc0394fa5836a06e428a82989f470ec412085270b293e8621d83ae8e331ae438c4f9f8ba21112294c4090a513e76165860c9f37004c0dc4f198432077478c8e0c9f330b2c14c4f97876239d46fd4f839f0601227cac21903ba3a4a7c9c1e11eee3cde79b804a9f2320ac1288f1d025a04a47588ddd07020a1a3a2c7450e2a14027c7c34f1dbd3c6678c80729eeb3dd40394f6980363da27c6c1f100b93e2e31c85d2813b08bc04e4f898d3a1a6c285c6190cd1140e28585028c8b1a143224f8781123e1601e82ae9eab10447aa4f839e6e0e7a7c0c5f91d4d027600c81f905063ca4144824b013a37d605f8df49ebb110c059469f88ce3d720c5c18b0d3d3dfe35c80709efb0ebc7bdcf79073d14a627e85289ef31c1c37d4f7789fa0e827bace0d1ee7063c1d04529874214a437d870707613dc62498f6f8e6e1c327b6c01d045a01da7b5c20100b93da61e3803b00bd3d9e32a84a09ecb0abc7b1c0a9015a00527b0cdf700f93d7e2e88522877b14c41de4f5d895a11f27adcf3707413d663538707075d3d5e793805c9eab00947084f53847a0a227a8c6690d2d3d3e1c381749e9b0e1c0be4f4b8b9e111a7a4c207050d0ed621c83b49e8f10ac1cf4f458302005228cc387050d142628485190ba53d0e32a86989e83195c79fc0bd03e13cf600d803b078e018279dc52907613af600c8ebc9e0b00940244ebd83f20172742c251011539f66ee82869cf310ec3a74e2182560aba6cdc02500f9027604e805c9b0f0884039482b84a202323b5c0251c111d8e020808e8ec318741a982e88ebb090c6fd472782321c9c3adc00300f91d6610a82888ea714c41e0475180823af20f8c1f104060aba3a7c02f075d1d3601286b11bee38223a0c439075d1cfe01a8e208e7301a473c473380d239f2394c3951e091a8e1ca86a28e4f01b474246f988ba20aa1cfc395073d0e761ca839c87430e541d043b5872e0ed21d6c39707590ece1cb83b287630e5c1d840d380da034a040c06b010101ee035807a810701ac041407d80d601f21d7c397075d01c6034807080eb01a403a46f39b0e0ffc6cd46f18df21bc2373c7590dcd1b0637986c08dcb1d7437240078eba001a391c74f0e8102463b180908e2f1d8c3b047158ec61cfa36ac76b0da90b0e39c82c28e271d3439447118ea61c9a385c7530e1510763ad841c8d871d6c361469f8eb61a7a376c75b0e6517163a885c4883b1c8c20e43e98e2e0fa2374c71507d11b9638983e88d871c441f442c38dda0b0a150c6e905411a8637282a081231b0c04840078d42001a34fc69f000d3ce607d80dc9bf7102c0358dfa9cd3108c7554e2f85aa39a22afc55f1c5d1cde3a687369e6f1bf43544f358a5e174a799c43b07d20ebc389875d0e11021e09180dd02f6) (ReplayFast.packedGroup 6 0x1a8215bc3d51c09051e15b81469ebb137488b43678cee0d9a73cc40b1cf11be605a86f89e4308a4790441d84a21652021c0431eb90e661cc841c9c0f0f547034dd98a8a3762875c01921d54176205905ca0ff137c83f503b814e40ea8b9c1271dd145c63488e8e99370b2464d502b8be640aa717c5e91c5d206640b87ed0cf220623b3c37b05111b4e3698766a2df00ec1e58dfca2db3a741d0516b8e3a45a62669096a2cf04840ba5165840201922c7c58f0929458e37d8f469ccf399c2c95133803244ca898c3d500ce081c898841a8ab713c42ad8de2a2c31014821515f805601228aec3ff0761456e07e82df024a036a79fd15b00be3cfc030515b807200dc6fa81f100c9445609380fd01b912e625c843b080e124a709c02f081644547094dfd803237f28acc2d70c19455e00d83d31c09455638e9150a2a743bc1575151880a416a8a7c56f0d8541a620290688d3f10ac34f514d81363c928a5c401095e105a84ec401213945260118a16a28f03d4399514584421ca2881d1030d693cde0f18f371c3d450e1f08416a2831dec22a8804a27f17ac304501787fe405a801c241200544f61cb8467080e1b0a89ac02b18a9418620280ef00e21acc8304ff9881e3fe270ace1507413fb620286a09f43103c03e45dd88ce3fb2241c0351d090c8e1918f8e8747120c1d1842e828f17740a38ff69e8b01147a24c55880e3e8221ac52107ea14721d3c3a70a360fe421a4bfb814e031219fc613226a0cfa08ccbfb02323152508c6170c5928365068a109bb307142c68dd8a27717642a99139857e18020a5c0af029544de3408ba686cf175c2aa860085770aec2eb82f70c2e0d9c89ac6f70c5517762ee828c8d271a4c1688e0aa26707e40dc513182e60a22897c3570ccd44b61a782eca25719f41b55129869e165a893c55d0b25449615682609fbf00947ef804aa2470b1c2fb81ab053544862f682cb0c1d447e16585ed052d3e8e2058fa2a23b1b9c36b8246a237090414351198b9a146a74ac2d10d1a3a5277bc2cf02da3bda79cc1231e2a3ce288bc6590262129288ace751d5d444e21787fc8e7722d441a80648d831b0439d500788ce401a888c0f500e9443e00c829103fa06d2886c01721d9442e07c8074a21314d471a5107822241da362c0690d89441614881ff0369440e7488f00a203010476883bf022210e424950ff85920a5287ec03b00c143ee0178eaea1f3094481650f78bda3a9a7b0cf6100911cf6004873ca1eb004429283c0a1e70f2c878c03b07810416082823100ed43be049812101b943b60828076a1d707b40c081b49c3b387403a50e983f20a22873c5150a0e174a872c1651da1438e00d83a8a1c30b24063474f88161d3a86fc4cd0172429a7d1c02f1bee1c1c7d18e08a1bb06e40db81830526174a86dc02b08763dc41d740d388d203ac06950d98996105a7fcc4670dda37dc2598fcd022e008c7fc474f8e0e37dc017874f00fa419e21c9066a1af0094797818f009543560128f92876300ac1d850d381ea3f82868c39f0e5e11ea867c08902fa00f401f8ec0a19b172421a50cb8a1a160a864c1231da13dfe1df80a71d651cc607a847f1efe1cc2863c43f012e1092396c72d218b1bfc1ce50c386ea0a02860c63d0b0542fe1ba90bd83ee0a22832c0f520ca01d285dc1391da142e62018b909fa3010c7e850b78e4e1ac285ac0a3094542ce26784b718f142c602083bea15f0b3c1c650ad814e111a855c2ab05460322854c7970f1a11343c750a7804a101480fd01f00913f5e0048fd6a14b1e5c22b8790a14704440474fcb81c23f2c06e50a187fe133420b509f802606ea84ec4bd082d426e7eb805ca133102c3a75097880a105a355c6ab0d6942560eb804e8be312142f88642893b12741ac8666a1270f042235091888a20c2845c30b06220bfc47048c391860bec42582f1109d0bee46182f505f62312839c229211522be83988af0a9222b2847c0251ec2012a83ecd1d0452338271ec401096a105a535c5310b2a095c02088c9888a0f0a461c84d11860c1c464421f94d641f410f4a6b94d638f45224a6b94d6298a846c107066d4226465908914a6422e1118c8ca113232c11282291465232e84488cf118e0bc44655089a112232417e88c4a1130bdc18488c2a10f3d6c02440a5814a028400a5085880a3822841c4051d4b00947528e08a10315543d6507f820e18fc244507d844229aa393cdf31bee103c393507b9cee01d216dc6ef05b534a60558014994b008400a4c9b8bf20a6a535ca6b1a52088c64d4a6b843a0864652421f843e29ac10b8a42a0f302a400a4a41948213fc54d5077804a01ea51bc02f0816020a10fc2210436087c51b4ff78bba3fda352c6a50ed141d6377875ea0e715542a58916a0e30094025492f80860f02490cdf71bf520c641886f9123b2474229844f124924764908459125d1be622d86f908aa2472837c5591ca141b683685510aaa2452836c8af0a9e22aa835c6b100e541a638e86a0a0cf044425150659c3a11f2831c42b08f5418638e905aa0bf119c20086e49e0711a40758f02a0bb00bc1d8505b897e105a82cc3570949415e169820ea0ab0dec1425053824e128a828c01b078e1cfa7c6cdf51f19413e215904d873e1cbc23e504b82460222824c1231135411e1248df49e5f00943b5807d0096))) (q (q (ReplayFast.packedGroup 6 0x273484c86551d8e270a7abcdf51ead39de21580f91ced490e1158288a403148c2f7856888cb089c568404f809e11941c38aab2402441c5c35201804a01cc35a8e9100921acc38e86ff1cf610549004e7f8856340a083c42b164d013e027822708ca0e1c0838e7f190e441e01282150c7e090414081d7211b012c2ba8f5a9cff08541c381fb050209045c3863f880a1dac2ba8e7e820f013c1148227042a441c56884df070e07ec5718281020e18fc846824b049e1a6430e82ed21de3622893c5310ea6159c49780450c0e0abc83fc24f0cae1662291c5690ace13c4291404f809e0e1c26f9077a48601ca7a9c111048241da792c11102f1091604d8343048a3c9220ac459212d013e73d842720fe1a8c03986b51d220e1c2b6806f220e10547a981d700963834027802315ae1d4c2b0845b047a1f1220ad1070b0a3eb427c807309be11942a1838704c607ec79482870496449c57487f30aca1054298825d15cd490690e869aa24f3eb427c804707360f6429885630c0e2ba488dc39b1fa20abc91b91f908862bb2883c465156a40262d08abc9e5b480c37d446587da119256dc0250d521af4025876b03ae446a232c4e108360f241c386a308ca01cc038821501ca0a2484a817b03f61a9c0888c8520122b42232cadb070e138420d91270caa161435183c90a86098c35886b51bee3a4437f8f2d08ca47ac01281fb00920a1c05a8241220e05f2796c6b50dfe097420584071e8e2c8256dc4e108361a8c1e48387072a490410a82850512075c0fd85610d361a741ab86190cd22b6c56b8caf23d600947ef84110dfa03947964adb891601a470686a90d4e1acc3a78adb00e203940bd524189c20e1c039924124871ac435a80251bee3a44025804903ae02d4143817d048201ee088807a88cb2c6c58e8f47085612b423387010e26386c34f847b01ca18840bf869d016a17f42325127a24e1a6a920d24101960e7a920c4e108360f2455984e1070e1c1435c807501ca05fc05a86af005601340eb84e1070e03940bd828706aa05fc051804704c20a9406351ff8e0a1ae403a86fb00d20e542b591ff08e21d2256dcadd23fe2b6c56c812708d22b0291fc0f51e23188c788523d88562d6a64ed0331939482601a920700323ecc90446ab83ba1aac7dd523b81ce057291cc5b917e93ec601a92071f6148de2009235896a3a6a919c4cd07fe3a6a603cd05233e301a18ec347063a3b7a918c6a316e148be65a8fac9b63168c2d98db0996b13fc27d8cb4a45b074429f522b87fe0972914c2c5055d489e1138c7ea44b1bfc7bb522384721ef26fcc4f91f59323600c8df8846b0864646401d803a08d2910d21b170d467e206919ea43f3d1c23491ff0df548762c88562a4372dfc90cc5b9171d485e0888ed0a42b173c909c447095148466ae8c54a1db00d478e90371bea017a11ac23521d9483e38e914aa41b0f047688535025a04a48d6cf1b2359482e7c082990be61222904d02d1da204b475881cb03a239a41e15207803202fc8c9520586920e2a3a4c3a10e9215ea901c707226948067a38bd8a3ff15ac20486c2a3fb410c66951fba08634da8fcc3bf078614c41ef51f78a720f0a8facf4716b547ce38e86fd073e1c7c748871b0e0e0ffc8f8d045089e457a8f7c6fd1e8d47b61ff9042a3d73d1c65451e99fba174a8f3cf4717c9428e01190a2a3cb196c30f51e38b220f0a8f0c01303791d1627687450a59477e0c081baa3bb031402e51db885e20c270ac4ff1c29476632a84d50d35475e0498014a3ab16b45fa51d39d3a3dda8e8c1fd03da0aba8e7c0a3055d27ce70c89f29ff710ac23480eb1ff535462d885a11aa1373e2d685bf1b9d473621587fca39712f475f51c9869e09628e3c0130369095612a87629e2b04e478a80e288fb11a4075847c837f07bc0df51c58126038a71ac5331c69467e036919ea38703cc5ac51c1806a01041ed4e4b849a02341a582849c87390c7258b429fb706cc7ed51bf836e39841444f9b80163e6a6f3cde7079214ea8dec4fd16e120464088549102546ee1118c869fff00f47ff51b988d203bc23f51b786f60cea287c2ad007e143a8dac24d011935860208ed10252143a613c12301bd306e60d80ed01f2309a60dcc1b01de35825a9cb5b01f22d4a216c41f085939de03a8e77073d46ce0768b38a3630934096808ea35f100c2008db8a35b37d403251ab8b4a16a46e05095851242540bf51a986f60e1c5dc51a78492093483ccf8718f70e0410282888e7f12bc2628c7a80b340b41268ed1006a080c39f805907820efc0578dee8e7f080c103902d049a09247688483006a1cfc8c183c30a4a41e28d2c3d700c1468e1288ee2a34345b484e519f88d61b0a84ac0b521293abe0158eaea33b07dc8c45001806a40028cdd14308fd36ee25e84d11b75466604481330a1d465e2158e7aa32b04e4044519383fa01728c8c4012085463e2019042a31b17fc232518b825e02328c4c291036d461e19980fd05d946162e385cd0a413e1e7588f86815b094420e8e850b2e0a0c142808d015a0d641668deea30702bc15751818666035419d517f85060a148bec2cd041d41e601a81f100b241e28bdc381051145e607a8fbea2ef44f438d51758742445e74e914aa1b718842c1433f8cde0cfa15dc6790575422e20390da85f7422c17d4e0587fe) (ReplayFast.packedGroup 6 0x8a45c0425d83f611bc2da8bac833306645d5825c97ef03e45f44adb80e61acc56d4bd7866a08f24c5c42b13152eae1f686a31d0218b67a38b728c4b081c1ea841b00ca02f405f81730c5a3d2212eccad033200b43518b7c848b38645b841999556150c01681990c4a0974682818704c625fc01280731d421ac435a8bf71bee3a44208876b048a01f212ec1fb04c62eac2c2854312fe01cc7d6825d09f22f5c4b7c3c91f7918960cc8aab005a25bc68281fb08de098c2b683ed0c8e167c3124d0583f60f54703801922de323477280391e2e3e74731860c92df2eac0fd846f0ada0fb4323858504c618962a1862512de01cc12e8fad0d6a15cc37f8d0507921fe2682cf471aad18962a186251a0a01cc12e8e7b0ff20f242158bcc9a0b39dc4bb4bab83f63ca41ea8c8d00ca00e46fa4199955600b40cc8bab195b16d45c34bab9d0207ec00c8ec7073e2f8403984050d623a6c383844b21322f5a579c073080a00bc3588e9b1cf61c1c7f84ae789b6106a568c4ff1c321d2438083e51c363baa0ccc199044e2b445558adf990e089c4c382290b6a46a48834ad1833208a40fd8aab15a211bc5d64ad183f625ac10a8dff0c7d264603984050d6a3a6c3518e7b0b6a3a444c884591e092afe141837b0479273e2da8adf131b13fc7d6425d881609720ccc199170d1b4e2cf8bde88df0dec9214199805a06642da80730d6a3a442028e9b1cf61164782897e833300b403dc5b5157d013e01d8dfc805b01ec0168387009e138424683cb033211bc10a822721d20a24142805b048205fc7a680e502221b4c27d83a10df637dc51b8c848da72634038446f870e138424683cb08de13ec1d086fb0e0a37dc35c807501ca05fc0bd805b02220a1c1208a37170911be237848d079613841c386d300b60a1c1208073131b1ac435a8df70dfe38646fd8cac8da70e1c0bf8f4d01ca044403a86b10d6a37dc37f8e191ffa32b2237c48d079613841c381f921d20a1c115824103d211bc27d83a10df61c146fb86b900ea039407c817b022228dc5d5446f9cee2eca0f4c3ed1711066603d838708de085411390e915a1013e016804f0332089c64382270b62322a0ccd22f0b621a8c5bb404f80f600b41c381f921d20a1c10a804f170e09040fc8073080a1ac42d885a11bee347c7048f290496008c6fa8ebc809f013c574407b805a06640f4807b09f60e1c4c684e11f5a0854369896a8c2b18540bf498d805a06640f4807b09f60e8438286af0df637dc1c38729042a263426e899b004a012c0eb8281048238244d9c40f1a0926364cd86d389f60e8438286af0df637dc01280491f82012c05a80e503ae05e42bdcf53050101ee2bd8215070e341c2708289050a075c12089a1004a3f7c02580e50d4e05ec6fb807a8af7465c2bd462d9e5239122bdc38717b6138483b83ed139d07a60f4846508dd07a60f4857b0b3a2bca30ac0a302f515ee0cc81e909f60e8438286af0e02386c2378229042a0e1c574895515c613841f690bf05120a1457581eb049e0abc2bd8aed0d3e085407290948af704ac0be80a7094511be39481e9805a2ae20ccc02d070e013c2d881e90332089c883898c8333013c01682630d4606620f4c02d03d2013a15ac3090f6d07a62d8838703d2441c4d041e9830e098c0ccc0730d6a3a443588df7080a16c44d080250ed601f402581c10686009403e914d0091020e3518ad0809f00b42d88aee805b013c23789b30af62b9c7a7912709fe1d2c1c38207051208547a482410a8619ac1318069072a386438186fb0e0a1b346fb86b900ea0394923846d09be05ec0888d090ad610443a486c301061854002802d1c2a066415a85e1062a07a4369862ca48f0e1c1038289042a1d2c1ca8bdf0ad610442388d029e9f449c3a58387040e0a2410a8f49048240cc794824b1c321bec3828df70d7201d467a80e5146e37d40888f4ea24f1d2c5b84ae793661d2c2bd8ae88e970f54246457b870e26cc1038289042a3d24120846f0af601cc3588df71bf61a8c3a585a116f51d2e8198c848af740242bd83871366081c14482151e9240cc794824b1c321bec38286ed0d7201d457380e51bea0ffc7a7817f022212ac26e84df15da401c575457b88de2aa2238c0690e061bec382874b0d861ae42bd847100e941fe2989127125e41fc6ee5245844e261a4d9c46f009e1a8c4b4448d89c2106a237c1fb070e1d6423784df155626cc24683d508351236246914f170d1c2e35f870b1cf1453e2d08b90891b0e1c7a4824103f600647638b8700d20e5420280731d363eb4358856f1bee1b0c0408dfb0222123476b8cf8936711bc1f689b2933337ec4cc49b3809e2aac23789b3133625f62d0897c93933b7c3b0869893670fb40fd8387050e09044cd840500e648dc3588df70102044476b899e88df07ec1c38759155607ec027838708de138420d8289050e0f241ea822b048213844ce842b073e1bec3828df70d7201d407280f902f626cc0888a3688df07ec1c389c900323d241208ec7232e11bc5ec4ec7879a43f2237c069072a10140398fad1cf63a6c358856f1bee1b0c6fd846f19ed272676389c900d20e5420280731f5a39ec2d08e9b0d62274c237914e9d8f3b1c4e4d19713913b1e0348395080a01cc74d8fad1cf61ac42b786c308de01cc3588707080a3a6c73d92370896)) (q (ReplayFast.packedGroup 6 0x1d2203dc07b010f48c44ba802d010e2ad407f8ea0810f07ec120802d042a08a41448bad069242fc574820f049614c461f80b9055e3a9473189b280f7097404381fb0482105429887491f5a13e42b18f9d036e09e403d840515b510563a485a11cf601cc359871d0b6a2cd420a90828e9318fc03d40878e92491412080868e9326444e7420f805a2ad468484111d4a03fe05c8b58810f18fc232402d805a021c777802d010e00d48d88249195a00b4124820f010e00d48d88483139603fc55f874881ff321c07f47499396083c016808709061d246844abf805a272c0438483041e104c3a492429397083c01680870906089c60d898e93370e1c7a44561957e3d2226fc0fd02e9083e01680871ec22e1c0168087025b120c8a74087805a0e6c04382511e3a40dc816918b041e137c2ca85970a7a1734096866489bf083c01680871d0a008c12884df0a32358c2b046d3a06e3c747c3456183ae3a4c39489a089bf083c016808704a240b436984df134a34046908d271a15137e78e8215044e4034648420f805a3e44043412d87b6123207fc02d0da633141d087050d7201d40728d23070e13840bd817f025e3e2416b8f86810f2e4401680870116023401f80ff025a07dc758412d805a0234045803f09be0a1a07fc02d0da6339407f80870c5a0234045803f09be04b48c5902d07da0a1c10782d50ac218d62708f888ac316742b58395198e36746e083a1081211c226fc3811d6103fe01680872316339436980ff011a0fb4096856109be07ec7de86348ac30e1c24684e1050e15847c444df810e00b407f83ed205a33943698c9109fe137c70c40ff810e266c0fd851901fd266e0168087205a462c4cd8387050e07cc1028eb10119266e3698cb71c32168437d89cb1b5a480c6c540878b3a1b4c1cd808713362fcc24683db005a0fb42b583951a1e301c8b148339f1240c441985c70cd1321e016859d0ad60e541f68b771c8a386437d8d0f180e47fc67d4c079da63b440918c09233e345a4cdc087180e16844cd91271a0d301e043908d005927262d08f528e933eb42d08cb4810f00b4126824900de021c0fd862d07da11bc3a4838709c227246038f890c0e3e1a603c12f1e2a04340bd4749810e07ec316846f07da33943698635977239dc68a462d8b422e1a07fc6d30b42342a043c02d049215ac67286d30ada01bc1cd808707da425407f84ff1c321d2438286210d7201d407284df070e138434e817b0c0e3ac226fcd0123fe345207fc06f07da09341248c91070e138407f91a7047a3e1c15386071b121a6c31a866881ff04bc0bd80e520f618b2043c02d19ca1b4c1cd9079229a09dc13c8c8709fe38642d08cf51a1647fc07f8d03180e137c04340ff849a092426e80ff1f0e0f6416b8f16996f168465b514da0f200b41268ce50da6321c27f8e190b421c1467a8d0b0d7247fc1c382891a0601d46ee84df01ca185283cc02d1da63b440918c078ad60e546438e190b42301c37d4ce58da6085483c8ce5245e348a672c229042a00b4124824d131e453467252438b62347a917c387050941e683c86d3042a08a48d48284a0f308a4113802d0492093483c8c1b0b3a0854670914da17e3e1a893c4fb07421bec38385a11d5e33d2846c56b072a3b4c7688123211a13ec1d086fb0b4a301a846c5a11a0d41e6016824d0492085483c506383f60a22656cdf51fd11b4e01686d30cd632b41288f1d206e40b48c585950b2e14f42e686649ac740dc78e8251042a0a141c08f86995b167c5c84c8f89f62f6a60dc59d19152b46115919c931f089c64746d3a11a188c236866b005a15b43698f91131e07ec237864715a2167c60d9127195a12c4233842b21a132b673b8d6298370f24768841b0246439460d887c95a308547258c7b050609247c3498f805a1b4c7c88f61211a01bc1cd9095195a167c311866b005a449c56884b108ce263c70c87011c36418a4c7c98f195e3cb67968f4695a3188c5688cc2a24f04bc26d918b1ffe093425284a31e96198a656c2151c9631ec65681f31f0d42561e490948da700b47c886d2a1af13fc3a450958836136c7b0902d008242c41e082491cd214bc0c28ca4a11b00b47c886d307da167c5f346d38b6a1b4a83bc035236237d41248ff19e92059c0474fbd86f63b0a7b0c3d51136019c0b4841a931b26346474c878b42321a711c22716cd331e27f84fb198d331627f84fb198924be29883bd125e164c7338e229ccb0cdc73283309ea716742cf8db29e9f17dc7534e8183f60064763457b8b9e190a0ccc00f077d00b60168729033100b61148b8103323a040168aab033213ec1d087050d5e1bec6fb837b042a15ec874896a833306645c64e639fa2110c1e1402d833200b47318eeb9c8a3eb2370c6e117c5391627f8e449d0303947e04e63844e322c2d78c908af70094782804b016a075c2bd81749c8b13ec5bb4e15804a3d826abc03b00b9341618f80e095bf1bf438d871f074237dc74890d68d531aa435e8f2e84bb16d44d24199805a2aac0cc8215044e09748988adf1e420dec14481d7130e00948464adf842a08a42b681fb08de0a0c5dc824107da191c66f86231e8e1fe437d83c91bee37ec66e425d8332089c555825d15be081c656c229044e08543b38b6a84bb07ec0cc8229005a09742378bb884bb0664114825c9757) (ReplayFast.packedGroup 6 0x9161ea82450e9a41ea2f7c5ef004e263c4a89230931f0f54918495184ba009c103856d073625423a6d1c3175917be12e85ee8dc7092c3a6425d9e4207a612e8fad005a009c0f4822b131e1b8a0f4c25d1f5a07a4722496198de167463841e9804e1b8c241896103d23f9411583d5131a2f7c2cf8be083d3258420a825d13320e8438286b900ea03d40f48b869333009c10386e3005a13e44e7889b07aa26624e7c4ff16e2258601382070dc609743518fad0b42273c1158960939f120c5bd49998ad2019416b8e8c8dc7097401386e303f208ac4b08fac932301cc359916a8dc7097477580270dc609742b6839b07aa081c4a8c41b00ca26444a88fac8dc70974775923104ba17be03986b30e3a1a8c37180270b4245a456e903324662b5a279c37d05110976013802d0ada0e6c10a825d1c463f947f485ef1dde226c1ea84f28bdf009c12e839b0ada08547118999005a3f941eb8fe91da240b4279c0a3049a0314887829106ea4674279851b0b8e17bc4e5d18113670bb41994999842a388c4c68b870b6a2e4a4c7cfe9006a13e48ce80c5014602224c6c37d20c5097610a8027131e13ec1d086fb1bee263412e81f922de2aac5c28dff1bf526561e590fc931f0854013802d131a263c5c681f900320f5415b90bf00ca00dc0624991a2e248024c7c027044e26341cd8c8b042a15b41ea820705120dd41be898f0aee1fe24c7ce0b2401263620a8aab170e15d41d089638dfe1c7c8b4474d849e0aba3a4cfed0b1b3a6481144639bf6163482e4027804e25aa1aec0e1012e174a0abcddd0505009e0138e1f0e0a1abc0ab835d0e520854231808d011600240088023007e00f402581d704fe06d41a5922888c709442ce8b9086bb009c0ab85430e5208542ce835d01160a14141803f22f90d76128898e82af387c38286af08c6105203dc375050d009e5c6874906ba3eb427c807b005a098c0fd874d02ae2584115802700e61ad437f802d07da47d24b0c4f9237e15cc3e3415783f601cc35a86ff00de0f2481690b10ad21ef481d83ed045609e43ba91f5021e1f940ab878a804f01cc35b86cb0d6a3a443518f1f142e008c0448111004e33724a8c5730ff11d3603d835d082a39ec05c8ea107da032a3a4c6a319160d747d686a300f600b42b6806f0e921d343de83ed047a15cc3fc832f0f161d8e07a8b728e9b00b43a480730d6a3a4435183c91e3e32123a4c6a316991b8e351863f805a30b21aecb8d04ba1054114821506ba18fc2ba8fbe8c7f07ec14182491c96039c5c08b39217e3e148cc435d882a08a41ae80710d6a3a44231cfc315550d7610a80e501ce2aac5c08b39004a0d7427c83a107b31c143578a1686bb07ec0db8f9b01c20c64144407b80f62e1a15cc02d1885054e03986b30e3a1ac46fb84051d42366c0a9909680f701ec0adc5b1171904f65c680298b4a2e42013c0f30172285c780815b004e00a415c835d0dc501ee5c3896b00f61d2403986b51d22118c31f874d04a2254403d87491f5a13e413185430b4201cc91584630d661c7431f85b5213a1a8c09e81fb0e9a094438881fb07360f643b1856892a34524047476380e61acc38e909d1a0233e43038fe68e9b01cc13185430b4248ac67f413d80e61ad437f8caf1956254465886550b3214cc09e8ed723d504f609f813d055e0dc430391d923d518fe231874900e6098c2a185a124561a8c03d802d186207ec31f4711807e38d231fc5a118da01cc35a86ff1f5a13e41cd92371e8e16d41ec8b6518d2319c2b285691dae04fc09e8f0888c71d247d684f900f60e6c020874d08c607ec31f91090ec617f429891f90b32158c05783591e0e38922fec4cd21723a6a231c74900e61acc38e874d213a01ec02086b70d961ad438885a11f5a13e4351839b12a21d8c4b0853123f2166421c80af06b202e42668ddd08c617f42b149618222330c09c80b9099a48ec601495184a226323a6c07b00821d247d684f90b421a8c016839b12a207ec3a691090ec6254c29891f90b32158c0578359093e38940a286071b55254e2d0802d16c52546020839b186e0944298808f23f2166491b849f18691d2603d825d0e9225448108b8492a307ec1148215005a1d3461d828106fa16d4623474d805a09442d08c448e9309740fd821500f60e6c020863f22121d8c8a78531050247e42cc8e25015e0dc231fc251229d11968d08d1a882b00b45a7425d8d462d9a0a7c37d050101ee5c3896b1556101403d8ea11cf603fe22c8e9a80f7085403d80ff03f60a0a07fc22915561a8c07f910706fa320207fc6a30b6a3242041c4050e3a1c6c38f86b31bee3a440388d9b029e3c1203dcb8700f60904041894f04ba1d3403986b11bee2662043c4cd1d35020e03d82410a86098c20a8083010e1684039922b1565021e1208415042a08a431f84648107090420a807b0a86098c07f85a100e648ac2da8b1e80f7021c03d802d01061d24202874d1d3613344c1474d8d46261c10a822920c60df44ca4749805a1a8c4a8895303f61d242d08fad00e6258c27c86b3049e092c298871d0ac6181c84e82af1cc625823a4c2150452418c1be8958810701ec04181fb048210543a48fad09f21d34127824b0a62158c303911a8e9b10548044749842a08a431fd06306fa2b8a041c24101061056202863f041f1d3403940ff8482)))) (q (q (ReplayFast.packedGroup 6 0xa6213862d07d600a22c3c5870759149629281851f3e0f0a316c62d0b4a2e1a316c62d17192ad62d28bc29333320c1138a48901f029c2244763844e320a3acccdb0446320a316c03522ae00a60148b82890737d402e40298052109e2418b90805300a41f8862d084e2e3a2fecc6f021e03722aec42b1401137e1fe89f488cb3ddc50240e994d203a4517442787fa00a601489f48573119c21580ef20990a7619d9181021100a656d83ef0051063e0949208805300a456d413d956a322a02cc12309bd00a609e839b0052063c1eb8d61070201643ac813d073600a40c783d700b2266476881292412048c5c091b316ce2e340f4cc8100e9063e09e8adf139e07a45c3813d20ee04f44e78adf031e0924103803523623ecc24182b9070e0a747c342b9972216a45c9429d8c0e0b6414e85c70be63d420eace5901da03e45a1418f840e00d402e800d090604f47d98029079a273c8d8808f13360a1c0948123070205ac22482af03aa15744188427073e1c1435c8075031e16a45db80ed1691063e8d480ed169504f656d8eef049a0924014839b0bfa085409e818f05723fa464383d6831f04f42fe821507363bbc01481f905723fa412483d71da2028c3b1413d831e17f40f48b87042a120c09e820705120dd4800418f970e0fe42728c8f0bfa2d3c777824d00520e6c24191cb031e0f5c5c6805908ca3214333880f16f62df43278b74831f081c1e687ab0de6105c38e86b30dfa408c1d0818f16e5323e0f485fd969e120c2fe8b86990f3b4405190bf055d321611984f28b1b16347024c81a44a1ad2623c0e301ba03f41744029988e120c5c68029170d31c62e8853a88cb169427e8464988f00d41038065188e46c48238c47040e019401a8ff0988f009c5c78207006a019462380888937126c2224c6f81c6037418d8321051131b667e8227190931a62638dba90df21bc444866f1115319e1848856986f3c8461b4c478146031416782d7051215fc2b44c45859e0312621c0e302191e6e3c486750f3530ee0898f9a986f41cc6714c3589824632294c02f0a5130c626d817a985b10ac5f24c1b9e9e06d2603c1b71f3634123adc5bb1771044e0fb81eb055d034e089875b01a5300e2e391188d531aa47bb4bf99cf62f7e2158be2956b088c67040ff81fe2e3239cc03b07960efa07fcadb07de2aac07f89670e71249633b89248e730e5455a8bd916b203d473f8738956b2ad45e8c74917112ad68b08b5a81ff2aac07f8adb12ce273c55a8e7b169a39fa56fc22f05712ad610a82b90d9e2ad41119161175d2ad68b08b7292cf0fe456d46cfa3762eb231fc3ff082d18ee0e581cf055d105607a8bae81ff2b6c1f780fe83d32e041118b6681ff2e1c0f48adb15560fe407f916112ed0ae60fd850d237e432a122c2a5156907a65558adb03d22e1c367824512ce101420a874916a618fa122c405042a25ac12283a109f2160c31d8b93169e020c15c46cf87f21b3c4b3c9670e9225da367c21507f2101412283a109f2254c56f9097082a1d243674415880a2d6c20a863e83d30fe40f48b4d175a2f645d5c0f90e652d368b08b8883d30fe45c3840506f645844bb8adf21b22fa44a984f907423efc07281e895bf2b7c38e4add81722d820f4c0250df61c1437f8df70d5e1c7c0f44adb804e2e3a56bcdb51cf2363a55fc30910bd1a4e747869302fd2ad615182608c97192c06e49cf840e266611987668e2b03e470e871493231314313919a8e2b189c38a4931826a0aba25bc43b096e193c498498f87fe40524b0c7f708b61dd24a9c233218103fe73d8ea1080a03fa3a6c0ef17f11d0e1e683be8d9f131462346a99d3a425a31fcfbf00e23f7c359818f0d51134e86d919a882b10140418159082d0ae6268909682b305440ac8e14848b1bec3828df70d5e079a0f4cf05080a425c03e80b509563c920f3d07120061daa096c02520e210148018e08804f009c0f4863f03ce120c20a812d09f616741d087050d7201d40798bb6825b04b45c641e78c7e1ca431f8027048a04b40f48047005a01bc13182b90e9a061c0fc916f176603cc03a86b10d6a37dc38386ff0742254c4b08dfb20ba0714269810f0f02079c36787431bb1134e3839099087237dc7fe8111005e3f3468b84d3094525860968bd092a704b455c474d857218fc09681e90e9a03cc03a86b50dfe38645bb474d8d46328a15cc12d0571091609681e9004e00b431f824509061d345d6895312c11d36013874d048b18fc09681e9082a09145d6895381e601d435a86ff191e0e82122c4150c7e04b403986b30e3a1ca48b48ab8825b07a4013802d040e04b400c824507aa0adc0328039006e1d8c10a89511bf215a24a8c2d701891d8e141828906920dc48574245848a2e1c013874d890607a45d585fd082909165c3863f0e9a09144c8863f0e9a091403986b30e3a009c81990a115650916013863f005a40cc0398e7b0d621acc383871d1596425c1228b568e9b18fc4a980730d661c748b490088c7f07a45d545ef9f3a18342f481ba84bb0d342cb424588964262096c1e904ba18fc0968e190e0a1ae403a80f3170104b6016802703d2097409682450c7e15b403785ef047a0fb4087876310a117be5b8812d804e04b42f7463f84ba07a401689510c7e386438286b900ea2d4c1f6874c92a3009c2f7848312a5) (q (ReplayFast.packedGroup 6 0x8a65d482292215124e21c8dfb1cea426215cc3eb07de2f140e5c12907de0fb412081cb057233f42498b251bf61af437e91e6892733f47a386fb0dda1c0470d84930e0e37dc1208beb112e2aea15cc1cb10aa04a41f783ed1f6641244668d991846364425682b8919b3ecc5f28f470df61c043768e1b09262faa0e5c85508360f5409483ed03964124466802d11ae343c2d98cd291af3ecc0168f470df61c0438286ed1c361ae424988d700ea088466a48d79f6603bc5a248cd805a33dc215839f0e0a1ae446688d381de2d020e5c855005a106c1ea812907da072c4698d8f228a34da469c02d08560e7c38286b91b0e333a466c0750d3f088466741cb90aa00b412d83ed0252106c1ea8855119a3d1c38286b90d3e090437d87071bee225c469822100ea03bc07281cb024e2a920e5cee7094605dc05e80bf00a6015c7f181ca91a700b4556469f9e8e1bec6fb82411bf63d1c37d86ed0e02386c249802d11a62bf2249c69f01ca124a469cf470e0a1ae437d86ed044201d40728aed092710ac2568467080e10ec3928f2b092523360168241119a234c70f86fb1bee37ec57548d39a862c8c56b87090d66361a466c02d119a13ec6a18b231b0e1d3c35848cd84820e8437d8df70e0e225c575489d888e174429e4897946e419c84c485587e227d239dc42f0aba1cea3a9cb3f177d1cee1c98a4112050986005800f00c10036008800d00c1097e10c82211975084e2ae89fa84170d241aa817c82530f2c20d8261025243cc0e883cb00760efc1f783ed09c2136c42a805f0032084c0b883490415084e87983cb00760efc27084db04260fc41f683ef03a2098442a805f0032019409483eb0ea6097c1c9873b1132225c44e842f0a9e240c22d8826913b10bc48a89070aea21a244cc899123619d447748998d0219c4478489796ee2a7c1138dd090d330b45e2475380760f2c02f801904c2085415582a306aa0d3c3a9817490ab085405f816f10d237d46ef8357069e172c2e7860d0c860cdc14c82fb1772206614a881885371a0414d42958ce219d433688fc84c30f2c01d83bf07de0fb41308c8d00323b9402f8061017a3ad41a48357069e106c270816f09b61cec7348ddf1bae00542e585cf033a190c19d82fb11b222645dc42778ba2377a130c26107e20fbc1e5829504ed082e0b5820a84ef019413b8238853719f449d429584c243cc0e883cb00760efc1f783ed07e202fc42a841b09c2136c4348df51bbe0d3c2e585cf0536190c5eb42618796098414a82ab05460d241aa834f0ea621560b7841a8ea70f2c01d83bf07de0fb41f8805f02fa002c27084db01c6111408685cb0b9e0a6c66d429582520fac1f6842f079643cc14a80650836138412f873b0ea5084e2c8821284bf0744103853104bd1d4e46b88d308b6207a14ad0f303a237d2130c12921e607441e5803b077e225c1308111052a37d4105c03b00ca05d413d82cd04be1d4c105429585460d241ab834f10aa0a540bd817505f6138426d8ddf1772172c30688d9113319c433a88cc912f225c1aa834f01bd225e877812921e607441e582af1bea0194101825684c304a48798527079600ec1df82610836136c44b885585460db41a78e6484c304a48798527079600ec1df885522620984127841b09b6225e0a5889884c30744130853b05560d241aa85d11862111242ad0f30796074412d82571ce216441518349069e225c246889d052a0bec33a8bb8825343cc0e883cb00760efc1f783ed07e23ecc824889b005233ec09484452412172c2e782af1bea019478d82cd05aa0b1c246841b0c86439411c82ed21120cd45dc821f10aa341459e48559a0233fc42a4d059a0a1e0a520cd891481362e11382211925362627d84fd1485320664086be9ac710bc3f74d61a422105a25ccc551ede12e26aec4b5082e357473c4d2584a21462691cdf71c21156e01d83c10ab60182684d19502723c5401f91c90119327e26e8f4287b33d1c01283d8926f0b3c06348ff805203fa207c40f08763dc484c48c38aaa3fda434c173059e2fea432c865043a086464f48659a4a088c64942fb91860bec432885b05e62172432c30505f22192430c86910c123ee47d88ff11ee19d449b4ccb8446332a47fc6730d0623fa47dc6810cfe19c447d4d0581de0bec5d74d0185f627e2402cda3100a202c22687fc90d30be4188886899ff17fc5344cfb81160d540444cf596be2f8c07a8a0482b300640dc82c723a23c9c8eb415382b208540a94ce5884602ac04c4ce3804a3e82670c7a704da1e8a027c3c7009d336e3218332998f01041e04cc5880a1daa661c60d0ac532de0778fbe8f5f00a491040558a9215543d7405180aa014400a47d187c241320f3c7d10fb20bf43f54159880a020c0f3841702b201c2069c0d30e363fb2069cdf71be6034a0f3c4050d621ad46fb8e9103cd32d686a80fe99631acc37e86af1ee921ce43982fd10c932be3c3878505e21e22656c60f106132ae34e86990c0e19641574ca387e62e22648c1090ee1323e35b86cb242e0572645c4e50d31321e2d88a04990b1adc70d84c309011b0e3619162983f039c60f4c819d22285a637d02112d52ede164920a972704e4251498d845626325c0c02912d52df609c80dc96eb11a40758f1095bf387c7bc8eae92e300a44b8462d804e2d52213c5a51719) (ReplayFast.packedGroup 6 0x11d218fc457102909e6044825684c30b240d841eb808a47da0e7c6771111007e16480c7039e0b2414c85cb013217dc00f90ff00ae014c062836f115a068400a41cf85920314278816702da037a078ca1b14d203c454741b182e60312074c1810371036e0ea878f13f1030607680f91849015618f8d54803f43fc75385ed00aa03042b38de91eda007c0b981ea803f3a9c2f682c90ace030402a85c306de044c00f8261018d007e7c084f100aa3a9c2f985ed0bee03042b385c302ce0dbc914852102260e1c20d8de91eda007c2e380b501b6073c6fe81b10e6a09e4125858301d222ac07f88bc8e6b060414186bd835e00520d8c66304960a0c11781b0839f13c475385f70be617b46f48f8100aa03042b385c302ce036c1b7922902260e1c20d85c9016a00e40e787350e7a08bc0d888c08b8737a47b681eb99ea1e2a074c88b17e5030602a84f10592159c6f48bb71eda05cc060802903f2098440880dd01d21e2a0d8cf6d03d6044c2908283042a06c400f86bd0b86286c53480f1117d23062b385991eda22f483e811324520a0c29081b1003e1af607f86bd137522f654d89c91539159e0fd85690ace06c445e828281d323040748a1a9183230460c80f317fd230607680e718ad222e444867b0cda222a444c88f0cfe222245fc87510fa11cc43b48ab984235dc0788d5480ab150c890805490230d2c455473583a648a429e836f007642aa0f5c34d2451015602a90ff0e6a0a0c0f581b12102204202ac8110e6a015445ec34903a248a2455c0e1028120460f58ea70bee204a39ad0ff03f23f1487f81ab03d60b241b78def102107ae87f873503d622ac1b7850a91571cd445590fe8a8b15142a78916915707e47e24735a01613e4278836f02ce05b406f873511551e3e0ea89ef01e2280239ad0ff059206840d787352452074c3c78014915713e445590fe915b0b240638df5030244ca455c36f059248a40c09133018d1e3e14c85cb01311dc65fb8a0a8e8324542a489128e6b22f446088bf12711af67508adb1625180607b82250c5223322edc47908ee1ff22e1ca8f15b635da2c7c58f0b86152c48945c39156163e2a28551115900fe01f80888a4300fc124808e89e30b241a382990b8e0ba2259c4750f2211cc3c644758f32200c23a880c890b1d04829445da3a638f2207c1170966119c207442d822e119c20284c70d7a1cd42c780808773131c07a87d086cb130431191b8867b102c49b431f81fe29a216dd02301ea3bca15fc4050df61bfc6fb87070e3e3ff484c848f082d07263cb81c9159a1e4a0e4c79703921e0415f88c30aaa1e643c286010be6170c2ed878d05b6326c21642db85b60b243b8845d0f161e441d28485085d0b6e0d887810f0609c42f98e6105321e24177831f0f0e0cf41b282db0de907263cb91230f0a3fdc2a185490f161e540e48e5109e20edc1dc878f215211542fa83a50ee21484169805b1c7237aa216c77108ba11543c587910f1e0e94242842c959b17642a786008fa310ac3e890428e5703e47d546a1898e1cac35044b98cb20d5425244499da2022401e844888d711ac08a84b891c739e47bc8e18919f171c716448188561cb424048cd9c32435c38083e51db1231e2e890cc917f152c45f48bd8aaa15242a788bc8233046456648c59cd200541dd80b10891034e20280d28c631acc907430f80562332183c307061e0c5c18888e4861f0c1c467831511890c1e185830f060e231a317d07505b9156631785c30c61142e16382ae86d70d5c28543698ab238a214fc36b053e0da2180c30105f20c4c188886a86030c0442d831711c50c0618082ff10c52386189830111c1303e71f8c7e97fb0bcc186830511c5291e61b8a4683c707740f18b7697af0864665471183de1c425a2c5b91b612d061109226967f16e46e74aed8b72354239fc4c70e7d247611590be8df307446f342bb867a0aea283c6f91239060e283818286cf08bc86542bf857e0d9a055c0ab1fc501fe205807e95af3f4475a449d893a44bc0464a3797fa408a49dc98f00e124de01786550b2e164c12085271f2d24b62028d5c9243101c01584b51ac1246e1e4841a91eb303c0148ac491e71acc8aa44f7807632320c1c1830a6e13da478c1dd20e123be1e2907e82af3a1401e82511c96055a46cce910dfe3dcc83848d79d0a3c7481448cd87fe407a450ce6704ad203e7aa91ef0d791f0e21580f5190a408a3b1c5d10b9210c215cc177126e05ea0e5c6230c522ee2094c3ef02520ae456d83eb07da10bc09481cb083213841f787ef085630b45f485b71739124e24988f50cfa24b2249c66d0cea23ca11ac22104690ae609481cb08320fb41f583f1085e15743f742298f8e15cc3e141298396138409483ef07d62f0c67985af178904a61f783eb178a08a40e5841909b6138409483eb0572019c014820717822f2405e80bf02de05a440782610876391c37180dd178e39bc32788a085730fac5cb81cb09c20fac2db8bc8845304a41f58bba8397072c1f5812917760ae40e5841b07aa0fac11480290ec508a60e583eb1562090449081cb07da0fac5df86b10572072c42a841b07aa0fb41f58229092602f405f876317861b8c44bc59d178d1d8e5e185b3172d124e249817f01ca1d8c03a8215044243a45cb47638ec601d2249c42f04820dfc30884931061))) (q (q (ReplayFast.packedGroup 6 0x2244447866f10e1147611e8a050c8e04f414a8bf2843f2ed45ca85a31ac907d6007801b07e60fd41fb81f502623b9c25284a3069a0d4c1ab80ab19ca28bc1e080610ab60ea43b18de31e92080411d821f0f7907d61fa800f017a02fc00d806103ea2b5c8e880ab20a602642e585d1084214741d448cf801e02f405f801b00c237bc46784a921e202aa467c0bd017e006c00780611bde137424c8df503ea47440e38595153a198c1d483f5119d2a7625184a909ae137428f866294a710bc2124a2f81fa049c06f4a25941e3f2a508c65d0b2d283e04b90e6939304848e246f78a1a281220ac5bb174d03de37b841501e603dc500496192c21fba49ccbb9043a2e9a3dacaff01fe2c4a3d0c7a104d61ed249bc769172924ae6de85a31b7d24a61278ee2877b0f141de48d185a6234248fc35b04ea338237bcb5313e110b615182a5054e3e3220ac6f7082a10b453346f796a62892374c03723ad15de86286e88ab30b3c1a48757055e029c254449b815e126a052c57704e644ac37b855880a30b4c0528051018d09f6166827d07151b06166827d0711064e2a78193028d06362aa818d028d162e7e883c28b133cec0474327858a0c9c1c544958b2607442cb442d81ee27e2040c467080a01ac263842d20be162c2c480810d82125248bc06d072a487a35dc6bb20e124561218cf08bab0fc410dc21b0baa294a17ec2fd1095086e2ea821a922708648cb48d1838e1d5a14dc37f193d052615382a302910a5614a829b11a123b616282cd037523660ee8840919b0aa4151821091870d2c0a448c18e021bfc70d871f228611ea096c7050d5e1bec6fb812c81a307e4068800d1836019245fc2071e5207d20e5c647039624aa45ec113050d22c635c8d86915b086474d48ab8df61bfc3a7871f095618fa452c43f0785228e13987888d7f009446c86bf2109051667d8144913f009479b48959eb641c2449c0450a720f02444c5ad0e8a4572442cfa320d5210601290710d763842408c4bf1d35200e05280c48fc70d642cb47dd88da390c39947c581de11a482647bf8c6e174a3cfc09318751e3e2728ee309d51da63c082750f111a163428eda8ecb0b44305475f86aa3d923abc355239d0a362f08309051917b62f68f988e83035474b40b1816234a239ac41f21251c5e1038ec68b0f10ec1f283e3096a161c39b85890921161e21d83e30e1a161a0fac1f5007200dc8d641f580be01840fa8df48de30e1c64f46ef8a9e1fda2fbc91f08aa24a22edc1fb036d12262a180fe88eb048c415443387aa2b9a02bc02500ad0e9611c87b484c300bc69140e985e2051a02bcdf72109014e3eb82f10fc5007e870826100ae007c194832b0592402c1b68e49224606cc07483a500a61bba1d2c4890366448c2fb8061074a10cc2108fda81d3015c164900b1c9206cc891801f01d211d4306803900c103a600f8329201609841bd832b01d2176c16e8b9c8c5f21fc442844d110d03a6164801f06320ca4805816706da015c72481a3036603a4130862f224622c2317cf270c5d176e00f832704c203a42ed46ef9e4e0182317c01501be33922edc2710bb518361d2842e8bbf21ec2aa88408af333341108a48839f15e40e788868af319fc33d888e8acf089c68e44f1949e334c10c8c8886830d0453744b3869a1a341c8431f863e27ea23cce43141d015e870801f064e015c64d82c90966115e00c85668437303c10d8a3280ef005c03b431f977e03d45aa405784c203a400f83270bb6007c194832b05ba015a068c1f908f1015e0748057003e0cac3f987f901a215e422b881281a313c40688be481d317b400f82c901d1015e00f82c900ae17b4074c62f0c19015e02b826101d213c466982c9063d115e22b87fe81d3007c194832b05b9015e16480c7003e402c1b6832700b6015c2ef80e92451177e00f8327201644340b984f101a20ca419585db05ba097e12f85de8c5f0dfc06245df9522086c51e45db8f821f1422b87be89e3098427845d5846a303a278d0e1003e0ca4195848919360c9c00c84f10acf07b407444f1803e11d480544b388ea0312181ce550606286c07a8bfe86070c0c72a447980321cf4030447586da37d21a0cc1f18b50c7e00f837b01890c0e07580ef145d0b7623a84b283632fa40778a0a81a3007c19583270b05007e16481b1003e43fc0f680c6803f39841648fb701a20b7427887e10592007c0d882a9071205cc27884570fbd0b7606882c9003e06c4154838902e6159c1c5866b02ce0b7423c85df0606185c31787650ebe1d5c37782990bee0c7c1a08457112a44ec4514341803e0b240d882a90712059c3cf431f86823a2a16ec2c9003e06c4154838902e6203418f80d19f02200c164801f03620aa41c481731f021ff42b382c9003e06c4154838b0cd60e240b384f11f0211dc2ed889f11da0d0406883030c2e0b7437887690532175431745db8ace11dc164801f03620aa41c5866b0712059c2788f810bae176c2aa866b08ee175c89c87550e2e1f74317c3031421176e44988a50682034418186170c5e28422b3d0f7003e06c416482a9071205b40b98f810f22176c3c641b18362007c7c08567071e05cc0b6878d1f3a42922edc4570f2d159e1648ec1018915162a2874083630b240d885668b8712d475f45679f02398423a80e5176e2e2223ac0e50bb6) (ReplayFast.packedGroup 6 0x26241fa8b4f099a105c38e86b3113632ec10d9110913708848888b72846b0fd44b4898f046a01ca26ac101076a0ffc26a8ad5043216e474d8b15097e0fe458744d582020ed41f98aa904320ffc1fa85b91d3612fc592443187fe48d2080c3b51996040421889e11472296426a8a6f07f216e453a44d599960ffc25f84170e361c7c3768e911c1e251c7d9889b09aa29c2218cccb086227da28ecccb13ed10c60808ccb086227a45bb8ccb0a3a0fcc547451d99960ffc25f84170e361c7c3768e911c1e252c7d9889b152a1356088900688630fcc080894d131210c426a83f50b7214724c4c01b07a643b226ac5b907ea13524a6cccb13b9250e6538f191379147666589eb152e04bc2e08ee9154113566658a91129a2b3470743b5876a135428e8b7717420ffc7dd86b10d6637dc38e8ffd022224b468b8ed721b2348226ac3b509aa14744a18a33131224b42e08c7e9467135428e89431b1624b42dc8bf71a5d250e1fa83d312862e8c66582352445250e5bf83d307ea332c11092228a3b0ed466583f3149113561da84d512861474368898987f234ca368c3f519b1147628e86d1044e263c4968d3e8a3b26245a0851c928713541da85b907e6250c78c8219125a2fdc4dc494387f2329a26ac3b5199628cc4a18a5909aa0fd453144d599960ffc49685b514be13545d34a3399960ed45198d5107f229d2519c10119960ed4218893f0b72332c01783ff03ba383c84786a702221c1c82284391e460fd462a8a968863332c51943b588623624675802f07fe0fd46d58d45192e1b443588df70e0e38247fe8241022224b42da8d41076a2e9a6d5c3f51996097c2dc892d17ee36da1dac6550b32149c1da84a886c709041b14d9b91e63eea6c4cccb149e10c6218915093630fd44d84d6587fe3a6c5fb9099091e27326b0c3f51a59357647986d09aa3332c2dc8a589a7f2fdc4d64d2989d21fca07dc0fb1ed9348e04b80e2938319544e04d1f8ec2037a57ed17315f934160148aba9a030ff45fa4ccb87f6332a67fcaef1a3e403c68b4ce1812a474266dc4c7169d1c9e393914a9997332c1fb8b8281a7034c59c47478e8e25a2665d1ed171132c64cf84391e45326e2d88d1091573ddc15f85bf1eee22ac6a04ad789f62b5a646ce791b6d321632f8131095131fe676833d19e531be8bb914a98cf3ecc6ba4c57817225aa628c271062130ee686833d1a2930e61fe8d10986f16845e34c318ada486a612c3f90f5d040608089f49843307c4de4c1b87f225ea3a3c029155104061fd810086c345b4850435f86be2e9c1b08b9486c71d1c6fd410186c604044fa4a45805229124a8c9511e2d04061fb810098232bbc0148cd682032e3c5a78b89183604048b08b82820316e40808c11184230445724c2180523332608c4ff1821040620987af155101de118810100ed307e58a80291a65306e6378b4e982345b47024c0f8a4e164a1b1c36307ea2e0a1b1c3ff20860ff4500435f86be0d8a036c06d18a1053e115814e97ff0ffc4084bf787fe01cc74d86b109561d3a0dcc3d3040e006c28981b921c606ec1158f8096a72d4c8b282010a2600dc8058fd68cbb197430f4bb78caa13925a9c3d319192d161108c388e7f1cfc63b4b3f846e432a576c09521cd2ba60fc8029045e143480e828308ae380256bc42b073922261118faa8e8f37dc38d91508e4f1c9c38d470f885612fc826407b840a01ea26ac02b1dae13547b38111087201f473a90448dcb1c24658870e8d8f118c38d452d80d600ac1ff83970e3a1c6c38f8df70e0e3a446fd8ffd22ba411402581c50686027c0ef86e70dd61b1c3a3852d09de1b9482f8469023d16267f3858883b7076c4444acd8122452a54ec6331f152996307869c862b183c34a4311973a10ac5cb41d3862a0c443e341cd839a074c00a4a4786ae18ea511c39708ce3cca329c65301ce3042329ca23166d020608b80808a07194c28141c7838e16524fcccf51f7e2812352c2a71de918ae5d68e9b13f10a362f0828d0d4a18aa4ccc2431f712456735859691c30a941638f168c8b18642f38644919f049c06d48c3918634fc5a28dae91872cfc5768d4e916f13f427f8d4e912305cc701488f99a2090c5744873854e0ab41084871869e09e2435c0a31185219618688e08e230b5c71b44b385a212ca129c2530e2117d61538e62874f17d41d3484b868e0b1418c838a8e870c843b047358d921b6a35ec34904b917fe2db8bc48bf326645e245798af22f122f8c75313f517ae57289151999147e15288b6851b0acc146421790ca299452c82171471147603986b300fd11fe70e847e89af1acc83444639bee1c1c231443585e22ee2218cfa30e350ea68b08a92852b16fc2d68dd28343068435e423f854e3a0a10fc03b0e8507d643982f1061221aa0d4c0bd0036003c0fa84d702de05a40b984dd07ee018446783f503520ea4210851f0ec617c421885f90bd6026406f835305be0d3c2548735043e165c6f1421f840e080411f821b052a2ee418387828353006c007806107ea448c717851d013233942e585d1095240bc32f8353066a036c0d48207040208fc10d87828353018421a8dfd03520bec5da8b950b66087a28ec0df012e0b941a982df0a12141411e86470a3a17fc61b829517722fdc337c84b18ce213a2ffca0b047a0a5452385ff060e)) (q (ReplayFast.packedGroup 6 0x40942df81e5013f16948a8892d0e3a1c6c3598df70e0e40fc6fd8ffd20ba426404f83430a560afe1238735023d07961ff8101038640945a785bf097e105c38e86b3207e264c57090491809070e0e183f5020216c468883f3038704040f285bb038608d41878f770e0a1ae4039821507f20afc0568aea857f0afc61d430f87f226dc6bc8029161e24b419e8d74846b16941fc8d12838704042d281e50b7e0fe40e141e5a4362b6c08085b10b7e0794187807283cb0ffc35886b50d661c1c37f871d1eee105c61084ab1cf208d20e1c1e5038508d63a78d7a83cb22ac69641c3820216fc0e1823503ca264a11ac3ff19962d3c81284f083cb16fc0f28235209233346698c0509fa32da11ac5bf15f62bdc7bb84fd0dfe3efc38f80ef0b76452c5618afd174d07965818d471a6a3ecc7bb91171a99070e1ff85bf00e63a6c35a86ff1eee269c6968af7098e12bc5a78fb31a5d040608081da820f10bc10987ee820308d481081070202098c0138361046a070c03880e501fe0ffc5a7904323e6248431f90d909560d8c1fc81e5197246a480c43639982406c66441e581f232220e1c3ff0d621ad43838e910dfe0ec4706915f073e0e840e182bd09da178c0f24361820e0ffc11a802b0dca47cc1d7863f08a6112c7c142358202041c47f83ff20862674083810111fe009c60d410796ce041c5c6415384664152083c107046a054c1b08749091e48ca1b0c101169e13545ff836306c245421b1c215044e088c4b583f5040e2ed41bd836304fd13562478b4f0a3a405c26a451d87ea158226ac0730d6237dc7fe87071ac9123e11384d482a708d4083810107fe33ac247815306c2416a247c107046a33ac3a48101020e123c5a7851d0eb2273c4cb451d820e08d42478227129626f2247cbff19d50d86363852c861f332c2fc4235820e040411a848f155614741b09017044616345a7898f097e40fc18780b507ea2ed41bd8059181514761b084d587ea3442247cb81091e0fd455d448f891e0ffc26a448f92be0fd41e98b25044e16849198b27117e2d3a0f9c1f3040a162211ac10702020ffc11a84cd082e1c74359902319d508d65a78235091e2ac428e9017042a02b4678451d969e16a480b8215044631ec8d48942891f0ffc4b88b0f12b612fc4e78e9b04462c1211ac51d04c60ffc6108235044e00a475d8e9a846b256c4de85a10469041e08382271706118e1fa8b8e820f041c9198b4e820f0fe408385670202405c2b383ff00e63a6c3588df70e0e1b447fe9099091e118c5fb89d688c70ffc74d80730d6237dc7fe87072132123c82e8527022237ec120846309562fc45fb85991b9216d46e585191e823d32368c3ff1d3626840148b2f0b4212d467f410787f2041c36883ff00e63a6c2b090170d6237dc3838ffd213204442478cb0929715841138bc48ac304041038ccb00e61ac46fb8dfb0482158245fc01b117d041e1fc81068863088c57141078202041c2189017042a089c1118c7b176a0dec4a1c289050a07cc1268f868da3089c5c7451d999617e480b44319f2200a44bd802912f908d67c889be820f04040838235202d0d861139016820f25541f9820704c6307c08382270b6a3ca42188b1916220e1c4cd902723b23b5c1258607230508d61138af0820f2c5c2d08b148203041c28e810716d20404083921b046a0ffc1fc894307fe410c80b89aa846b040490d823515e60ffc82183f90da108d690d81070202252c4b48ba7169e0ffc2668e9b06c2085411184f9046925a65a783f90b1a332c1ff84d1129b13c474d494ba436041c0808ccb07fe0fe44a58fb323da350427884309297410c57d4947a0862a323f8d04313c9041e08381db999627d2083c10107fe410c0808107129a1fc43688e7b131601cc35a8e910d621c1c73d8fad0bc616e40ed8e0c8fe30ffc10c87f1010e2d3a3f8c10107fe08645798107129a16b482182190b823c644e9895f13aa48dc77689cc820f041c080894d128d082682184f0820f04042d6894d0fe22ddc1ff8e9b15e63eb42e084f9129601cc35887071cf60ffc0838209208632fa3f8c3ff04323a6c4b4894b1cf62bcc1ff8e9b0736104c1d58ab9006a3ecc0448fef07ae112c3f8496987fe08647dd8e9b0b823eb43588707129613e45798e7b07fe3a6c20981070412368c7d99043165108261ff8e9b095625a401a8f131e3a022c7c382090c0e0e1492049699cf60ffc74d842b246e112c59083ad0caa303a083c1071f6610ac91b8db8929b0fe490d494b899a2d3a4a3c3ff1287410c368cccb09e113561138810820304045bf4235a1822e52080c5ad046a04045e343b58c661a5a11ac5ad02020fd491c4101876a040411a84d50da2333244dcfb3169d1b461f98b6907fe1b44608898907ea2d3c2668e9b082e089c38e8d450d66408a368c3ff0da226ac25f8e9b044e26c2368d017044e1b4226ac23502020ed41ff8af715a6135474d84bf07e62bea26ac22707ea2c0211ac10107fe135411a889b0432251c4a184310b723a6c2668b4f1f660fe46bd494387f216e44a149478202226c10c8f1909aa08d41ff894708623a6c25f8c671d9d251e1ff8811136d226e08084d5190608d61f9823504323c641ff889b08623a6c25f84cd169e26247d98db491370ffc2dc8e9b097e0fd44e8423596ee0fcc66583ff046a) (ReplayFast.packedGroup 6 0x12c2265c45d09fa3efc0a589fe896303d44ff445d82960fd45de414b87fa052a229c0ed169d052e1fc814b08a6117425883b915d512c60a589d888bb052c0768aca88a7052c20ac3f515c9075620090248297152c8198405029610548b0845303aa2ddc266845c83ab07545b9445d91fe3a6c10c8d4288a728f40ea8a8e882b0fd4675814b0e920fd44fd414b880a152c81980ed08a610540a59161186631d42df8f77189a1bfc2dd871f18ee105c1be863d0caa12ac34c414ba2c230cc63a8c53029628aa229c0ed0a9640cc20a8453186631d422e8c7288a7458420a444ba22e3dda20ac0ed07ea30f2187c4c701d61f42125c4f909a5080e0e08b9883e3152452541d5899a1aa2076c3fd01d9054e7dd86b50dfe054a0dccda51b661c546d4415389fa39fc1ce414b89fa088c7d640ed87f206e4076854b20660fd40ea844b029610545448a5d0b7a2a2a0a5c3f50a9603b40dc81d5089608cc0a987670a56092c10181f11bea0c3c2c7814a889740cc2768a4d082b2dc48198bdb1f5e2e6a0dcc0ed175a152c81983f5037227fc0ea841516ee36941119196882b10545d58cb2882b088c27e8faf0e5634f20eac3f501da2ef20dcc9ff177a23fc3678bad237a1cac5ec40ed87f2152c1fa89f501da07540dc90330bd2159c81985e9082a2ddc4898afe882b40cc2f48aad1f5e2aa20dcc54b07ea06e20eac0ed13ea152c1fa81d503721052218cc131a9203bc85b903e882b40cc8b0841516ee350c10c92370b8236d414d8dc0882b10542df8c96882b16fc7bb86ff042e1c7c14d8e3d1a810a7e0f582ae83d3116c3fe41d593ea03b42a5903307ea06e414f85611906086466641b9a06608cc0a987670a56092c6fa81f10b1e08cc3b3837b09da20d4271817d085e02bc40240ed93ea152c81983f50372075420a84cb11fe07a456c8ac7161213f4076888883d312c447f844b086207a2225c44b158110561fa854b13ea06e455881d5a06610540ea916108a601cc35a86ff1a1e16fc7bb8c9683ab458447f81d51f7e13f45b9441599d610143ac881083730fd42a589f503721054819851d0997132c2b3cafb15b23ebc59144cb8996159c5bb44cb89962f5c554451d91fe2adc02384cb08621d1a265caa90a3a2aba20ac40520661054265916108a601cc359871d042e43646e044cba2c223fc2658b7304461d6a265c4051d36132c5f44415a06645cc20a916108a6178c2fcd2371b69178e20285bf1d3612d46a0445397ae325c10e8ca0882b45cc229821522c223fc03986b50dfe10147bb8e9b096a32e210bc5bf082906e64fa854b20660fd40dc82170bc617a657b85bf1625178e8198561053f34b42df8d76837340cc2f18ab1178606e42dd8d78837306e414f45e3a2e6114c10a8ab100e61acc38e91511c7a35d22ccd161151d163e2fa812b08861644254414ba06620d41bd84e302fa10bc0a588308b1b1bc44f644538a5640cc80981f10242024c2299185188d13b6119852b0ece430489184ec8acf2f5c8cb4561880a20422a5c1c117090c3e1bd830e8a93086466745418382292a296c401080a2c72295c24f06de0a12290c22f0159074626e81d0841713e410a8faa83a33b8c32a859303a2082c12b451d81f207a2276c37b0466254c31e918509ab461c8db44b181f203bc562430f81fa092c187448f86fe138a14dc63d053511d611b918888a73e9c2c1444b88d21c3a21ecfbf19d10f7615080e2876330fc8118d028757094409c82bd857a165a08bc1171cb90d8e4398eac86c304c477342c389622a2a15ec10f1a3d0a863b0859684cb1a1c76d42479142165211ac8470a9e21220f2c7ad0a9e1ec20edc42f04261e320e0cb8700cf019c1f982c280cf019c5c4409f87f22e2203fc3f317c9019e03383ff00fe076c03381e5046a03bc072809f00d22aac59c8b91182e15ac6378b8a813f019c1ff807f07fe076c03381e50b7208d40779025169e2dfc5558475167101fe03f81c120b501fe015809f030e0ffc35886b50d6637dc3838e911bf60ec4025826b0a9601fa0e0c1db00e600ac04f818707fe1c6c38f8df71d2237ec7fe804b009209940e0809b06863cbc15e82a10b4a1b64123406780ce25aa19ec387202605ec0bf88d1050908d649d81da80cf0cf404f823500ce0b0a19ecb8d0b620792161c1db03ca08d40138b82853f23cc03841cd839a150211acc3103cb2e3c1fc83f5171247b45c141c39cb643a20dcc0f91751062e10e8cde823f08dc8604067a2ae0f4c00881b900cd040607e82e301bd033e005909e813f076c5b3810107fe027c7e38e910e3e416c080809f03c20ffc7e386a70e0e0ec42a4852b1d221c7c20b90450b7600ac03483971bee1ab46ac8d27044616fc8108921087a114c0e1908f1bf60d0c6f286d70db61b5437386c90dea047c14f80cf03160b0a0e1c3ab013e04042d883ff03c23f1c3538e910e3e105c20980470a860f7438390450762149c0e19021169e248421c81e5046a10741fc8aea83cb040464d8af11e6234620e1c543041a22bc2c785e91166114c40e409f87fe04042df81c3204a027c0f2430f849e0abc6fa916683cb07941d583ff0202070c8128b4f08da150c20984bf17fe105c10a871d0d6601c481f8aab01ca00a41ee89650fe6305c09184e30a420e1c809905702e907961ff81010386))))) (q (q (q (ReplayFast.packedGroup 6 0x350204dc005000e024404d80050b7e334a076c3f5161d026e0038005012234346698d0f0a6217042c986551a29024687c8aea800b026c00289f501ce03b408e844b0121047604884fd1f7e1d2407789650b76267c4c1917312fd03b6002811d01ce253a04dc005023a27d400380e7013603b48b0813d095e0fd40f889a6827b101409e83f50a6226e44d385930b82270209ec4bf03bd03b64ab83f50432465c4ad409b800a04744fa80e701fe02461fa8996800b04744fa80e70b0a02442a181e1000a083409e8405004a3f7c81280ed1d26085c04d8bd708ee18f43d9413d8b7e2ab2002c091023a0014076844b004a1052002c09103c2150c4fa800701ce001401290711d261a9c10a8df7198a09042ca853922fd03360bc90570501001604889f5023a001425f813d03c2039c1fa854316220f7c06685bb163104f655381e12206408a002c09103c227d408e8f7709fa3e4c3818fbf032a001436680e501ea03e410a81970b760a2c5658aaf236e18f457a409193ea04740038091080212bc09e8ed5048207540ee87210ed507c620088ac83bb077474d41d587ea03fc5c1413d812212bc20089f5023a075409e81f1004a3e5466b41f1915a2bfa09ec4af080238f474d871b0e3e08546fb8e9115de3314838824103ae0a041bd813c83ab0244257840113ea04740ea8e9b204a086462741d581fe07541fa8c5e812312fc048414b998a1afc7d44091823a039c0f889f5000e1614048814d02960fd4298859303e6026c57b8b110caa170458c41f3829a161404d919703bb0864570414b829a1614106809b16562bfc0ee87ab09ba1704599409b880a22b404d409183e227d408e83f5029607cc6248091159d07ce51b80b90d562bda0f8c4bf023a27d42c281f1029a0fd413180ff15ca026e2028025214e425c38e871b0e3e1acc6fb8e91207e01f4704907101360d0c0ec82be83e327d408e80ff07ea2b9461e8083212d062633b880a823b27d400380e7031204740f890f90b7e264a0f8c467095e07c407390f9095e10040efc8ad135d04760c48467095e001c0f881df0b7e04745bf41f18802010429885930786193421c8e73082d077e00389f5031243e425784011d36086466b418993ea001c073818903be43e40f889a10a62164c32a89930b8226920f8c9ad13ae08643a891971371077e00389f5031243e40f880411da2077c2988593093e0f0a0efced1022201048ca8cd7181207740ef41f1800e27d40c490f91a2e1d4466a891319d9077e07784690d89062600390f90b7e2dfa0a9c4e90f55046e05c8a20819b195426e8387206222a2003c00703822f32003c0e70a82001c06684531226080a066c1c1031203340a9811b1f22052e8a38b4e823709446cb811b201e13145a7902301ea1adc3598fbf1c361c744c8814b0495054e1288597083a07040a98f910a662d3c26390230d6e386c1fa8d692346197c6b881f30b12077c6a983ab0c4e46e460e41df8466430a0a9c1c1076103360a981e1015a08540668e92831310042578e9b042a02b20a9c1c112e5047607680cd80463a12003c0e70382001c0668fbb0d6a3a4408e89c311e22c6a08ec219232e07046cd811c8237365c7718d9c819b278c53d89490123101482d809111e1001e0e08cf701ce07044fe80cd000e03fc8b08af8800f039c0e089fd000e046a0a5c2331ab5046e08d811d87ea2c3208dd06107ea3072066c007019a070455981e111a63f7a066c1c1130241844ae40078382114c0038b99038204740e080ff09fa3efc07a85bb169e033486a8b1d22e62c7a066c9c522e6271a003c0cd0382046c4d48af9000e34da08dc1c1023604764e18cb51635046e22580fe800f0e54012806b095e452c808871d0e3e046c08e86fd1d220e7c1d090710852077c0ec8189000d03b65668e1681cf0ff41fc830f01da0c0c0a580e716e240cc0a98bda81db039c0f880ec861f039c4ff430381da039c0a59051177907c60148cd0829707045e580e787fa039c0f8903316ee03b42df814a83e307040738b6e829700a451a814b07ea0fe40148c93180213b464b414b805241241fc83f5185e325c1dc8c9281cf0ff4076814b03e20c3c269845d029a40cc01480e71f761ad437f8f7707f20c0c2588d0e81cf147427e8c1301ce13343e883f91a8514760a68fbf07f2194a269c0ed1136117418781f10296134c7dd82190d6a1bfc7bb851c828b0514044451da06614741fc84ed0bf1147691b8c2889a7117418780ed02960fe426984ed00522e72276c46901de1c3a269c029167511760f880ed08ba16fc819905119dd11760f880ed005241445cb430f83e203b48198a450b7e28120f8c0ed0382309467b8453061e07c41dc8b4e861f114c07681f1169e052c0e08a15184a0c3c53d44538382114a0f8c0ed038215040f88fbb0d661c7422e83f9179911767d9914b179d07c60148b98829703b401481c107f2052c22e81f1206627d41dc84f100e61ad437f8f771a1d07c61fc802903e227f48cb8cf68997086404344b1898e1f4222ec0ed005207041fa845320662f0c2df8ccc88a70fd45dd43b187ea35aa0a5c0ed20922d3a076c3f907fa11740a5854b206603b42298cb3150a36947bb87050d720ec2229c45d08a6052c2a590330962451c54444b188ba114c0a584b109961ccc51d44b18296) (q (ReplayFast.packedGroup 6 0x15417581f70286182c0a442eb800a02741178281048210a425585bb17721bc47b38633087e439a156c09101b600141fa80570a2a045404e811d045e0ab40d58e5b1d4e0a641408ea3048205e425583df0852219c42882f310d90ab600281150122047411780db055a093c1b785970ec20baa156c09100ae036c002811d05ce0ab40cac22f07ea15f40ca82fd8602215c17e884c85d70bec5d88aaf175e1c9c59e42ad812200141738115045e0e1c17d8bb1022a0e1c02b8005013a024408e822f07ea0ab40fb819f035a044c7e880b101350ab606d8281048210a42578bae80af02440868005045e160c02b82858be6396c85e8e5e846b195426e869a80af015c0488005045e160c1758115013a0fd481c81b703ee036c0a18e4d02920dbc089820d8886026a0a4c2fb17720f7c0a44143925213741c386150225015e0488005045e160c1758115013a04741fa810d00ae050c127836f0b2e0bec32b8195977216ec02a405781b6043413185ed0be6396c72f81f7022e0a041208a0501fe015c4dd414990da1a0443d41438122036c0868005045e160c1758115013a0fd40c19039036e044c0a18edb0b2e09ec17d879b1771050e31c86330283174c220809a822f08d42aa855111190456048811d000a08bc1fa818302760b9c08a8515022e050400c803b03f210bc0a18fa5036a3a247a78e5b1fa60a047ed8ce523c604620a1c0130afa47948f441418122042c50683f503bd045e0028115012204ec11783f5022e17b47a785c30419045e173810b141a170c21784e510fe214c4308ba908562eba08ac11d02760244002822f022a045c0a081f70226110c2fa84a90b2219541c682848283001411791bf0b0504662c983b70951045e002822f0b0604ec1fa8e890282397c15681b7032a07e41ef4115800a08bc2c1810b141a0fd40a1814903ee397c3bf82031762046408b8115158905260858a0d036e17b42f98ea70b86052209dc005045e0772048c005045e024409d9173024e085c28a857d0606024c50785ed1cb6196c40c85930c3e12a45dc80d7076e1dc41ee4303824e0374071876101ce1294172817105170afc144421787560ee4181413b8122001408782170a2a15f4512865b0c3e04ec04980d90bda396c252869709d504ee002810f042e088c00280910276043c10b8a250cb6125406e8135055e0afc2be80f7045e0a241b882d105150af600c8d568517080c3cc87970cee2ee210bc22f042e08cc04941f183e2232c43288e505f223aa09dc24f02760af2048c00501220a2c187c3b9061d112e4bc86f700af01c43da80570d61105620a8fbf179110a655783b1212d105654c8a7922ea2a4a1eec87d10a20c3443643b9845e0a8c0f98e5f0356160a187c223060708bc2c18e6106060a22145c091000a024c187800501220eac049828b057f07dc7e88dea8517001404883ab0a2a15f404982bf013a08bc1fa83b920260a240b883df1b460f72125c28b04962a347df8d7487bb23a446a8313121d0ee65d8901305122ee43b2817109760f7c487867712190ec638e871b0d6637dc842802500e225121d5c093045e160c0db8303061f093c09283dc8607044c76f89c8812708bc00580130126025c0da81bd21ce07dc08986e314210afe0488005045e085c51290ef01c21d841728495055e044c8bd428b897612bc6bc8fbf1525092e2628bec812300140878091044608ce1178583042e397c0fb8f9a844708bc28a81ab1cb60a2210bcfc90b05024608780f70122080e002822f0f0607743c2831305f21e6476f878683e7093c10141f186b62ff446541978faa1f0418982f9101a3b7c3ef413d8f7a1f4c18982f90ff23b7c3ed4091823a001411783f51762065c0f881f3007607e408780910bda08347a782c91f3604f2106c10f01ee052621784e510fe221c22d881a8123001400c81f9045e060c87581b7036a145400980e101ba28940a483510b9e0abc8c183a701460242101c597069a0a020f9c959128a26143a489b483e30fd402381e181ee043c0efc3df0f1507761278597069a0a120eac0e50802044420b871d0e361acc6fb807119c6277a0cbc4bd095e314a0cac151049e1f8a0a8d18302973f441df413d9fb6397c2c1411d8a420012076cc690e7d039e3b0912905d10336098865f094d026e1ef83be812313946564083848e0ab422281ea800b0ff4002400780460f0a002cb8707f22d9c0738005133a00144fa80070106150c0f08091004a41c474986a7042a37dc66282410b2a14e427880e722fd02464fa809b0802001404884b5129902460028091000d020e04d89f5000a001c07680cd004a3e546b084b50105033601280cd1f2a04f2076c09b13ea0014003811d01da052c0a8875119d505462008d43043248d20a5d0f901d9047600389f5000a026c06684f1246d033687c80fe813727d4002800701ce026c2028025023a150c0f090d51c2e3f7c8478e930b761a9c74880e5022208541118df70e3e331484b8241095605442ca853902963b8c10b8c7717720dec066414b87ea35d208ec02500f204740128f95029635840128f950296020c68783f50a62164c32a8eb88107101484b8e9b0e361c7c0418215044637dc7488cc520e209040eb8ed5050231d41bd8d5e829701e407f813d9a863b54120814a823b0fd46ba80ff1f2a) (ReplayFast.packedGroup 6 0x7ac6fa41499f62097406d82e70ed207d45ca414781ee043c0a387690d4a31120a3c42f027b0c443c640a181d2015405082d3119a050a050c05501d204f40a4816706e60e147688fd101421a240f340a1800a04f41b981671dee051c0d080a1003d051e002858307ea09b40a34149800a0154074813d029204340b78161034e078681583b8834f1a7434c85ed0cae19440678c468293001407481490c723a9c1dc414980aa03a409e8c9f07ea069c0a483df001e39a41df41a78d3a1854229871103d505260b480dd028f036c0ef413d81ee043c3c98ef906c61e043b48551174103a602a8005029218e4319813d07ea006401d805d00be07b421780e91f62091c1db81fd1cbe00640c18581037a174c009842481d305243198005027a006401d805d03fa397c073863900be40f402a80f7021e03a43448223071103a633581870f261e243cb87850f0e153c074413d829219ac02a8005030e069c0f088cd071a0a3c086845902fa048c1fa858102860a9416a82c7048e40e410682f1027a1fdc0a387d288b3233434390e503cd0e36344838506931254108428f83c2069c0a4817f0d0e1a4424a828e85e31bbc3fa428f80aa2334439850b0c6619ac002818301ce0d7406d858107ea0bec1c641e1829201540f0420d876e026a0f0c3f50b0210bc1ef87ef0f5231443de41d19cc20ee20e3c1e50755069e0a486330cd60154002818701ee043c3c981a7119a050c16a82c7059a1e5c3c287890a9e051c17880e70f0d069e3c987810aa22e8413885810f05052602a80050b0608540d380190076017402f81fd03da375c0cd81a5038e3ec412381e103a205f40bb837302921ba408641d1800a07f40f6824703c20744255820d02ea043406b805306010836347891483c3065433041c7800a06940cd801903da07f407b810f03c2083481e85c701ce071c360868d04470d242cb41c78cd600140c3856d038d083634e86950cae1b020f0c78f09ca1d7c32a8118834f00142c1805503c20a3c10681a5034e21cc4668459021a088c754845c88b305240bf420d87ea0f7c22c810d051e01540f08005112611742f68fd7041a058c1b9868d0465083602a81e1051e0434449845d0bda0fd40be87410246014c5d68b950b7e083222ec69d0d2a058c3b091c51d81116614781e107ea05fc0bb8373070a0f7c0a8c89302a10a3e02a81e1000a160c10a83f509ba0f7c4498459033606940d382111d5223b434b8761051e014c5d685bf172911661fa805503c20f7c44984dd000a160c10a845902ca05c48728247060611742f6868b1fae014c438859688bb0f7c83686970b220ab448f87e488b30f7c0ef80db075643bc8368ec10d1605d42cb81950246095a0f0c3f503c1114e34c869d0cae3bc2225c00b23c110c6002858107bb3e6c07143b98b0206da1dac1830ba6039c69143ab8dc228121c6c3df10be214443c819310f50d7631c863301ce0d721b7c42f06220ab444088830aa6210a1acd1d1077e3b9c73443558cfe1a0c47e430f9e8a0c26071876101ce165c172825684bb006487782a1019e47440ca825d01bd0a8606e80e11e8a39c41504255832a0952136d0ef01ba0524067426b861209b4135883e861320f413a8858860712ac18042e78ec244a41734301975a2ec4200862a85fb0bf449a868111f1045e5dc8771022e2fca17ec67d0cf619dc47b42eb91d2239c22c8820858721f455f886c83eb07d442d886305ee217215dc7a505761e9a15ec7e1102a0bdc3f442b39272295a137c04309c5054e27481530fce09bc3e042ad9a8629848cb8d30812302445d6428f80a62eb45d8923714d10a361da8f8b0d2d0a163f486710fd90a060ca80e304bb0b94073423384f2165a0d0c1a10b05088e1528181028606ea0f2c1e50aaa154440941e7892a095c2cb41b983722a22029c1e700a60bdc18487ce81e31a743288f8a818303c40608c1901de357a10bcd4314c210c457f420d961635548b08d5e84070abc1ef8892828721cc0a1821083930dcc902825c838f1e143c387990f1207d430b828c832f065432f8118832b0d641aa8596829309f41c28ec1028737bc0e34091972a17045dc40578f0a1e4c3c485e505660a3c36f86dd0e461d546f087950a723aa43cb86810391015602b800501220154187810c80ab01545d68f0f00ae17b40028091013a0fd40a181ab02922f6a0a1c5ed045e160c1198e5f01b607dc08b8d06815b058c1444057812201545d68005045e015c127836f0b2e0d643b082fb021a024c0714057800a02441178055175a02b402b810d01260afc1818289202605c46d1819680af00145d680570afa050a02bc57d045e065417e805701b506563b082e701b2125415f917b0c95050e0ca814301b5065611782fd05ce050e04980dc815b0014048809d045e02b402a8bad07ea160c10b9039036e3b7c086811305f60e1c7358597041a3b6a048c10f0121047654282c3150d02460488005045e0a141118582822b07e415e409181ee01541018bac80af024c07040558122043408a800500ae093c1b783b90b2e1d8402a40578122036c00283f500ae145408a809d023a098c1178143035617b472d82810482112c0a4c3df0bbd050e048800505ce036c02b8115023a01541c3819480ab0ab404880db000a015c28a8115013a047411783f505f6))) (q (q (ReplayFast.packedGroup 6 0x15c002851501220064074803b00aa039c72d86bd018204f46fa857f21d504f6002803b0032145c02e819f23a21ba408680db085e02c485440e780ae001428a8091003203a402a80e7027903a6459803b0abe0172073c03b000a006428a8fb1240e0a640a380bd01d204340b0816f0afe039c02d83591bd503a60a380bd000a006401d8149033e016c1df8051084603a404c4149828e001428a803b240e0a642bf90eb001637d414080db05ce1da417d8b94828f001401d9207003201740f6819f028e04343748deb0afa0abc50780d70cb9051e00c8175032a3d8c8e8413d800a024400c80570a2e015407b810f028e04f40fe819f100504f621787690279051e08780f70076001400c805d00be18346f580e919ca42a2074c19f0371039e005830e80c700ec00c8063077e067c05891d0818300641c48edd2325028634e8bb70d2d024600280570a2a015406080a101221af4087810d1cb6045c0b1800b1da2039c07140b3888202ca048c0a10182001402b851700aa15b4087810d029a15f404880e90bda06ac0a380d7141e479430f8651057a059c0a482b30cee1a043f541498292069a0a3c05701d200140d98055018204340878fdb0082051c093830e828f0154002805701d23f6c020851505320a8c15285ed01220304086857d021e039c0a34173882a2f820a3c0e302ca11746d181ae81d3024402b8055018204342be80a103e2035406b8ed10502039e3b081e68123001402b8055018215f408785170122327c5d880e7172a2eb408780e509564394181842907be099c3f240e7800a145c5d683df096a1fca060c0570afa001405080570a2a030472d8055022e039c07481d30fae0c5c3db40e98f0a1e0c189879881cf2eb45ca819901b1002e00591c681b31e0c13887808183015c2be805701d23d3c00281b3035617b402a80a1028e03040e880f702ea036c07380d90541051e02b80e9000a06ac2f680550142051c060c0050122030434b8651144903a602a80a100ae15f40748bad172a05cc0ccc5bf075505ce4518782828f051c0b9830b05fe1f620b9c7b905ea1eea0a3c7870f060bcc3c440c1975a2e543b485bf0181045e46682cd028503a618381e10f120c143c240e78a2a048c613857d21de03743b081c70016004c07385ed0356396c40c8697174e045c159883b04ea213a073c1b505aa0b3440c8697022e0acc3378bb8814315fc02bc0570076001400c83f50142015407485ed02e6397c14c85830b8e06940a380e700ba0794087816f02da2fcc17e80910cfe0af20b9c01903fa0b2402e41478bda00ec00c8215034a01740f28ea707562fcc2f9836f028e073c0b9876881d3015c002801907ea028402a80e90b0606f40098199021e04347d8820d061d066600281b70b0639b47e480db05ce1e0c3c987850f2e1e1c159867f0a9e0be46aa8d5f0fa22eb2074c00500ae0064050805501d207f40cd81bb033204342c086e90122071c02941bb871e072413e41998376036c173878903321a0433e879b0f2e19143cc41bb800a066c0dcc1fd00321ba48e881c7032a037a0cccbb90ee232ba074c215000a015c00c803b07ea028402a805d0376060445a81471bea079405f82ad17e60724111865f1b4606e4180405781d201544668143054a015c05081f5021e04341068ed1033210da111c2850d0219d440b419984ae165c132861909320fd462383df033107d60748055119a015c76f80e900aa23340a182c7014220d445c81f501b61e243cb87850f0e1a0421a41f581d2015400288cd02860b1c02b858108963f220f0c7bb056a1f1a0e8c7890f320c343c14057800a03a402a88cd02860b1c16a82a5014222e40c3856d0122014c3b085971032095c3b8804101123a5c06a8056835f1f7c3f382f71019069e0728bf317c2154c20a416785761eca0a4c7bb0cf21f1a08bc771177103a6050805501d2045c0a48ef702ce05cc16781c91e19052608b80050292078408b8055014203a40a481611da20434002858307ea0f7c0d382c9035e38e418741c781ce18741728495055d052608b8055014222d40f283ab0ed21e2489b8796822f015405080e9000a052408b810d02c6071c18e8430838f147c2c181c7064e0b140e441c7819e3f5c07180e70c3a0d1c119411782920154050800503a200141fa811703be036c06e80df1096033a08bc0e9032a05ac1c582d1022e071c0e7414980aa02840748005029204340fa820d0772395c2c0861b07b906e62e081b8841b065409381231db61254738859683eb05240868055014203a400283f507be069c2f6906d17e620643b087db01221fe417b87e4834f224c0678fd7077e069c7688308834f048c7388e250b2d052602a80a101d205d40bf83f509c6233c0ef40e9871e03dc08787690f021e4c3c4855106be313a050c00501d2028401d814905a607b402d83bf014e2fec76080a101d200140a482d300b600ec1df8bfb014e43c40d386390c6622cc11a80e71cd237bc0ca8c43000a060c1ae80db0f15069e2c18c9f1cd2375a0a4c0a1000a00641fa80e900aa051c05e81491d82007c8ef414980aa03a400283f5028e0524086816f02c2069c31c86330769052600280a100aa03a41fa8147017e060c0a486391cbe0d7445981b701b608543b4836e829300ec64f81490bda068434b8e690cae) (ReplayFast.packedGroup 6 0x33942c983bb1bd5026e166847480170ff404880cd000a015411b800b023e045c02b81830b06190431b85d3087e07ac25181950136050c157813501b1026e02b800500aa002c11b85830c82060c31b85d3087e0fd404d413b8886080a08bce53106a06da066c00500aa002c02b83f5046e060c2c186410c6e174c21f81eb0946033409582af01370a4481c809a8017001402a809107fa015c1fa82370afa04ec0a486bd022e05440f584a30942052c32d800b14a6439a06cc479021203620a8c00500aa024408b86bd00ae08dc221843f07be439c44991e5055e0c6c17182d108f203620a4c0910afa001402a805707ea08dc0a481eb094612840ca865b1396052e14881a303663d920a4c005087e0f7c87391e50c3a1a6471388fb174e1f9413987bc8277001402a809100ae02a432f865b21ce10fc0f584a302560abc1bb8055000a015c04880a90cbe196c873843f03d6128c09582af0522414c2be8237136502c633d83548153125425285971d9a39c2048c00500ae0ff405483f500aa08dc0c18091023e160c56886410c6e174c21f84eb190a024e1ef814a81230ff405480550afa02c4048837d09d502460028237051202440d5833b01260422058c00507ea08dc1ef80b10b2e0a0c0d5814881630dec11b8289123a06b40cf81748153001402a805702760fd411b81830152160c56886410c6e3f44056c5d3087e026a054c00500aa015c09d8237030614540548375015a02c432d85d3141e10fc15f858b0b220a0a058c49512621292056c00500ae015405683f508f204240ef40a9800a04ec11b8289012206b40cf8113015202c425140ad846e060c056858315a2190431b85d3087e07ac25180cd1c4102b611b81830a2a15f40568a2f222a0b8c50740ad815a125425284a1032a24748c140ad86f6197c32d814905da174c0d58337087e02b4251413d88f21e42060c5bf17e50246002823702760a2a02bc00500aa08dc04886370afa18f402b832b1c5606dc24a8597059a09ec1084057800a015411b80910c8215f431e815107fa015c76d8e4f032a09541ab813d119a3e6c06081e501c6085a09ec00500aa08dc048863d00ae077476d40578122015431e84e300ad039e7cd873d084a0e8c1df405781ce001402a8237012219042be863d02a204f41118ba700ae1f9c13987c082a3394c74381b6827b0154048800507fa039c31e857d046e04f47268349036e0cb46038da3028323ec5d380d5108a09c4429413d80aa024400283fd01ce125431e857d07ea08dc1778475052239b445d817f01ca368c47d81730f82202c0c987d481db23a4486819311a9039e0488597092a01542be86370c820fd4002818315a2093c7e88141055d02ce02b8b8709a22d3a052d15b22a502461fa800500aa08dc0c185830a2a029414881a3036602cc18c83290d7a3f4400a80e701da047471587650b9e0e9c2718090818303043d0409185ba2fa4048813d0b82340a09ecd41097634f2076c6bd1fa20df471585cf1d56026a073c4950c3e2bb415740b3800a015411b8583014a06cc0d181ab052213e41fa83fd01ce02cc076811d8ca2195c8738fd1002a0254211829e81db0154002823707fa0fd42c184f9014a0a440d580e70166393c729833701ca138c27c81731b460bf2059c4950b2e02cc64584e91ca623ec5d38be101da054a059c0b322421a5a059ce53103202cc07281b1066e2f841a782af21de17c45a191751855039e0028055046e160c05281b3034606ac14883f503123b0a06ac1b1169502961fa813d014a23340a182d505a60f7c217896081671a5c0cc40a5800a04f402a82370b060fd40c1800b01ce029435e80d5023a0de432890e707be02ca06cc0d90f2e1e042aa8ba081673f444498151055e030c059411d896613a41c8823f1c560b3c2e783a72121035605283fd01ce001402a82370b06145427c83f501aa13941bc82370b06145418a40d589d21d940b3817300ae058c67a40a587fa04f4073800500aa08dc00585830a2a0fd4177833b0666042416f80d505c63b4487381e71c9e02942728a64814b3b44152824709ca0ac4335842f084a0edc3f9879d0ff21f943f787bd02aa11cc05240e7800a015411b800b07fa04f42c1851509f20fd417780e706da0ddc1bf860b031a393c19c80e502e205cc048824b0239063624a82af031a05ac448826e831b0f7c0c6416782ce02420c6cfd1077e10bc6d18e3705d622a448888d5121a243c336818c81cf0fd41ef8055000a08dc19d80fd0666160c28a82ef0ada039c6f6814d0d2e183c15887f90ff61f943e985e1067d039e4498055000a08dc19983fd027a0fd472780e70b2d066640c817281cf08dc199834f0676039c872825681cf08dc19d80e50b0613e4073411d887a047209ec00500aa08dc2c183fd027a07dc0cc813b057e044c7e88093012a02a408490e701120ce419d861d12290666002813d03ee015411b8583033e06b41fa81490b2e06261ef817482930dec19983530c3a05220bac24f0dc63f4405883be82cf19fc339881682c7202c2aa87aa82930dec26a413d87ea0f7c0028055046e002c0f983fd027a0a24272837506fa05446d1814701ba11e443b414782120c6c071413d88de0012073cda31c4e0bf40b940c184e209a43d140918312203202ac3fd00a9015e0768be080ab)) (q (ReplayFast.packedGroup 6 0x33c7eb83c31c4a038c02980db021a24da009c00b000a14341fc90cb042a3b542988593167e1d841b38e6704820ff481981830026194400f8247054a07bc02281eb0ac639a474a868b0342014c71b8bad17622e5420084b51d36010c07b810f0ed1010e5d88401082e05f40bf80e503aa0ec449e401f8a62010412983c31cd2375c2b186070c060abc22085d2802714c473386650b9e171c04185311cce010412983c314d639a41538dd71985002e1fc800500aa002c1fa8019003e047c009804309d6015c04d805b03f20e441a6834b0949016e11b81b71f36398418c842f23ca3f7486e4057800a047c275818300ae197c031805b0ba610fc250405b846e0a4c320833306a2129202bc005023e13ac02b81fd046e115c1fa8183055e160c3208637022a174a02bc005003200ec23a80ac8087001402a801f023e004c05984e90016010c02b82ab0122202c049805b2282111420f80608127001402a801f023e004c0598d288123015c15182ab0026002c01d80050032477202bc043000a015400f811f002602cc274800b046e115c1fa81830ada161402b81f923a202442c186410c6e039c2e94091807600640c380a7015e017c1db82791012202c40387cd038a151c2ec874480af001402a801f023e004c05984e90016006411b8457007611d40db8f9b055e0ff402e80a30b060cb406e813c8087001402a8237003e047c08b4013800a002c02a8237003e115c08f83f50306004c21781170126015c0488df5055e04ac021809501b1024632f813100c6174c21f84a880c718dc17091e48027004c002800b003e015411b836d023e184400284571bea0fd42178da309c6018640581e90ef5004e0028055003e047c271801280af0a4c32085fa8027001402a800b003e015c009811f1b460182009c23701fa004c0ce815905be049406f401381fa006411b81bd0662004c16f80dd02424742030c06100ae0014005801900760fd4031819d002a33941df805b23b5018e0028055003e047c11b800b00c60274030805700323ec422b83f505de10bc050805b0121028601d817d00be39c441883b71c4a166a048c0ed1215018e03087e70d02202a030c00500ae015400f811f1069015e002800b003200ec02a8237003e115c02b836d0905015e002801f00aa08dc7cd84750016115c02b80fd0149015e002800b07ea007c02a842f023e368c2718237036e394c1498f9b1f620274886818300ae018431b832d0ba6399c0a08425076e0d5c836821704d6033406a4061800a007c02a82370b05015e005800500aa08dc00f803b000a006422b8482803f001428a800b00aa15f402b8091003e1e3c2758655092a018430780a10d7a0df42ac806302323f9c738406180ae002c048800500aa15f400c801f09d614541bc80e90141007e28a803b003208dc0c180610d7a007c0b5805f00ba04646f591d10cb62bb2030c03b003201840d58deb06660cec0b7816500be04640cb8ce11c81018601d801900c201740cb81691bea046424c81ea812707f41488377017e0b62048c00b00ae15f4002851500aa0244054860f01261af40608eb70721030602a800b00ae001404880a903f2030208ac44301cf02545294093800a15f41fe851507ea08dc0c180c10356024a060c03b003202b602e80c5088642d2054c00500aa002c02b8091003200ec2be83fd0a2a0fd411b818303fa0a44785809386760ccc217829d021212948638e4081230a6c04e83610152389c32d90e7087e07ac2518df5029604ac8e882af06ee0b6202bc05500ae024424784e48123001428a80910016183c02b86bd003215f41fa8093015a0e4434a811d0ca20302056c00500aa002c048805706fa368c01480930a2a183c00c83fd07ea10bc056886b1006031400980a7028e037423c862e815b001408a800a8127001428a809100aa002c30780570afa0fd404e837f1b46024a00fc0bd003e43ac6fa409386fe024c21780ad062216f4066c5c117b5024602b83f500aa0dd4168837906ee368c274857d07fa0244049842f015a16f418840ad924a249a02bc005001600642be851507ea015c30780ad09c61a5c08e86510cae030621780130302439c7ea82ae815b001402a800b007615f41fe8237015a03040d58deb06660cec06b81088183001428a80570c1e15f434e8da305fa024c0028055046e0a22056c0050a2a015c005860f0afa1a746d182fd013a024e5d380c117c1015e005803b000a015c90384e480af0014005857d0032145402b80e90d39015e002800b00ae015411b857d05220ccc15183fd1c9e079c7d8829d1da1024627c89f91785015e02a891d0009002e05680050306015411b80930122015c00580cd01b3160c32087be819b08dc21f81eb0422039a056c093000a015411b829120720fd402b81830b06190431b80ac8127001428b800b00ae15f406686bd026a0364049413580aa002c1bb837909d50336002857d0a2e002c02b80cd01b2024c0ca865f095103660028517093210fc09d859721ce0d3c8f240cd8afa024402b800500aa08dc151829101b2195406691811da2079a066c00500aa08dc148857d019a0cec1fe810881b30334275800a819b01542be8005046e0a4419d83330a2a145c005805703060a6c07e816f02ca389c1ef82d9085e033425483bf1c82003c21240cd8932) (ReplayFast.packedGroup 6 0x1c7c8429097048214646d140cf882600145f280670b62033c5b9822d17c6045c5e640cf804a386437d85b51bee42141208ee317d102ee5c4804b0176463c55e40bb969a012a02bd0df1881001e0258057000e104c0028ada800f015c08984130176012c02b8005149e001c08c804b22c2033a003c413000a04640338a4b0a6245844ed87f1098e10ac05c83e121a21c942b98439000e421a05dc04b0176293c06890428177293c02b804b0826001405d8119a2c227aa05dc4bf085645847a3811f1181015e08c804b023a2e248c78057017504760258a4f231e282208cc04b02322f9c8b08abc8233012c08c85a501fd0466025918f149d04560618772822743e4066404b9706012c65140f99e6a1592005d115001502de05c8b508097012c5bf406d89ae4442025c96b170601b4025407d808240b4768824902661492036c5a108c5016e757806d0e11002e0978089001e3ffc78a8c470ec2173c005404b9706012c02d80b700fa02ee5b190230d661c7485c905a816f012c87c8b83016e0fdc06640b79706012c02d8b4f19b6094481180f50d6a1adc74886cb0172285c851815c80b7016c5c8407d87ee282202bc0571da6432403e86b30e3a452c68d407da07e303202dc05b00fa16c402d8f911056048c088900f21f20fdc53f8a1b022a2a5203ec82b0246044480790f9082600141fb8a81143a045454b405b9f223a1401e900f206e43e402d807d016e044c69240b78b62019c2da8d9c80fb019c209800518da01cc359871d0b6238f46cb405b80ce20ac091900f21f2104c0028d99184618c481f404b97060fdc555805b141201f42d8804a80fb0fd45fa404b804a101425f91511d36429c38d871f016e02ec6fb8e910ed601f402583431e5e076488e405b88260014092805b0232047407c8121004a454438f8e911c2e2de2090c413000a347208ec0670239046602d81250826001403385b1023204766368560823303e4080cd5d16ed03e6080812080b7049408e81190826001402d8413000a009420291510e3a1c6c38f86b31bee3a44038876b009603e412081d7029e2ed202dc025080a11b420984bf22a2429c38e871b016a1acc6fb903f00e201f407280f902222ed41bd8179168e016c27141198b622e3408c80c0824b0fdc4fa4101878a0ef42988443087e164c733865b1bba14142b2405b824e445408080970a1208ac02d879f222904861e288ef125d047e31086230b19047655590df169d04661e285310a2607ec2b2411783f614c463d8ed51e5217d4371411588d212bc845409580ce29ea031c3fb13e900d60318095006903f60338cf681e322d47ce88351c4e426a074c06716dd0346202840113cd02ce20289e280c7018c5d18b870b6a00d2031cb870b8200d2029c067156500d65c380350166018c1fa800507f22e9c7d980530b5a2cd2029cba70b5a014a031c0b307ea03c45c380b3000a00d47d980e901a20fe403184030b4a34c48218d4280c7018c69a40e980ce2be4695840507f203a2078c0b307ea00d40598b8701e2034400280fc81a3137406840fd81fa3ecc08b85ad0229045e1fc85ad0b7e45846df41158b7e2cc2078cb8700ce02cc00280351f662acc20285ad00ce35bc82183f91b2502ce0598b7e819f16c44f440b3970e02cc06785bf17de40cc8ea40d1879a087c06890f081db098437d40d1888610fc29785351d822a7465540618b4e230a01ad22107fa00d41fa922080af019c5ea4035806a27dc910803500ae00142d68a0880af27fc01ad221000a2e1c0308057006a1bcc0688b9707f22e7c01a8b99174a161c5ce839500d2119c36140e980ce47ea068cb8700c2015c01a806719ce2e1c910806100ae0fe401a800501a2019c00280350de603c425a90411b2900d601a83cd2419034603386f32086363202bd22107f201845c39221000a015c5d285a51741015e00280fd01a204541f08403235e1c3c824805681a310040339237208608645e680d116e5018691083f9170e4884002806101d23534697918f1a8101865c39221000a03b46768061080604568218d0c81db03b45c140fd8b5a16fc6be40ed970e100491080fd246e410c10e821917d22ebc0768b7281fb2e1c91080f1000a0a52078c401096a48dc8218417042a1c7437e83a109f2160c31e818a81db18f459f406380c62c0a053cf6900760f1c00d9033014e0efa074cb9723222e72073c42f185a1fba070c42b1ef639e206fc0671775036621180e081a3063c76840cf80ce2f4a066c0671495029e2ad80a68183019c5c240bf9fde1122059c5b9170d016e09282df00b502b623384ad0c5211ea054c01b00760f1c7bf8f68814f38cc87140a5a1a215c42bb40a3879a13da050c06719f1027687a88c480af015c504409b800a282204acb870b520242049c737092d02460028b90810700145d24063a2c2351a030cdb922c22cb202dc0fd01bd015e5f380ef169101560338cdc80a7371c8b08d84808b0b2c470404387a622fa00fc3ff0a59004e00c80d0801704bc909400583822e14002800b002614c42c986191cce14340c1801f0bea19540df85631f3a179c7eb88a50ba5007e2988e670b26143476a81831db609943428689243a03c40ff81bf0882162a009c00b000a14341fc85310b262cfc3b083671cce0ff400985f50caa06fc2b18f9d1d2a)))) (q (q (ReplayFast.packedGroup 6 0x104c0098005197a45a48e980fe8103104c00980050036012c678404f80260ff404d804b8b5a012c031840523fa16b4053804b8b4a01e4050841300c6001c00983fd0b52169403f814d080a01e4025804f072a025405284e50102251c2cc83a9040e0f348d088a909f206444a98569223e23a2040c06300fe28f40408a3e814b001c03c807f029a004c1fe8063009e025401d85a90b4a166410383cd043e0f04221843f0a5e0ea429a8371014a0a8c32c828d0aae180c4a980f9052e18cc30f82e5141a042c8b082c314cd024604880128167004c209800516f502762098005013902b60c28014812b037c04a404f80260ff402740a5800e081c1e6803b0026087c1e08443087e14bc1b882af0c0e15a4281828c80ff2d3c02a80790826001c01a807f0a86028607f80a880ff101403180a1014a01fc2098007006a101403c8013000a03fc7bb85bb09fa1c1437f8fbf0d721c7c0728073082e0854255833d22c2371a03fc0a100f2169403f40a58826004c0028b770b4a410c65e40a18036104c009800519e2006c55a407f8826001c03bc0ff0069018e1fc801280ab137c009c013171d007e6468d90802716e400980a9000e104c3d7805500c6007c0518067004e2be2031c013000e104c3d78055003616c43da401f802602a402a80270d46007a02ac5b92436004c56d8055000e018c819801b186d018e00d85b119dd01560098055000e104c01a80671896101404380670d3d01560098adb00fd004e009921a803f001c20987af15a5005e64e8c948027056c0528013000e005c38b80ce802702940ad8013022601541fd801f01f50156052800700263db4116815b002e04140748f6b02da43a200fc3fb00a9004e00380a502b6005c38b80130052007c08980a100c62d3c03b8067000e005c38b8b6e80c701ac00380170e2e0fec0828067015a018c00380170e2e33da056cca9015a2daa050c007002e1c5c05040a582b6168406680072066295203bc4ff2341018e23380a480bb38641ce842b1479004e90d8063016602a405e80071712004c02e8055800e028c66d801b082610bc03b8055131a13ac8e64077800e2d3c7b680e5005218a408b8aaa80272e2400980071eda039401480fd098e046408e807701a62ae455280cb08fa1cbc56b411d800e00a45d98aaf12c62b5a08cc4c7000e00a43148117157213ec24040fd8b622d7a07dc007014603f202ec22d1eda07e400b810501f60174074c1f900221cf40da8511038502f600380b3002e046438b80a900c602f45a7811d19b603a43008e190dfe1c7c7f687011c36001c0148f03023e01dc557411f800e081c014826311ea08c42da84f31591047600380170e2e00a408f8e190dfe1c7c08e411f80ce32a205ec0070166005c08c87170152098c0a68105023e02f45839042817b2d9c31482250179047e00380b3002e046438b806301f9046605480630232047c00d83931c8a10bc21587fe823f2dcc70c86ff0e3e2d6c0038029023b45a455b411980360e4c0548e45000e02cc00b8063020a01b421784bf0856248c26e81ca817b435c1f183e507ce0292036c06317110176216805d017a05bc0b6816104fe12942518ce5148d004e003822d1eda07e400b801b0826041400983d700763af4216816f02da05840368f5720b209fa089c007002e1c5c03f410188561182059c04f00ce001c0318c8701663a044fe40b3800e019c014801b0aba10bc4f987ef0dfe0f3438f80b320b629ea06fc0b3208503062ae805681670ffc05940a980362e0a053c01b1999027600d8cf080ff006c06f406d830244cc7a790ea80a70aac892404f93f6006e06080070826006c01a80a8808700d45a7401b88260274002804f0086006c3a48124808702740218413000a01fa027c0431a0a001a021c0430b62001c014809d009e40cc577404f800e00a40298043800e010c02780c0808716c4003809d008640cc5c64043814e010c5a7812508260274002806718da01b2021c125013a029c2d8800700860402053c5b1000e027405380c08037001c04e80c1078e224c01d83bf1d9214dc00d8b4e819f00a402940a787e640cc5f1401b80760f1c00d8dfd1ed2061400a81a9118902761f980c1013a001c1e3803b0036104c01a91571e7e3cf41548ec91c52378c3b190e2813b033c053800700760f1c00d8ec9013a0efa053c0a7000d012e25f804a819f001c1e3803b077e110c00d8eb2809713345154007819e001c2dc804a819f2e3c1fa8b83000f001c90c8112800f001c4b5409b8826026a003c3f9000d02462098090803b09a413886bb0ed5001e00380cf08260072067c413000a033a003c5ad000d029625f842b072a13fc0524117880a10ac3504113800e25aa056c467095e18a41ca842b015a0fa42b7872c81a3030c1ef8774800f001c5bf40bb849a40d2003c00707f6001c025896713e900760028d12800f0074025841300ce02ec003800521f2364406891911b310346415806721f2104c002900f02722d3c7fd8c22800f001c02580bb1a02463c61c40bb803a02ec87c80c08177012c05d80cfa31e2e4205dc5a11a25015e2178902803b2aac02591610176001c0258ab700ae104c00280cf17ca16c40688b73045a007409683a117c613e463d85db1cbe15d411440d1804a104c27f8e19112a1bec37f81d71bee) (q (ReplayFast.packedGroup 6 0x12547b383cb0b2602bc44e402587d62f1200ecb7f15b6029200dcb91000f001c04f801c800f006c1218007073611b4012401d803a2e3a012c0350b0a01e42158066803b168c00d400797060fdc1f58006803700d45bf400787ea00d400d8037006a001c00d8063048601e400e858507a62d4c01240378b0a0182012c25b04360e92003c053000e00d401283d900fe010a00dc0350085001e00e800700360fac5aa401b800e00d403c84110b0a02e475283eb0bd5001e00e801b006a104403c80b9000d00d601a8053017200ec01b801d00d60334036854307da0342036c07901fe032a035c053007628dc5c440658172130c16d405f80de03d41a04037808e00d6043805f01d225ac01d8053003a01e42c2803701ea130c1f5806b040e0f5403280b520461adc365815f06b600d201bc03b003a01e408985851a1e081c79e803680d700ec03c80bc80bf034c02f803b15b616745e2405f87d602ca029c01d169d013e6168776807721540434035850e091402980c4803b034c05380a500be00d400e803b101e268a01dc05f00d6336200ec05f014a01b401d801d00be00d44d1403b95b62e8a01ac05f00f2013c0528087006a1614035809b007602040708bd28103352c0408d9880770064051803a813701ac043805f00f2013c01a8585013a2e8c04d80df0e96028c2d58da081bf006401d8cfc813b021c01a83ed1b6d01ae02f80a515b6281a02fc05f014a15ac1ca806b005a01b404e85dd22c50276052802d006a280a02fc5a316fd00ee1e5803b0e7243cc4ca809d00bd00d604383f1006a27d408e896b003b090c208801d041d033e1f68be4814b03345c1403580f205340538034801742ec005409195ba25ea041c01901e101de203900680af0a94287404b880e288a01cc56b14a900d6066803904c6090c01a812504c600d4121804b00ae11b4215842f00ed02060768f4680ef04a43e5405784c601dc02b803480ef048401a405780ae168c1f78bd280af0fb47098be28097098c0678034807327d406680570b0a00e4025846d010210ac03b84db014a1d2c07c8ba6810311b42c2808309b602943a58ba709820202025c585009601dc052807f87da2e7203bc54300ed012e2c28083014a0fb4696403980ae27d4066804b1706037c215846d0b0a00d40fc842f007200ec75e80b501fe2b6c1cf822f20261c043898c3500fd00e601a81f9003202441eb91a515b6229c01c822f202614fc07889050a9a241a025c9f5019a2e0c02580df96fe0fbc56d404b806a2b6c1fc804a814320646904057969e013e04380e9021603340278057023a0284067842b0486161403340cf8b460fbc5e240a18142236408c85a30e960fbc2d58dc48143168c1f78cba80af015c06f805713ea033c05082190b4e465c5e14067885e019a050c0cf16da10ac05083cb1ac5033e0678b7304323ebc4cc8d8f079612342d58dc0819f169c6bb4057819e2e5c66983ef16d210ac1c980fb116e0f2c02b404f819a042c04380e9009e047409389f501fa04ac4078913130d04ae64488d902330fbc08c40fd848610445b68219041e0fbc07e4127848604961ea81290f9103e62609112809f0334085808701d2013c07c80df93ea037c09288d91f5e2682092c219048610442d3820f137503e64fa858501f208640928faf232e0fbc49541258b4e33ba07cc42f16ee384c5b980f908561fbc1e58b6e81f30fbc07c411f87961fba027c0cd0216021c074804f019f2da45cb896d21aa2e82027c04f07de2da408f80cf02430f2c57340cf8822033c69c8d311a9e0e5c7a388b70ad6089c238411f9a5a350c27e8f770df61c1c87d8d3707960c4421783ef0726240a027ca61146a296423286fb0e0e43ec52d83cb009d04760858b7e81bf037c4c340a181422dda08cc9ab0b462742085c08713ea0334085411789c23d32089c0ff177d042e1f78adb1705041634d836b0d3903f64d385a3137903ee0678d491a9e34c44718d38819f1674067409181fe024207ccc930b46329a074c3ed010d037e0f18840800f001c75240d387de021a067cd330a5234ea066c3eb010d032e1f68082817b03fc5e140b38b3a0252054c3ef0009029e1f880868143384c5b74025804a0282052c1fb003245bc70383d5056e459420d803909b23c5c2f7860522b102866408f54813b09dc6f14037879e081c8ab8065007200dc4a8409b8e161d72003c007111d02560038bdc8123001c6b94087800e2e1a041c00719d101fe0038d0a80cf096c3e54063800e25d202ac3cb22de013e1f7873a8097001c5ec4043800e2e6a00dc00716b1004e4ff8007812216b40318007002600a400d84cd0152100c025401b8826001c02180138036004c0318095000e019c02780a300aa01bc2018209010d004e00d80550106001c009841300fd025600d8055010712240274081885e0c443fe406780ce004c559407f806a2a9a027c4270121010e01480428097013c74f401b80362ac4009c01300c62d32009c01300960272027c01b0621012e031805517a22d3c202804f2086004c00d8413000e00d4025822f03f2404c2d48bc8809f004c2098007006a012c11781f92026001457480632355012e027807f080a012c26580948097104c00980810096020a04ac04b0165020602780810e9201fa040c063009e0204025807f00f2) (ReplayFast.packedGroup 6 0x1400180a900a201bc024806101562df404383ed021e00fc09c80e306423fcc061803500be018c1ed8fff232a3fac223800900224414006877304520242031c0c312d6207c05b80910b6e2d92030c00700de021c0548003027200145c984a908323c5460b8743007e1ef2028c087000a0fc44f84049800e04e4046403f96c22d145104035864a3e3a001c087000e012401f803d001e04e4002806107e2000c6ee85fc8007001c09c808d04a200fc00780e3007a01041f591c1006a3fd490a8007009200fc01e8041027202341288003088e17441f591c107de172c28d800f16fa038c03082e906360c9491683f10cc618242a288191b822a7c6bf80631ba1000e0038139172612a426c80028093001c78a8c1701ae001c5be81030272038c3b08487094900fe8ca8006807717dc22d844f126500de23380668037106c87c8ed1216200ec24d85cf0061002e23684c3006e084c4164005800e021c7ff84db1da6002c002812f094a128c7a580028017021c26e918b097213740978fff219e462c7628009001e18ec16b800b1d8a0044007800900a23ffc769801b000a3ecc22385d1039a0fbc24683eb07b600342b1401b825e137404383ed1d8a00fc7ff918b001e0024760817b1d9a3d745238049086e0fc4237801b021901268c5812f007e001412c400b89ba369a002c0cd00e63b1401e80410046003c7d9812f01523bb400284db15ce462c81b84a31d9a196c2c883f100160bb403b86d300f202d403f855d073e1c143578049128101fe38890ad1c7638dc15c810d07b6004c16782c901ca0ccc105856280f305dc0be8377021901de77680a9201e33cc2ff8b9680e7403c1fc83ed244100168078005244101b65b280f3141501ae05c8b6480cf12b482740639e8e009c38288b1174d018609f91b480bf04e4765400180023d1a001c663027e000a019d12d05da0d4404740318a0219a4001c3570119000621d8407085612b423386fb0e021c1c37687131c3631541d680770922117c080847b0002000c0188033068a184c2eb82c1227a0e6437584ef0b8901761288e85011a235c01e81371179001e0038aaa80ab015440084550eed0156227844d0ef9007e81186b70d96007a01dc3eb008233ec7688057079242c4057844523060dc46ee85cb0b9e181c14486970a4608ac324403589b2106a017c4c3204602e4647401f89863bea00dd18b1d8a0934007800a80330c8478a8108802f01bc1a0805f0e99001e00d80a9014e001a009c5cb0af5001e0668b83171e021c00389f50026005c1108d871cf63a84358844f0e0e42645c24017971e227c1108d871f5a1ad427c8e9120e2075c4b78b8c802727d456d8b7e801b172c7af4007801a25ac043801300aa001c00b83ed005e10cc00c801f17a5006600984330c4a0062017c3ed15b600bc5bc8faf17dd007e00f821904be0384660402f8026006426d80610069005e003808707da0f2c0734007810e004c02a803b005e10cc1f683d500ba001c11086a3232e22146544007802600b400387f509fe326400b80e1192d01760438055007600bc009843300cd00be1f68e45002600b41d086fb0e021c143838e1b0d72361c02e84db00c22e9c031840b005e0ebc21c905300d6350c1b28c1280d70e8438286b91b0e004c01685af174d018e72283a10e0a1ae46c38013005a16bc69c405d802639141d087050d72361c031802d199d00ee02a808707da40cc1e583931c8a10bc01d890280ab004c043805d00d62a0402a83ed08662a440708a9680ab0174009808700d62a04521805514c62a6c1f68a9101c22a5c03085bd15410156009808707da189454d8f770df61c1c02a8a8120ba149c03c405d8026021c035807300da136c030843307da290402e86fb0e0e0e4c1318a4b0baa08e4527840b005e0ebc46e842b08a2236c89f88de80db01cc043806d07aa098c2ea922280db021c03583ed00d901e6094859480e7004c04380730866004c043807300c201ac1f68a4100ba1bec38381290b2a149c82e8a7f0b5e2a0a039c087002601ac1f680730c4a01b2039ca3514b6238c52f406d9482017437d8a510e0e39e4525406b87da40cc1e5873a801b25ac00689f4806b004c69d8d45174e102c017842b1e8e130437d87c50e0e121460a401f80e61ac43839197003d006669d8d4501c2352a006cb8f0032004c04380350e960f54819820108663b9400685ef0ad2019e27c83a10df61c1438386b900cd00d604383ed002600b4217803b073e1bec38087050e0e1c4c70d86b9023e361c03384db006a020c5d38b99081600bc1d7843920a6141c5ce8365186a304a033cd87002600b45cc8e79173d00ee009802d00760c42031c013005a1bec38287070d7239e46c38cd480c31d2c01a405386ca2cda027d23d16a9010e5148adb18b1007656d8a2a80272d3c00d80a90036021c1f58b83014e0e6c00e80e9085e004c061804300a6024402740539b0e1ad47488fc300a625da021c93f07b22802009c013008640cc0308be51f6a2f4a030c221232e2e22021c04304421ca45f180538f8615cc8bc4043a28e2f9201dc221228a2fe2009c39b085e004c503855d1402130c01d8a030b6628141ea890109b216dc505403b8026103c4fe83cb20663fe450286fb15ad00de05c893e803b029c00e89f4806b195426c84a50836))) (q (q (ReplayFast.packedGroup 6 0x376c29d85c90c1e0fac8168757118e1064418402b84a2165a00dc0a71496029c5108007005225ac015846b014e00044f7400d814e0034043401987d629c2008c2a71fb1003e05882fc80030004043400b801629e2004c897004e0022005ca8315be2a8a004c59d14a9000e270806080030fac003800f07de00f40018001001200441e4804700ae0dc400584191065002e003800f00823b4481683ef007a000c000800900220f2400c83c32192044402b8371008e0abc1b486f90b9a0fb446382890832001c10a803107da00a44b583f1020a3b8434c82d7123a1884005801b004e00766168e7a8037084c08d8a41105d002e4b5831f001601d435b86cb0036317400f8d748037006c77e8c5a803712b4233847e8033001c01e800100ae0dc41f7800300220f2481683ed008e11142e78031083220cc770869905120cbc19180d88023001c1f680572162331c222801b18e1003e1f8800707da000c014896b001e292c5288a491e5a293a007c00700020024001803d001e00a4008814d01920e0c02382d71f1212ac7568289042a02fc1f683ef12d6007401a8043007605346b3801908ce41943b6844d0edd0076003801107da000c014896b003a3d648698d748023001c004800107da000c01e83ef008e015c008904b024613841c3808d0046018200ec007005225ac015800f001200041f68003007a0fbc0238027003a10ec2038c2d1ef90076003802912d6009c1f680571b6e0dc415790d305ae18d400e4043800e00a44b58f591b3e009c6b7403ba28e009c6c840199eb201a420680671ace15ac23387192045004600c801d0022010a00ec04f18f10046003802912d600ac89a87090dfa00440338a2718b615ac034804a80233d1c00e400f800e000400883ed000600a44b5800f01722d745ab8b5b1e5a2d52011cf07020900460038123022d003e003800300020fb401483ef001e0f6c05f803d008e015c21787791e0e0152007c00707da00a44b5848d07e2003c3ba8007005225ac05c862d0235003e2178add00ce30b44124009800e00041f68003007a0fbc0238057005225ac74290f904a2008c05f808d0222048c1b8805d055e39f4008839300c20f6c0eb905705aa12ac217803f0b2e149c3268df1001e002401d857317a500ee01d8826806b01246cc4009885e002401a86a70e0e01541d94035809a02e45ae4009880e44d421d80930e1900060038003000209440468123006a43e401e83ef008e015c15781571bba01ec1f683f109ce002411e4035800e3a141f684e700c1003e414891908aa2422000c007000600d4023866707de0fac000800f17da00a44b580591e720fb4864805f00a2018c6794059800e000401480c2801f001c001803d00520fb400784e701920b5c16788fa801f001c8258123001e03740638de902de0b5c47d400187da0002027ca2d004e3172024cd69004e29f2000c007009e01241f78003008e199c01a83eb005225ac1f8806b0002016427390b3123602fc033806d18f236dc8a38a9680db193c25b8839017231aa033cc611af63d646b64059800e0fbc1c08059085e191c43484928003001c035800307e2013c02483ef008e199c1f58dcd1b02370c033800121922f52035c00700060fc4027804907de011c33383eb0b3e019c1c08059085e191c2498213005a2f1a033c007005225ac27380190172133c41c86710cea20dc168882280330064518404f800e000c01a8bed07d60fbc014896b07da017c1f8804e80c7001c014896b004e3cb4549404f809e33ca02fc0071b8a37546c184671e8e12b4796840d0df6368437683c9220101466b880271505013e0138a0a8093001c023803d00ae0aba01ec007007a04cc044403587da001c027804900ae3b4429f80470006199c003800301120184273808d001e011c20c80e301ba311c01a81710b8e18242a280a0809f001c024808900c2003c00183ef008e0fb41f584e71806311a024c3ed000e01241f8805f024604cc02380030cce0fbc02b83eb055e2474323810f01ee0144273888b0c22124c43784cf009d0186003841b07d64702024c00700be048c09983ed000e00a4061800309ce0fc420d83eb23820f6c0458049012e39a41e186f90b921824848405f800e048c099800300ae00a471883eb00bd0146003802912d62ee4036806b00a1017e00383ed09ce231c20d853b07b647041e14049800e00a403e8ca4808f001c1268137011900460038251050d0026003805704a23a1401f82870012004420d906f11d900fe20e80068033318c0138c7c801b0014006810908f200641f581da803300fc0378005009200340848019008e25aa00cc00500de003408480490032001c01480f509861e2c1e883d5172e2f0c3c884d90b7a2f22023c0f5000a011c05c8fce80a3001c0148fce809300641f58bbe8033001c0378005073610bc00c896b1fe6390c084804907de1e345f28fc117be0f543c5404988561e3200cc019007f00145a74019800a011c061800d017201bc7218c90801b00340018018801729bc061800b144d00666848006801b001c00180050152021c7f983ed007e00341f583f1003215e4061842f18ae1ddc188855d044230b200cc007010e0fc41f680a900060014024823b0032305a024c007000a3fcc01f800d18ae045201fd0bb000d003604383eb000e) (ReplayFast.packedGroup 5 0xfac7c38001000631ec1f682150ea601d4358800917760f24009878a8013001c3838029226a25aa001c00d0016004401683eb0006002c037800919dd004e00390e5123500461f5800b001a009c1f68ceb187a001c000800b00220fb400b800d005225ac009802f000e00a44b5800b20461adc365805700de000460e84691dfe007c03284c3009204441ad87311ffe022426c862119560182009c007005225ac869800a8023001c005800d00de0004014896b07da004400b80130032005402890d318c9006600380010016005c014896b18b63f846b34015801600548118c3c802b001c014896b0016000435886b50d6e1c1c7488e1b002a48fc5ba84c907c247c460e4015801600040294013800e000400583ed001a004400b8ed1022230f4003800b005225ac03886b70d9602e400f815d099e35e2008c0270015003604a8025012a033c000800b0fba00340008b46801b002c0778005006e2faa005c08707e2002c0698a068017021c1f5800d0016003e05d80068017001c00680571f0e002c04383f1010e0fb400080db021a076a005c007001a0e04153808707e20fb4001800500ae0004014896b123a00840078089003200c40198013002a13d40c285d10b92231c00588c90021002e00383f107da15b427081650832126c10986430015004e003800f010e000402b82a7123a00342b683ed00520fc401080190066000c002803101120e044b58ce50132108400d84e102ca10641098013001742c419a8493008a002a00dc007054e0034043800101321744672800f0116000c20d80110df20f0a00cc5cf0b9a02640564011800e00341c0808707e2000c002802912d600441448c7b05aa3e240154011800e021c1f883ed001e022c5278007010e106c006805707da0e041538003000a00a4217821307b6008c897801111f6124c19786928023021c00680030031003e003800d010e0fb41c082a707e2000c00280010052010401c80110ece0a1c00d808505ae10bc1098a4f006a0ae47c4832f001e006201ac00707e20fb400284e102de127420c88751132035200dc007010e0fc41f68287010a05f420c81068023001c020800d0ada021c1f6891d07e2000c10283930036290400880608057199c47d800b80162a7a008c3f108320302001c0071d0a40dc7c890f9000a015c01f80110a7a173400186648037001c000802912d629dc5368a1314e629bc1cb840900b500660008a1f15062a8c48b8a78802300ac003400d802203a4006401181d20044053808700022a3450c8a2d01d611a480280188023021c1f680070002122c043801b1da200440208145015e42c41e4805721f2)) (q (ReplayFast.packedGroup 1 0x45c4842b07e227d41108e7b13e9000e05389f5171e0884000cb7f010e0fbc04383eb001a002c008802d000a2f04003801100ae003c006800b005a) (ReplayFast.packedGroup 0 0x74808707d62e0c1f783f10002281c001801d0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26056 : (runProg 6 (evenMask 217) (s26056,get4 s26056 0) p26056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [52, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4019 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h10 h21 h36 h38 h44 h56 h72 h74 h85 h102 h103 h108
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have good : Claims4 f s26056 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4873 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1031,(R (R Z6911 u10 10) u74 74),Z1031,Z1031⟩,⟨(R u37 Z1960 37),Z7308,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z3074 u59 59)⟩,⟨⟨(R Z324 u8 8),Z5159,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1249 u120 120),Z7006,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2355 u38 38),(R (R Z7490 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u56 Z3282 56)⟩,⟨⟨Z705,(R Z5754 u36 36),Z705,Z705⟩,⟨Z1509,Z7115,Z1509,Z1509⟩,⟨Z2563,(R (R Z7604 u21 21) u85 85),Z2563,Z2563⟩,Z3637⟩,⟨⟨(R u65 Z859 65),Z6770,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1649,(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),Z1649,Z1649⟩,⟨(R u102 Z2799 102),Z7766,(R u102 Z2799 102),(R u102 Z2799 102)⟩,(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4981 u36 36),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1111,(R (R Z6933 u21 21) u85 85),Z1111,Z1111⟩,⟨(R u121 Z2100 121),Z7358,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3158⟩,⟨⟨(R u91 Z541 91),Z5291,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7035,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2429 u103 103) u109 109),Z7516,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3319⟩,⟨⟨Z751,Z5793,Z751,Z751⟩,⟨Z1534,Z7158,Z1534,Z1534⟩,⟨Z2591,(R (R Z7629 u21 21) u85 85),Z2591,Z2591⟩,Z3696⟩,⟨⟨Z914,(R (R Z6814 u21 21) u85 85),Z914,Z914⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R Z7234 u10 10) u74 74),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R u56 Z2862 56),Z7795,(R u56 Z2862 56),(R u56 Z2862 56)⟩,(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5078 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z6955,Z1148,Z1148⟩,⟨Z2211,(R (R Z7417 u21 21) u85 85),Z2211,Z2211⟩,Z3202⟩,⟨⟨(R Z612 u74 74),Z5409,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1404 27),Z7054,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2447 44),Z7558,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3390⟩,⟨⟨Z771,(R (R Z6718 u21 21) u85 85),Z771,Z771⟩,⟨(R u27 Z1565 27),(R (R Z7179 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2646 u123 123),Z7673,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3780⟩,⟨⟨(R u27 Z941 27),Z6847,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7252 u10 10) u74 74),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u56 Z2879 56),Z7839,(R u56 Z2879 56),(R u56 Z2879 56)⟩,(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5120,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1200 u85 85),Z6978,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7450,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R Z3258 u123 123)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5587,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1477,(R (R Z7095 u21 21) u85 85),Z1477,Z1477⟩,⟨Z2481,(R (R Z7584 u21 21) u85 85),Z2481,Z2481⟩,Z3570⟩,⟨⟨Z804,Z6743,Z804,Z804⟩,⟨Z1622,(R (R Z7199 u10 10) u74 74),Z1622,Z1622⟩,⟨Z2693,Z7721,Z2693,Z2693⟩,Z3874⟩,⟨⟨Z1005,Z6891,Z1005,Z1005⟩,⟨(R u37 Z1879 37),(R (R Z7271 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2953 57),(R (R Z4846 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4884 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1035,(R (R Z6915 u10 10) u74 74),Z1035,Z1035⟩,⟨(R u37 Z1970 37),(R (R Z7328 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5176,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1253 u72 72) u120 120),Z7012,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2378 u109 109),(R (R Z7495 u21 21) u85 85),(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3294⟩,⟨⟨(R Z719 u74 74),(R Z5766 u36 36),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1513,Z7122,Z1513,Z1513⟩,⟨Z2577,(R (R Z7610 u21 21) u85 85),Z2577,Z2577⟩,Z3644⟩,⟨⟨Z887,Z6794,Z887,Z887⟩,⟨Z1653,(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),Z1653,Z1653⟩,⟨(R u56 Z2808 56),Z7774,(R u56 Z2808 56),(R u56 Z2808 56)⟩,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5019 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1115,Z6937,Z1115,Z1115⟩,⟨Z2122,Z7388,Z2122,Z2122⟩,Z3178⟩,⟨⟨(R u91 Z550 91),(R Z5375 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),(R (R Z7039 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2434 u103 103) u109 109),Z7533,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3352⟩,⟨⟨Z755,Z5804,Z755,Z755⟩,⟨Z1538,Z7162,Z1538,Z1538⟩,⟨Z2600,Z7640,Z2600,Z2600⟩,Z3729⟩,⟨⟨Z922,Z6820,Z922,Z922⟩,⟨(R Z1762 u97 97),(R (R Z7238 u10 10) u74 74),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u56 Z2867 56),Z7808,(R u56 Z2867 56),(R u56 Z2867 56)⟩,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z5085,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1180,(R (R Z6961 u21 21) u85 85),Z1180,Z1180⟩,⟨(R (R Z2221 u108 108) u123 123),Z7424,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3209⟩,⟨⟨(R Z616 u108 108),Z5443,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1423 91),Z7067,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2451,Z7565,Z2451,Z2451⟩,Z3465⟩,⟨⟨Z775,Z6722,Z775,Z775⟩,⟨(R u91 Z1584 91),(R (R Z7186 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u56 Z2652 56),Z7678,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3813⟩,⟨⟨(R u91 Z971 91),Z6857,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1850,(R (R Z7256 u10 10) u74 74),Z1850,Z1850⟩,⟨(R u121 Z2932 121),Z7843,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5131,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u56 Z1205 56),Z6988,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z2285 37),Z7456,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3263 u123 123)⟩,⟨⟨Z674,(R Z5610 u36 36),Z674,Z674⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7099 u21 21) u85 85),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2485,(R (R Z7589 u21 21) u85 85),Z2485,Z2485⟩,Z3577⟩,⟨⟨Z810,(R (R Z6750 u10 10) u74 74),Z810,Z810⟩,⟨Z1630,(R (R Z7203 u10 10) u74 74),Z1630,Z1630⟩,⟨(R Z2699 u120 120),Z7736,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3879⟩,⟨⟨Z1014,Z6897,Z1014,Z1014⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7282 u10 10) u74 74),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2974 121),(R (R Z4856 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4889 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1040,Z6921,Z1040,Z1040⟩,⟨(R u37 Z1974 37),Z7337,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z5191,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1344,Z7024,Z1344,Z1344⟩,⟨Z2403,(R (R Z7500 u21 21) u85 85),Z2403,Z2403⟩,Z3302⟩,⟨⟨Z724,(R Z5773 u36 36),Z724,Z724⟩,⟨Z1517,Z7132,Z1517,Z1517⟩,⟨Z2582,(R (R Z7620 u21 21) u85 85),Z2582,Z2582⟩,Z3661⟩,⟨⟨Z898,Z6805,Z898,Z898⟩,⟨Z1657,(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),Z1657,Z1657⟩,⟨Z2850,Z7784,Z2850,Z2850⟩,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5026,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1135,Z6944,Z1135,Z1135⟩,⟨(R (R Z2166 u74 74) u108 108),Z7402,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3184⟩,⟨⟨(R u91 Z558 91),Z5382,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1394,(R (R Z7043 u10 10) u74 74),Z1394,Z1394⟩,⟨Z2438,Z7538,Z2438,Z2438⟩,Z3372⟩,⟨⟨Z760,Z5822,Z760,Z760⟩,⟨Z1547,Z7168,Z1547,Z1547⟩,⟨Z2626,Z7648,Z2626,Z2626⟩,Z3749⟩,⟨⟨Z927,Z6826,Z927,Z927⟩,⟨(R Z1788 u36 36),(R (R Z7243 u10 10) u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2871 56),Z7813,(R u56 Z2871 56),(R u56 Z2871 56)⟩,(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R Z5092 u36 36),Z175,Z175⟩,⟨Z1184,(R (R Z6966 u21 21) u85 85),Z1184,Z1184⟩,⟨(R u44 Z2229 44),Z7435,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3239⟩,⟨⟨Z621,Z5463,Z621,Z621⟩,⟨(R u91 Z1427 91),(R (R Z7082 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2455,(R (R Z7570 u21 21) u85 85),Z2455,Z2455⟩,Z3509⟩,⟨⟨Z781,Z6733,Z781,Z781⟩,⟨(R u91 Z1591 91),(R (R Z7190 u10 10) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 Z2660 56),Z7683,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3841⟩,⟨⟨(R u91 Z980 91),Z6871,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1857,(R (R Z7261 u10 10) u74 74),Z1857,Z1857⟩,⟨(R u121 Z2942 121),Z7850,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z5145,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u56 Z1214 56),Z6996,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2339,Z7466,Z2339,Z2339⟩,(R u56 Z3269 56)⟩,⟨⟨Z681,(R Z5716 u36 36),Z681,Z681⟩,⟨Z1501,(R (R Z7104 u21 21) u85 85),Z1501,Z1501⟩,⟨(R u121 Z2516 121),(R (R Z7595 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3596⟩,⟨⟨Z819,(R (R Z6754 u10 10) u74 74),Z819,Z819⟩,⟨Z1641,(R (R Z7207 u10 10) u74 74),Z1641,Z1641⟩,⟨(R u56 Z2755 56),Z7740,(R u56 Z2755 56),(R u56 Z2755 56)⟩,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z1021,(R (R Z6902 u10 10) u74 74),Z1021,Z1021⟩,⟨(R u102 (R u101 Z1935 101) 102),(R (R Z7288 u10 10) u74 74),(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,(R u121 Z2978 121),(R (R (R Z4860 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4903 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,Z6927,Z1107,Z1107⟩,⟨(R u102 Z2048 102),Z7349,(R u102 Z2048 102),(R u102 Z2048 102)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z5212 u36 36),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1356 u74 74) u89 89),Z7030,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2414,Z7507,Z2414,Z2414⟩,(R Z3314 u120 120)⟩,⟨⟨Z739,(R Z5786 u36 36),Z739,Z739⟩,⟨Z1527,Z7136,Z1527,Z1527⟩,⟨Z2587,(R (R Z7624 u21 21) u85 85),Z2587,Z2587⟩,Z3670⟩,⟨⟨(R Z908 u2 2),(R (R Z6809 u21 21) u85 85),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7229 u10 10) u74 74),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7788,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5041,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1144 u85 85),Z6949,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2170,(R (R Z7411 u21 21) u85 85),Z2170,Z2170⟩,Z3195⟩,⟨⟨(R u44 Z583 44),Z5394,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1399 27),(R (R Z7049 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2442 44),Z7552,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3380⟩,⟨⟨Z765,Z5854,Z765,Z765⟩,⟨Z1551,(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),Z1551,Z1551⟩,⟨Z2639,Z7656,Z2639,Z2639⟩,Z3756⟩,⟨⟨Z932,Z6843,Z932,Z932⟩,⟨Z1801,(R (R Z7247 u10 10) u74 74),Z1801,Z1801⟩,⟨(R u56 Z2875 56),Z7835,(R u56 Z2875 56),(R u56 Z2875 56)⟩,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,Z5104,Z183,Z183⟩,⟨(R Z1196 u85 85),Z6972,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2236 44),Z7444,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3247⟩,⟨⟨Z656,(R Z5472 u36 36),Z656,Z656⟩,⟨Z1446,Z7089,Z1446,Z1446⟩,⟨Z2469,(R (R Z7575 u21 21) u85 85),Z2469,Z2469⟩,Z3540⟩,⟨⟨Z790,Z6737,Z790,Z790⟩,⟨(R u91 Z1598 91),(R (R Z7194 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2676,Z7700,Z2676,Z2676⟩,Z3861⟩,⟨⟨Z992,(R (R Z6884 u10 10) u74 74),Z992,Z992⟩,⟨(R Z1866 u108 108),(R (R Z7266 u10 10) u74 74),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z2948 57),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,(R Z5151 u36 36),Z300,Z300⟩,⟨Z1229,Z7000,Z1229,Z1229⟩,⟨Z2348,Z7480,Z2348,Z2348⟩,Z3277⟩,⟨⟨Z691,Z5736,Z691,Z691⟩,⟨Z1505,Z7109,Z1505,Z1505⟩,⟨Z2541,(R (R Z7600 u21 21) u85 85),Z2541,Z2541⟩,Z3620⟩,⟨⟨Z826,(R (R Z6760 u10 10) u74 74),Z826,Z826⟩,⟨Z1645,(R (R Z7212 u10 10) u74 74),Z1645,Z1645⟩,⟨Z2771,Z7758,Z2771,Z2771⟩,(R (R Z4743 u8 8) u72 72)⟩,⟨⟨Z1027,(R (R Z6906 u10 10) u74 74),Z1027,Z1027⟩,⟨(R u102 (R u101 Z1939 101) 102),(R (R Z7294 u21 21) u85 85),(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,(R u121 Z2982 121),(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4874 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1032,(R (R Z6912 u10 10) u74 74),Z1032,Z1032⟩,⟨(R u37 Z1961 37),Z7318,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3089⟩,⟨⟨Z326,Z5162,Z326,Z326⟩,⟨(R (R Z1250 u72 72) u120 120),Z7008,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u102 Z2366 102),(R (R Z7491 u21 21) u85 85),(R u102 Z2366 102),(R u102 Z2366 102)⟩,(R u56 Z3284 56)⟩,⟨⟨Z707,(R Z5755 u36 36),Z707,Z707⟩,⟨Z1510,Z7116,Z1510,Z1510⟩,⟨Z2568,(R (R Z7606 u21 21) u85 85),Z2568,Z2568⟩,Z3639⟩,⟨⟨(R u65 Z866 65),(R (R Z6780 u21 21) u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1650,(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),Z1650,Z1650⟩,⟨(R (R Z2801 u117 117) u120 120),Z7767,(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5005,Z88,Z88⟩,⟨Z1112,Z6934,Z1112,Z1112⟩,⟨(R u121 Z2106 121),Z7367,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3172⟩,⟨⟨(R u91 Z544 91),Z5292,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),Z7036,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2430 u103 103) u109 109),Z7518,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3322⟩,⟨⟨Z752,Z5796,Z752,Z752⟩,⟨Z1535,Z7159,Z1535,Z1535⟩,⟨Z2592,(R (R Z7632 u21 21) u85 85),Z2592,Z2592⟩,Z3697⟩,⟨⟨Z918,(R (R Z6815 u21 21) u85 85),Z918,Z918⟩,⟨(R u102 Z1749 102),(R (R Z7235 u10 10) u74 74),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u56 Z2863 56),Z7803,(R u56 Z2863 56),(R u56 Z2863 56)⟩,(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5079,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1158,Z6956,Z1158,Z1158⟩,⟨Z2214,(R (R Z7419 u21 21) u85 85),Z2214,Z2214⟩,Z3205⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5431,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1420,Z7056,Z1420,Z1420⟩,⟨(R u44 Z2448 44),Z7559,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3403⟩,⟨⟨Z772,Z6719,Z772,Z772⟩,⟨(R u27 Z1570 27),(R (R Z7182 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2647,Z7674,Z2647,Z2647⟩,Z3784⟩,⟨⟨(R u27 Z945 27),Z6850,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7253 u10 10) u74 74),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u57 Z2915 57),Z7840,(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5125,Z191,Z191⟩,⟨Z1201,Z6979,Z1201,Z1201⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7451,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R Z3259 u123 123)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5596,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1483,(R (R Z7096 u21 21) u85 85),Z1483,Z1483⟩,⟨(R Z2482 u108 108),(R (R Z7585 u21 21) u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3572⟩,⟨⟨Z806,Z6746,Z806,Z806⟩,⟨Z1626,(R (R Z7200 u10 10) u74 74),Z1626,Z1626⟩,⟨(R Z2695 u120 120),Z7725,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3875⟩,⟨⟨Z1008,Z6892,Z1008,Z1008⟩,⟨(R u37 Z1880 37),(R (R Z7279 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2954 57),(R (R Z4847 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4886 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,(R (R Z6916 u10 10) u74 74),Z1037,Z1037⟩,⟨(R u37 Z1971 37),(R (R Z7329 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z3100 u123 123)⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5177,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1307,Z7015,Z1307,Z1307⟩,⟨Z2382,(R (R Z7497 u21 21) u85 85),Z2382,Z2382⟩,Z3296⟩,⟨⟨Z721,(R Z5768 u36 36),Z721,Z721⟩,⟨Z1514,Z7124,Z1514,Z1514⟩,⟨Z2578,(R (R Z7611 u21 21) u85 85),Z2578,Z2578⟩,Z3645⟩,⟨⟨Z888,Z6800,Z888,Z888⟩,⟨Z1654,(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),Z1654,Z1654⟩,⟨(R u56 Z2810 56),Z7775,(R u56 Z2810 56),(R u56 Z2810 56)⟩,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5021,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1132,Z6940,Z1132,Z1132⟩,⟨(R u44 Z2128 44),Z7391,(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3180⟩,⟨⟨(R u91 Z554 91),(R Z5376 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,Z7534,Z2435,Z2435⟩,Z3353⟩,⟨⟨Z757,Z5805,Z757,Z757⟩,⟨Z1539,Z7163,Z1539,Z1539⟩,⟨Z2604,Z7643,Z2604,Z2604⟩,Z3743⟩,⟨⟨Z924,Z6823,Z924,Z924⟩,⟨Z1765,(R (R Z7239 u10 10) u74 74),Z1765,Z1765⟩,⟨(R u56 Z2868 56),Z7810,(R u56 Z2868 56),(R u56 Z2868 56)⟩,(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z5089,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1181,(R (R Z6962 u21 21) u85 85),Z1181,Z1181⟩,⟨(R u44 Z2224 44),Z7425,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3210⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5452,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1424 91),(R (R Z7069 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2452 44),(R (R Z7567 u21 21) u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3472⟩,⟨⟨Z776,Z6727,Z776,Z776⟩,⟨(R u91 Z1585 91),(R (R Z7187 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 Z2654 56),Z7679,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3816⟩,⟨⟨(R u91 Z973 91),Z6862,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1851,(R (R Z7257 u10 10) u74 74),Z1851,Z1851⟩,⟨(R u121 Z2933 121),Z7845,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5136,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u56 Z1208 56),Z6989,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z2291 37),Z7458,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3264⟩,⟨⟨Z675,Z5661,Z675,Z675⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7101 u21 21) u85 85),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R Z2487 u108 108),(R (R Z7591 u21 21) u85 85),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3579⟩,⟨⟨Z813,(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),Z813,Z813⟩,⟨Z1632,(R (R Z7204 u10 10) u74 74),Z1632,Z1632⟩,⟨(R u37 Z2703 37),Z7737,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3881⟩,⟨⟨Z1016,Z6898,Z1016,Z1016⟩,⟨(R u102 (R u101 Z1932 101) 102),(R (R Z7284 u10 10) u74 74),(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,(R u121 Z2975 121),(R (R Z4857 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4891 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1041,Z6922,Z1041,Z1041⟩,⟨Z2011,Z7339,Z2011,Z2011⟩,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z443 65),Z5199,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1351,Z7026,Z1351,Z1351⟩,⟨Z2404,Z7502,Z2404,Z2404⟩,Z3303⟩,⟨⟨Z726,(R Z5774 u36 36),Z726,Z726⟩,⟨Z1518,Z7133,Z1518,Z1518⟩,⟨Z2583,(R (R Z7621 u21 21) u85 85),Z2583,Z2583⟩,Z3663⟩,⟨⟨Z901,(R (R Z6806 u21 21) u85 85),Z901,Z901⟩,⟨Z1658,(R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85),Z1658,Z1658⟩,⟨(R (R (R Z2853 u103 103) u117 117) u120 120),Z7785,(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z2853 u103 103) u117 117) u120 120)⟩,(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5029,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1136,(R (R Z6946 u21 21) u85 85),Z1136,Z1136⟩,⟨(R (R Z2167 u74 74) u108 108),Z7405,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,Z3186⟩,⟨⟨Z560,Z5383,Z560,Z560⟩,⟨(R u27 Z1395 27),(R (R Z7044 u10 10) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2439,Z7540,Z2439,Z2439⟩,Z3373⟩,⟨⟨Z761,Z5825,Z761,Z761⟩,⟨Z1548,Z7169,Z1548,Z1548⟩,⟨Z2627,Z7649,Z2627,Z2627⟩,Z3750⟩,⟨⟨Z929,Z6830,Z929,Z929⟩,⟨(R Z1789 u36 36),(R (R Z7244 u10 10) u74 74),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u56 Z2872 56),Z7814,(R u56 Z2872 56),(R u56 Z2872 56)⟩,(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z5095,Z176,Z176⟩,⟨Z1193,(R (R Z6968 u21 21) u85 85),Z1193,Z1193⟩,⟨(R u44 Z2230 44),Z7438,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3240⟩,⟨⟨Z640,(R Z5464 u36 36),Z640,Z640⟩,⟨(R u91 Z1428 91),Z7083,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2463,(R (R Z7572 u21 21) u85 85),Z2463,Z2463⟩,Z3512⟩,⟨⟨Z784,Z6734,Z784,Z784⟩,⟨(R u91 Z1592 91),(R (R Z7191 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2662,Z7688,Z2662,Z2662⟩,Z3854⟩,⟨⟨(R u91 Z982 91),Z6872,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1860,(R (R Z7262 u10 10) u74 74),Z1860,Z1860⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7851,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z5146,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u56 Z1216 56),Z6997,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2341,Z7474,Z2341,Z2341⟩,(R u56 Z3272 56)⟩,⟨⟨Z685,Z5723,Z685,Z685⟩,⟨Z1502,(R (R Z7105 u21 21) u85 85),Z1502,Z1502⟩,⟨(R u121 Z2523 121),(R (R Z7596 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3613⟩,⟨⟨Z822,(R (R Z6755 u10 10) u74 74),Z822,Z822⟩,⟨Z1642,(R (R Z7209 u10 10) u74 74),Z1642,Z1642⟩,⟨(R u56 Z2764 56),Z7744,(R u56 Z2764 56),(R u56 Z2764 56)⟩,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z1022,(R (R Z6903 u10 10) u74 74),Z1022,Z1022⟩,⟨(R u102 (R u101 Z1936 101) 102),(R (R Z7289 u10 10) u74 74),(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,(R u121 Z2979 121),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4914,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z6928,Z1108,Z1108⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z7351,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z518 27),Z5217,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1357 u74 74) u89 89),Z7031,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2415,Z7509,Z2415,Z2415⟩,(R Z3315 u120 120)⟩,⟨⟨Z742,(R Z5787 u36 36),Z742,Z742⟩,⟨Z1529,Z7139,Z1529,Z1529⟩,⟨Z2588,(R (R Z7625 u21 21) u85 85),Z2588,Z2588⟩,Z3689⟩,⟨⟨Z910,(R (R Z6810 u21 21) u85 85),Z910,Z910⟩,⟨Z1712,(R (R Z7230 u10 10) u74 74),Z1712,Z1712⟩,⟨(R (R Z2858 u103 103) u117 117),Z7789,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5073,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1145 u85 85),Z6951,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2175 44),(R (R Z7412 u21 21) u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3198⟩,⟨⟨(R u44 Z585 44),Z5400,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1401 27),(R (R Z7050 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2443,Z7554,Z2443,Z2443⟩,Z3382⟩,⟨⟨Z766,Z5872,Z766,Z766⟩,⟨Z1552,(R (R Z7176 u10 10) u74 74),Z1552,Z1552⟩,⟨(R Z2642 u123 123),Z7657,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3757⟩,⟨⟨Z933,Z6844,Z933,Z933⟩,⟨Z1811,(R (R Z7248 u10 10) u74 74),Z1811,Z1811⟩,⟨(R u56 Z2876 56),Z7836,(R u56 Z2876 56),(R u56 Z2876 56)⟩,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5115,Z187,Z187⟩,⟨(R Z1197 u85 85),Z6973,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2239 44),Z7447,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3251⟩,⟨⟨(R Z665 u69 69),Z5475,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1469 u21 21) u25 25),Z7090,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2470,(R (R Z7578 u21 21) u85 85),Z2470,Z2470⟩,Z3542⟩,⟨⟨(R Z798 u8 8),Z6738,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1606,(R (R Z7196 u10 10) u74 74),Z1606,Z1606⟩,⟨Z2677,Z7701,Z2677,Z2677⟩,Z3866⟩,⟨⟨Z995,Z6886,Z995,Z995⟩,⟨(R Z1868 u108 108),(R (R Z7268 u10 10) u74 74),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u57 Z2949 57),(R (R (R Z4839 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z5154 u36 36),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1232,Z7003,Z1232,Z1232⟩,⟨(R Z2350 u38 38),Z7482,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u56 Z3278 56)⟩,⟨⟨Z699,Z5737,Z699,Z699⟩,⟨Z1506,Z7112,Z1506,Z1506⟩,⟨Z2553,(R (R Z7601 u21 21) u85 85),Z2553,Z2553⟩,Z3632⟩,⟨⟨(R Z827 u72 72),(R (R Z6761 u10 10) u74 74),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1646,(R (R Z7213 u10 10) u74 74),Z1646,Z1646⟩,⟨(R Z2778 u38 38),Z7760,(R Z2778 u38 38),(R Z2778 u38 38)⟩,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z1028,(R (R Z6907 u10 10) u74 74),Z1028,Z1028⟩,⟨(R u102 (R u101 Z1940 101) 102),Z7296,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,Z2998,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4876 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1033,(R (R Z6913 u10 10) u74 74),Z1033,Z1033⟩,⟨(R u37 Z1962 37),(R (R Z7320 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3093⟩,⟨⟨Z343,Z5165,Z343,Z343⟩,⟨(R (R Z1251 u72 72) u120 120),Z7010,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2367,(R (R Z7492 u21 21) u85 85),Z2367,Z2367⟩,Z3291⟩,⟨⟨Z711,(R Z5756 u36 36),Z711,Z711⟩,⟨Z1511,Z7118,Z1511,Z1511⟩,⟨Z2570,(R (R Z7607 u21 21) u85 85),Z2570,Z2570⟩,Z3641⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z6782,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1651,(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),Z1651,Z1651⟩,⟨Z2806,Z7768,Z2806,Z2806⟩,(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5012 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1113,Z6935,Z1113,Z1113⟩,⟨(R (R Z2112 u97 97) u109 109),Z7384,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3173⟩,⟨⟨(R u91 Z546 91),Z5354,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1380 91),(R (R Z7037 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2432 u103 103) u109 109),Z7519,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3339⟩,⟨⟨Z753,Z5799,Z753,Z753⟩,⟨Z1536,Z7160,Z1536,Z1536⟩,⟨Z2593,Z7633,Z2593,Z2593⟩,Z3726⟩,⟨⟨Z920,(R (R Z6817 u21 21) u85 85),Z920,Z920⟩,⟨Z1752,(R (R Z7236 u10 10) u74 74),Z1752,Z1752⟩,⟨(R u56 Z2865 56),Z7804,(R u56 Z2865 56),(R u56 Z2865 56)⟩,(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5081,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R (R Z6959 u21 21) u85 85),Z1167,Z1167⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7421 u21 21) u85 85),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3207⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5432,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1421 91),Z7057,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2449,Z7562,Z2449,Z2449⟩,Z3441⟩,⟨⟨Z773,Z6720,Z773,Z773⟩,⟨(R u27 Z1572 27),(R (R Z7183 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u56 Z2648 56),Z7675,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3786⟩,⟨⟨(R u27 Z954 27),Z6851,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1847,(R (R Z7254 u10 10) u74 74),Z1847,Z1847⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7841,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5127,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1202,Z6982,Z1202,Z1202⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7452,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R Z3260 u123 123)⟩,⟨⟨Z671,Z5606,Z671,Z671⟩,⟨Z1489,(R (R Z7097 u21 21) u85 85),Z1489,Z1489⟩,⟨(R Z2483 u108 108),(R (R Z7586 u21 21) u85 85),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3574⟩,⟨⟨Z807,(R (R Z6748 u10 10) u74 74),Z807,Z807⟩,⟨Z1628,(R (R Z7201 u10 10) u74 74),Z1628,Z1628⟩,⟨(R Z2696 u120 120),Z7728,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3876⟩,⟨⟨Z1011,Z6895,Z1011,Z1011⟩,⟨(R u37 Z1885 37),(R (R Z7280 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2955 57),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4887 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,Z6917,Z1038,Z1038⟩,⟨(R u37 Z1972 37),(R (R Z7330 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5180,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z1329 u25 25),Z7022,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2386,(R (R Z7498 u21 21) u85 85),Z2386,Z2386⟩,Z3297⟩,⟨⟨(R Z722 u74 74),(R Z5771 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1515,Z7128,Z1515,Z1515⟩,⟨Z2580,(R (R Z7618 u21 21) u85 85),Z2580,Z2580⟩,Z3647⟩,⟨⟨Z894,Z6802,Z894,Z894⟩,⟨Z1655,(R (R (R (R Z7223 u10 10) u21 21) u74 74) u85 85),Z1655,Z1655⟩,⟨(R u56 Z2813 56),Z7782,(R u56 Z2813 56),(R u56 Z2813 56)⟩,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5022,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,Z6941,Z1133,Z1133⟩,⟨(R Z2164 u108 108),(R (R Z7398 u21 21) u85 85),(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3181⟩,⟨⟨(R u91 Z555 91),(R Z5377 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),(R (R Z7041 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2436 44),Z7535,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3357⟩,⟨⟨Z758,Z5816,Z758,Z758⟩,⟨Z1545,Z7165,Z1545,Z1545⟩,⟨(R Z2616 u59 59),Z7646,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3745⟩,⟨⟨Z925,Z6824,Z925,Z925⟩,⟨(R Z1786 u36 36),(R (R Z7240 u10 10) u74 74),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u56 Z2869 56),Z7811,(R u56 Z2869 56),(R u56 Z2869 56)⟩,(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z5090,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨Z1182,(R (R Z6963 u21 21) u85 85),Z1182,Z1182⟩,⟨(R u44 Z2226 44),Z7428,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3211⟩,⟨⟨Z618,Z5461,Z618,Z618⟩,⟨(R u91 Z1425 91),Z7071,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2453 44),(R (R Z7568 u21 21) u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3495⟩,⟨⟨Z777,Z6728,Z777,Z777⟩,⟨(R u91 Z1586 91),(R (R Z7188 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2656,Z7680,Z2656,Z2656⟩,Z3823⟩,⟨⟨(R u91 Z977 91),Z6869,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1854,(R (R Z7259 u10 10) u74 74),Z1854,Z1854⟩,⟨(R u121 Z2939 121),Z7846,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5138 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u56 Z1210 56),Z6992,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2329,Z7459,Z2329,Z2329⟩,(R u56 Z3266 56)⟩,⟨⟨Z679,Z5677,Z679,Z679⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7102 u21 21) u85 85),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u57 Z2490 57),(R (R Z7592 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3586⟩,⟨⟨Z815,(R (R Z6752 u10 10) u74 74),Z815,Z815⟩,⟨Z1635,(R (R Z7205 u10 10) u74 74),Z1635,Z1635⟩,⟨Z2753,Z7738,Z2753,Z2753⟩,(R (R Z4019 u8 8) u72 72)⟩,⟨⟨Z1018,Z6900,Z1018,Z1018⟩,⟨(R u102 (R u101 Z1933 101) 102),(R (R Z7286 u10 10) u74 74),(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,(R u121 Z2976 121),(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4901 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1095,Z6923,Z1095,Z1095⟩,⟨(R u56 Z2019 56),Z7340,(R u56 Z2019 56),(R u56 Z2019 56)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z447 65),Z5201,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1354 u74 74) u89 89),Z7027,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2406,Z7503,Z2406,Z2406⟩,(R Z3311 u120 120)⟩,⟨⟨Z728,(R Z5776 u36 36),Z728,Z728⟩,⟨Z1519,Z7134,Z1519,Z1519⟩,⟨Z2585,(R (R Z7622 u21 21) u85 85),Z2585,Z2585⟩,Z3665⟩,⟨⟨(R Z906 u2 2),(R (R Z6807 u21 21) u85 85),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7227 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R (R Z2855 u103 103) u117 117) u120 120),Z7786,(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,(R (R Z4763 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5033,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1138,Z6947,Z1138,Z1138⟩,⟨(R Z2168 u74 74),Z7406,(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z3188⟩,⟨⟨Z565,Z5387,Z565,Z565⟩,⟨(R u27 Z1396 27),(R (R Z7045 u10 10) u74 74),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2440 44),Z7542,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3375⟩,⟨⟨Z763,Z5850,Z763,Z763⟩,⟨Z1549,Z7172,Z1549,Z1549⟩,⟨Z2630,Z7650,Z2630,Z2630⟩,Z3752⟩,⟨⟨Z930,Z6833,Z930,Z930⟩,⟨Z1791,(R (R Z7245 u10 10) u74 74),Z1791,Z1791⟩,⟨(R u56 Z2873 56),Z7833,(R u56 Z2873 56),(R u56 Z2873 56)⟩,(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,Z5099,Z181,Z181⟩,⟨Z1194,(R (R Z6969 u21 21) u85 85),Z1194,Z1194⟩,⟨(R u44 Z2233 44),Z7439,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3245⟩,⟨⟨Z647,(R Z5466 u36 36),Z647,Z647⟩,⟨(R u91 Z1429 91),Z7085,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2464,(R (R Z7573 u21 21) u85 85),Z2464,Z2464⟩,Z3536⟩,⟨⟨Z787,(R (R Z6735 u21 21) u85 85),Z787,Z787⟩,⟨(R u91 Z1596 91),(R (R Z7192 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2665 56),Z7693,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3859⟩,⟨⟨Z985,Z6873,Z985,Z985⟩,⟨Z1863,(R (R Z7263 u10 10) u74 74),Z1863,Z1863⟩,⟨Z2946,Z7852,Z2946,Z2946⟩,(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R Z5148 u36 36),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u56 Z1219 56),Z6998,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2342,Z7475,Z2342,Z2342⟩,(R u56 Z3273 56)⟩,⟨⟨Z686,Z5724,Z686,Z686⟩,⟨Z1503,(R (R Z7106 u21 21) u85 85),Z1503,Z1503⟩,⟨(R u121 Z2529 121),(R (R Z7597 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3614⟩,⟨⟨(R Z824 u72 72),(R (R Z6756 u10 10) u74 74),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1643,(R (R Z7210 u10 10) u74 74),Z1643,Z1643⟩,⟨(R u56 Z2766 56),Z7754,(R u56 Z2766 56),(R u56 Z2766 56)⟩,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z1025,(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),Z1025,Z1025⟩,⟨(R u102 (R u101 Z1937 101) 102),(R (R Z7290 u10 10) u74 74),(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,(R u121 Z2980 121),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z4942 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,Z6929,Z1109,Z1109⟩,⟨Z2086,Z7353,Z2086,Z2086⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z522 27),Z5221,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1358 u74 74) u89 89),Z7032,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2418,Z7510,Z2418,Z2418⟩,(R Z3316 u120 120)⟩,⟨⟨Z744,Z5789,Z744,Z744⟩,⟨Z1530,Z7140,Z1530,Z1530⟩,⟨Z2589,(R (R Z7627 u21 21) u85 85),Z2589,Z2589⟩,Z3690⟩,⟨⟨Z911,(R (R Z6812 u21 21) u85 85),Z911,Z911⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7232 u10 10) u74 74),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2860 56),Z7793,(R u56 Z2860 56),(R u56 Z2860 56)⟩,(R (R (R Z4774 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5074,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1146 u85 85),Z6953,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2179 44),(R (R Z7413 u21 21) u85 85),(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3199⟩,⟨⟨Z596,Z5403,Z596,Z596⟩,⟨(R u27 Z1402 27),(R (R Z7051 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2444,Z7555,Z2444,Z2444⟩,Z3384⟩,⟨⟨Z768,Z6713,Z768,Z768⟩,⟨(R u27 Z1554 27),(R (R Z7177 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2644 u123 123),Z7661,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3763⟩,⟨⟨Z934,Z6845,Z934,Z934⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7249 u10 10) u74 74),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u56 Z2877 56),Z7837,(R u56 Z2877 56),(R u56 Z2877 56)⟩,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5116,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1198 u85 85),Z6974,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2242 44),Z7448,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3252⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5488,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R Z1470 u25 25),Z7093,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2471,(R (R Z7579 u21 21) u85 85),Z2471,Z2471⟩,Z3564⟩,⟨⟨(R Z799 u8 8),Z6739,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1609,(R (R Z7197 u10 10) u74 74),Z1609,Z1609⟩,⟨Z2681,Z7703,Z2681,Z2681⟩,Z3868⟩,⟨⟨Z1001,(R (R Z6888 u21 21) u85 85),Z1001,Z1001⟩,⟨(R Z1869 u108 108),(R (R Z7269 u10 10) u74 74),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u57 Z2950 57),(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z5155 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1238,Z7004,Z1238,Z1238⟩,⟨(R Z2351 u38 38),Z7486,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u56 Z3279 56)⟩,⟨⟨Z700,Z5750,Z700,Z700⟩,⟨Z1507,Z7113,Z1507,Z1507⟩,⟨Z2557,(R (R Z7602 u21 21) u85 85),Z2557,Z2557⟩,Z3633⟩,⟨⟨(R Z828 u72 72),(R (R Z6762 u10 10) u74 74),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1647,(R (R Z7214 u10 10) u74 74),Z1647,Z1647⟩,⟨(R u102 Z2796 102),Z7764,(R u102 Z2796 102),(R u102 Z2796 102)⟩,(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z1029,(R (R Z6908 u10 10) u74 74),Z1029,Z1029⟩,⟨(R u102 (R u101 Z1941 101) 102),Z7301,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,Z3052,(R (R Z4869 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4883 u8 8) u72 72),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1034,(R (R Z6914 u10 10) u74 74),Z1034,Z1034⟩,⟨(R u37 Z1969 37),(R (R Z7324 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3096⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5175,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7011,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u102 Z2370 102),(R (R Z7493 u21 21) u85 85),(R u102 Z2370 102),(R u102 Z2370 102)⟩,Z3293⟩,⟨⟨Z713,(R Z5758 u36 36),Z713,Z713⟩,⟨Z1512,Z7119,Z1512,Z1512⟩,⟨Z2574,(R (R Z7608 u21 21) u85 85),Z2574,Z2574⟩,Z3642⟩,⟨⟨Z883,(R (R Z6793 u21 21) u85 85),Z883,Z883⟩,⟨Z1652,(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),Z1652,Z1652⟩,⟨(R u56 Z2807 56),Z7771,(R u56 Z2807 56),(R u56 Z2807 56)⟩,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5015 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,Z6936,Z1114,Z1114⟩,⟨Z2117,Z7386,Z2117,Z2117⟩,Z3174⟩,⟨⟨(R u91 Z548 91),(R Z5373 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),(R (R Z7038 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2433 u103 103),Z7528,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3351⟩,⟨⟨Z754,Z5800,Z754,Z754⟩,⟨Z1537,Z7161,Z1537,Z1537⟩,⟨Z2594,Z7634,Z2594,Z2594⟩,Z3727⟩,⟨⟨Z921,Z6819,Z921,Z921⟩,⟨(R u102 Z1755 102),(R (R Z7237 u10 10) u74 74),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u56 Z2866 56),Z7807,(R u56 Z2866 56),(R u56 Z2866 56)⟩,(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5082,Z141,Z141⟩,⟨(R Z1170 u21 21),(R (R Z6960 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7422 u21 21) u85 85),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3208⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5441,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1422 91),Z7062,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2450,Z7563,Z2450,Z2450⟩,Z3463⟩,⟨⟨Z774,Z6721,Z774,Z774⟩,⟨(R u91 Z1580 91),(R (R Z7185 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2649,Z7676,Z2649,Z2649⟩,Z3792⟩,⟨⟨(R u91 Z967 91),Z6855,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1848,(R (R Z7255 u10 10) u74 74),Z1848,Z1848⟩,⟨(R u121 Z2931 121),Z7842,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5128 u36 36),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1203,Z6986,Z1203,Z1203⟩,⟨(R u37 Z2278 37),Z7455,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3262 u123 123)⟩,⟨⟨Z673,(R Z5608 u36 36),Z673,Z673⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7098 u21 21) u85 85),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2484 u108 108),(R (R Z7588 u21 21) u85 85),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3575⟩,⟨⟨Z809,(R (R Z6749 u10 10) u74 74),Z809,Z809⟩,⟨Z1629,(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),Z1629,Z1629⟩,⟨(R Z2698 u120 120),Z7735,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3877⟩,⟨⟨Z1012,Z6896,Z1012,Z1012⟩,⟨(R u37 Z1887 37),(R (R Z7281 u10 10) u74 74),(R u37 Z1887 37),(R u37 Z1887 37)⟩,(R u121 Z2973 121),(R (R Z4852 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4888 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,(R (R Z6919 u21 21) u85 85),Z1039,Z1039⟩,⟨(R u37 Z1973 37),Z7332,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5190,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R Z1331 u10 10) u25 25),Z7023,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2389,(R (R Z7499 u21 21) u85 85),Z2389,Z2389⟩,Z3300⟩,⟨⟨(R Z723 u74 74),(R Z5772 u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1516,Z7131,Z1516,Z1516⟩,⟨Z2581,(R (R Z7619 u21 21) u85 85),Z2581,Z2581⟩,Z3651⟩,⟨⟨Z896,Z6804,Z896,Z896⟩,⟨Z1656,(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),Z1656,Z1656⟩,⟨(R u56 Z2815 56),Z7783,(R u56 Z2815 56),(R u56 Z2815 56)⟩,(R (R Z4760 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5023,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1134,Z6942,Z1134,Z1134⟩,⟨(R (R Z2165 u74 74) u108 108),Z7399,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,Z3182⟩,⟨⟨(R u91 Z557 91),(R Z5379 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7042 u10 10) u74 74),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2437,Z7537,Z2437,Z2437⟩,Z3359⟩,⟨⟨Z759,Z5820,Z759,Z759⟩,⟨Z1546,Z7167,Z1546,Z1546⟩,⟨Z2623,Z7647,Z2623,Z2623⟩,Z3746⟩,⟨⟨Z926,Z6825,Z926,Z926⟩,⟨(R Z1787 u36 36),(R (R Z7242 u10 10) u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2870 56),Z7812,(R u56 Z2870 56),(R u56 Z2870 56)⟩,(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z5091,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1183,(R (R Z6965 u21 21) u85 85),Z1183,Z1183⟩,⟨(R u44 Z2227 44),Z7430,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3219⟩,⟨⟨Z619,Z5462,Z619,Z619⟩,⟨(R u91 Z1426 91),Z7072,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2454 44),(R (R Z7569 u21 21) u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3508⟩,⟨⟨Z778,(R (R Z6731 u10 10) u74 74),Z778,Z778⟩,⟨(R u91 Z1590 91),(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 Z2658 56),Z7682,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3830⟩,⟨⟨(R u91 Z979 91),Z6870,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1856,(R (R Z7260 u10 10) u74 74),Z1856,Z1856⟩,⟨(R u121 Z2940 121),Z7849,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5141,Z247,Z247⟩,⟨Z1212,Z6995,Z1212,Z1212⟩,⟨Z2330,Z7464,Z2330,Z2330⟩,Z3268⟩,⟨⟨Z680,(R Z5714 u36 36),Z680,Z680⟩,⟨Z1500,(R (R Z7103 u21 21) u85 85),Z1500,Z1500⟩,⟨(R u57 Z2499 57),(R (R Z7593 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3589⟩,⟨⟨Z816,(R (R Z6753 u10 10) u74 74),Z816,Z816⟩,⟨Z1640,(R (R Z7206 u10 10) u74 74),Z1640,Z1640⟩,⟨(R u56 Z2754 56),Z7739,(R u56 Z2754 56),(R u56 Z2754 56)⟩,(R (R Z4039 u8 8) u72 72)⟩,⟨⟨Z1019,(R (R Z6901 u10 10) u74 74),Z1019,Z1019⟩,⟨(R u102 (R u101 Z1934 101) 102),(R (R Z7287 u10 10) u74 74),(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,(R u121 Z2977 121),(R (R (R Z4859 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4902 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1106,Z6926,Z1106,Z1106⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7347,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z450 65),Z5211,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1355 u89 89),Z7028,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2407,Z7506,Z2407,Z2407⟩,(R Z3312 u120 120)⟩,⟨⟨Z733,(R Z5780 u36 36),Z733,Z733⟩,⟨Z1520,Z7135,Z1520,Z1520⟩,⟨Z2586,(R (R Z7623 u21 21) u85 85),Z2586,Z2586⟩,Z3666⟩,⟨⟨(R Z907 u2 2),(R (R Z6808 u21 21) u85 85),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7228 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R (R Z2856 u103 103) u117 117) u120 120),Z7787,(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z2856 u103 103) u117 117) u120 120)⟩,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5039,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1139,Z6948,Z1139,Z1139⟩,⟨(R (R Z2169 u74 74) u108 108),Z7409,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,Z3193⟩,⟨⟨(R u44 Z574 44),Z5390,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1398 27),(R (R Z7047 u10 10) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2441 44),Z7545,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3376⟩,⟨⟨Z764,Z5851,Z764,Z764⟩,⟨Z1550,(R (R Z7173 u10 10) u74 74),Z1550,Z1550⟩,⟨Z2632,Z7654,Z2632,Z2632⟩,Z3754⟩,⟨⟨Z931,Z6842,Z931,Z931⟩,⟨Z1799,(R (R Z7246 u10 10) u74 74),Z1799,Z1799⟩,⟨(R u56 Z2874 56),Z7834,(R u56 Z2874 56),(R u56 Z2874 56)⟩,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,Z5100,Z182,Z182⟩,⟨(R Z1195 u85 85),(R (R Z6970 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2235 44),Z7440,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3246⟩,⟨⟨Z650,(R Z5470 u36 36),Z650,Z650⟩,⟨(R u91 Z1430 91),Z7086,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2465,(R (R Z7574 u21 21) u85 85),Z2465,Z2465⟩,Z3539⟩,⟨⟨Z789,Z6736,Z789,Z789⟩,⟨(R u91 Z1597 91),(R (R Z7193 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2675,Z7699,Z2675,Z2675⟩,Z3860⟩,⟨⟨Z989,Z6874,Z989,Z989⟩,⟨(R Z1865 u108 108),(R (R Z7264 u10 10) u74 74),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u57 Z2947 57),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5150 u36 36),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1228,Z6999,Z1228,Z1228⟩,⟨Z2345,Z7478,Z2345,Z2345⟩,(R u56 Z3275 56)⟩,⟨⟨Z687,Z5735,Z687,Z687⟩,⟨Z1504,Z7108,Z1504,Z1504⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7599 u21 21) u85 85),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3619⟩,⟨⟨(R Z825 u72 72),(R (R Z6758 u10 10) u74 74),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1644,(R (R Z7211 u10 10) u74 74),Z1644,Z1644⟩,⟨(R u56 Z2768 56),Z7755,(R u56 Z2768 56),(R u56 Z2768 56)⟩,(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z1026,(R (R Z6905 u10 10) u74 74),Z1026,Z1026⟩,⟨(R u102 (R u101 Z1938 101) 102),(R (R Z7292 u10 10) u74 74),(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,(R u121 Z2981 121),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z4956 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,Z6931,Z1110,Z1110⟩,⟨(R u121 Z2093 121),Z7356,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R u27 Z531 27),Z5282,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1363 27),Z7033,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2427,Z7512,Z2427,Z2427⟩,Z3317⟩,⟨⟨Z747,Z5790,Z747,Z747⟩,⟨Z1533,Z7144,Z1533,Z1533⟩,⟨Z2590,(R (R Z7628 u21 21) u85 85),Z2590,Z2590⟩,Z3691⟩,⟨⟨Z913,(R (R Z6813 u21 21) u85 85),Z913,Z913⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R Z7233 u10 10) u74 74),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R u56 Z2861 56),Z7794,(R u56 Z2861 56),(R u56 Z2861 56)⟩,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5077,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1147,Z6954,Z1147,Z1147⟩,⟨Z2207,(R (R Z7415 u21 21) u85 85),Z2207,Z2207⟩,Z3200⟩,⟨⟨Z608,Z5405,Z608,Z608⟩,⟨(R u27 Z1403 27),(R (R Z7052 u10 10) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2446 44),Z7556,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3385⟩,⟨⟨Z770,(R (R Z6714 u10 10) u74 74),Z770,Z770⟩,⟨(R u27 Z1560 27),(R (R Z7178 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2645 u123 123),Z7663,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3776⟩,⟨⟨Z935,Z6846,Z935,Z935⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7251 u10 10) u74 74),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u56 Z2878 56),Z7838,(R u56 Z2878 56),(R u56 Z2878 56)⟩,(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5117 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1199,Z6977,Z1199,Z1199⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7449,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3257⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5496,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1476,Z7094,Z1476,Z1476⟩,⟨Z2477,(R (R Z7582 u21 21) u85 85),Z2477,Z2477⟩,Z3568⟩,⟨⟨(R Z803 u8 8),Z6742,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1620,(R (R Z7198 u10 10) u74 74),Z1620,Z1620⟩,⟨Z2688,Z7719,Z2688,Z2688⟩,Z3873⟩,⟨⟨Z1003,Z6890,Z1003,Z1003⟩,⟨(R Z1870 u108 108),(R (R Z7270 u10 10) u74 74),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u57 Z2952 57),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5158,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1248 u72 72),Z7005,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2353 u38 38),(R (R Z7489 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u56 Z3281 56)⟩,⟨⟨Z701,Z5751,Z701,Z701⟩,⟨Z1508,Z7114,Z1508,Z1508⟩,⟨Z2560,(R (R Z7603 u21 21) u85 85),Z2560,Z2560⟩,Z3635⟩,⟨⟨(R Z829 u72 72),(R (R Z6763 u10 10) u74 74),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1648,(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),Z1648,Z1648⟩,⟨(R u102 Z2798 102),Z7765,(R u102 Z2798 102),(R u102 Z2798 102)⟩,(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z1030,(R (R Z6909 u10 10) u74 74),Z1030,Z1030⟩,⟨(R u37 Z1959 37),Z7303,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u44 Z3069 44),(R (R Z4870 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26056 ok26056)
