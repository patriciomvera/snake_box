import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s24624 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (node (lf 33538393350187) (lf 9371846795140289593372) (lf 33538393350187) (lf 33538393350187)) (node (lf 6510223433) (lf 9445777885523826507802) (lf 6510223433) (lf 6510223433)) (lf 7449976913)) (node (node (lf 270351) (lf 107212853477404) (lf 270351) (lf 270351)) (node (lf 93091568007182266614972436) (lf 900818887963639860) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1794139) (lf 8117504250012521594950) (lf 1794139) (lf 1794139)) (lf 2056315)) (node (node (lf 8043492070650799079562) (lf 1035935128759353396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100905971869) (lf 129752305074196) (lf 139100905971869) (lf 139100905971869)) (lf 15772475619) (lf 8658067553)) (node (node (lf 106113677910169) (lf 139647305891936) (lf 106113677910169) (lf 106113677910169)) (node (lf 1035937878814244998) (lf 122058407919676) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 66527500738633) (lf 3195179))) (node (node (node (lf 1138823) (lf 3506547) (lf 1138823) (lf 1138823)) (node (lf 129754989985965) (lf 9371981903129110954012) (lf 129754989985965) (lf 129754989985965)) (node (lf 8043744303020015894674) (lf 7674638258362913259556) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7047094321)) (node (node (lf 14161191059) (lf 1144021518340046878) (lf 14161191059) (lf 14161191059)) (node (lf 4362543145) (lf 963880277863219272) (lf 4362543145) (lf 4362543145)) (lf 16846119067) (lf 70926889492541)) (node (node (lf 103914654638235) (lf 1144016569262653498) (lf 103914654638235) (lf 103914654638235)) (node (lf 1581121) (lf 90170691190816) (lf 1581121) (lf 1581121)) (lf 128108474425541) (lf 3227907)) (node (node (lf 88253503491431971867082756) (lf 1144052856904466556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012101) (lf 127556637229126) (lf 15638012101) (lf 15638012101)) (lf 136904835670185) (lf 3440955))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 26941189365801) (lf 8412616109902717845544) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443416773) (lf 7231970450385677025328) (lf 16443416773) (lf 16443416773)) (lf 8121131109)) (node (node (lf 83418980840616371454885892) (lf 878300894926897196) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026781) (lf 13959299123) (lf 35738222026781) (lf 35738222026781)) (lf 995415378645057692) (lf 141304224522429)) (node (node (lf 52229017165839) (lf 954873085252239432) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197728433) (lf 107763145932836) (lf 141300197728433) (lf 141300197728433)) (lf 8707908163813707907236) (lf 3326223)) (node (node (lf 6641602578041397330052) (lf 8486258964412544385052) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794243) (lf 129757271130206) (lf 1794243) (lf 1794243)) (lf 15906726115) (lf 3342661))) (node (node (node (lf 9740205152083657146372) (lf 1144021517937393688) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 864788446912544936) (lf 8412616112101741101100) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122060220809414) (lf 8707746011679214305340) (lf 122060220809414) (lf 122060220809414)) (lf 16443547829)) (node (node (lf 5838659603) (lf 900827139535339566) (lf 5838659603) (lf 5838659603)) (node (lf 95509714816837451367415836) (lf 127552879132686) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 139652943790238) (lf 141304358985951)) (node (node (lf 35736342749213) (lf 1144030862913814612) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926681115941660810297348) (lf 15972810794) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 127558852821190) (lf 3244315)) (node (node (lf 7046832169) (lf 7379535384781250838556) (lf 7046832169) (lf 7046832169)) (node (lf 14832738501) (lf 8560172033800502018062) (lf 14832738501) (lf 14832738501)) (lf 1067481769849749676) (lf 3408215)))) (node (node (node (node (lf 286727) (lf 3244397) (lf 286727) (lf 286727)) (node (lf 59927477723179) (lf 963856088607408156) (lf 59927477723179) (lf 59927477723179)) (node (lf 14027423944) (lf 7674638256163890004000) (lf 14027423944) (lf 14027423944)) (lf 7449944113)) (node (node (lf 5436219407) (lf 1116978478823964700) (lf 5436219407) (lf 5436219407)) (node (lf 103366241058964) (lf 9150485882748046737466) (lf 103366241058964) (lf 103366241058964)) (node (lf 6241869851) (lf 8781587036667273412678) (lf 6241869851) (lf 6241869851)) (lf 17114833147)) (node (node (lf 1286173) (lf 1144013270727770164) (lf 1286173) (lf 1286173)) (node (lf 9298010295745849426076) (lf 10335109146) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1876069) (lf 70926620958785)) (node (node (lf 105563922088092) (lf 1117018065000661092) (lf 105563922088092) (lf 105563922088092)) (node (lf 4899528773) (lf 140750105870396) (lf 4899528773) (lf 4899528773)) (lf 8121032745) (lf 3326251))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 61026184060971) (lf 6641584558137745408030) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327672045637) (lf 7674728330355460833316) (lf 64327672045637) (lf 64327672045637)) (lf 13577380159482652917808)) (node (node (lf 29138736029715) (lf 878307491728326696) (lf 29138736029715) (lf 29138736029715)) (node (lf 8120639513) (lf 8486529204579442917448) (lf 8120639513) (lf 8120639513)) (lf 53332555767837) (lf 114852675792889672658288700)) (node (node (lf 121508719730843) (lf 954870336271843392) (lf 121508719730843) (lf 121508719730843)) (node (lf 70922862469153) (lf 107762877497376) (lf 70922862469153) (lf 70922862469153)) (lf 134706081112293) (lf 3326211)) (node (node (lf 88255274414894044026257412) (lf 900803494800850968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 876621) (lf 120960238452816) (lf 876621) (lf 876621)) (lf 1117020816129196200) (lf 3277117))) (node (node (node (lf 13221798021) (lf 878287699444989976) (lf 13221798021) (lf 13221798021)) (node (lf 3288719401) (lf 8486529186987256873000) (lf 3288719401) (lf 3288719401)) (node (lf 121510330671253) (lf 8781532981377116962864) (lf 121510330671253) (lf 121510330671253)) (lf 8389566549)) (node (node (lf 117108525703317) (lf 900827139401121836) (lf 117108525703317) (lf 117108525703317)) (node (lf 68723570860085) (lf 81373390077966) (lf 68723570860085) (lf 68723570860085)) (lf 1135028616360984732) (lf 139104127525053)) (node (node (lf 88521357615247) (lf 1026930679290298440) (lf 88521357615247) (lf 88521357615247)) (node (lf 565315) (lf 129753378816036) (lf 565315) (lf 565315)) (lf 1892455) (lf 3178773)) (node (node (lf 8412526040113556504708) (lf 7379472334386467536924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925259) (lf 130857453863016) (lf 1925259) (lf 1925259)) (lf 1126030764565946594) (lf 3260743))) (node (node (node (lf 352267) (lf 878296495806578716) (lf 352267) (lf 352267)) (node (lf 105564995961000) (lf 963864884700430380) (lf 105564995961000) (lf 105564995961000)) (node (lf 16711868617) (lf 8781541995173441486908) (lf 16711868617) (lf 16711868617)) (lf 974951)) (node (node (lf 3825410069) (lf 1035935128356700206) (lf 3825410069) (lf 3825410069)) (node (lf 103916399665309) (lf 84672327663636) (lf 103916399665309) (lf 103916399665309)) (lf 70925010329693) (lf 17114718431)) (node (node (lf 6509830175) (lf 1026938372113596502) (lf 6509830175) (lf 6509830175)) (node (lf 7822338331541218279556) (lf 108863462883376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7047274597) (lf 3359007)) (node (node (lf 127555161366692) (lf 9150422815860589019164) (lf 127555161366692) (lf 127555161366692)) (node (lf 5436465223) (lf 9445669792535699652622) (lf 5436465223) (lf 5436465223)) (lf 1957999) (lf 3244381)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 59927477723173) (lf 1116978477548699676) (lf 59927477723173) (lf 59927477723173)) (node (lf 1712328) (lf 8560172043696106668064) (lf 1712328) (lf 1712328)) (lf 8657936489)) (node (node (lf 1204243) (lf 1144000076588236828) (lf 1204243) (lf 1204243)) (node (lf 1098981675319459988) (lf 9150611983537613340730) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14967087323) (lf 9445732879214366670928) (lf 14967087323) (lf 14967087323)) (lf 17114816747)) (node (node (lf 33537051025429) (lf 107214866743354) (lf 33537051025429) (lf 33537051025429)) (node (lf 1581215) (lf 108861986488346) (lf 1581215) (lf 1581215)) (lf 59930430971941) (lf 141304224751809)) (node (node (lf 2886000675) (lf 1144039662764933220) (lf 2886000675) (lf 2886000675)) (node (lf 7047028805) (lf 122058944790596) (lf 7047028805) (lf 7047028805)) (lf 128108608659657) (lf 3391797))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 11142328842871013457958) (lf 9371720695450234617886) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14295916741) (lf 8707800041680603316260) (lf 14295916741) (lf 14295916741)) (lf 2056437)) (node (node (lf 29139004497941) (lf 107213658783784) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104750433446281258) (lf 1144039658134208608) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 105181121531399715726983244) (lf 139105067180253)) (node (node (lf 121508719730837) (lf 1026926277485690944) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806492703664302850080) (lf 122056528871456) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 134705812644005) (lf 3178761)) (node (node (lf 125906229436579) (lf 7895918118056491204636) (lf 125906229436579) (lf 125906229436579)) (node (lf 745539) (lf 130855843250256) (lf 745539) (lf 745539)) (lf 8255283307) (lf 3440961))) (node (node (node (lf 2617368583) (lf 900827138058944536) (lf 2617368583) (lf 2617368583)) (node (lf 4362477613) (lf 7084360466799689891884) (lf 4362477613) (lf 4362477613)) (node (lf 1761367) (lf 8117504237917893689392) (lf 1761367) (lf 1761367)) (lf 7852433461)) (node (node (lf 6641530511650192507012) (lf 1026927928967725100) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738221977645) (lf 9529802766) (lf 35738221977645) (lf 35738221977645)) (lf 69825498701855) (lf 9445872513899808129212)) (node (node (lf 122606352326799) (lf 1144024265844047944) (lf 122606352326799) (lf 122606352326799)) (node (lf 1728707) (lf 12616957994) (lf 1728707) (lf 1728707)) (lf 61029808136231) (lf 3293461)) (node (node (lf 3154436131) (lf 9297933718055750565916) (lf 3154436131) (lf 3154436131)) (node (lf 6241787981) (lf 140753461313646) (lf 6241787981) (lf 6241787981)) (lf 7315693613) (lf 3244363))) (node (node (node (lf 3154370575) (lf 878304192388087836) (lf 3154370575) (lf 3154370575)) (node (lf 417811) (lf 9150611975841031946284) (lf 417811) (lf 417811)) (node (lf 14295834777) (lf 8117504248913009967172) (lf 14295834777) (lf 14295834777)) (lf 113643749955258445950943288)) (node (node (lf 1269787) (lf 878307492533633076) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 96766955749396) (lf 139100906021021) (lf 139100906021021)) (lf 70925010313297) (lf 8658083961)) (node (node (lf 6509830173) (lf 125353654517856) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 127555160834096) (lf 1630279) (lf 1630279)) (lf 7047274569) (lf 3227941)) (node (node (lf 32438747504683) (lf 864776896805077020) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 7305757411287486660628) (lf 6375989319) (lf 6375989319)) (lf 8523735087) (lf 3277151)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 130304812884133) (lf 9150611967044938924060) (lf 130304812884133) (lf 130304812884133)) (node (lf 102157552558725185994768402) (lf 8560226086891635212320) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8657936433)) (node (node (lf 1812127763) (lf 86870747512862) (lf 1812127763) (lf 1812127763)) (node (lf 4362543157) (lf 1135012667535917120) (lf 4362543157) (lf 4362543157)) (lf 14967070931) (lf 9372081034554964132026)) (node (node (lf 51129505521685) (lf 1116994971498381370) (lf 51129505521685) (lf 51129505521685)) (node (lf 2089147) (lf 127553684439066) (lf 2089147) (lf 2089147)) (lf 64328208785445) (lf 141304291852480)) (node (node (lf 29140078370853) (lf 1144040762276560998) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399367) (lf 140750642741316) (lf 14027399367) (lf 14027399367)) (lf 128108608430249) (lf 3408183))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 131403519221903) (lf 8412490009113151242280) (lf 131403519221903) (lf 131403519221903)) (node (lf 117112149942421) (lf 990906273405468714) (lf 117112149942421) (lf 117112149942421)) (lf 1859795)) (node (node (lf 46732801187861) (lf 1116999921246863400) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451571470490) (lf 9529876494) (lf 137451571470490) (lf 137451571470490)) (lf 105181121531399715324264476) (lf 141304224719069)) (node (node (lf 990895282853224596) (lf 1116999922857476160) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12953460897) (lf 140748226822176) (lf 12953460897) (lf 12953460897)) (lf 130307497435301) (lf 3326217)) (node (node (lf 125906229469349) (lf 6346436651858344083484) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679555) (lf 129757136912476) (lf 1679555) (lf 1679555)) (lf 7449960491) (lf 3195205))) (node (node (node (lf 2751668231) (lf 1035935126880305176) (lf 2751668231) (lf 2751668231)) (node (lf 97318524526761) (lf 864785692898099244) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104422856248573974) (lf 8781695110963702595632) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980549861)) (node (node (lf 7822230220957683957892) (lf 1135001673426501676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723570810925) (lf 108861181181966) (lf 68723570810925) (lf 68723570810925)) (lf 105784551419033653416149022) (lf 70927023726687)) (node (node (lf 14966579355) (lf 1026937272601968724) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 14764703786) (lf 55531042086981) (lf 55531042086981)) (lf 131407277777095) (lf 3490073)) (node (node (lf 3288670245) (lf 7379508363183486566428) (lf 3288670245) (lf 3288670245)) (node (lf 7315628109) (lf 8191075022739054264334) (lf 7315628109) (lf 7315628109)) (lf 139104127590573) (lf 3342675))) (node (node (node (lf 86871016292486) (lf 954848892238331932) (lf 86871016292486) (lf 86871016292486)) (node (lf 33538661720085) (lf 7084387492795500675124) (lf 33538661720085) (lf 33538661720085)) (node (lf 117661972889752) (lf 8781587035567761784900) (lf 117661972889752) (lf 117661972889752)) (lf 17249018101)) (node (node (lf 85232590831888008332066826) (lf 98962489499700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139101174472877) (lf 114359142055956) (lf 139101174472877) (lf 139101174472877)) (lf 12987084341976450596896) (lf 8658083905)) (node (node (lf 53330676293657) (lf 136348770959456) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007083520135) (lf 107764756545596) (lf 127007083520135) (lf 127007083520135)) (lf 57731273269289) (lf 3408169)) (node (node (lf 90068884532266470469812234) (lf 8412616103305648078876) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6375989263) (lf 8117504225823265783834) (lf 6375989263) (lf 6375989263)) (lf 139654017663150) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (node (lf 59926672416811) (lf 954848889352650780) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510223433) (lf 846764694902751264) (lf 6510223433) (lf 6510223433)) (lf 7449976881)) (node (node (lf 401423) (lf 1026906486276390940) (lf 401423) (lf 401423)) (node (lf 103915996881045) (lf 1144013269855109172) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376104027) (lf 8191291226307494019142) (lf 6376104027) (lf 6376104027)) (lf 8523849851)) (node (node (lf 8043618172539944263818) (lf 1116991672963498036) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100905906333) (lf 130851816718356) (lf 139100905906333) (lf 139100905906333)) (lf 15504007331) (lf 8658067521)) (node (node (lf 106113677893785) (lf 139651063988320) (lf 106113677893785) (lf 106113677893785)) (node (lf 1646665) (lf 127555966140476) (lf 1646665) (lf 1646665)) (lf 66527500738601) (lf 3244331))) (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 129754989961380) (lf 9298275991627431346204) (lf 129754989961380) (lf 129754989961380)) (node (lf 1744981) (lf 8707655926492527198244) (lf 1744981) (lf 1744981)) (lf 8657707057)) (node (node (lf 14161240211) (lf 878296496611885096) (lf 14161240211) (lf 14161240211)) (node (lf 4362543129) (lf 1026930672914923592) (lf 4362543129) (lf 4362543129)) (lf 9224371956933029675162) (lf 70926889361469)) (node (node (lf 121506840682651) (lf 1144021520219095098) (lf 121506840682651) (lf 121506840682651)) (node (lf 70922862567473) (lf 10737762336) (lf 70922862567473) (lf 70922862567473)) (lf 130307497681093) (lf 3260675)) (node (node (lf 88255274414894044227608610) (lf 7084252369413516525592) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15638077641) (lf 129755660517446) (lf 15638077641) (lf 15638077641)) (lf 1117020816129425608) (lf 3506491))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622125) (lf 8486403086197690269736) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295802005) (lf 7305757426680649449520) (lf 14295802005) (lf 14295802005)) (lf 8121131093)) (node (node (lf 83418980840616371656237060) (lf 837764098019508268) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723839311931) (lf 13959618640) (lf 68723839311931) (lf 68723839311931)) (lf 1135028616763703452) (lf 139104664527069)) (node (node (lf 52228882915343) (lf 109960491696200) (lf 52228882915343) (lf 52228882915343)) (node (lf 141300197728417) (lf 108862657576996) (lf 141300197728417) (lf 141300197728417)) (lf 9003056068993060733092) (lf 3391763)) (node (node (lf 8412526040113757855906) (lf 9150341751067296202780) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925315) (lf 130856782774366) (lf 1925315) (lf 1925315)) (lf 16846266603) (lf 3162439))) (node (node (node (lf 1138699) (lf 878288799225069596) (lf 1138699) (lf 1138699)) (node (lf 864788446912544936) (lf 9150485875051465343020) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430150857) (lf 8781532987974186729532) (lf 14430150857) (lf 14430150857)) (lf 16443416757)) (node (node (lf 5838725143) (lf 107214061436974) (lf 5838725143) (lf 5838725143)) (node (lf 95509714830349899516968988) (lf 129751902421006) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 139652943757470) (lf 141304358887647)) (node (node (lf 35736342749209) (lf 1144030866671910996) (lf 35736342749209) (lf 35736342749209)) (node (lf 97926681115943859833552900) (lf 17180917802) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 130857454854342) (lf 3277083)) (node (node (lf 89464347826477860678582308) (lf 7822257242551085383708) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15906480325) (lf 8781532962685419290638) (lf 15906480325) (lf 15906480325)) (lf 1135037413930401964) (lf 3539287)))) (node (node (node (node (lf 548871) (lf 3260781) (lf 548871) (lf 548871)) (node (lf 33538393350181) (lf 9150548916650155622428) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027423944) (lf 7305757417884556427296) (lf 14027423944) (lf 14027423944)) (lf 8657952849)) (node (node (lf 401441) (lf 1116999920441557020) (lf 401441) (lf 401441)) (node (lf 134153036538020) (lf 1135009369001033786) (lf 134153036538020) (lf 134153036538020)) (node (lf 6376087579) (lf 8781650087062056714310) (lf 6376087579) (lf 6376087579)) (lf 16980599019)) (node (node (lf 18143888236565) (lf 1144021519816441908) (lf 18143888236565) (lf 18143888236565)) (node (lf 9298023808193998979228) (lf 96767358402586) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 57731139264549) (lf 8657838145)) (node (node (lf 105563922088088) (lf 1135032459752079460) (lf 105563922088088) (lf 105563922088088)) (node (lf 5436416071) (lf 108864805060676) (lf 5436416071) (lf 5436416071)) (lf 7047028777) (lf 3408175))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 25841409253391) (lf 7379454321087469649950) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995510293) (lf 8707745998485074772004) (lf 51132995510293) (lf 51132995510293)) (lf 13577380158383141290032)) (node (node (lf 46730922074131) (lf 900812289283219496) (lf 46730922074131) (lf 46730922074131)) (node (lf 1531963) (lf 9150611991234194735176) (lf 1531963) (lf 1531963)) (lf 68725987057741) (lf 141304224768237)) (node (node (lf 103914654638229) (lf 963877535526600768) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664571351088) (lf 108862389141536) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 130307766132933) (lf 3514795)) (node (node (lf 88255274414894044227608580) (lf 1143997876692320280) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 745551) (lf 122059750096976) (lf 745551) (lf 745551)) (lf 1117020815994978472) (lf 3350935))) (node (node (node (lf 122887) (lf 878300893584719896) (lf 122887) (lf 122887)) (node (lf 4362477615) (lf 9150611973642008690728) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206549) (lf 7674737344151785357360) (lf 134705007206549) (lf 134705007206549)) (lf 8389566517)) (node (node (lf 99516071190661) (lf 94567328907308) (lf 99516071190661) (lf 99516071190661)) (node (lf 33539064438813) (lf 84671925010446) (lf 33539064438813) (lf 33539064438813)) (lf 1826911) (lf 9445872513900345131228)) (node (node (lf 10805829787) (lf 1035937878545055816) (lf 10805829787) (lf 10805829787)) (node (lf 581699) (lf 130852890460196) (lf 581699) (lf 581699)) (lf 57731273482311) (lf 3195157)) (node (node (lf 8412526040113757855876) (lf 7822194192156302082076) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1053962173263921290) (lf 140753058660456) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 1941613) (lf 3342663))) (node (node (node (lf 1171595) (lf 878297595318222876) (lf 1171595) (lf 1171595)) (node (lf 105564995944616) (lf 9371909854331165917228) (lf 105564995944616) (lf 105564995944616)) (node (lf 14430052505) (lf 7674737355146901635140) (lf 14430052505) (lf 14430052505)) (lf 974935)) (node (node (lf 10330428900450345598996) (lf 1116999921649516590) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139100906021045) (lf 87970862596116) (lf 139100906021045) (lf 139100906021045)) (lf 53332690051105) (lf 1153061709118554334)) (node (node (lf 53330676293663) (lf 1035945575126450262) (lf 53330676293663) (lf 53330676293663)) (node (lf 8412634141899923931268) (lf 114361021104176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66527500755045) (lf 3490079)) (node (node (lf 127555161366692) (lf 9297996768450533867548) (lf 127555161366692) (lf 127555161366692)) (node (lf 6376005711) (lf 7231844334202947633172) (lf 6376005711) (lf 6376005711)) (lf 7449960551) (lf 3277149)))) (node (node (node (node (lf 548899) (lf 3375473) (lf 548899) (lf 548899)) (node (lf 103915728511141) (lf 1134992876326617116) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 7674737335355692335136) (lf 5839167571) (lf 5839167571)) (lf 7315726417)) (node (node (lf 1543675923) (lf 1144021518205829148) (lf 1543675923) (lf 1543675923)) (node (lf 466967) (lf 9298276008120105762874) (lf 466967) (lf 466967)) (node (lf 14832853203) (lf 8707908152260916215888) (lf 14832853203) (lf 14832853203)) (lf 17114816731)) (node (node (lf 51129237069845) (lf 1026922978950807610) (lf 51129237069845) (lf 51129237069845)) (node (lf 2089153) (lf 114359544709146) (lf 2089153) (lf 2089153)) (lf 64328477483045) (lf 141304291885304)) (node (node (lf 15235063971) (lf 1117019164512288870) (lf 15235063971) (lf 15235063971)) (node (lf 7047094345) (lf 127556503011396) (lf 7047094345) (lf 7047094345)) (lf 128108608659625) (lf 3424565))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 11142328842871013425166) (lf 900806793335734302) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14295916693) (lf 936845484885409834) (lf 14295916693) (lf 14295916693)) (lf 2007267)) (node (node (lf 46731190542357) (lf 1026913083346157608) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104750433446281242) (lf 1144050653250650208) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 105180088500219139439820828) (lf 139105067180221)) (node (node (lf 846764701413228692) (lf 1026927930309902400) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559217) (lf 127554087092256) (lf 12953559217) (lf 12953559217)) (lf 128108474179749) (lf 3211529)) (node (node (lf 99517413531813) (lf 711654509474201628) (lf 99517413531813) (lf 99517413531813)) (node (lf 876611) (lf 140751448047696) (lf 876611) (lf 876611)) (lf 7315742763) (lf 3522881))) (node (node (node (lf 4764852231) (lf 83572212629528) (lf 4764852231) (lf 4764852231)) (node (lf 401453) (lf 9297969755648862617644) (lf 401453) (lf 401453)) (node (lf 52232641470535) (lf 8560226095687728234544) (lf 52232641470535) (lf 52232641470535)) (lf 16980582645)) (node (node (lf 7822122132367603810436) (lf 1035935128222482476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723839311925) (lf 96766553096206) (lf 68723839311925) (lf 68723839311925)) (lf 52232909938719) (lf 9335178535360133824700)) (node (node (lf 14966595743) (lf 1144024269602144328) (lf 14966595743) (lf 14966595743)) (node (lf 1859779) (lf 13153894442) (lf 1859779) (lf 1859779)) (lf 108203214782563847118798886) (lf 3326229)) (node (node (lf 3154436103) (lf 7379481341585722294300) (lf 3154436103) (lf 3154436103)) (node (lf 7315529805) (lf 5903651735997144842254) (lf 7315529805) (lf 7315529805)) (lf 8389500973) (lf 3260747))) (node (node (node (lf 5301854223) (lf 878307490923020316) (lf 5301854223) (lf 5301854223)) (node (lf 1482805) (lf 900815589428756526) (lf 1482805) (lf 1482805)) (node (lf 16711852185) (lf 8191291225207982391364) (lf 16711852185) (lf 16711852185)) (lf 13872528070710259515448)) (node (node (lf 32437673631771) (lf 900827139937992756) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557138605) (lf 103364025614356) (lf 106115557138605) (lf 106115557138605)) (lf 53332555735073) (lf 70927023808609)) (node (node (lf 53330676293661) (lf 125357412614240) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 129754184122416) (lf 56630687899719) (lf 56630687899719)) (lf 7047274537) (lf 3260709)) (node (node (lf 90067113590792198824411146) (lf 9150449837458353291292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 8191075029336124031002) (lf 7449731143) (lf 7449731143)) (lf 140203773452463) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 103365905588388) (lf 9298185919634883772444) (lf 103365905588388) (lf 103365905588388)) (node (lf 14430150867) (lf 8707800039481580060704) (lf 14430150867) (lf 14430150867)) (lf 7315529777)) (node (node (lf 5570256915) (lf 107212987695134) (lf 5570256915) (lf 5570256915)) (node (lf 3825639465) (lf 1144019866924875840) (lf 3825639465) (lf 3825639465)) (lf 16846151899) (lf 2072701)) (node (node (lf 51131384602653) (lf 1116999922454822970) (lf 51131384602653) (lf 51131384602653)) (node (lf 1433759) (lf 129752707727386) (lf 1433759) (lf 1433759)) (lf 107598678076773038304280644) (lf 141304157634752)) (node (node (lf 55528357437477) (lf 1135043458626453624) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107132035271) (lf 114362497499206) (lf 128107132035271) (lf 128107132035271)) (lf 136904835899593) (lf 3424567))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (node (lf 16040452239) (lf 9297996775047603634216) (lf 16040452239) (lf 16040452239)) (node (lf 14832804037) (lf 1153035862406725674) (lf 14832804037) (lf 14832804037)) (lf 137455329886418)) (node (node (lf 83417800140907063963435012) (lf 1135014319756378152) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548349) (lf 9530433550) (lf 1548349) (lf 1548349)) (lf 139103053766869) (lf 141304224719037)) (node (node (lf 1302559) (lf 1135014321366990912) (lf 1302559) (lf 1302559)) (node (lf 17248559281) (lf 11006197796) (lf 17248559281) (lf 17248559281)) (lf 134705543946405) (lf 3162383)) (node (node (lf 99517413499013) (lf 6862945485923151052828) (lf 99517413499013) (lf 99517413499013)) (node (lf 1794253) (lf 130856648556636) (lf 1794253) (lf 1794253)) (lf 7181459499) (lf 3227973))) (node (node (node (lf 335897) (lf 1116976279800709144) (lf 335897) (lf 335897)) (node (lf 106114751783085) (lf 9298023798844391161900) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038163) (lf 8781713125362212110384) (lf 14967038163) (lf 14967038163)) (lf 16980549845)) (node (node (lf 7822230220957885309060) (lf 1135014320024813612) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 68723570745373) (lf 114358739402766) (lf 68723570745373) (lf 68723570745373)) (lf 105785658228184424664121374) (lf 69827243663455)) (node (node (lf 14966579343) (lf 1117009268907638868) (lf 14966579343) (lf 14966579343)) (node (lf 97926681115943860034904130) (lf 14898937898) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 131407143526599) (lf 3522841)) (node (node (lf 57727649128485) (lf 810733701276532764) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027432133) (lf 8781370833098833657870) (lf 14027432133) (lf 14027432133)) (lf 139104127393965) (lf 3391829))) (node (node (node (lf 95667109314694) (lf 954870333855924252) (lf 95667109314694) (lf 95667109314694)) (node (lf 64324987297813) (lf 9297996781644673400884) (lf 64324987297813) (lf 64324987297813)) (node (lf 136353804877976) (lf 8707854102468317904964) (lf 136353804877976) (lf 136353804877976)) (lf 16712114409)) (node (node (lf 85232590957989897477251082) (lf 107214464090164) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139101174472861) (lf 120956211920916) (lf 139101174472861) (lf 139101174472861)) (lf 6913040483) (lf 70927023611969)) (node (node (lf 6510092321) (lf 136352529055840) (lf 6510092321) (lf 6510092321)) (node (lf 127008023044231) (lf 108864268189756) (lf 127008023044231) (lf 127008023044231)) (lf 8121032805) (lf 3457321)) (node (node (lf 90068884532267569981440010) (lf 8486403079600620503068) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731087) (lf 8191291202118238208026) (lf 7449731087) (lf 7449731087)) (lf 139654017630382) (lf 3490145))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (node (lf 33538124898341) (lf 9150539909450900865052) (lf 33538124898341) (lf 33538124898341)) (node (lf 663625) (lf 936836688792338464) (lf 663625) (lf 663625)) (lf 8657952873)) (node (node (lf 663567) (lf 1026927927893983260) (lf 663567) (lf 663567)) (node (lf 134702859460757) (lf 9298023806540972556346) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241869907) (lf 8560226107782356140102) (lf 6241869907) (lf 6241869907)) (lf 8389615675)) (node (node (lf 8043618171440365453450) (lf 1116999922052169780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808194401697964) (lf 140747421515796) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 15772442787) (lf 8658034785)) (node (node (lf 88521290514584) (lf 1035953271707844708) (lf 88521290514584) (lf 88521290514584)) (node (lf 44535120453701) (lf 129754989428796) (lf 44535120453701) (lf 44535120453701)) (lf 57731139051561) (lf 3260715))) (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 1062952877965025444) (lf 9372062967922403770396) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 51132995625029) (lf 8781442902787499622436) (lf 51132995625029) (lf 51132995625029)) (lf 13577380159482921549872)) (node (node (lf 115459056894099) (lf 878300894658461736) (lf 115459056894099) (lf 115459056894099)) (node (lf 8120705081) (lf 1117002666804510792) (lf 8120705081) (lf 8120705081)) (lf 1810525) (lf 68727329235005)) (node (node (lf 103914386186389) (lf 900825487919087680) (lf 103914386186389) (lf 103914386186389)) (node (lf 70922862567457) (lf 96767761055776) (lf 70922862567457) (lf 70922862567457)) (lf 130307497681061) (lf 3293443)) (node (node (lf 88255274378863047984037892) (lf 7084360455804573614104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476249747652) (lf 130855172161606) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1117020816129425576) (lf 3178813))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 3288719405) (lf 9150485872852442087464) (lf 3288719405) (lf 3288719405)) (node (lf 16443416725) (lf 7674692308155511570480) (lf 16443416725) (lf 16443416725)) (lf 8121131061)) (node (node (lf 99516071190675) (lf 878304193461829676) (lf 99516071190675) (lf 99516071190675)) (node (lf 33539064504365) (lf 15972810803) (lf 33539064504365) (lf 33539064504365)) (lf 1135028616763637916) (lf 139104664527037)) (node (node (lf 10551960966121102983190) (lf 109964249792584) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 141300197630113) (lf 114360215797796) (lf 141300197630113) (lf 141300197630113)) (lf 9003074083391570215076) (lf 3424531)) (node (node (lf 8412490009117514285188) (lf 9297915703657241051164) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925339) (lf 140752387571806) (lf 1925339) (lf 1925339)) (lf 16040943843) (lf 3211591))) (node (node (node (lf 122891) (lf 756690508633669660) (lf 122891) (lf 122891)) (node (lf 97318457409704) (lf 954857685445673004) (lf 97318457409704) (lf 97318457409704)) (node (lf 16711868629) (lf 9445615774628938547260) (lf 16711868629) (lf 16711868629)) (lf 991351)) (node (node (lf 1253401) (lf 1026916381881040942) (lf 1253401) (lf 1253401)) (node (lf 139101174472891) (lf 130851414065166) (lf 139101174472891) (lf 139101174472891)) (lf 1144036915530088606) (lf 17249067247)) (node (node (lf 53328528793625) (lf 117657073090646) (lf 53328528793625) (lf 53328528793625)) (node (lf 125907571875973) (lf 103365904662576) (lf 125907571875973) (lf 125907571875973)) (lf 130857387704518) (lf 3293467)) (node (node (lf 128104984289445) (lf 837755299040804892) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906611405) (lf 7674737325460087685134) (lf 15906611405) (lf 15906611405)) (lf 9298226494919463764140) (lf 3178845)))) (node (node (node (node (lf 155659) (lf 3309933) (lf 155659) (lf 155659)) (node (lf 59926672416805) (lf 9371909845535072895004) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027423944) (lf 8191201133424225517600) (lf 14027423944) (lf 14027423944)) (lf 8657952817)) (node (node (lf 663585) (lf 1134992877333479452) (lf 663585) (lf 663585)) (node (lf 134153036538004) (lf 1144016568389992506) (lf 134153036538004) (lf 134153036538004)) (node (lf 6107586587) (lf 8560280156475442823248) (lf 6107586587) (lf 6107586587)) (lf 16980599003)) (node (node (lf 33537319477275) (lf 900827140340645946) (lf 33537319477275) (lf 33537319477275)) (node (lf 1581243) (lf 103364428267546) (lf 1581243) (lf 1581243)) (lf 55531981545509) (lf 141304359002361)) (node (node (lf 105563922071704) (lf 1135032463510175844) (lf 105563922071704) (lf 105563922071704)) (node (lf 7047028807) (lf 114362363281476) (lf 7047028807) (lf 7047028807)) (lf 66527500509225) (lf 3440943))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 61026049810471) (lf 7895981169550786134046) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544308438262509879316) (lf 8781532974780047196196) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1007733)) (node (node (lf 46731190509587) (lf 900827139132686376) (lf 46731190509587) (lf 46731190509587)) (node (lf 33539064422427) (lf 9150620998433449492552) (lf 33539064422427) (lf 33539064422427)) (lf 68725987057693) (lf 141304224768221)) (node (node (lf 121506840682645) (lf 105562445185088) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664571351072) (lf 114359947362336) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 130307766132901) (lf 3547567)) (node (node (lf 99517145063587) (lf 6862900449926877265948) (lf 99517145063587) (lf 99517145063587)) (node (lf 876623) (lf 127557308317776) (lf 876623) (lf 876623)) (lf 1925227) (lf 3375425))) (node (node (node (lf 581639) (lf 864774700667502616) (lf 581639) (lf 581639)) (node (lf 401455) (lf 9150620980841263448104) (lf 401455) (lf 401455)) (node (lf 134704470204565) (lf 8560181059691454447664) (lf 134704470204565) (lf 134704470204565)) (lf 7852564565)) (node (node (lf 117110136316053) (lf 107213927219244) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723570860077) (lf 87970459942926) (lf 68723570860077) (lf 68723570860077)) (lf 69825498701911) (lf 9445872513900345131196)) (node (node (lf 122606352326811) (lf 1117002671837872200) (lf 122606352326811) (lf 122606352326811)) (node (lf 1614019) (lf 140748495257636) (lf 1614019) (lf 1614019)) (lf 61029942616135) (lf 3227925)) (node (node (lf 3154452519) (lf 774704904257503260) (lf 3154452519) (lf 3154452519)) (node (lf 1679437) (lf 130857722298476) (lf 1679437) (lf 1679437)) (lf 8389501035) (lf 3162443))) (node (node (node (lf 1269899) (lf 878300893853155356) (lf 1269899) (lf 1269899)) (node (lf 434227) (lf 1135001672419639340) (lf 434227) (lf 434227)) (node (lf 16711868569) (lf 8560181070686570725444) (lf 16711868569) (lf 16711868569)) (lf 2039929)) (node (node (lf 10805780629) (lf 1135014320159031342) (lf 10805780629) (lf 10805780629)) (node (lf 103916399599773) (lf 90169885884436) (lf 103916399599773) (lf 103916399599773)) (lf 70925010329681) (lf 2105473)) (node (node (lf 35736342732825) (lf 1144031962425442390) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670170696942895236) (lf 120958090969136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 57731273498665) (lf 3178789)) (node (node (lf 15570641060) (lf 9371783744745506291740) (lf 15570641060) (lf 15570641060)) (node (lf 7449747535) (lf 8117288049742616723476) (lf 7449747535) (lf 7449747535)) (lf 8523735143) (lf 3162463)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 1144000075715575836) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151123) (lf 8560181050895361425440) (lf 5839151123) (lf 5839151123)) (lf 7315726385)) (node (node (lf 1812111379) (lf 878307491057238046) (lf 1812111379) (lf 1812111379)) (node (lf 319511) (lf 900825485033406528) (lf 319511) (lf 319511)) (node (lf 16846135515) (lf 8781695128555888640080) (lf 16846135515) (lf 16846135515)) (lf 17114816699)) (node (node (lf 51131384569883) (lf 1026927929907249210) (lf 51131384569883) (lf 51131384569883)) (node (lf 1532079) (lf 120956614574106) (lf 1532079) (lf 1532079)) (lf 57731139018789) (lf 1157564759124410560)) (node (node (lf 15167946915) (lf 1135033563021803622) (lf 15167946915) (lf 15167946915)) (node (lf 13490512069) (lf 129755526299716) (lf 13490512069) (lf 13490512069)) (lf 136904835915977) (lf 3473717))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702671) (lf 9150485867354883948574) (lf 11879702671) (lf 11879702671)) (node (lf 121510330785989) (lf 1044942872669356074) (lf 121510330785989) (lf 121510330785989)) (lf 2007251)) (node (node (lf 46732801155093) (lf 1026927928699289640) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107355) (lf 1144052852273938528) (lf 12685107355) (lf 12685107355)) (lf 105181121531399715726917660) (lf 139105067049149)) (node (node (lf 990895282853224602) (lf 1035935129564659776) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12953559201) (lf 129753110380576) (lf 12953559201) (lf 12953559201)) (lf 134706081079493) (lf 3227913)) (node (node (lf 125905692598437) (lf 9150296715071022415900) (lf 125905692598437) (lf 125905692598437)) (node (lf 876635) (lf 122060555403356) (lf 876635) (lf 876635)) (lf 7449960547) (lf 3547567))) (node (node (node (lf 13355835527) (lf 107212585041944) (lf 13355835527) (lf 13355835527)) (node (lf 401449) (lf 7084387488397454164012) (lf 401449) (lf 401449)) (node (lf 52232641372183) (lf 8781587024572645507120) (lf 52232641372183) (lf 52232641372183)) (lf 16712114405)) (node (node (lf 7822230220957885309074) (lf 1116987274916986924) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 68723839311917) (lf 103363622961166) (lf 68723839311917) (lf 68723839311917)) (lf 69825364418591) (lf 9445872510601273245884)) (node (node (lf 10671579279) (lf 116557561462868) (lf 10671579279) (lf 10671579279)) (node (lf 1613893) (lf 13288128554) (lf 1613893) (lf 1613893)) (lf 131407277777123) (lf 3375385)) (node (node (lf 6912598055) (lf 7822203199355556839452) (lf 6912598055) (lf 6912598055)) (node (lf 6241755205) (lf 720654008523685902) (lf 6241755205) (lf 6241755205)) (lf 68726792429613) (lf 3293515))) (node (node (node (lf 5301985295) (lf 900805696709787676) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286629) (lf 9150485876150976970798) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711753881) (lf 8560226106682844512324) (lf 16711753881) (lf 16711753881)) (lf 13872496543863466164280)) (node (node (lf 50031738707987) (lf 954870335466537012) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557138589) (lf 107762072190996) (lf 106115557138589) (lf 106115557138589)) (lf 70925010313249) (lf 70927023808577)) (node (node (lf 4362346521) (lf 126453166162016) (lf 4362346521) (lf 4362346521)) (node (lf 98530627489893313900199942) (lf 130853695766576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66527500755017) (lf 3309861)) (node (node (lf 90068884478223274941366282) (lf 9371810766343270563868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302181903) (lf 7674638252865355120666) (lf 5302181903) (lf 5302181903)) (lf 139654017663206) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 1062952877965025444) (lf 9371972895929856196636) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14698586323) (lf 9445669802431304302624) (lf 14698586323) (lf 14698586323)) (lf 8657903697)) (node (node (lf 82814444134824463330082835) (lf 1026907585788018718) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825639449) (lf 9372062987713613070400) (lf 3825639449) (lf 3825639449)) (lf 14967070875) (lf 68727731888189)) (node (node (lf 51131384569877) (lf 1135009370007896122) (lf 51131384569877) (lf 51131384569877)) (node (lf 2089135) (lf 130852219371546) (lf 2089135) (lf 2089135)) (lf 107598678076773038304280612) (lf 3162371)) (node (node (lf 55528894308389) (lf 1144050654123114616) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012103) (lf 120959567364166) (lf 15638012103) (lf 15638012103)) (lf 136904835899561) (lf 3359035))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 130853696299150) (lf 7822320299542938452008) (lf 130853696299150) (lf 130853696299150)) (node (lf 16443482325) (lf 1153049056546455594) (lf 16443482325) (lf 16443482325)) (lf 2007157)) (node (node (lf 83418980732527781374738436) (lf 1144006673658003496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738222026805) (lf 10737836064) (lf 35738222026805) (lf 35738222026805)) (lf 139103053717661) (lf 141304224653533)) (node (node (lf 18144022454287) (lf 1144019867797536832) (lf 18144022454287) (lf 18144022454287)) (node (lf 17248559265) (lf 96768029491236) (lf 17248559265) (lf 17248559265)) (lf 9003074085041039229124) (lf 3211535)) (node (node (lf 125906229502117) (lf 7379454319987958022172) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925325) (lf 140752253354076) (lf 1925325) (lf 1925325)) (lf 8255266859) (lf 3260741))) (node (node (node (lf 598041) (lf 1135014318682636312) (lf 598041) (lf 598041)) (node (lf 106114751783081) (lf 9371810775139363586092) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134471) (lf 8117450201319434911804) (lf 14430134471) (lf 14430134471)) (lf 16980549813)) (node (node (lf 2080579607) (lf 1144008872681259052) (lf 2080579607) (lf 2080579607)) (node (lf 95509714830349899919687708) (lf 120955809267726) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 139652943790294) (lf 14093889002893577470062)) (node (node (lf 1318945) (lf 1135023663659057236) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 15570108458) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1071984270166999238) (lf 3162395)) (node (node (lf 3825541157) (lf 8412526031313100505116) (lf 3825541157) (lf 3825541157)) (node (lf 14832771277) (lf 7305757407988951777294) (lf 14832771277) (lf 14832771277)) (lf 1135037413930598604) (lf 3490133))) (node (node (node (lf 95668115988618) (lf 963877533110681628) (lf 95668115988618) (lf 95668115988618)) (node (lf 93091568025198314593337380) (lf 7822284277342989189172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136353804779672) (lf 8707908145663846449220) (lf 136353804779672) (lf 136353804779672)) (lf 17249018089)) (node (node (lf 85232590957988797898440714) (lf 1026919680415924276) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103915996946589) (lf 122055723565076) (lf 103915996946589) (lf 103915996946589)) (lf 15504023779) (lf 8658067577)) (node (node (lf 88521357631641) (lf 138547794247776) (lf 88521357631641) (lf 88521357631641)) (node (lf 1035945575462789314) (lf 114361826410556) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7047258185) (lf 3522857)) (node (node (lf 1417261) (lf 9150485866255372320796) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 8560226083593100328986) (lf 1712209) (lf 1712209)) (lf 7449976937) (lf 3514795))))) (node (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 59926403964965) (lf 9371900838335818137628) (lf 59926403964965) (lf 59926403964965)) (node (lf 794705) (lf 999887084515049504) (lf 794705) (lf 794705)) (lf 7449944145)) (node (node (lf 5436088335) (lf 1035935127148740636) (lf 5436088335) (lf 5436088335)) (node (lf 134702322458773) (lf 900822186498523194) (lf 134702322458773) (lf 134702322458773)) (node (lf 8255152219) (lf 8707800060372300988486) (lf 8255152219) (lf 8255152219)) (lf 8523833403)) (node (node (lf 8043618172539877081226) (lf 1135014320561684532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298023808194401632412) (lf 87971265249306) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8634112179769926238370) (lf 8658034753)) (node (node (lf 864779649745649816) (lf 1117018061242564708) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 57729259987013) (lf 130854501072956) (lf 57729259987013) (lf 57729259987013)) (lf 8121032777) (lf 3309867))) (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 9372080982320913285148) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 8707709969688055742500) (lf 51132995624981) (lf 51132995624981)) (lf 13577299093589848621104)) (node (node (lf 1220629) (lf 864783496760524840) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 1144024264971386952) (lf 8120639529) (lf 8120639529)) (lf 68725987057749) (lf 68726792364093)) (node (node (lf 121506572230805) (lf 900827140743299136) (lf 121506572230805) (lf 121506572230805)) (node (lf 70922862534689) (lf 103364830920736) (lf 70922862534689) (lf 70922862534689)) (lf 125909316706469) (lf 3318163)) (node (node (lf 88255274414891845003001860) (lf 7822284261949826400280) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 745549) (lf 140750776959046) (lf 745549) (lf 745549)) (lf 1049465172316979368) (lf 3244349))) (node (node (node (lf 13221666949) (lf 125353654517827) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622121) (lf 1144006672785342504) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206597) (lf 7674728336952530599984) (lf 134705007206597) (lf 134705007206597)) (lf 8389566565)) (node (node (lf 99516339658901) (lf 878307491996762156) (lf 99516339658901) (lf 99516339658901)) (node (lf 33539064504349) (lf 17180917879) (lf 33539064504349) (lf 33539064504349)) (lf 9298154428528259072156) (lf 139104664395965)) (node (node (lf 10551960966121102950414) (lf 1026930675532202056) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1153027620096835744) (lf 127554355527716) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 9003074085041038983332) (lf 3490067)) (node (node (lf 8412526037914533249156) (lf 6641602571436743295004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794187) (lf 129757942218856) (lf 1794187) (lf 1794187)) (lf 16846282987) (lf 3227975))) (node (node (node (lf 221195) (lf 774704907143184412) (lf 221195) (lf 221195)) (node (lf 105564995961004) (lf 9298113870836938735660) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150809) (lf 8191246184813662093372) (lf 14430150809) (lf 14430150809)) (lf 1040503)) (node (node (lf 2214797333) (lf 1026927929101942830) (lf 2214797333) (lf 2214797333)) (node (lf 103916399665325) (lf 140747018862606) (lf 103916399665325) (lf 103916399665325)) (lf 53332690051153) (lf 17249067231)) (node (node (lf 4362346527) (lf 117660831187030) (lf 4362346527) (lf 4362346527)) (node (lf 8412670172896167502018) (lf 107763951239216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1908841) (lf 3326235)) (node (node (lf 11812544676) (lf 8412553052910864777244) (lf 11812544676) (lf 11812544676)) (node (lf 1062970472298815684) (lf 8191246159524894654478) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1135037413527748780) (lf 3195229)))) (node (node (node (node (lf 286739) (lf 3342701) (lf 286739) (lf 286739)) (node (lf 59927477755949) (lf 1026906483659112476) (lf 59927477755949) (lf 59927477755949)) (node (lf 1712332) (lf 8191237162221244547104) (lf 1712332) (lf 1712332)) (lf 7449747505)) (node (node (lf 663601) (lf 1135014318951071772) (lf 663601) (lf 663601)) (node (lf 134152566636692) (lf 8486529196882861523002) (lf 134152566636692) (lf 134152566636692)) (node (lf 8255135771) (lf 8781650092559614853200) (lf 8255135771) (lf 8255135771)) (lf 16980598971)) (node (node (lf 51129505521691) (lf 102263910301754) (lf 51129505521691) (lf 51129505521691)) (node (lf 1581231) (lf 107762474844186) (lf 1581231) (lf 1581231)) (lf 59930430971973) (lf 141304359002305)) (node (node (lf 2885984291) (lf 1144039659006836836) (lf 2885984291) (lf 2885984291)) (node (lf 5436416069) (lf 120959433146436) (lf 5436416069) (lf 5436416069)) (lf 136904835916005) (lf 3457327))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 61026049810447) (lf 774706003769131038) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832804051) (lf 8117504231320823922724) (lf 14832804051) (lf 14832804051)) (lf 111830139851395718072385586)) (node (node (lf 46732801122323) (lf 92368305651752) (lf 46732801122323) (lf 46732801122323)) (node (lf 67623924883483) (lf 1035953265466703968) (lf 67623924883483) (lf 67623924883483)) (lf 68725718556701) (lf 141304224768189)) (node (node (lf 121508719763613) (lf 107215269396544) (lf 121508719763613) (lf 121508719763613)) (node (lf 11806492703664571285536) (lf 120957017227296) (lf 11806492703664571285536) (lf 11806492703664571285536)) (lf 134705812644037) (lf 3383707)) (node (node (lf 99517413499043) (lf 7379409283991684235292) (lf 99517413499043) (lf 99517413499043)) (node (lf 647179) (lf 129756331606096) (lf 647179) (lf 647179)) (lf 7449976939) (lf 3408193))) (node (node (node (lf 1543626759) (lf 878307490654584856) (lf 1543626759) (lf 1543626759)) (node (lf 4362477613) (lf 6862999537914772619308) (lf 4362477613) (lf 4362477613)) (node (lf 9003002017000365523092) (lf 8781541988576371720240) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852564533)) (node (node (lf 117110136348821) (lf 1026915282369413164) (lf 117110136348821) (lf 117110136348821)) (node (lf 68723570860061) (lf 90169483231246) (lf 68723570860061) (lf 68723570860061)) (lf 53332690001951) (lf 9445872513900345000124)) (node (node (lf 10805829775) (lf 1135017070347386952) (lf 10805829775) (lf 10805829775)) (node (lf 1630403) (lf 11811553322) (lf 1630403) (lf 1630403)) (lf 57731273252903) (lf 3277077)) (node (node (lf 6912548903) (lf 8412490002516081475612) (lf 6912548903) (lf 6912548903)) (node (lf 5436448837) (lf 140753327095916) (lf 5436448837) (lf 5436448837)) (lf 8389501029) (lf 3195211))) (node (node (node (lf 1171471) (lf 837755301926486044) (lf 1171471) (lf 1171471)) (node (lf 483379) (lf 1144008871808598060) (lf 483379) (lf 483379)) (node (lf 16711852233) (lf 8781541999571487998020) (lf 16711852233) (lf 16711852233)) (lf 13872528070710259515496)) (node (node (lf 10738671764) (lf 1144021519413788718) (lf 10738671764) (lf 10738671764)) (node (lf 139100906021037) (lf 9932455956) (lf 139100906021037) (lf 139100906021037)) (lf 70925010329633) (lf 8658083965)) (node (node (lf 4362346525) (lf 1144031966183538774) (lf 4362346525) (lf 4362346525)) (node (lf 8412670172895966150788) (lf 122057602613296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8121032807) (lf 3195173)) (node (node (lf 15570698409) (lf 7822284264148849655836) (lf 15570698409) (lf 15570698409)) (node (lf 5436465167) (lf 8707583860102396117012) (lf 5436465167) (lf 5436465167)) (lf 7449927727) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 130304812916909) (lf 8486529180390187106332) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107586579) (lf 8191291205416773091360) (lf 6107586579) (lf 6107586579)) (lf 8657936465)) (node (node (lf 5570207763) (lf 954870333990141982) (lf 5570207763) (lf 5570207763)) (node (lf 11437512781245633052694) (lf 1116998268757999680) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 14832853147) (lf 8781713156148537688168) (lf 14832853147) (lf 14832853147)) (lf 16846250171)) (node (node (lf 33537319477269) (lf 1035935129162006586) (lf 33537319477269) (lf 33537319477269)) (node (lf 1532063) (lf 122056126218266) (lf 1532063) (lf 1532063)) (lf 59930162274341) (lf 141304291885248)) (node (node (lf 1351717) (lf 1144040758518464614) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 130855037943876) (lf 128106595147973) (lf 128106595147973)) (lf 136904835915945) (lf 3359031))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 16040468655) (lf 1144001175227203614) (lf 16040468655) (lf 16040468655)) (node (lf 121510330785941) (lf 1071964470836232234) (lf 121510330785941) (lf 121510330785941)) (lf 2056419)) (node (node (lf 46731190509573) (lf 1035935127954047016) (lf 46731190509573) (lf 46731190509573)) (node (lf 138001394393243) (lf 9150621013826612281444) (lf 138001394393243) (lf 138001394393243)) (lf 105181121517887267174711324) (lf 141304224719085)) (node (node (lf 990895282651873428) (lf 1116998270033264704) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17248559293) (lf 130852622024736) (lf 17248559293) (lf 17248559293)) (lf 134706081079461) (lf 3293449)) (node (node (lf 99517145063557) (lf 9371657643955939688476) (lf 99517145063557) (lf 99517145063557)) (node (lf 99740291233317385855844362) (lf 127558113624156) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 8255299691) (lf 3178821))) (node (node (node (lf 13288718471) (lf 1026904287253135384) (lf 13288718471) (lf 13288718471)) (node (lf 532529) (lf 9297996777246626889772) (lf 532529) (lf 532529)) (node (lf 12618104422856248672278) (lf 8707908134668730171440) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712114357)) (node (node (lf 7822230218758660702340) (lf 1116999921515298860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723839311901) (lf 107761669537806) (lf 68723839311901) (lf 68723839311901)) (lf 105785658228184424664186958) (lf 2089087)) (node (node (lf 122606218076303) (lf 116561319559252) (lf 122606218076303) (lf 122606218076303)) (node (lf 55531042054213) (lf 13959299114) (lf 55531042054213) (lf 55531042054213)) (lf 128108608643271) (lf 3424537)) (node (node (lf 1384489) (lf 7084360458003596869660) (lf 1384489) (lf 1384489)) (node (lf 7315497029) (lf 6936696425724523053070) (lf 7315497029) (lf 7315497029)) (lf 110016824868412175078228012) (lf 3342667))) (node (node (node (lf 81605370723245044522893318) (lf 900827138327379996) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 33538930286613) (lf 9150611976940543574062) (lf 33538930286613) (lf 33538930286613)) (node (lf 136353804878024) (lf 8707800059272789360708) (lf 136353804878024) (lf 136353804878024)) (lf 13872528070710259417144)) (node (node (lf 85231410240267290920763402) (lf 98965375418420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 139101174472885) (lf 108861583835156) (lf 139101174472885) (lf 139101174472885)) (lf 70925010214945) (lf 8658083937)) (node (node (lf 6509830169) (lf 126456924258400) (lf 6509830169) (lf 6509830169)) (node (lf 98531217785703672605851654) (lf 140749300564016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500754985) (lf 3326245)) (node (node (lf 90068884532267570048622602) (lf 900805693824106524) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 8560172040397571784730) (lf 7449862223) (lf 7449862223)) (lf 131407344877742) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (node (lf 129754184655012) (lf 9150620974244193681436) (lf 129754184655012) (lf 129754184655012)) (node (lf 14430134419) (lf 8191345248612301635616) (lf 14430134419) (lf 14430134419)) (lf 8657903665)) (node (node (lf 10403094675) (lf 1116979578335592478) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 954873078608461896) (lf 8120639541) (lf 8120639541)) (lf 14698569883) (lf 70926889492573)) (node (node (lf 88521223397525) (lf 1135014320964337722) (lf 88521223397525) (lf 88521223397525)) (node (lf 2089119) (lf 140747824168986) (lf 2089119) (lf 2089119)) (lf 130307766132963) (lf 3195139)) (node (node (lf 55528894341157) (lf 1144050657881211000) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 122059079008326) (lf 14027399365) (lf 14027399365)) (lf 128108474212521) (lf 3391803))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 900812290893873192) (lf 1450033) (lf 1450033)) (node (lf 14832803989) (lf 1071986461069115434) (lf 14832803989) (lf 14832803989)) (lf 8389599349)) (node (node (lf 83418980840616371656237074) (lf 1144021519011135528) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35738222026797) (lf 10738393120) (lf 35738222026797) (lf 35738222026797)) (lf 1135028616763703500) (lf 141304224653501)) (node (node (lf 52229017165851) (lf 1144021520621748288) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557105825) (lf 103365099356196) (lf 106115557105825) (lf 106115557105825)) (lf 9003074085041039229092) (lf 3260687)) (node (node (lf 125906229436549) (lf 8412471988117571960860) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679499) (lf 127558247841886) (lf 1679499) (lf 1679499)) (lf 16040960235) (lf 3293509))) (node (node (node (lf 598057) (lf 1143997877564981272) (lf 598057) (lf 598057)) (node (lf 106114751766697) (lf 900814489917128748) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967038151) (lf 8560172059089269456956) (lf 14967038151) (lf 14967038151)) (lf 16443547861)) (node (node (lf 5838675991) (lf 1144021519279570988) (lf 5838675991) (lf 5838675991)) (node (lf 95509714830349899919622172) (lf 122055320911886) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 122610177982622) (lf 14093889002893577470046)) (node (node (lf 2214846493) (lf 1135023667417153620) (lf 2214846493) (lf 2214846493)) (node (lf 97926681079912863791333380) (lf 15838576682) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130857454854370) (lf 3195163)) (node (node (lf 7046766629) (lf 9150395794262824747036) (lf 7046766629) (lf 7046766629)) (node (lf 15906513101) (lf 8191201123528620867598) (lf 15906513101) (lf 15906513101)) (lf 1135037413930598572) (lf 3359063))) (node (node (node (lf 783713206178758790) (lf 85771235885084) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 9298023803242437673012) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136353670561944) (lf 8781713136357328388164) (lf 136353670561944) (lf 136353670561944)) (lf 140754200461544)) (node (node (lf 6862900449933387776138) (lf 1026927929504596020) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100905971885) (lf 127553281785876) (lf 139100905971885) (lf 139100905971885)) (lf 15772459235) (lf 70926889590849)) (node (node (lf 106113677910173) (lf 138551552344160) (lf 106113677910173) (lf 106113677910173)) (node (lf 963880284776317062) (lf 120958896275516) (lf 963880284776317062) (lf 963880284776317062)) (lf 7047258153) (lf 3162411)) (node (node (lf 26941055131685) (lf 9298059818845317169180) (lf 26941055131685) (lf 26941055131685)) (node (lf 663629) (lf 9445669799132769419290) (lf 663629) (lf 663629)) (lf 8657952877) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p24624 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eda68ac4910989344e2e385c50c7501f6035807c92f325e415687850ec603ea644cc8b19120fdc6414c8b87da0fac6454d11825a1302682c3dd0815340601883ca99ff1ba42704cfd8c6618dc3694cfb8dc617e267cc6530da533ae1e58ce386a618ea630c2ad05bd30c627484b4984f0f742074c1b8892034a4bcc3af075a25e25f8c423096d1ea640887a8933b10ec2604997887e13023f3c8350fcd260633e871892f30ab40fb4975892213824b6c06d013e1b524b0c09f093a04024a8c5590bed250e097818c8ec720443b1493d8d5e1aec31d493781da24b622180d284c3084c13049218cfa1c6a48cc559072e0e02487c15109bd242602383e108920da2406c1cf0aa51fce3f9880c920701241b648f7878a137a341c6830cce1bbc2f886dc91ab031c14648cb81da06323ebc7d7076d1cd64118734918701b45a782ad161521be6718867877e103a167c2cf10de0b3443342cf859e0b6c461483b9a0a20ea45ec3c706221382159c26f0565226641e883a9123122c0a180f88f7320d43dc487f863e059c0bd88988f2720ac3c9479d907a1e7242fc06d05d6335a163c51f0c7505960b2885f109a059445e86530cfe165c01683c900560dcc28388dd058d059642681650cb224b41b9c59d0cfd0596426816510fe33ac2b383bf07920be42f0801905ee00ac0e482e505762244465837312f2240c4c3819f0ba2101c61843738e0a243c47b897104de19141b948cb91aa1c144654891909a059443f83bf0b4210241998ce290ff0efc1e482f90bc2006417b802b03920bec0f4833f081e229c43f8705119625c42e8857b178d21fe4bc88d51112261c0b884070ba2306a42dc45f09bd214e217863a86e7067c332829f19f10b1e344863b078e33fc6864165909a0b1c32e828b037206cc146806d19ae0f241e383bf0bc21b44366843f0d1213044c080c7025a0dcc45e891902ca216a1b9c3bf103616842048372858f21341e483c7005a00ac01482c7126e194c33f85a10b3a214c1df840910fe2242429c6530cfe165c34488530842116c68688dd863a17da448c019077e00b41b4806d19ae0f2401585e103921b3444886890dee23744c78951124224244b082c50ba20d5c6304937917a24b6496899d12f124b668888bd99fa24da448c3bf0792178448788f712e2232c0cf82c50ba2309a163c65b058e12f436786d10d1222444c08974912321341e483bf08de19fc2ce84090bc221fe1b9821b04be217e49e88bd12590dce0f28ce2858f196c0368cd7109a0f24016802b19f60dcc34486cf085e214c48c890311120b1c4bc83bf081e101c5be48538cfe165c2ce85070c750dce426802d004234044ba846f08e6119433f837f0b2e0dcc37b890f11ee21fc4298943058e02c45f84373804200b41bf8921121222444b6895110be265c16380b106e62fc2680c02900320344239897499f7344467e484d909a344c6808cfa9a272134688c31313031c144c04d0f823a2c5213fc26d04fd343634486ea8fb720e43ed4d0b975234260428adc9a0f0bdc44f4d05907a2092457c8af01d51dee40c877a9a071ec4414c82b10513406382884c99ff0c7c22d84de93031bc44c0472b8e5620ba67ec70519f71c1c4964cf98cea09f467bc791104d267618986f7133933d621f80d899e7044c583489f8cba0a320b2c979078e01b41898311133a138444f84d102ca3034678cbf3055a301a3d9c65d0d9d1cb639687b28eaf20ac3ab4cef814e03aa40dc6570cfd1cbe397881b0c5d249627e85608f2320e43c848bd8df22602457c75710561ec2453c6530cfd213642688a71179205e40c8816914f22bc3858313114d22f645e86f7115d2136426892512eb267437b8978927b1c2c37b893c924b25d423a8cef0dee2492677c05f12a125d602d885f0dee214a4b2c6890c752136189884c928725944ba83731285213649b884d0e16249602f805b128611d4429484d80be016c4928475109933b634486cb042e1b3a49bc9370e1625e2675c3bf0eb30e8c206472b8e561d6234ac6950c7533a60158019038e071417f822099cf2cf45a78ce5840e2dca158c26f0561338e035880990123386042808316d5337e5678cdd810a2d123efc83d0fbd336e076812d031933663de874f90221d3a36ac49702011b4636a86310da1335e34782b899ab196c3694cd3959a023456d479786620a5c3cb87ac8a8f140c2af45418a8218cc2a3465f8cbe14f2668c45f06fd202656d808f15a51eee404878d90461eea22cc66b08b108ce11982970f1a20ac3cd4381869e0e023c7c8190f1d01ee035807a999f13f42af41f580d207d2666c8330efd332e1a483d70a1e00f41af4cc990221faa663c3490a2e0d7a662c34907ae145c021835e8f0f196431d47278e4e1e1a661c5bf07953306021834906be06a465fc7bf0eeb1fcc3ba4cbd8b7e17823c0c8350f0132ee39d876c994f329c3c04cb9893a0f2a65bc4570c5e1f8465ac839103932ce3b687c390661f0a658c76f106a1cca3cbc83d0f2d32be1ef840c995b08542f0473b90661cea655c8330eb932a63af8ca7906a1cf23b8c8230ee1329625386490d511fee3fe87fa994709bc0f882bf056132862098456993f17cc2b24c9d8ad215fc5264c9b8ad213ec28e4aaf8af615bc5574c9985320af4195455389f6154a337c6650cdd) (q (ReplayFast.packedGroup 6 0x37ae1a7839d19a120ce04a88329bd30c5c08247ed80821fb2653c22f194d127e250849f1bc9379e0ab8d549bcb148c29a863a9bc733241db4de18876377e1ca836899d71ac46de8cea9bbb196429f4ddb87ee1d1a6ecc079063601ea6ebc4371b7937560ad807e9aff13ac6bf4dd3824e027c0824dd1892212fa6e1c36906d614846c041b1836200d2419c13f091603e23eec5b903e9123e1f18dc2891b0fcc419442d891a123c21687dd0c5d373e10a81c28fb7104c22b842d0fb61f826e6c0471b970f8c22183689b9301141454dc7869e330a6e2c45b0841112e1f286c30896131a65cc06d1971370e29c8cac9b83034433180d29b7f10fc06a4dbd8b8636ee2e0863a9b7319841484db7844e36d62a485f69aaf16e40c78d569b67350431d85c3079536c62dc879a8b0316044e14daf8a120d7a6d6c79b0fdd36ae1a683e3079515361f9854c9b5324942fb4da7808a034a6d2c45d084124b6023892c98cb0f8c6324da388e606326d0c0a10841351e01781c498cb14e463240db9a8e0a3206ac0db003603526cac3e50a6e14946ca4d9f829201fa6cec49f0c75366e0a7881e9b330f942ee8d338d861ac46a08d330c75365e1f285290a3e36566a084c509821ac442944a38b7e207c11c8151029217dc2fc85610d2618e42514cad8b7e32b249bc047126d1d4639387508fdb0f543f64d93885602f26c8c3e50d7a17726c7c51506bd1fb6215835c8f9f012429c836e858f14a4163451d8a3a1fb43e74d8d8e1a1b3a6c5c44306dd362605480609aef0f8c6bb4d878ec60eda6c2c48b0fae1d9c07c4d838b8617046c0c431088218ea6bfc4830965153628a83870a9935f63e187b69af714541c8835e8a9b0d7c2a687b70f860dda6bcc52d0bc135de29c85e09aeb196c3674d738f861cc26b8c3e30a5617826b7c6e309b935b60768d3c9ad7025408980f886c7145c04a83d70692019c2d9818f076e1f5c3e687630eee1e3407c81a901720d8a6b4c09501f1329e03b8ca703e9359e0c781f49acb15641be4d638f6e12243a34d6188be0df26afc5b31abb063c39487d69ab707d43c487d69ab30d140c54d57845e07d26aac23500f9354e24187d699cb122407d4ca1887218ea645c69f096d32261a282689123011c1b74819823e2062229c5270a7618ea213c42b06c510662138453012e106241ec6550b1e13f429f48399956122407e80110e8d20de2448835812a03f2419c54d06ed20ae04f810090470f84023844906dd208611c807a903f08e403e481d80aa01fa40cc09f01a520362ac83809003015403c47ff83ca09aa3fec06711211ed6334880c8dbf07fc67241f380d207ca0fcc06903f1154e334855286bb0d241ae41fb80d207ea0fbc06903ed0d861a4836086c70d241b1435b86920d6a1afc34906bd115e33584568ce719ac65046658cca19ca33bc6650ced19c633286708ceb199433a46678cce1b7a36ec6670db903de03380f681fb019c07e40fb80ce03ea1bbc34b06ed03e603380f884fb09b413e428184da0a0203bc06500ed0dd61a583748f5732241f48c8a8efb1ed43be475b8f6a1d6a14bc82b052d0276415809c8e531eac39447898f561e223bbc7ab0eed1d9e3d587668ea71eac3a947418f561d023cdc8350f351c7e41a871e8edf20d43b747438ffa1d0a3eec7fd0fb91fb640c88008fb320e440e472390721c8a3eac839106d1f4e41c87fe8f3f20e43cf4769907a1da2390c8230e411f1e41187c68e8f20cc3a3471d90661c723e8c8330fd918be410862e8f9f207c31744198fb210621dbc7d3076d1f363e883b68f371f3c1db47998faa0eda3a3c7cd076d0a5e3cd82968e8b1e6414b409d8e8a02723a1c74701391c8e3a1809c802b1c8c00a471f8e3e0052394c72900291c9639280148e431c8400a471d8e3a0052481c34d120535462c789248dab01b436a410380da040a07fc06d01fd04160368104820f01b40834ccb8722332a1bec34f06f901fe035807e820301b4080442186a210821b4c34d06d10dfe1a7837e8a0f0d4c2834367869a0d9a1b7c34d06dd0db61a6836c86d70d341b5407980d601e2484c34d1aa120461a6890882cb1bb40b247f190221fc26a8c04907c2111c29d836e9a8312546a0499d87c226726a7c33903113536290852f0c75352e1f0834d08760dba6a4c2390bed351e02281c49a8b0ce411b82688e731eac39c4cb5869a0f8421d804906d125e635384b4875f0a5c3178cb50f31072e1d783ab12f1070e0e5801d0385350e32c86d29a83124c31d4c8999120fc41f98c8e9a3f347c5964d3f8e4e1d9267cc71719f21c6269ec67d08fd1d7e41a875e9a7716ac2d484fd0ac934e62d284690b4d34de1a683db06d13486035849d02ae348269acb27161a043c5bf4d3386a20f2a632c34d00920daa62ecc5d0d3e31924b0c06d12c134c6497893f0de624e23f5c7eb10221ef2697c4910981265e1ee89969a4334840804d2d976a045458b4d17874610423bfcd170efd34ae1dd840e9a531b9411d85f89a4f349c086811b1629349e5978115160d349627a84b4987709cc06b475d8eba02f44198748932f12444cb48059056201240ec81d0c5d2ffe5ff82ad1875348e01281c49a43008c03c476b8ffa1daa68fc10d162534761568b568e9720d43a54d1b81ca062a3a6c8230e9934663ae8d179066) (ReplayFast.packedGroup 6 0x17724bec2b90c620a2a4aac663019e0a3243cc87912fa12bc4aa4ebd8d7e178a4aec06d0266257409b4ebb8d92178a4aec0c7078e0efc097828d1c6e198c25f487990f212a4256895c90f321e4253888c9d731e343e64eb78732104275ac6e702a61382759c7410fe932a60a187fd1952399a758c6c70c75390e2dc8e429d5f1ab431d4ead80aa20041bf813b08a213624d3c45f134d397e1e88e5e9073019c15685b910713a9e11c8e3a9a47005c6914d7389fa15724a1cd7300c10ece19f894287630ec400883b31d4e0ab4755c7651d531c9c0fc4ea7855a045407e4ea585060702751c12512c10c2e09583430615389e29b85250c7534061dd8e26998f0be436845b78ab60e0215bc06d09420adc680451d8b5e16dc28e47f380ce16cc10482ad076e1e643b1872701fa003c72643098086331c3df87270fe6145c1eb818f040e16cc6608e4d0bae09cc155869b061125e608d84eb09060f644bc4e1182763842727c03d071e393a743c3a108763a1a731c4511cc53a8602683769d3f0d743f584b09d3b0cf40c54e9b8a5a177a74cc14910013a5e1dd840a8147028c2104e958732102a749c151100133461a7839519a13a4635f85de9d1f12446e7c3e51b9d19ce07186729b930a7c332447d8cfa11f253ec0d5013e195c6e480d293af0c7c08349a7892213724d2c46108ed268e4eb89a3016602c453e49a39346269405c89a69d1b01541bf47db89aa038c3ed4e8b833606741714d019a020412140ccf7050127be1fa837493af268c4eb80b513dd3a2604a87fc9d0f0f841b34e6d8c861992531c45314c301241b74a5b9cda29142b78a4294af29842bd8a6294ab0f5c1e78bae94a72c241048b1a94a3101c2028a5e949f293c52d8a53057a295a527ca4f14aa0b245284a4f85860b4c5274e7b819a39ea635c39318d53a160978e838d82130a740c775034139fe1af8cbf997e06aa73ec51f1a8139ee331828e9cd739ac5b24e7996e62b8c0448bae8417082c5a44e77968e145c5e34e75975a0f3c5c94e73887a3502738c4cd0ce5091e12381cd0f2d399e02983f500ed31ae1c8838d18d539967338e64967f08341078b3e9bdf19146f74e6f90522052736c5890ae62ab2526c5710b0e162c5264e6b84222cf2734c04501a1399e2c3858b0afa292a732ce650afe16245554e65948a15ec5204e638276137a730c7b90fd9397e24183eb0f3537d60348df48993014c1bb44c389860eec2644e5d999212e272dc105062e040272cc6d909b5395e19f826686eb014c1ba4d6b893a053426f4837906e030416484b6839712246b540758fd612da039c07500e6072a72ac3430319394e1ae87eb096539460a581009c9f0f3c1ae4e4d8b6607e2725c04d06e919be2458d688bcf190433745df8bbe0ef42f34e49893a040a345c68b0d1a0f2a6e5c047072a372a723c23b1c8b053c03e4e43845207da720c48307a21e6271fc34d07c20f2a33ac6450ce938f634382b28c93192425786a89c77015403d4e398602235271bc65d11a938d671a8a45148615ac5204e359c6a160c2bb8aa89c6b2ab42b68aaa9c671bfc15286651a060cb2718c67d08f538b62df85e29863120c6184da189220f2a5eec0491b411d161a58744806f2df401b835517ba0e92715c4211b7537a647b831f09b906460c881d503e92f760468bdc8f2b1dec3ca482b9bd220aa5eecb6517ba2dec1c1804d1c56021456a8b51164e2dfc7168af301da366c5c3860b17120d14717c14f031538b603483cf06921fb43db87c306ea11446cd8b870b721d1c240848909062c345c0815709bd38ae0428ad5164e38ac5c28d9b170e388c3058b889c5718046cd8b869c53124426f4e27878a1782712c123092e1302711c3450cfa1af438d4e21878a1302650c42f087a36f2226c44d1941387e1db8cc90961387608f814d1055386e0a481849b77179c2f0868b1b7538660f28e17842a09aa70ac15100f100de01b83a116f13846113807c888f0d140c644358b86170422384350c7536161a2826a987702542448d5e901f1ddc4074745891a16bc6fd44a38e461d121b2c6e309c500de1d2838316fa128c00b8037008e01241b28b6515e62d4459f818f1706077c0348b7b009a0d2c61d808515aa20846c24c3b970607f41038b85197a181c5c3476f8ede1c7c0d380911875128e70884a29b9f1af425f4da98a72373a6d0c5391a95128e2518b829b1314e410a836f1b061782251cb7d1c1e0e945938b65170a181c5c3808509462b526c2cb87091a1f143e5876f0e3e1ce46c481a0894701ac2514bdd87de2f72634c18f0349128e2df8c691b56352c2514c698b7e08e46d44c679b42344a621c4890f35302e04a8d8497bb0fa41f583ed181631a46218bdd18ce054440f4e1382a21382708c08d16f9383e5be861317051dfe021877f198f0f5c6634e0d8b7e17e24b0c15712c137de3308df69c17361c07e4e099b5a1362703c44307420da26f9c0670b661f5c3b387891be5381665f81a49b630fcc6d84e039afa0d7a6f9cdf301f1380624d84991bc937fe24d83ca9bfb16cc3a34dfb8f8e1f326fcc81b08f537de0de828a9beb16cc3cd4ddf8886377a6f9c00f03e937c61ea842b0fda1fac6bf4def853e19c23a4c77f06bd1cc638e87310e9201840cc80ba9bdb1314260865b0d1618ea406c39d1019))) (q (ReplayFast.packedGroup 6 0x125c091899c85cf0f8c3e742d787c23782161ce0506bd0abe1c483748553117c23c427b87b60e7c206426d8906376a128c38d0919093e76a8cf71bdd093603382ad0b72382a123c09f01fd090e2a183e30a7d05ce18c8313060d05b6036816b9a4e34d20b0c4cf0ce503ce33180cd0519018e063895c80a307542f78552809f19042c1802b854e19c2014c06d00521bb4015898b00a20aec66b891300c6233c15f82c5059624c447e88830e22013c4aa8e37130e21044ac885710520aa4736406380a20aec015898b00521bb403189310e22261c0278841105203cc4598ebf1d9223f2079c2a70b1219da027c06d0056262c02882bb19ae013c48940638056262c02882bb00da335c48982bd11fa0b044418e3710ae3afc76240518056262c01486ed01e624c40288161131e0c643868913130e018c15287b10f5a20a43ce86650c5a191447e82ff119e328c18e88e482c300a4015898b00a21afc079893102d6244c177885f05e2220c18b889d02c206245eb416b81e624c401480510dda018c3d68899052e05ac4728ed709a225c20b5c68700521bb4079893100a2018c3d688990be21b72028c02b131601b466b891300a20932058c5e90db90146079893100da00ac4c58cd7122600a4376823f00a21ec43d68829113225c40b5898f0d0e0a5c36e84d1113a0c6c058416b8056262c01486ed07920efc3868689130e0a9433286770c7a1914321858911fa2564459828d1d7e10fc2f08cd482c710fc14640f38056262c014806b0e1e25c44c780f31226058c0b58345009e0c4445e883f113a1e7c2688e3d17be04f4606416b82c600ac4c580f3049a244a0b1c0290056262c1a082f90d7e0bdc12740f380da0b9466b40b18be22392031c9710056262c01486ed00c602c4196829911fa0bfc12888ce816300ac4c5817301e6220c47283030486233a031c02b131600a43768c99065e23f44b8830102e6220a028c0290dda0cac15282a3130e018c42b404f8056262c01486ed0e1e0c444b8898f00a22272015c02b009e0c4c498404f80560c64489868504de00a437682c312e202c4472816310ae0a8c0bc832d1c661eb43d789870f3a1f5433e804f19463294467895910de119410989690cd6037c12381ed1165058e4b8802b0632244c1618163130e38cc0b5831f1139058e4b8869b00520f1c1df8019004219f4239846d08ea0dbc4ac84bf06fe251c20484a7080231c46408387191902c64b8869b078e0efc00c80210162058c42b847308da11d41b78959097e0dfc4a38409094e100463883891901058e4b880f3005600a4058831912260b0c34286ed05460cb43d787d5194a2564237805d128d03ce0b58ed6816300ac18c89130586261c43f8e32809f25c4015831912260b0c34280290dda0efc031885702f20cb43d787d5194a2564237804e80c725c41df8475009f251c204840116f900ae015869b0e2e00a2015c30f11ca263c34d83c9077e089c2fc85dd0be21a0c421878f005621bc12f88cf061a174c48981f1187d00ae01488b3049207344378231068a0c3448981f117a6233a014c02902ca262c01586ef131d00ae4378029109a00ac18788e50632244c0b2898b07920efc12f88cf0bca174c0f88b5e805700a40b2898b0e0624c2014c06b15ce00a40418b76805303cc467802904262e2407988cf0052084c11f806d005606cc459804f12260bbc18682b9062e262c4988631113a0b5c150828d1106029c063885701ba058c457404f96c60ab4027402996c603cc467806d00520aec058893117aa23f4031806d12f902c60148b6300da0c34031c913055a2c7a014c0f3119e00a44988b89042e3b4a014c0f3119e00a447e806311060bf45c44063809e00a447e8b6301e6233c03187b10f5e1d5c3ea8b8905fe0b9c4c58913055e19244ac8663016238cc4c3847308ca0a3c42b8969014e0a8c73d40b182da3112031c23f02de0cba027c06d163d00a60368b1f047e0a6419587af0faa1ec4414879304da2d8c07988cf108e018c0358b8915ce2b1c5a68217009e2f3c014888305da0c0c489898b055e192c354827f07b2122404a803f1abe0fbc4338bb280530424014827f1b9202e4058898712b211cc42b402984e6006401486450ca209ec4c38959160a034623980d09cf7037c075402b8056006447e81c717aa097c49840f396c607f41e483bf0bc239ec5a68bcf005600640fe81c900da08245c48b1f0ba6262c42f83011226220c0f880f311ca3b5e18d889c9cf7081c5e74bd5857a2f525ebc8cf1d9e2f5a622ce7b10ad230e3ba8724849b09341df8971081e101c4618c449dab191413e4ed18cba0a2a5ebc02b003207245904bd585a6244c177898a849f00ac00c88cf0392093c6734133818e04ca5e9c02b00323b4c0e382f30442096c4728bd3062222725e9c30d122601c4768806d00d62f545eb82ad17a53b4e10f833304453b460b489709d9f2c8c766c20716693b2e0428ad49d9319146e44ec580b622ca126c24d04ae3b12763c3150bf1093e122824f1d8b2394187893099db194c67642ef80da0bbc66b4ec391321b7261dc03f187507ce6668cab03ee07cc1da800f01f938ce31f8e32983700640148c1a852f1a1c33340518d0e1344333404f809e014414b48af915e0cc2760c65705153afe1e483bf0366088c14586610cba) (q (ReplayFast.packedGroup 6 0x4ec68d80bc80b3085469a40078342001c02c80ba9b771af45fd4d3583ca14b469a8e9a981b0e7415444f7971213dc2768c0c994736ec0508e2a875b0f9410b81310d92328c6228f4719ee170c79f8e2687570eac1d680fd81fa003c0fc4f57842e177c3628dba9a2312446884f55874632ba7a9c12b067e06327a8c6a318613d3e35e87169e9b085c7484f4b846e17da7a4c3c5098d3d1e3648ca3188a33dc2e0844b0a853c9e0958f269c5734047154f458a5a25527a1c6ab0c753d0607680d49e7f10dc2634e5987f6122c0a18e5899ff0994187826a82b3056467f4e5d8a92397279ec3130bf13cee1a0826a8fff0d043ff4f3986be0d742848423008a084c14181311ce53cde0ef8c689e6b0f743ac47af8f5e0c5c6a34f338f2e0b8a798c2ad1c9a003c07b4f2f868a099a796c235131d293608f809f14993cae28b87ba84c30cfc1304f29829a216a793c33f11953c961fc87469e4707947894f218f7a1d3c0614f1f82a6137a78ec2271ccd358e6b187ec9e3704b477f4e4581da04b421f8e451dfd3c6607283b292ab084c4aa4f13867e3c4a78bc6e50e2d3c5656381069e27084c1354f118a6219740e14f0f8ab23c3611b86e50bf53c2e1dc840e90a710f44294f098d3e3492094c49702521312783c67d0b5536c61418db0866f0cdc37387189e0b05240c4462d89d618b2781c2ad03e53a0e0988e82885b12242164f018246369a77fc43f09853bf618681889df71c8c3174ef9802e035a77bc0ed025a130c0c388b301a93b6e076843f1db53bd61f88bd69de7180c30a8c949de30d4c0c980349ddf19642a2483b90761b7270ec67d1c3916d609784c28a3b16d428e4eed8a2a0b0a775c05d01793ba61fb8bd69dcf124467f4e43855a390a76ecedd16d62ebc76f860317613b965ea8b569dbf391c6c547eb8fda1fac76f4ee388a21f1c5ef4ee188e2063276fc4890856044c2594229845216e40c78d5a98e314540ff8c709dbb023c5b98d8b0c02391c5ba4dfd80d237f276dc12d01a53b660768ed782560a0c06a4ed58d4e045425a4ed3884611447184ec581e60a3432e84c29d771fb457f4e459da203523ddc3d706be1eec2eb4d938b5e0fcc3a34cb78852109465b4cd98fda33646c94d8b9c8a362a756c39d1d5910ce2198eba9cbb089c2fd46979cba1ef215cc69705713afe08682ad16993aee05088dc9d4b19f42d24db59b6a3a825eac06917a939ee22d8d6e9ce7036401781c89c8b023c0468b248f6b1f6440187b48eff1dfc7034e4180ce122c6d684d89817019c6054e3d8a2e0b0a71cc48b049938de169824e9c6706cc17e82889c3b1b8c38c4d8f8086363a705c1250209382609884c09c0f16cc1038d669c0b122408a87f29be3184c3008c58992f12246d9460f8c1e188464b4de1847620726c9c10f007a039c04a8d92960b055c58281069ad3042c6b4480f8b6631a440785d69bbf0c642704c878712321a6edc0690b66063c3a3876d0351374e141830492f30dd43f289789b9309cc0614dc5892e131a3aec0e70802042c04a875c89b304fc24584d89b87019c2458d87080136ce08687f29b63027c0928e689b4f125c0814d9d890613ac7044d8b965a022c5b54bd780ce2f5a4c3c49d130d35ee1138e3a9af30e3c5d6838717351b1e6a784c10d8e35026a7c4c51ce6130a6a3c4971ba506fe11a807d0622099a0d8c1bf036134d60e18d0704d5349e00d8d469a3304e44c381349a2b01fc011810699ef0eec1e285e299c701546ec414f846a053c03f4cd78fda34640e54cbb867e0d145c44ca5846a3912651c217191b1b242ef4c818a2a31c60c782c2988b085c44147dd831e1f7261fc3e51b652fee1f285dd078a12fa5efc3f31c952f5e245874697ab120c2dc8dda97a701344374b638912120c5fd4b4d891604fc07d4b1f82ae01e236ac12302921b54582c02300f12b1e2508d9c94b705543d74a4d81da369a4c7c15100f9262e00f80330381261e04f810692fb198414546318c6218dc2a14971847216fc2fc896d863e01f24b4c683034125761f286c9025e34524acc6590a85255614181c28587010c1614839822a20e24a3c3a11b8505ce686817292630fac720491380d236c22a6c0430a9910661a58418855f0fd4157424f853e093a43cc10910f10ec600983b091fb293452d4743807635ea138c2151af10276138809c8e4709c43a145c984e21c8a213c041084d141628285c880a315a402844c987ea1322472c0471c0d19d614f867491bb12646e248cf808e377a3dac56d0f6922f617a895491670bdc76848af8cba38e21b9c65506e522762dc81f891070f9475d40db81b6070a43fc383082121be1c3848c90cf0e241af485f892e048c2624857900e175a426c48309b1172634b85c8908f13a472c4841823e052c123830d030d20fe330853c906723742fa47d58f6e0d7a3e7c14b1a9d1ec60228ea4802b1d3c00a47af824e25b23cec4951bc91e4e1f4838b1d411e3e24b8129098d1d5e08c8df08e8b048415a814b01fd04060a6849d02420402354c3dd1d291a161c28cc48d071dc43c1467387be103a332c0c50069194622f839d1ac9192602a880c8c5b120c25a453f80aa37aa204c35119c51006085883287b732ec63443758696120c1f88746865b0e343a2432b808e362a17cc49d1c390bc62958e8685df) (ReplayFast.packedGroup 6 0x1afc7c547dd879e2bac1c28601166a1e9c3f08b2f0fba23763058b388fbb1e743ee85091ebe2c9a3f0c601166a0f3c021860b08561fb459c87bf0f7a1dd43a787dd164e09e408e80c300b606823eecf4d1e7614240eb82c28f4f063c591479d8d7a0f945fd8ca10bb902be05786db968a023459043598aa2360c6b840af86b202bc04686db0f1f181c5994751964e081459146db811a1b6c391c60116691b6e57585510b9210ec5938139165e09e408e86da8bcf10ec35e8dcf17f6124c3ce43378d7a177a057c0af165909460268250815f00ec026835915f2039c2468bad0e462ea42f385c9175e3dbc2e48baf0e9217245d783d9015e108c33e8751066e2eaa3a8c119069635fc77287e4815f19f41a085c9175e0f642d783a107e60d2c3a885090a4202bc5d5862f0e3611dc20f893c815f2d5c24183d902320fcc1a5806917aa376c6af87e5015e35fa3a8c36d002e01e40ad81551756370c58945e79ed62be45be827902722ea408c8bad138e179c5d986a3064a0b8c3d3874d018617fc2118551175d179e57c8b7d04f204e45d48119175a08fc376867d0512277c3a88baf0c5614ac40a89dd1052179a3a8c5cb04451c8e1d0843b0aa22ebc39187498bfe2eca39ac13f0802122c7b447238cfa03bc23f46db87420a2420289d88d3b006c46e462f91ba24f438d45c987c614ac2a884311ead15461f183a1094714ac1b34415831e381c7268227055634521d3c08d16510d66594808d17190c9e04a82ad0e421e0c7bd42e5840a3e6200acb8d128600541d38baf08ae2d5c10b8f6317522cb41c4804307e60d2c03485b905ca122408787470f6e1f941af85091e9a177c1ac8bb285cb063c2dc8069042e01347b18ba915862b045968389014e010c1f9834b0bd22c4c04f812512c22eac275848317aa244c3e687b70f8a1c841af8ea117be038420a87230a12146428685511e9a177c680862f094605cc5d98e0b0db60c9c1728a9a89471054251445796fa2ea47b18b2d014e0fcc1a58b571ed601a42dc87310f6e115c24482ad0fae1e247bd44578712010c1ae842506be143428c818f0b7201a45618ac107e60d2c58984570f061f347bd848109062eac1558b0488af01a408d804d06961f1c3908bdf01c2172439187e10c5e115c34e862c8e632d5c2dc80691ed62df45d483f3069633345ea874710723dec5d584811626105e15581571a3225821d3c015171a250c035822d175e06a47a3422d965a08b41d383891ed62d5c5be87af1626347c1568f7b0f061e143e3876317be03ec5a68451027638a45d5422d814e2df45618ac1009a0e2402183f306962d5c7b580690b72063c398835f0e920b0c3df87b7045a077439387c30e3a1d1c7bd8bdf01ea105c07084a28e6316e403480a715862b041c4804307e60d2c28c850d0f5e2c4c1568f7b0f061c9c3c68799085a0d720d4c6c90262085c1f28c8d188a33dc28f85290786131c21b8c3e802b2e344a18015175e06a410b81be86b31a6c69241a9965a2df41c4804315f22ea4073811704f210ac79087ec802b2e344a18baf002a2cb4364821707ca01341c48043069601ac5ab8069031e2be4073848d175a32346228cf70a12147c29483c3187e06a41d3873506b22c4c04a810b0e611cd60c78069009a010c1a587351626025439087610f0635a470887dc8e6b1b241f28359885e1e3a0d4c04d07120d2c1af87b70f861c745ef809108a23cfa00acb2d16fa0134021834b16ae01a40c7820515f2039c08b8279002a025458984970e6a0d640d4876d199a3dfa1acc27900860d647c8875101851cd65ab8af90696010c0268b7d00d2063c0738015012a2c4c24b8279022e08141f2838919823e443c187850e6a1d343d480610186108c6e78bb3097e0c9434d8e8a9f2308147bfcf7b05563e4200ac0151efd3e460488155020d3bee0708efa9ee30aac0ab89869287250c7b88f9316893dc64a183f31ee20e247ca8f9119893e661568f7a9ee3250c1f98389198a1edc3e18ea10bde3dc2196c04d07e60cb27cbcd1716653e566658d7d17a53e4e0268d17168e21bc6be8cca9f231edc3e18ea10bde1dfc7c7cd1716b93e3600781fa9f170d0438d49439f162e32246c38d009a077c4a1848c9f17345c7c4c5fd1725271e14489c698770f640348c3a9f0f0a9c0f1462d97aa1f9431647a18f420aca26cc4d908013e1669f88349f070f4c5c644d989b21fd63b387f49efb3df45a04f81918206744684f7f807e045c13c80ba9efb081c5a94f7b831e2272755c48b02220ab40c785b9040a3aac41a4f7984f206a27bbc20718d13cc61048f309eeb16cc5b04f738efe2d827b8c77f16ad3dbe1038b569edb2d541028b7a9ed72d5c1028b7c9ed31d7c3f784da8e93010c3a487dc9ecf2cc42418b2e9ecb13cc2738b308eaf2cb457c8bab0eae2ea27b1c3cf07aa2ea27b0c61d17a1363e5c1810d166532fe6c78515197d3d7e13c8cc082530f940944f47842e04c47a34f5d92fa3b442ef4f3b842e3cea094c6c902513ac635a8eb089ef13dc5be4f5b820e04da7acc4370142034a739c283008a39ca07bc0f701f6003c1da81f899cb01c467242fd85fa035a465c12b11953cfe21784209d07124442d4e7386be0d7428484231ce538ae21f8e8285530e641544e27891212da69ac7ed0f7a1d3c2158cd7012a)))) (q (q (ReplayFast.packedGroup 6 0x115c00a8025014e10e459a837103522cbc1bb8b210f4e2ca41e7803d157a2afc593838b009a0fcc1a585051c9e0d7c272842d08461424583809f082e1ccc24281d700c205547ae80e51df201e2282c7bf0f6e1c9c41c8bd5113a2c1c7b88b3089cb115c00a8025014e10e459a837103520ddc59087a716520f3c01e8abd157e2c9c1c583f306960d7c2168509160e105c24282590903055403e441786961e04489889d0902105c7b344858f8a1e4c30585491d4a2ce21bbc5e9008a085429681e5038a064c2b28ea511b906a622b8015004a01ac1bb81a916690dde22b8439002a0094035838b014e0fcc1a583710bd22c9c55f8abd166a2ca4591837716421ebc2168b0688af180421cc015165910562948e7c86ef0f940f2821504e214b474d83c3078a17046938f11187e10dc21085651a710056046801486c3011c22183a106d902761028d66802b2d5c04e8015004a0ddc1b083e3008e01a4026834b168a00ec0c7841508722eb419581df04a2123428487c501ca110c3b7443987c6011c295836f08723d5a20ac025002a02741bb8b4506c20f8c7b5832b007614242958bad04a232cc79b4377971a07de29c83e30655027600a802503ee10541b08baf168a17f45d682ed17520f642fe8bad040e063c01d804700d201341a5809d0706017c221836d0a1214847bb880f0eda1a7c5ea871d17662eac04883410cfa18ba04ec04d0076081c1ec84570f8a063c15d85b900d2029c1f9834b17be0ddc66687470e3a3dec24284870912038404e87a086ef013401d820707b2115c3e283f306ee15242fe8bad0eda17fc5d9804708860e8433e836d0b5214240eb8f7688af063c034834b0f02244c38f8f7b0902122404882ab1c162c4a20ac069171a2ebc20a8ba907b2115c5d6832d090612245d58ea31625115e0f2853312a91056098844910460f8429386c683ef009400a81f706c2011c5be85b9175e2d141048415070620445d484430d4e0f641b687310a12215a20ac5fd175a2df4104802507e60d2c22b8ba902361a9c1ec862d192e2eac5898157093a261c20a83190f063b8c2724457804a0bb61d0881083ef005401281f705d90eb60f285331e0d0bb65be83f306962ebc5d483d9192e1a9c08d8b130c5a1f845d541f7971a2ebc41185330ead00560468014824b1a8c25a401596ae02340fb8355004a049400a8b44824b16e403483ad05da3d8c1f38213175200f41c483f306962eb412887c50f721e6c7398489024a2c4a1f3c1e51e890bb65d782131f2a0bb45d643ad84260d541f386c91d360eb21f3c03d0712295479c87b70f862f4c0988283042601145d681e50f6200bc67a41f7804a07dc1f3808d08ad10b610283cf0b7201a401e842c88af115c5a243e7811a2df401281f70b7201a41f9834b1ec62ea408d852507ce14145d587e116260ab42448799076e09343938763001e03ec70881fa8fc3055c24e8ddf130d14161a584830c5a244c34d87c51d362f4c5d643e79752046c7b180450b7200f41c4835507e60d2c2f4806b175e0f9c7ca82090d4e325c5d6862d0f762c4c0f28bab0a12055c24e81c5130e00cc28283ca8a4b2df45d4811b1ec60fcc1a58215175e1a9c3168bab192e379c58941f7811a07da216c2ad1ef61e0c393878d0f32393c216835e845b348c11a8dd483ef07dc012822d168907de5be8525004a01ac0fb8a550f5e2c4c68f82ad0fc229541e6838906aa2d343b087c717a62f7c73a845103ca3a6c2968f11087e328a0fbc1f716fa009452d8d1f14b62df42dc806907e60d2c0358baf16260ab43a487e1975612441f2843f086637443618cea83ef2df410481f68a4b023429247498916361c5a645258a4a2ebc10a8b4506aa0052292c1fd0b96088c04681f79f2a0f5c01283f306962df45d681e514b62c4c68f8db309162eac0fb822702b601f20fbc2ad07123e545d683d70b7200f41f981f703e61e0c3db87c70bfe0d7c7508bb30a12152475245198a123d3225cc7b71b5d10b628c850d08590c9e0c78069064d0d8600a8c28815f3c841ae4025815e1f845968af901ce013401c8025175a0e3412887c50f961d2c3dc873900c2075c1b08ba902321fb45c6874905ce25846d443618fc200945d6838d15f22cb40738039009a09443e5873900c2075c0578bad04a21f143dc838d097214243ab8baf0a7214dc2928b8d1a820d842118dcf0c0a2eca3abc5fd17591d262fe8bae89732eb41c683710bd22fec1d28b8d1f2a2ebc10a879d0386206c2b18e3485db1ffc3a440258fc202bc01289dd175e07943a48235067609a2174cd0704c5009605781e50fc22be45968ba909722e341c4875719b22c4c24e8d21163e2c1409c8017004a0ba417681c089731f845d480af00b22ebc5968af907422d5c29981e5097227645d944b980920db421183d90b7201a408c803901ce0fcc1a5869f09ea18b425c8e1f17561fa4244874d138e2c4a5fdc0491a95271e02489030846030c13989c693bf116c6f449dd83ca08542968e9b191a227c0e149d987423c1a4e3c1c7004a2c7a4b0c4231b911f863f0808d0f1d1f8604687e092871a6c36b87128fc31c8c02c80ae8fbb01241f18d888db714cc743454d874216aa057c6db015e0d542a680148ea31d3c05d454d811a02bc3ee8ecf0fba0f3c026854d1666182c59c867d0ea2) (q (ReplayFast.packedGroup 6 0x91c2b3858701de00a42be8973154609141bc89b88afb03bc0638705080e2e242be89b90822347c4fc457d9c763adc5f48081183905b61868195067203bc0638247050e031407981b904ba097c4f681ad036e018c2b3857113722abc75b833b062628b42b78a3b0e0a2a3c5ff8b7c80c70ce4031825f061a09740ca81ad036e142407980ef018a031c14389ed143615f4235839906220c4c19d8247145a138c51d8b7d1a3e13540b68c909477181c7b04a3582d233c22bec3110af614242be8a5713fa29d45448a3503e20b2c0af8c02945b17e41e28da51a25286e12f825d0ace26e450685630ac20c4c2e285f8941b15a42be857b155926e607780c5074a3c2c4dc840e93db03bc06281ad036e0d34530836d072a26e61df8035037e015a031c9b900c614240ca8cff035e096c4e889ed138a09141bc8a0980ae0c4403e49ed8a1215ec50449c5867203ba4ddcb1b021a2cd24dcc5091cc921964328ae9022a2bea432c1111a1d0b6e16d89bb138a0b344dc42db89c634b451682db059628ea31acecb16f90f264de858313f902961468635014905b6302861d191d018e07983bf078e018c43283c91a0e131c19c816c8793018c1e383bf01e603b4260816c832b25f4760819513a2159c0f6419581e622cc0ca83bf0512031c1e384c712fa00a41e4828b0c663b042b3888904ba3cf42af4889818e2194076816c90cb22242c188648ae327b42b88587156d27b6555856f155106562b381ed05120a2c3198ec112fa159c4e88561069e39941bc8195048915b650f856d138527964f289e90de627b24e7ca1b13ce0b344e74a09917215fc4c449d1980e32745258ab6939b02045944087810e2eb24e5cb33011a2eb24dbc6a71c1d26ce4d989b70ae6162c55449b7936629042b88a48936715a42bf857d148526c60418b6e89ab26c44d98a0909aa28524d9c4d1099e28324d8c9b3136213344db479f96ce020c56b478b87b22e3a332c40b10110ac64e689d1094e272a0d8c1b112f909160658664846309140f8823105621e7c3c549a9947e016c4d448c3953a1c922e6c18f118631a2258c48309ce0f5421587ed0f6e1ef41ba8cc90b9a12c26c9c5c7079530c634f8c309b1314540ef82c29b0f054c42d45eb8bd63a826bfc3451c3935a60d98ed08ce319042bd86709abf1a443754d5b8b663aa25eac34907aa2f52661c06b19852c360898b0c8a531af4261451f8dce0c6c27041ab877a38820d1c1a31b7a1adc29485de834717842f185290a3e3d0a002c1ab000a068a6a5c2ad1d7e063c69f8e4c994f16e46534c35986a0ab45fb4d3980763cda69bc0431e55292e2b98a4a946328c43384c078b1215bc2bd8a4897e707b41344bd997b2301c5f98cf100e207cc3d282e09a6b15a461e4d258b2e158261ec5ed1085303642185e90ac9300634385f110871b7431488171085140e5c48c01055a30f20cac5030329155e2c2819d168d10ce22f80ed08660e746068d61088a155c31d849b1e3d34862df8daa8013011c0044d158076077c0d5484d893a3ca23fac1cb0fea2132688c2071aad2f4e21e8dd094f7014c61d4a7987760d346ff894694d70ef45e94a6980ba1fb240ac3d71c7920164028814946339bc3144a2f8df22ad216cc2d9059a29e2516ca2d14d228bc26a8a6e945b29ac51684cd146129ae26784d114d5255615f82d505a229ea0f0c3e112a907660ec81e1168d00560ae801499eb0d2c77a4ceb8c363bca3f5c3d50fd5339621f8ef68c1f186c3074cdb8c3637c23aec0390eb9244e1a589128833120c20c482b813e20aa66cc1531dcd32ce10a8e9a884f0f542134cb180d2357a1b1c04106c5328e0348d5a992f0f146f64c8d8b7237ec12849439286135a246c03b091931c602380ed088620621cdc39b082130a61a58d9297bf0d1438b44858a3e12125e9c5c7128d2d360478b7c9673246400b800883b7076c1ea8c70963f01846588f36938f011c4e34b0d808234d2582c3bb1cce398c4f74a9d8eea06924eec9dd1ced2a5e2888b4093bb143c28a8b48938f0e7c2218d36824f10fc24b81270981261e66d812d0ede22cc77f496189fa0e024aac4491a21055e0ab84e5062a01f246ec5030ac108a60ff82288f6b16246f746ff8dfe38da334c66909f61ed244ec89d11ba2a5c37c8ab291bb1bdc3858a9c913b1c1c38286f1153520e6022828303911ffe5bf8af302262c32283c5c10a0d1f865998bb702322bfa3d7c3e50d7a38b207ec7670f1203f23d3c30d0d311e8621189028f2b01541c0476f825a03b46df4757995633940f94731842a079429681c28e471b242da471f83b631c2317c5bf07ca3682004c3e30a560e5c1b540078012001a2d4c3e30a561772292c18f007e3de2251c3e3072e128a28cc3e51b8d141611c85bf0bed139624e8b04890b14a461f445799962eda21cc05502b601e2216c2131ba5105e046802517360dde11a8e3a845b1e5413e415587ae3e0a012c015004a2ccc3038b2c804b00545968155004a1c8c0d4c3e311c9055600a84390f1e10e400a802508ae06a40aa838b166a2ca401e8377045a2c8a1bbcb2f1ece12247518b06845b16e403483cf07e60d2c3a387b70c160d7c28c8b3882ab055400a8b27164610e400a8b29079e06a422b8b3503fa0d2c1028b210a5a07942428913045a3d9a0aac0151646) (ReplayFast.packedGroup 6 0x161406583bf07720ef401481b1084217e42af85470c660914146402981e60c34189813d01fe029409984d50052018c2c280cb077e0ee41dd83bd02da0c4418781b70842015c0dd41b781e604f407f80a5026613541878288832b26f416689d3139209045b2416d8ace0e0c0db81950cc206c449284fd02d915b643a887700691086210856d1431108621089bf0ad62702210c5770b06285a144c6610af225f2065c13d01fe04cc26a84210ace0c44187806301960a343198561103a3a5440440cb80520c4c0318713051100a6079830f027a03fc052813309aa19747688d0700c615e42c28e650842159c18883130b0203b42be834703261af406588890051032e06580570b0d16162b381ee8b0303cc187813d01fe029409984d50cba3b4468380630af2032c2b38313084233a42be8ef10442348a2bec55f145a15822bcc567062606e4210892509fa28b42af44d580c603fc099813d06220c3c18984d50a0515c6592808f1659140e03e880889ab10442358d170af90f261f18890851303b41a342478b1200aa0cac1950af106de0db85850b0106de50c858d137d03fe188830d01fe0eec0db810281ff06dc07f41bb879227e207fc30f061a0c4407f802300fe018c2078808835f28342b8413d82120c44187831300c60c34079813d068e06bc123816b098606ac35e85f903760a2426a8b1d0c062c2a26ac10d164a180c59b428996ca180c5c341bb93762e120d7c0ef027b0c441878063061a03b40848ec5037603fc0118d9f035e0a24041813d023a2b22144cb65023a2bc20d7cb6d010601f456e413d810601f456a40c796ca045458540c587761382031c13d08ea11ac03183bb0512031c0d7830d0626137418884d50d320b3a052c0c50149018e188813d08d6140c3368289018e06bc11f830d00c60e8c1ce8037062613542718699962e2d6c156833b13ca2f12031c063035e0a2409e846b062615f626a84e3177d140e4e28289018e06bc09e830d08d603b423a83131422282c51284cd13d20c444da82cf09c628d2144c0c70267060c09940c7861a27140638311048d021e0438b32835f018c08481af05123b1419c87e085130a24084830d048e351c0c08698851306bc031850301da06ee0848ec5037506be0d78109061a03cc0f28ed10512130c2be41af923a0ce40d7428781da06ee43287fe835f04241868287077606bc08280c501dd06be0b582870772096c0dd8109027a018c079850309863b1476881af048a0e745044287850e1f6c0b58287021203cc26147db821203cc6e2869981de0424186857c850f0424186865d1da2341c10a80c5050e351c08284a10da50a1e0848ed1042a1974079816b09821a3419d86cc837706ec1e383bf00da042407984c102d60d141438ed1042a331a143c06d078e0efc0798109098205ac43c80ed00da21945bf41bb878e0efc084830d01e60a1c26381bb10f22dfa143c0f3078e0efc0368d070212130414344f788ee02342018417176111de59b80251655100e669837b810a0204596428781da05aa0d6c3bd1e9104f6079813d0cba06b414480c709860a1a1bbcd1f16f90a2e4ee8b92850f06b414480c7019604f433086570cba018c18680f306760a1c12f85ab062615f44468bca850f0c3c189836d047e177c2be88d9111a2e241668699139d06b609e8287138904f614680ed051606b41bd813d080611b41bb440383ca16ac0de891c86ef0c3414580f311aa130c0f28d05051a20446a384a5014e09cc23b867d06221b34189830f092a33fc26e807d03fa06f41bb84030fb613dc2038d1e8fb72a8c54f8a3315422a9c32687da880718d42028d1e86ef1a6c16784d506ee26b42018baa935b280c507840506ae31ca1bbc9af13ee05a45ec413d91aa06b4682828d10220c346a38063135a15d41bb8503062204f41c78bac935b351c28189f7080e2eb209ecbf718be30445f08c3502792476187826486f706b446a828b01e608541bd45039b1e2c621bdc3e51b2a340426041ad867606b4187828b0a060dec2d581bd04c923663688b9911b2247462e8b84923b1a8c3508c7a91b3288c3788a26911b223438086ef14292236511870514250dee18688d506760a34189830f035a15f4188828b08da135416784e306f613d610a826486f71b445da8b31178a1a8c27a8a1282db0dec0b645038cfe0c4c186828d11aa0c4412380630afa2f2c4f28b1917060ab45ae41ad861e0c4c186828d11aa0c44123828b00c608fc079825f037207944f6867f0afa2e4c0d6869913c227f42818a008d330d5c50289d5140e278c20286f1180106b60d689e7143a140e37885028aeb35e4636838b18e904f609e89ac80c7159c031833b10350b364ff89e1059a2722210c4210b1215bc4e04421938615cc50f42cf89c613545c041bb859e236448e82cb111906560ca85750b1a27020cac9bd0aee27ea0b6c4210d3218ea031c30f02da018c0ca8265035e06f40dd80291cca27440ca856706220ce402b80ef0b0f0314778824506f30d3c2b0405786f201f402b457d86220ce4123816a8af327f44e18579143d06b65488a7714e207c40d6416d80c60654186825d04be06e40b68a9114ee29c40f881ad036f060c06380ee835b28641658b5082db0c440ca833901e60c340dc825d04be27b40d681b700c605b419d80ef018e))) (q (q (ReplayFast.packedGroup 6 0x28246988689058e178227dca07136613ec49f86f7125d13ee5038a0111521bd447885d91266193c4ff861f0b960d4c1a78c9f0d1224d427d851b0fa6209c33a89390ca61022500ca070b1e26cc5008a0b139128065038a011365282e1e183b90b3a17724ffc11913fe0d343cf4a0987860ee42ce85e0940f0464502c027061e0c4403f8a039e162022500c8a90e0622ea2c7c61f0b1d27fe013807a93fb0d4c1a78561126927ee4c9857b1309187e4d9861f13f30d3408c8b6693eb1c1c4d942998d12102213ec29904f9279e32a8542915b0e94456458f869a2e4a2bec705130504662be834d17263c2c4d9834d023115f62be834d137a2e341e183b9136627d44f385dd069a0f0c3058b9713f227242c78d4913d127e61a689f893cf0d344d989f507860ee41388353005a34cc2ec8b8f09e2182c5cb89e713f327cc4f4c08515ad279e1a68b79168207f41e189f913ce27ec2fc831504b227a4454819d126527ee18c89e9125d27e64d987b31d8227924f3c9b313ce23c24fac9f907860ee42f183510bc20b1c3448271069a182c4fd83350b1e27d45a0820516a527ee1e183b90bc61784138834d069e30b461b8c6f040a27d41c5859b119127e61a68b7893eb0f0c1dc83510bc2278c34482c693e7009c12d807a93db27b44bd86fd12fd27c61e0803102fa3d6a4f6c7010e0a266a4f4c9b3057a231437c8707124633b448d49e78df21c1c4858ced1209279634489e093c7237c37888d693c334c44eac6f90e0e267a4e9c6f111dd273e37c8703134127264e4893b0dfa24e24e4c7070e06266a4e2c70712f5270e3af87811e61206e2b38353069a270c45b857f0b12261440d899293870d4c1a6856f0ae615a445c881b116927062b785731171206e32a881a937f19740e349bd87721d624ddc2bf057a23024d9c9b5136626e60428ae6936b009c6ec49b39e162eca2bec3c30772085c2be49af811e2eca2bac11107aa01042ba49ad80d6126c6c9480f840e203a107c20f041230ca4bacb1315f2044c5d4491d87c210ec1ca83668a3301b424b85189233182c5e448d9897e033c26248d587be3a52448c08f16e122360418b7091131b9c271488381062dd243cc08316d91f861ea848309d23a7a08cc61d1719045e3f081190236045c57d4877924a17d243ac411175921961ea8075084d0dfe00b845d06fd19fe388867e90730214570483787122e8240ec26b101116162c283e306d50bf606b82fd1d81206e2a182150a79074e01c842b07aa0e4472941d183a60744390481186920f3c3eb48058d12194c38686cc841b08345b647ff897a35d2338c29f0ce11f8608c8aeb023a2cba3edc68f0da51e8e591820316490466593811916fd1dae188830f00f91d5612e81e68e5736b426d47098bb2350a37ac2ff1ad1092e12583308dbf0a941988d030ce101462f78051100a18a2363c43b0985046608c811b15e51ace3718d6f08d21c6201ac8dd0ac20d4c01a45378d7a0f9410a879d0bc633dc29b8dbd085e373a34cc043056504f609e8b5f0dbe2d22333c3c71985192e0408b0686171afc1418219061506b636481ac8143208c05084528897125434584c6835b220c22581ac836f03b422181b68b6b10ec2da458d9a9e1b1c2178eb08b170d0c35f89208b0f353474344858922361a13fc0b904fd0bf617e80d2878f124c1e384848b0b38046904581843220e22bec5770bc515e635586b7081115de35986c5081115d604a848908561fb43db87bd19561d3c6648836856714546344249839a09247c34145856605143b587a28abf120c1fb8e1e8963120c25845478ae202345b540ff81fe2c8a21bc5330742240a050c0a1008a04c4141843701b1140e28189f313ea1bcc4f845038a06289437d8a108a071bd43848a1488970f142258dd68a0316fc62244fd863e17ec2fc85010ac1135611c81e500fa0c4413444b180ca3c92257c72b1d9109f632582d304f905e60bc86fb01d6199c44c8754851b195c146428f8cae0a3a256cd5f1a1a178a210c3ef07da2b9220dc3891d410da603485b907e61f5a19ac5bf0be90bd628482f4866716bc1fd87d685eb07940e142db8412063c28b85b307ae331469b8cc10f7e0b246ad42cf870a12c2122c6e319f106de1d08d3c836305444ba413386960fd453d40f58846387a079c919002e0e5c6b283bd0b8e0da41b5841b1a99033607a8e4c805306dc01482f305ea09140778283019a03cc17b81b10266094c5928ce7011a19cc5b541b183622db2144c34d0772178c2a241ad835a220a118c6870461042e1448b1515f6042c59742cd961e2e3c0898af485632ddc34f8b72851731ac2ba4289851233cc57542898232043c5744245866a00a2106c113161504f6673820d027909064ee828b152e2e520ddc19b168d06de19980288363022c59741959dba39e20b6cedd101104ce158816d026629b20b6c4af095a299209ec203167504ce2548a6681ff3b3459040f380520bd417b84c3019a0cd407740cb96322edc0878b32814b2dc40ef8b3c80c70f8c1b740578be217bc510402980c60c340798313061e0c4409e80ff014a04cc26a85670052195c760881b08da1c4423a82cf098607bc02b8df7032a162c16d40578ace07bc4d9857d0a02064c06d82210bba0f7c281402989aa159c07f8133014a04f4187831300c6) (ReplayFast.packedGroup 6 0x6f678581cd005208fc1a9834d004e0d3c12d807b047227cc14583a50aca249c4a5881b0542073c0f187790f221f4c13e88f3037a252432385cf1935096e10a82130052130412d8d0b136e09aa12dc3c107720d4c1a68033003e096c262865f038e236445e828d0e3509ae5718085175d096e1e083b9097d07365a3819b8afe0f0c1dc834d033607342a0881b0bc507362b9898483770d4c1a689e683370d4c1bc40298052266c45d85d908ea28420ccc56703c6073c02f89950b2a253a027c5ef179100a645d823f0786009c014804f0dda066403d88ed039a09a4132858906820d146fb89070f6a20b43bd88171f0e017c0cb894f033616442fb89950bde18a4042808d17b5066e1a6834f0a8219cc1d24199809e19b446f88bb0b12013c3768029047e0f0c1dc8353069a236c2f1819903360a242a0863d0375066e027826b068222ec1dc83c30bc6236c0cc80290cda08fc4c5866103361c4a0ddc02b105a017c3bd894f1f0e16440e789948337162437682a706a60d441a78c9f0d2a3c2c4bf8995123e101c0e78b7d1f0e0b2c3be888f106222f4736895e8333065c0cc404f936619b44f640298cda27e445d819b11da07344c68583047e1bb4027882d0ef63e1c0ce805b120e21740148268833722ec4c685830cda08fc1a9834f03761bb4027882d102e066c0e789950aca327c2f487150c4a096c2e888da8337263445d866d0b0606ec376804f105a1dec11f8f870336236c46fc25b0e3506ee4c688bb06a600cc00f834f142a0c0449d89a104b6327c2d288db038a06ea45ac49313bd229632a8a1890a3080472142498b12092241fc2171d790da61a5836885b30f6461842d585aa0b6233ac4910ce91e2e1eb878a8cff194c33f44c18d361302003c069191900060008006864f0814193474980ce1d22413c3d51ac51c1e1fb8e3886c7081c1b1422980d208a2057c041015d1bee0218cbe8de70f5472946cb877a325a33ac3dd1c11105e0ae84168caf0f64784461f810a2b8a2ecc5d9117517861a9834f1a49176602f894e8b1f22c402d88548ad704f4466455380b6017c42844fb8bb222d4452819f1145130627d89b306020c4c26044fb942a163a260c701130510260d981e686e71bc4377899a860326cc37786f712fd0bae0ea855284ff254c4c8835712c5058e430805d12a504661ab897281a326cc2b5837301a209fc180810907820d4c1a683510062194c08c84091d62058a15bca1b13c9058e347810515ea2de40888b0e823309fc32980d10602042408c83c307720d3436886cb056e0b32068c16304fe0c04084801f006203420b1c3010212282c08c89b307820d3401885e105d604140b186d105fe0b3427d828313fe231c37d88cc82c7178413f8657060204241e083b906a60d447588163098117864d9856b06e7273c1b9456b941626cc2b58a150bc1034606880d88ad709fc191c653053109fe13f883f13ea09fe50589b31392282c49c861f06460a6432c865d126609fc2b589fc8c3f282c4f089b2864726cc510856713660c8c13f865d0532275450589b30cba0a6437944fb8cba0a641a682ff050627fc46f427f8602042400f803104fe036421f83010212007c01880d90cb6282c08c89b30d961a244ea86f284ff0c045058119069a0d444fa88f1053e191427d86d1057619d4413879104fe187c49444fb9366282c18084fb0de724fc379892e89f71a2408483c10772102432d84c08647282c4d984fb12710bae32e868f05d61b32180c32313661c1c1808323107f13ec4d9480586a60d3441f430186020c8c08c89b31412201450dc70b0df2260a50aca1513650c0619189b3060228563818a1e8a8f095c2a3430186020d4c1a88eb09413282450f83229413288c191c301141604644d98a09064624ea504c35306a224bc37b8705127e24e4758880493cb1bdc49f43739416165a180ca15141604644d98033003e2824191893b0da20c041818a1b0382072432c837313c9286e50583231276046436883031436231a191c9b314160c8a504ca0914471c0c4d94a2194162722504ca15141604644d98033003e282451086d106020c0c51181c90cb227964f286ca94470464368830313660d344ff870711ad28865048a0b139226ca0ccc353069a06640cd8907131a19842a24a1d86a60d3450e4a099412287e4d9870b12fd287632a8544941326cc37c8a0894370d344ff4a09942a04643688301060600cc00f8653143207243658689069a237c48589910ba2282250cc353069a14f42a2859d1315285e0b3807115992856505887313661c2c4404a0b823226cc1dc834d081e283c505475987721d6420149bf8066007c32c89be942727cc2014a1180b62172507c3c3141b0c3c79e4a0b9416185c2ff8c78941731dc3058c7e9413067c6154a078b9e2342500c07b080527fe7be8b948aaf22ec4a7898d0aae241a3d3c3c307820c4c3d349f993da26ca08cc11904aa27e230fc65b089d1786191893a8bb33e040cc819b11fd165e49d858f93660c8e380892e858f00cc00f852d038d046608c89b30b1e280416385d90ca60d342f085a10b2e282430f84090d120cd41918c630c1a3102191c34d064632bc623860b1891187e10c81e68bc31c2c45845d9858e26cc28dc70709f71c2c4bd42c79402281c2c789b307860ee41a888a909f6)) (q (ReplayFast.packedGroup 6 0xac2cb80510332314c6758c928333183c66d8c5680a315e4014402b80520d4c1a686590af214f2014c68700a206cc014871b0cfa0662014cf0b0d0e00ac014805107820ee41a6834f0e3619f423a84730516191c4a284bf129e25042538c50805700ac0d9802907860ee40cd825504a6228c1798df70bba08820e3c3fd101100ae01589ed1366070638d83130e2506f63008b748377270445b8589132506660278553037900ae0cc81b303360c4c015867d04aa06f20ccc1bb0caa0d4c1a683510c760704318853d032e06620e0c1bb0caa0d4c1a8863b0cfa1e9c028419983323c2c014834d004e0d3c0e083a50516253c4798809059201e418b890c838306cc01482c7167906ee0d98033003e071c1e183b90bba066415d8029043a06cc019801f038e0f0c1dc85dd0a8613ec5a44199836606ec4c58f0b033106ee1e183b90382066420681bb0bba1a5201ac3c3003e00b40138031069e00d42fa41bb8b3606ea0cdc25504ae22a20ccc1b307860ee40cc85dd0376166c0e685d8833306cc014834d069e28740cc83a50516066c0f48556833328740e6819883d325244798255033a173c6114199836622ec483898d04aa0a6c327819d045a06620e0c1b300520ee41a9834d0066007c0e38655038222ec12a8b65043214f42cd840d02d907060d98033003e071c32a802906a60d340e6853d04322d947858b4c8367151418781e9032e0a241808373098215141a9834f0366150c0e08715193e174c26086ed1182234c46b82d30ade093a0d9c1e906020dcc2a28029078606d40d985e1047a167c2fa423d804e08f20d9c4c106a60d3c38a8c9f0b2e06ca0f4c5450eaa0dcc2608029081219f40f4440986e61c6c2604289860200a420483c306a6150c0dc866105110c062a283730982197c1e183b9060217740e0831d0e291a56014821e85a7231c16988c08cbf197c3aa854484172e141058b728cbf0ee41e1865f036a178c180cf0b06011a1e18785448cbf3c2c1e183b90bba0c062a28029004e0c6c03c8e788367065c2a181b30b9e0c022cbc9fb0ad215bc4c443738a8a1a1c1b9802907860d341a78f0b0b3e17d42cb894f080a312c1c48c468b3f0c742a2459786a60d3c2cb43738a8a0d4c1a78565132a0dcc2f6865e86e70d4c1a78565132a00a41dc83730382266c2b7869518b2167c206894f080a315234ac3730a8a094c12b88db127606d43aa43738a8a0dcc343c257061e24ea1b9c54506a60d3c2b28995131a15a41e183b90bba00a41a68c4f1892316c62c85430a2e0c54612891f0366241c1c4894f0b42266c1b9865f863a26821b9c3730d0e20ec6f741c18b3a0702323c405080e251231fc353069e15922cbc5990ac11516013807b1e1615122c1c40716d515fe49788e3142e226a140c29f05023b220bbc351069e11820bac57f02ea05dc497457f909e05ec42a423d9bb208f22a2c02910110c064c6893313121bfc47f4051942a165a015c4c106022682014c353069e00ac2b3856100a200a42b38545054215bc027894c8a8b0ee41a7857e805301441a78353005200ac2b38561077207042a2857f870610346bc45458ace0a842b4804f12910a86027894a84d7159c1a6834f009e3c2c145894b0ad225220e0c3c307720d4c1a681bb0caa06d40e04051869e0d4c014802b0ace15841e183b9069a013c206828b129615bc2b4894d1292014432a82590383178c29e405192960ee420683c3069a009c03d85f711c217bc2bf8c78809f0d341a781c0805700a411f80270056013c0f2826b0a86097c12c807b0a8a0a8406886ed07860d342e7893b11da160c2fb899500a217bc2bfc08517c50a8606886ed07860ee42ee898d1266239c31f85e90bee17842cc82a1131215fc4a4463f86a60d341a78565130a17bc5cb45459e1600ac1358543009e00a40f2825f004e096403d8cdf0a2e263449084c084d700a402783c3077200ac2ee80270c7e151412e807b137a09aa31fc34d1729151631f804f07860ee401585dd0c8e10342d185450cfa2852323c029009e16844e4871b136518fe014804f0bc2272449089b28b0728543768353069e17842b28599133617a44a786410aff0a942028a308a8b0d3c4938405190d013e1e183b9005617745e383c3069e0d4c01485610a8a09642fb802b0afe261402788e68aff0d3c1a985610b9e265402788ec8a8b00ac1e183b90bba2f1c2a1c543140e236a2a1c5d30ba22632015c02b0dda2854260830112760c4c4d0402b9366009c015854506f2150c03d87588a8b0f0c1dc85450bc62f1a2a2c029036a097c0dd871a805726cc014834d069e3c2c01582590a860e94145894f0ba623222a1c02904ba167438d402b9e16172c014802700f600ac3ac8379868a2482015c34d0a8206d479789ca805300a4260833b00550a861a9834d0c7a191c31f8545131109f62f7899884b7065c2e58544805700a4260871b0052130433e802a839b19f4260402b805606f6785819b869a0d3c14588ac805700a426086ed047e0f0c1dc8353069a0d3c0de8197039a172c0cd85dd0a8606ec31e8f0b05160e944a6802b105a205c31285e90aba252c2f785ed11c20c744a941cd837a065c014819b1e160d340cb8541069e0a2c1d289490b9e277463e41c19e160e920dec3c3077200cc00f81cd037a07140e085e31009) (ReplayFast.packedGroup 6 0x1adc08b884910f62214445886d016a2fac5f78517050100b605c802b016205d40c68029053202cc37683c106a60d44018802d10e62124449893d0af218ec3ed8681020a21c458380d102ee132c14b88450ff613e41fe857081a30a8c44983c1069a137443e80df099a05e45c08c0f00ba15d460f402d816600ac058818d00520d4c1a8802c817302cc01580b1031a00a41a98351110200b6027802d0c7502ce0158029136602cc49780b90532286a05cc0290ca60462059c0b30e1626ca059c9b3005602c40c6817500520ee405c80b305322784237840b0ae102ce4278873003e00c40698929095202cc5f640b9805621cc014801f0062196c32e8dc1134624a42548bec816300ac014801f006202c4068865b0d76194c32e89b301b204643858873125223c425480b915f5034605880290772034402789b3023211d4205857702d9046601589c5125d0376382893881a300ac01480d113660a6415b40d1809e02c605880310782396a058c02b016205ac439888102f60326785857081630a1c0158189062e21cc4388257005621cc0148b65057a03b444f886c8057009c0158dd91405013e014835306a224f2016c3c100621a3c356810502d500ae0278f0b068a284c014804f06820d14016802b016222044ab88cd0cb603240af8311113503261a98351164e0b2c31d868f122102c60278f0b068a02c4068802d02d20c4443140b182e20342027c9b30162013c37b80c8809f02c402789b308e611bc37b885500ba2512058c029009e196c14c89b313061c144cf847308de058a027c9b3005600a44ab86f70e0a258c191895a805b013c06e80b100520bec0158957097a00b436840c98de225ea027c33b01ba02c401482fb00560d1c376871112ae25ec45e865b009e032447d80a710aa1914140819700b6079c458410b880e3022016c2fb07860f041dc8353005a0c341888d331a3103ae03c840281a3101c59640c98192034206ec02905f602c4785802b07820c4418683131a3212f44b184070dae0f0444b84e102d2134460b40d18cb6013a058c02902fe060c0ae82fb005602c44ab8855113622f432d84bd009e037447d80a7053a03ac3ad883102161b3c34480d11305042e37687111d9225ea068c02b12ae009c03c89b30de225ec2378339037502c60bf80b101a21bdc4d940d1804e01e47858345101102c60158029016222f432e829912c502c6014817f0306057401580b10dda1c3c388890b01a212bc4cf40b180520bec01580b111ea242c34487fe816326cc0bf818302ba00a4015870501621d6c18980d192c62284430865b009e037414e8cee816303440bf818300561f8c1898963133e2284430846508de03744b78953099e0e2422c404f869a0d4425e844e805700ac12a81190b12190c1898181048e20b43bd80b1006a013c7c3805f039e0a82027c02900560d340588353032e22cc4ac805f009e25240ce88f2816300ac08c8643005209541a6810b06260604123882d102e16241a980b1080e18ac2e581b3032e3bbc085802b0232162412a83130302190c058840703ae0a9c51885e906a60d3c2b285a4836709542c48643054e101c51885e9048e20b43bd88250fbe075c1a9834f1f0e016c14a81cf0aca34ec4cc88591ce211ac4b540b1805604643218255069a042c1898181048e20b440b877b104a2264153858903ae0d4c4c181b30162073431f8977039e17b40f1825b0c4907361e185e90bea18a42c8864681630d4c1a8834f0b4a18ec34080b10ac906ce01581190c8600a41898181048e20b43bd86590cba25cc47d819d04920c3c47141818de215f208cc313021625ec203802b04aa3c2c0eb802906a60d444cf86f7023200d42b381b303021e1c2d5403586a60d3c01a855c836700ac12a8f0b021625ec4cf86f70052075c203811906a60d442b385911312060431d865d137e24140ccc19d168906061a9834f0d02303208cc99f078617d40d98992821700ac01487110ca626cc14c810b0dee04644a9847500b6218208cc05f0055042e32982990e2219fc085835306a218ec3478681130625dc48885ed04de04642cd805f128904664bb867f03ae169c4b984690c9a19a42098966821703444d98423069e35442ca827f0dee04644a2402b8056060450786ed0626042c18789d30dda042c0cc8027044e07320ccc66d0c7e0c4c12f825d13c60c344e9821d16c207c43788922821700a42118a0504be0664186825f04ba18fc189810b03d223ac47788e9114e17b40f281d583aa2e1a0f4c63f062607a410ec5f104f9066606888d7114e16842ce819883d32e1c0ea81e50cfe246c0f88b6083ab2d2c1028b6082170f041a9801f06a200c415d82f7067e0bec75880d9020a042c4358871110e224c43485ed03aa08c20e6c07b140506ee1dc8664833323441ab88c8830300ac0c088bf116200a438283231171060601586f7116100ae01489b30056060445884070e1e22fc78583c3033217d445b81b38bda2ec20ccca0f0c7d06064d981991e16108c0d98809004e01e470a818102ee38c20d9c9b51e16100a0cdc97312f623ec320828083333c2c0138345033500ae01489b31e161c44387802700560d140cc819b84ba28020ccc34f06a600d42ae88bf116206ec45b85ed080e3252015c02913661c44387834f06a600d42ae8f0b1366))))) (q (q (q (ReplayFast.packedGroup 6 0x44404a8067031e0ab43908761106906f62ba8cbb161906ee3b782ff1e3506ce08a8f028347126c07f40cd822a03320cdc49d1add060624d85c701fd059e10c8e9081bf0f942df80b302be037c20a816682f70f940c0817a832b1d7c3c080f68327124407f4191994212fa0c1c03f064d06063618bd282f722d46de41798c3606f20bbc33b0dce26020bac5bd0f3505c613c800282df1554283410d821a31820b4c0671885059e36485dc82c71354201401f803e26b20b0c01f0895057e00f8cc28233007c3174117803e30fa085c01f0d15041600f8cb881ff007c1e54051803e1794345805081d708146ab40df803e0f9466183c70436340206ecccd0f86359c72e84c88067010c01940d980ea0d6a069c0fd102103461c287ea819f120c27384b481730ec470240b58eda33340fc40b187fa033c2b8840308ee08e4410807d002e02c43098b3306220c7c13485fb0bf2164c2cc83bd06d502c61fe8571080611dc0588abd157e033c2e58085011e2cac02683e907160d2c59480b501a22c8434285170f7e1edc3ba87270f861e4c7258b2301fe01a42d9818f1eee064438e81dd01c202e2068c3fd0ae2100c30984d51665033e1fe857108062cd44b88476819b16e424482ad01fa0da2059c5050aaa02ca064c2050a49030e0fb805880f708543988cb303ca01ec11c82e8817f12446b740b98466381a05ac03d165102ce00f85bf00d60f943338d98806b160401a87b0816317a41fe847680f716fc3988239042a07942fc82630d120f9c38787b280a307140e181930cc618ea027c14900f900d62c9892480670f5c2d9818f198a1efc3db87270e8e033438e40038186000c05f40318436068a016c1b912f900ae1c18e8c80530d0c38d401588ee2ec400a8b9a803f02cc00f802906a60d444d986b91d5d009e34486531b19007e016823f005600a41e0835306a23c2c05989b300a224f40278cf90d021a3c00f8027125e260c488889b0172059c47d80b1058200c44404027880e009a018cd19115e062a013c031078200a478580b3136600ac028835106a624f40278cf90d1e007c083802702d634644318b2d02ce21ca013c02b0312062c07689f0803f00a4016823f016626cc015805106a20d4c49e804f19f21a3c34087190ca60d3c03d801f127e101c0138567108630f42f480b4804f24fc1a9834d006a14f449a8d351265007e016804f047e0d3405989b3005601441a8802906a624f467c86810d1e01ec38c8653003e248c203867d006a14f448b8d351229007e0278f0b016626cc015805106a200a41a9893d0e32007c5c2867d1c1d007e16082bd057e00b4027823f1e1602cc4d9802b00a20d440148353127a33e4340868f00f605ec00f886d004e212c15183310f5a22644858353069e1b742f485ed0aca2402013c02702fa3764201401f805a00ac014801f115e21a437a831b04d1007e016834d1e1602cc4d9802b009e1c641a8802906a624f4146805119f21a04347807b080e00cc00f802700620d3c06880c9019e19f4237828b0ad90346014802b0e32194c1a9834d08d219f401a853d04d621d2064c34d069e11e433e83a480f700a411f8f0b016626cc015835106a624f4028892f1306244403d80b911f602c416082bf1102233445786f50b1d02c65be80b1065d02e615e8c9916fa02c65c287ad0c023b0a03dc02b125e00a4013817502de22046ec88af0c6a0af447d404f805a08fc05989b3005600a4013870d0532196432e804f016225ec47d8973054a19c4418872d1932244418a807b11c6092c0ae831f0afd02c618f804f02f602c41a88f0b016626cc0148353005624f405c818b01da0c644f840b9804e03aa058c04f005200b411f82990cba19641a880b313660d4c015893d00a21a2466a870d003e00c406c8189022e222c36f8884809f00a4016823f1e160a6432e86590c7a0d4405989b306a600ac49e80510d123354386892f127224a449988f1080e15ec14f86711462209441787df0ff6013c26584f902ba105c201404f86a20d3c18f889508c20584495402d805202cc4d98579016626cc015802d009e3c2c4978221019100b605989b3005215e4014802d01620c0c11040b1805602cc4d98f0b016200b4014835306a2095c49e857916ca02e432e82990fb61c64146811f01a22334462840717ea0ab461940d196ca3c2c15f8583122102e612b8351016626cc0148353127a2d942bc80b102ba00cc00f89bb0172194c45287db0392034446240b984ae0d4401589b300520d4c49e8b650af200cc00f8719053219640e480b901a21b7c46840d185a2082c2e888fe8173241416888d6816700ac059851b01ba24ba059c0290ca600ac05c40b1816202cc015802901730a6415b8a1b125d02ce014835306a226cc49e89b3016600a478585790172032412b817b0215032601588c7080e2df41078194817326cc0148579044102d62b28934816700ac4978f0b0a8d02c6016802b005218f432c86530cba032405980b10dda1aec35b8139014e02d40bd897311f6066c0cb819f044a233205ac93311e20a040cb819f044a231a059c02b127205ec4bd40b1805200ac4d980c90cba19640168033003e1c14497832506522d9418186c5039215aa016c02b00520d3400f8031016205d40c680b30dda00b431e865b0d761964329865d1b82) (q (ReplayFast.packedGroup 6 0x3e7238809001e035e10a80d3846e0ce413340b3811e2d9a055c23704cd01c621580410de5003e723800e805b1b242da400f901205bc038802d001e02ac5be8cdf06e20a2c5c68bad16ae14540ef8205031e0b0c4c38f628157003c0168071130e0dc4145808519be2b5c5708ad115aa094c0ef80d280e305bc0078371005a0a2c1a5807116fa2b6c0328053171a2be40208cdf175a2d5c05982790a2a077c1028e7f0b9a3d8c048807e80e3003c1b8802d05160ffc66f808515ae2b545648ae115a209e40ef82050df500b6007802d042e0cfc0f6881c805b003c1f1807106561424023802d16fa261c22180ed103200de66f8bad16ae2b6c5d48b130076077c102818f055a04540d287570ed900b600783e306e201c4195823f1b9a00dc0768047088620644c385090696337c042804d00762b845688add1596077c0348205031e04540d285cd0c3a1db40488ae71e06035c1a28227005a09a2038c16f00e1024e30e8ae680e30f8c007823f0b7e0494038838d175901c65be815d0696337c5618ac1175a2be45ab8adb016601340ef803b04f201a4102818f07ea041417781a117562ea43b687730eea1ddc2418419023a33343e187d10e3a1ea466487371d42024c030854b0a9e03a405581630752037404e86d700e2136c25584e91e65058e241806906ea12dc2de86a5075d04961c5800f07c60d2c2df8cdf010a2b545648ae115a201340ef803b04f201a4102818f02ea0684565876d0ee61dd408282ef0e3a332439b8adf15ba018424184e707a2047405584b281ef0bf423d40d3840a320203fc12300fd02be03880f6805f076c5ab400f801e00bc0b18d8a805f391c0078809003b0ce470c400f801e030c4b88402801f030c0b780d3005e007401780d30546030c6cd800f0bd20e2c66f825315aa08b456e803b15a2063c10280af15920be408f822109ce120c1398e9f024a108c7ae8f4084e71a6c35182be824b16fc6cd8add0bd20be41108483023e2b545688205031e01b474f842301da111c06a82731982142409285dd077620aa092c5db02161eca057c03b04f202ba017c02f01a70a8c2df80c31b36003c1a582a701a6013466f8ad115aa2b2c034817503522b22069cd9b0bd20e2c66f8ad104a62b54565822d15ba00ec10282ad022a12240698adf1afe0a5c57387e50249034e156811500d20fa424480d30b7616f455d8ab90ace139c3798429084a1f6440182b7096a3d4434d82bf86f22b9a15bc7e50fd21f0c781878d0f260bac1af42a78186366c007834b009a337c5688ad5159601a40ba898715910a8e0618d9b001e2b6a061c0c31b15099604680b0839b023c57840af823a10ac05741c980d205d2061ce471011003e037800f0a5a030c4048403042a01640f28d011a4e047c72d40c3801e01bc2df88090806085413881e51e2609941f2831d066a1524042806f10121cc41398cb30d36386419080c307ea2e345be8b13175234741c4811505ba3a843e187a4801f02140074175807e063c1568205038602540e4412589e20492007c37b001e33840b7c237041d02be3f680af0f7e016c740407f892e3942007c06f080605bc037800f171a06a45be807f003a2c4a007c16f17522df46708f63001e2d140e682f91756120c08f80f10712029c0218ac1158608fc1fa80650ace0d2c2e585e901da2d5c0c78205088e2ecc35187e1084610a42128a7d01aa09cc66085090a1a0a8c3b681a103ae16942a48ea10f8a05d439788130c4d0a8e02983f500ca0d2c3e187470e3a0abc2de8efa839b2df45898b570912045415682050eae1e943f281cd1afe2ecc35182df0e1612d20e6cb13022a2eac7a88bb301830d143728980801f2d140218af9023a10ac13c83890fda02bc3df87bd00b61dd43a780c1001e06841028b5682df01bc201898700de00bc5be80b380fe2c4a03dc0b300f500762df85a9003a052c0e6401d8a560f8c4728551074204e41b5801b003a396c0b784a11b01073629583e30aa20e841b5801b003a05bc32d8d810d1e3c5203fc06706962d1457c8b5715b600fc04a82ad031e08140e64063847238341f2815f0b7e0a742ee84bb063e018c00b807e852f32ac66687c3052e3c0a150c11516250a7e2748bb2853b16fc14a4027804e274201ac8dd00690a261448d7505cd0a6e036849f01fd0a661ea8eec852f0eac1138db480eb10ac1c383d500ea1fb2028c06b0b7e36ac173841d009214e41f181ef00a107660ec8c5303be3082052c1d901490a564928832851b04b4076804907c211247ac8c1b02c2298a144c5bf043235da135c0ed04d50a1e1d083ac8503170c429427f81da36c213ec283025639a2137c4491a82319c71f40a188920584050422184422b7a135c4431dad096e211847884ab122476a421b84362c62129c3cf07a22e3a127ce610f89068e2e181a284970e846324249821e122432b4247879e1d0a0bac48702e909160fe82b2847b181c3108b7484671b04363422d845a2b5a017c3e50246125c7128d97098a10bc21e802e846318043058bce845b366c5cb42219b362f0a10ecd9b17a1086e17c8afe841f085c72b41f18a5636ec21a8d9083d30d2c3a387c30bd5078e6c08550805f1ac472d863b005e05ba0eec1110fe5073602981cc839f060412241cd8386072639283b51d51071627980b08387) (ReplayFast.packedGroup 6 0x10c0078ca516e9010e021880880ff16e45a740438dda009c0f782211c8a1bb401381ef044206bc56d804b168a2be45c68043069201940078bb116fa2d5c0c782050392355c589878300fe0244390422d810a2b92110c3e50d9204bc10b8cf7098907be03d86ed004e003c0d78b8d0692337c0598ba915b62ec45d5848303de2df40ed8b5683df2b6c0258b8d0086003c1a481ee83f30fec0a18e591d6601da0f7cbb115b60fec0328b57031e16e43cd87d70fde1ca472c80910e8a2c4a0d7c00f035d076e1fd818f0b7208bc1028ca2804f009c40440d7825a03b406b409988ba0df2013c01d004e003c04c8bb1037318145d641038242040a0d7c0850c162b9204dca950df22a9a04cc61d123101ee7b182531719009e4dc8bb2803f116c487400f804e007c04c809b001e01ec0d24071857201c205cc3d90171001e1f980068233019c08c40df8e06037a0d6c3d904a9069e3358cb682c7010c73f415f826206b2003c34b000d04661a48826822f019419940dd8722362206dc3fb194d03661038d4a8113037464183f917c901460288b7a803f026c00f81f880a30454588403587aa036200fc027042a026c0d3801f0d6e1afc2df80350e1e01442fa8e0d11ba097406d4051803e00d404d81a70e1e088201ac027042a026411c8266803f045c01a81a7004e01441f1808900d6007c08c828881130144013848f02c50146028800f01360e940ed81a7045a229c0f78e6480a3026c0078ba70136009c1168215074a003c5d081a7114e06bc44e85f304cd00d6013803517ba009c01a82e7091e0f8c007809b034e014410c8d750d1a06e2028c027006a123c007809b0112009c2478050806b057c1168027006a0f9465681ee806b00d40f7815e806b026c01383a5045a085400781a7114e2e840d785610c7218cc31b86cf006a113c4d2415f84ea09cc007809b034e009c1f182e7011201ac0af810b09760a2213ac22d001e026c13a83a51cca2e8213ac8a7034d09ce70b8026848f0c6418a85fa848b02c4609422d81360a720dcc15f011102a60dc80a882c7026c0b1422b883e1182110c5bf10ed069e0d3809b03f3003c0d2c1a51735076e642808f1899069e013809b042a16fc14a85de813302644044195846e17e20c2c33f06320c1208bc5bf1419030e0618b7c81d3224462940df8dde1c0454d40d7830a0c440c640d5888a035204dc5bf0136034c6f08808816b02d45be40d3863e0c6c2fc40cf8cb62592061cba9023a2be205ac2a11751026e04d80d7004d02ce5d4829f175502660138215013102a60548a4f05aa29fc1628a8481530c844aa8a4e81373a9c2014099846e3834189826681270e443f6407186323b1a031c1530dd2138a000c7750e9a000201bc11d00e100be1e880ce804f009c5a2802f004e003c5cd402f806e202401785bf045900de324802f805e202420181ed1a8900be0138037005e2e341f28062806f030c01b81fd1d4e034c2014037805e009c5c68221005e009c5c683e3175a077c01d8ba91756120c7538adb00960fe420180931626050c01b8217041e32f4113850916ae0f6c03b4037804e2c4c56d804b00ca2eb40ef803b15822b0c5d48b7d022a2d5c01b818f055a0ec4289850b0eae03ec0ca876d0eca1d8439e81a10e4e1c8403b827503f2026404d822b0b7a0eba049c39507c616fc036829b1b5617741b58367002e196c1c0855b158d00be013802f0a322eb4589839101262dac4048b570e3e07fc1d485151a721db46668d7b1acd024e0ef850116fa2d5c10280a90752024a054c043031e0acc15680b4805f009c5d48bad072202a40178b6a81533d8c0138bad0e861f0439c87b70f7e1dd41c881df0a2a010c1aa83491d4e2b6c032804b00c2100c0728b5701d2063c5be81a70e3a02a47a98af881271d0c3df87750a2a34e45ab4027801e009c5a1802703b6009c7538cde80c7057c24a849304e5009e013800f0126018c06f816e80c7024c007816f0126003c0138ba101662e2c03181a48167077c01d82470f7e1dd430e8ba70f5e07f41598b548127024c2ac85bf1065006629a852300320dfc08b409381660914013808515c22b5c2f380928167091401383e502be3a9c24a8493016609ce6f2891c848b009c139803b004e3a9c0528891048e1efc3ba861d011e2ddc5a782450f5d09ce404803b0a0220e40ef82470f7e02143ba8ad515a208141594027804e337c013800f16863a9c0edc08f167905d609d8d1a804f009c684802702ea3a9c0478b6c804f05d4671880902ea009c4f485bf080602140ed8ae1045b08dc4a841db83be091c3df877515a21a640fe80d2804f05d4013808504422b7a013c1751672009c1c98838804f100c0ba8b39010a2b840138092836704747a840279672021457081df09ce0f8c2df883f15aa2b441028027159209e408e839514a228fc5408e3313ed009e56883e30b7e20fc56a820516722b840ed8227004e142414d8d39159606cc3b6422199a20e5400b80210b09009e1f185bf107e32f42ee83c904b21aac226855b004e0cd20edcb3903da32220bac00f02ea25c40d2c08f16d105d6007816f810a2b620b1c00f011104967b68b42820b10ac432408997362b640448b6881bb0fac1f78be6801f003c6c5897101b903a65a28bad16ae2ea45c681df031e081414c40dd8806))) (q (ReplayFast.packedGroup 6 0xdac00b8078841b338c0c241c5894a083457841858012071a0b7c3fd02d904de34d842c82370cfc14b40f7854e046a04ec83f1e9a14d46de4009853e03dc0048ce3013900261fe84030c02002208dc02102dd002608d809d026e02145718ad100d216e40048ac915aa0e5c6328acf04f2128c21183d10042057c2208adf0b520a44273869b11f2157a08dc3fd0236100a0b7c39519a2358400b8ccf06d60eec6c3411b8c02046c04e8395067e182c3038bcb178e1afc6e5821718ca1c6c38b828f030900860a980208237172430f41038bfa2efa04ec1030c0205bc08d819107fa009479681ef038a181c2dc806906962e0c5df89311cbe1c9c3e287930fba17bc04e8b4683df181c5ae41c587fa07bc01241918c0e2f1a0b7c11b0273181c5d0411b8272046a0a7c49d09ca0c64709413987fa00941d0814f07fa009479683a117822d7c09c8345046104e624184e707160f4448987c504621e4c4c085ef063a29ca08dc4a5032202c40e2816f02362e8c5bd81a90aa2092c57b813908822d0c13c829113b506461d08ba3029f0f8c295836b002e053a0b7c5c91745040e3008103026f02143038ae082070e841fe816f0716021457181a90aa2092c2e48cdf1592110456a829104f2101c54040f7853e040c07b81af053e04dc081411b82362dea09bc239032203de72380f719c6075424184e707d60f445d2834b026e3dd41448b870d4e2d840348e1f0c26108c21b8bc88513184c78981e5179108760a48288826f0e2c27384a51696088c58e82a5170e04543098bc90c2e08741d081b7026e27da152c3eb07a22d8401d804d0696120c6588c3b0549088e5a5834b09060fac1e882b916962e1c108848307d6172c1e88b61044616cc0c78ca30c2e089c797821c85732d8401d804d069632c4048874481ef03dc7498bc3100204ec74c8bcd163a0ae46e58b028573139c1f587f508a20a8e1ca8e8c81ef03dc3ee8bcc81ef03dc0eacf2d178503de027848309ce0fac5d2804d07160d2c1e88bcd07c62d2c58e8b610076019c0c782a31792077c0f78b8703aa045430e81c917a22c0c1a280470656142469c88c30eda1dcc3ba80910f863c0c66487371c96089c259806108a2099c21180e501ed0ace35f8bde854b02440f18b028547132c026834b07fa14ac04d821d1e9a2e1c0e481a91605013e11a804e82070214151402199a2117c42d8017004223dc53c40a382061abc35d852708a62b1c6c0845d0145040e1ca804906d60eec08142a3853e0a8c11683fd05722b7c27382b315c2003c571815d01e60e8456c838b057a337c30b89b9068a19f454a8aa5054a19dc418872d065e0aec108822314bd0af61fe800f15c614cc0f289d905690ae61598ae1056f0ff40078ae31afe0ad630b89b885670ff4007861315c50a9e22f806285470ff420140f38ab203cc41942a18f520b82123c4890b7201a417282050e4e0ec43cc42378ab220340118237048e20cc2fd83c513ad02e610480b8853f27a40468ca516510a763038b9285372e5c3008b9484e70444428848b04e5058e28b816285330fbc1f58ade820b143c0824297829a0a260908188850b0f1473d8d1281ab0a1406a4273855a3e1212fc7411ccd09766fe87b684ab0424782820c83eb37f45a741e7871a392a0f1c12b126d00a609783430052368c74240298d8200a2081c14b056a040a0e1c3d9175106e60f385aa833f33340fa419d999e1e520ccc39d1ad905063698cd50a760dba059c0b30136050412a415f8b82170c0f140b3802a06e417886ed013602cc00a809b0372070c36c800f0dda057c295819d1562067c10b821516fa097412f88b3148e0664541425d8dda227454d86531d821b3c541868f057a2a320cfc09b03720054295800f0dda057c0ce81c30db20f8c6b8825d0b86092c2958ab10dda17243d98a83033e2d120ceccb30bbe085c5be81c30db22ac455a80df0dfa1a8c12f8ab3185e291c760819d150506e612a809b0371095604d81c28443023c5ba409b8136003c311820f8c162dd20c8ce3b04c9026e305809a825300ec000409b801e0054376861d179204a40af861d179214ac20284ed0136097c2a68551074211cc4d4409b8742026a094c015001e18745e481291ae2170c17880150a56177c3768d750aa1057e6af8d0d0b51037e06f8a2f153104a6305861d002a003c2e48bc881cf0f943648217188a33dc0c84015802a083c5d54015802a010c6c5401584e6083c021801507ca13bc376800f17621b64110806b0252095452d8af901ce03bc4d54129801e04a45be8bb102be08545898b4516ae09d675f8d3f05c9057e094800f16fa2ec436c832507ca13bc376800f095a2a6c1888a37027e2c4a094c21709de070c36c83f702522c4c0af873515f100561078015038605063068b6a802b09d4021827309de083c007807b0512070c3028141002a2ea45d68b5709060fdc1a480690b720edc3f884d708a20e74746414189de2d5c1fb834900d216e45d48adb0906050439542898db22ec213ac20f171909ce021820f165909762568a6e84ab357c375869301fd094e11f8d8a8443010c201420f8086003c30581af811a2cda021c1af0c1a083c0218ca516d5083e30581af8386023c0d741c3801e2ec2000c279040a122c0e182ad022220d43b280010ec107be11a820e835f) (q (ReplayFast.packedGroup 6 0x62063c0c5018d02be6558ccd015e07ca0a4c0e51ab1032607586830191031e27084e30932126c0f4408f855a03f2000c08f0001023637189a6810b048c1a2867d0e32052c18c8da680871edc21340378b6637f442b402f84ce0c6c0c4400982860d8a000c037011a0024000835507fa2c940b6802f00862dda017c00907fa00040b6800f16ea00dc5b783eb005e0f940468b25079e0d2435e885f1616019c24580850986108c727807f8f6e01fc3a34085801200dc5b7802f011a2c941fe800102da0f9435e885f1616003c5ba83cf06920424096812f039a2d9404a8707169d00de042808d005e00245928ad303620c744c7402f80120ff46c58009005e2ddc1fe816d001e083a017c00900020ff40b7880916da060c5b784e7090600bc1a1858b119622440e6825503a500be00483fd001e088424184e707da2024000838f16ca00dc0e680ed02922da43038891005e042470d80c6805f19f424184e7007a0e3c37984231c62114472587c50f921f9c3f88943005d05260048001071e120c2738b65006e07341fe8809007a20040a480c70de6108c0cc823d1121060e00483fd101200041c781511d3a0cf40768183093a3ad20b7c00902dd060e5b68b0b161a2bc2058c6bd066e178c67b84bf09fe0a02004c009011a338c65280b082f3001c5af41638f6e332a068c5fd1631007612e8b6080130074004800107fa0214201835507fa0344571800f030a0ff400a8e2315cd034606881908273077c108813881a318040688ae4827309e40b140d187fa2b440688cdf03ca3512068c38f0efe081c0c78227102a185c0eb8c8915cd0076068800900020ff4042840307fa2b8c007818515c6257456a83490ace121456c804d003a2b3c4c38ac915a209940e48aca81a30ff4201860100123364116409b8f8a392a027c4891bf9002600481f107fa100c1fe8009001e000401e838f079e0d240428d0915c6013c14c8adf0906184c570809b15b22b440348df51bfa0b3c3e287b71592185c068409b87fa003c571861315c2185c7878ae6809f0ff4007808515c60adc0c8400980020d541fe8009030602340d6804f035e2eec7968bc301362f2467183a502f2139c1c787eb160603b47a98b61170e18741568bd1068a062c18b8a8681373cb45e1848309ce0e3c1aa83fd002a2f442c581a5170e00dc581404f811a071c04d878f1e5a013c1e78ce303de04e458b8b111632120c00341398b7201a41fe8355074a0fb401e838f079e0d24244816902321d1c3e287b706ba108c09c80071c962bfc22880ed08f1026e04681c707da0d2465280b1164601a42dc809b1eca2cc42418e5f0fde3ab204dc0b10ace026a0eac2ad1f1a09320e3cca5165d06b65dc8b35035a013c58d41ad979a2d7c2dc83ed071e0464580860b179e06961a280ed1c5d060e0048001010a2b8c0c18085045a0ff46698607003b00745704183810a06141fe8cdf08423424116808519a60e3c1e784070c162b9c2c58379030618d434d8ac9023a10ac34b87ec8307162c31a80ed088e047c565824715a1028610a81e51bd614b4691400980120284118808d016218045dd8ba507d20a245b08b87017205e60278b1c81a30d7472580ed1da62b9a050cce30461026e749853f16650026000838f001208c404680b10c022eec5a58ba503aa331427382230f7a2c74664861701a206b465d8b0311962e1a004c001071e08c471d82270c023dcc5a5400180022d9c00081c7041a002200cc3e1014100260048001003208843008bdd16e5006600481c700020ff40bc80191b1608840d28b3d16e60d2c026809b039a060c5b7843b05de1c8c5858b651d562d3a0c1c95d0daa2d945a78183161500660bc801916e50026000800916d9071e00081c6851f04bc69742658246053477e8e48824b10ec1f089470d3a161a000c001024a07c67538d9b04c904961fe840307fa003c30f8085024a06463098ae0824b030415a409b851a261a012ccab199a3cc2000c009000200945c783a7172e0a741fe829b1e5a388c0218b98804b27a4000c009051e0a5c012819104ca2f7404d8ba516960d2c01d8f2d0876261c1778bc30e462c0c58e8b8700022d8204dcbdd01360d2c026843b05e2261c17787230c0e2d1c57f8b5d1632060c5c1409b97ba2d0c01d809b1742077c21d898705de1c8c57b8b1116f609e45aa8125031e25a4172409b87fa07c47968ba701362e7a0c8c265053e06445e686131791064614f860103210a7e012829f054a1b6c5a542a5974a01341f4834b179a0f4c012803b1e5a0bb41778bc316062c7404a848b19622d8214fc6db0c022e8c5a4834b009a3a1c17682ef0a4214bc5808b1b1a8226740978b8503062d7a012c3fd173a2eec6528024852f338c1474291829a3c02147c009046234240428ae305e20612118c6010459006616b8395003224720b9c12f02e50616570860715c905ce4b0858c80f30c640b986bf060d0026004818500f208361fe8ede83d30124531845308c60daa0d1c3a11a9a0d9a03cc00916ce0614106800907fa0694110807904622c2c24483fd1b1601ac1e883e303d22dbc70a81a3002e251c4488007169d07a6585848900ce0e2c1f483d109ce181c5b885510352108c0e284b303d21f9203cc22107fa362c03c82318c022dca03cc3e30292181c5b883a10a56) (ReplayFast.packedGroup 6 0x6c207ac00f050a08dc0f4838905b6097206ec00f050a011440c80f504b9027e04f811f001e0a1452a80ed04fa073c12e82070b66063c06e81b1046e07a41c48309198a06ec3db8375048d07be21f8674809f2734164804f06f607bc75b8081166a2ccc5958ccb072202663db87b90f8602620f7cd1706f5074e28782d483370ef4207404f8592020459a82811662066c599804f19961edc1fc83d70692120c0e9419b9a2e0a020b6c1ef0509044e1a483d51aa5041622b8bb8817f2dcc6658b708087114412d4009859200245ca80090086021e4e6806f039a1e7c68b840f17260eec208814b0c222e62021c0091722010c0048c2708223adc2078383079a0ef403acb8b06962e3c24183f916a637d43e282cf1d41010e0e6800980122c0403a80870086002405f8c2717721fb43db87b90f86103c15b80e99d6e2e8a05fc391178d021e0048b0100ea010c0048bc717820fe41c88c2717723adc20787ed17460ef417e40759a2e010e142800980ea00240218087081e3adc2088aff15ee0e0c046c2211995021e68b80758462010e021816d0012021c04682a7017e332c3db87c30722020c0748b69055e11446b58b0b038a122466b807502760d9415840e999961edc3e187b90722103c1dd8411056e052c3088ba6817f20dc3f687b70f861ee404c8ba0811b3adc0468ccb0f6e1f0c3dc8391184e103c15b8b9c811b309c5db40878012010c0b680871d6e02343f687b70f861ee40408b2b01330adc207408d87220e240408c14810f0204027cc27165d010e0b68009011a010c22f806308be021c040820d017e2c1c244811319ae041409d869f06ca088a021c00902da0234145804f03d21fb43db87c3055e11440418d6b008607cc2528265053e122404c40438fda1ef4664842b07ae08b407484890085013e3f687b70f8602041eb8349048a08341fa82af08a2013c05fc19b0c22088a046c0bf048e0234107c20f036102fe0f482470362332c3db87c3055e114405f820f8c2209520f7cccb036105b668b81ef02d907ce1eb834907ea0e243f687b70f860abc2288d6b0106083c2448dfd03e507be68b81ee84431edc3dc87c3056d07be0f7800906f610ac25283d70ca235fc0f4825507121a7c3f687b70f7a1f0c66482af08a235ac132829f1c4d07be68b8247001233641bd400980122bf400482f704422bec24183f907ae0d2457f8ccb0f6e37f4577400985ee00240f78bb50822103c75b8383077a2e7c3f683f505fb1edc3e1841b059f152441941ef8012088417b82cf03dd07d6041848307f20f5c1a48b71199607d43db42cf89060fe41eb83490822103c75b8383077a1fb43db87c31bfa20cc2a48ea116a907be5db8ccb0f6e103c75b8b9d03de2d62110cd17001107c604082ce83a737f459141bd81022cba004c231001208f204cc1bd0d3e0412021c113191606f2004c2f700120fe41eb83490362332c3db824709060bfa004c2f702da0fe400483d70692091c24187ed05fe1eda004c3d706920e0c1c481e90ab208dc04c88330b5a344c33d85a30a1214c400484b1008500261fc822103e200240e942f78106309c11882f7038e0bf411e40878722021a17ec3d7069207a41bd83070362097466587b707f20f5c1a485b317ae0bf4132430787f215641ce82370132097413288330b66050c2e28c0b02121b2a17bcc270462071c11e808105020bdc0d88ccb0f6e1f0c157825d19560fd41eb83490b6637f45eb84d304ca06643e7430599960c060f787b685ff37f412e42f784ba0e2411e808105020fd41eb834900960bf4132803305ee073c791829a85fb048c3e741ef877a0fd41eb83490e761f0c6fe841b055e15242698f1d0bed06563718194809f07bc0278b0685ab16cc16a4073841201cc05c42fb8a22077c1038b1e85ef0ab4245820907f2025408887fd0fe61d940098d5a85e70cfc10980aa856f0ef41fa82b705d736dc20d42e9969e2db45b48b0b16ca0fd405c42e58406097216ecddd098d0b5610486a10f75050628882071a71042e085814085a700ec01c8aec85a312940008284859f020c59242cb8a2200ec0ef880e8067081c019414180920502059c4cb0165007e24c801e859319cc007403380ce00ca163c11f10550b161ec897885873e3c12e42c181720a6a15fcba316f62d5405c8b10857b0f6408b411d87b21a9c08e84b70fca1fa43a3874d002202f215cc31d0e310ade39e87c5160902761f1809c82e3030c0b8829a856b08140c780da8387020c5b340018002070a05ac0010169030e00080c283b300040ec42a580022d8a14fc00112e90a760008376853700045be429980022b0214bc00117610a260008ac2850b00045d7428180022cb2132c001162509760008b5684ab00045d9424d800213e2123c001175108f60008baa8463000457c422d80022ff2111c001183908860008bf8841f00045fa420d800230620f9c001186507c60008c3883df000460241e980022e6a0e9c001185d073e0008b44839b00045c641c780022daa0d8c001175906be0008ada835b020c5b441a581062dca09cc3d7027106660008109024619bc58941678a5a059a058c3e5016100be1a2802e8323052c1a283bb039d061614286bb0e2d03d62d980f48013122c00441838286302a062c31d018905be59f8e6a82970d1435940198262)))) (q (q (ReplayFast.packedGroup 6 0x17610a81cf01d60972027c1cd1a2e013c1ef8b9500123e245cb4051801201445cb404f801207345cb8673172a013c028c3a31f11013e20581cc806f08bc12f8368805f120c423402387ba049a00bc86f070e093a009c205039d0026004827b001e0a14670805f00260994004801701ee07a40298023048e122400083f5069600bc0d8825d1bea1f140f3845100c5008e07b81e90696003c1f081e1092210ec6e88231051e097414d81c9039e32d4484814b0d9a008c12a402f8012017c00b80f700260e846bf81e904aa00bc01b804708860d840768a6b00a211fa01bc24707ea0994118806d067e00dc0e7813304b900de03781e504262072017c3e108763744092802382ca060200bc009005e005c01b801300be091c132823d07f2013c0368443072a011c1b680ed119e04ac13581e301aa008c2db8242809f017c025823d07f2004c1328143006e005c1238231053e072c3b18cab0e7e1f9403b82d9044e09541a28c8904ce01b410981ec805f017c0178009009e005c0098247000209940f482a50696014c02e806d853602e412e405d84d6078c0e7809104ba00ec658402f802e004c027802e802f00dc004805f07c210ec00b80470ede233c076828d025a3b6c7228233045637e200bc05f001208f40098265028600dc0d8843b07c2003c118805d072a0b5c48e8cb5002e073c1c0817303be156c41e829b1b72377423f8279098605f40f68a2880bb004c02f800904ca08f401b825d036207a41c6834b0072025402583f90286122c14c828908760f8411f815d00ca017414d81110252270c156820901f232a40e787c5015e1d840e8890917f6079c3d2852708aa350425f869b05c20b7c13b86110f2d017621d83e10b6a04bc35a83b3133a039424982fb14c6073a01bc0090026017c079804f000a01742218361036e10dc123800103d2142412a81cf054a0d2c34f825d040e00da02ec00900be03cc0278013000a00be12383d90462099411e81e9053e050c1a580dd1815001617686db1d0e08c4132823d039e0b4c284852f0a4202540a18d41133a04240cc812f0eca1d8414d87750e9a084413c80bb00b60012009c073001e0a14670802f0012017c0f48075068a3c5c34d8013039e08dc0d882ef00020b2c12e4013805e017c00481e900ea0d141ca8f170d360bbc123823d09060fe40008c710462003c032825d01120a6c0618209011a004c03682ef02160ef41048cfd0b66012434d8345090602ac02e836d0a1206d42eb8269100e089c0cf405d8072108c218811d019e017402d85f904b222aa046cdfd006e1f9428487a1096d02261a280a31e2d01d601781e9046e083a017c00f050a338403a823d0112120c02f825d013207f4104808d005d02661fa83d90696017c004825d1bea1f146388231068a00e402980c103620e3426483d91bea1ccc2b9856900c200dc07286a7031a0236090829a8113002402f8c710462095412e869f09d2120c1ec805307ea0d2c03285b31bfa387c3f2842305b202b405b8cb1039e10dc0dd4087839e0a1c0d840758012017c177824680e712740ac40718dc60d040c2819480bf0dec13d800880a335447a5404f80de0fd4044400980be3adc164807100a2002411280f503d602942a0804f048228e2027c16f0415002603880510012013c02f807500e6103c68b8411077e0e0c0c8808d010e2e52046c3cd13ba00f41af87b70f721f0c15b8ba1174e18445d140718012013c0768f5300a203d42a08071172a2d9c30a8b9280e303f40d2405180ea013c15382c900a20024027805f00ea01bc3cf807305f201c40d2808305d1014602f8eb700a101ce096899680e307bc76c887908460f540d6803d071202641ae405180ea013c02f80f500120be40768c27081e19cc208809f1a560efc1c1819100e201cc028808680e71b4458d8bb916be2f3c5c28115055a1a8c54589eb0e0a1c2c5498a8508d205fc26f4051807a002417c80d3011a2dec5aa8b1100a201ca046c3f5011a04165c18b1901722d72069cbb716fe2d640e98bbc80eb034c03a82c90349034e06980750385034e03a804f001203d406989b103ea21e2069c0ed025a10fc0d58a0d01a6061a07ec5cb13ba07ac09e821f014a28e207acd1700bd01d6027805f001203b461386731d6e3d4c20783bd00ea2d7c5ca8bc117722e8c5c280f510822c6a07ac48307f20454156814301f61d843b187c70e7e07ca03ac04f00be103c1de83cd1a2e3adc6958411070600240768f530ce6309c16380f500ea2e4207ac3bd079a03d407e810502a60fd405c8b5b16ba050c66587b70e761f0c0f9c2eb1ccd054e5cf83f9057d04163538349162e2c645848a5307f2120c287803681fb2e045c18b7b060a2d4207acbb5020a2e741808b5880bf3384004804f00be0be4132800f050a0734076825d0b6633641238489013e0a6c05a8209055a02e407e83f50f8207a4328816c813f04ac19f8153030d017e67081cd0692003c0278009047a295414283f9013e0994245805f0536035c05a87f304b9017e04f8265047a0fe4007828514aa002402780ed0256012c06b82471caa095434f82f3039e097428b803d069200cc02f880e81bb16cc12e409f847a0fe4007828514aa0d24004804f01da019408f809f0536035c12384830d4e111c12a84e901ba073c07a81bb8c22) (q (ReplayFast.packedGroup 6 0xdec670800b03d2014c00980f1003608f402c8009094a009c08480b5067e085c03c82b304aa13a404481f8804f0dec00581e900a6006c11e80130286120c02c83fb094a00fc11e814301f203ec048825d006e0ab403d81e3053500863a0802e8023002c0f4801b047a004c0a1848300b20b44010400b99c2016400d823d0026050c008823107f6009c14285af05a203c4252829f1816002c0e5803f8ec61cfc017401180b2009c00d823d0026050c1fd806f0806012c0768011005f022403b401180b20a142d782d1003608f4009814307f61cf439f875f02d21fc4008802f0ffa09540848446804f097400d823d0026050c02c83fb00ca08bc2dc80270462372c0e681130e82010a013c059045e006c11e801302860fec03a401386f6099402c8013039e016c0138285007e06c42ff825519c219f41a282b8807f01fc013cce10fba129403d81cd00de006c02d8ce1004e06c411e8059007a0e4412e8bd50f6e1fb41ae823108462932013c31d007e009a02dcce1011a097402d81b1003608f402c87dd039a2f543db809904fe024c1184099811a1f740e68349094a01ec14d8099042a1a6c3518255068a177c5ef8263063202a204cc059011a09742dc801b047a120c032826d0fca02640e6809f084610ac5268230813f019402c825d0b72006c11e848304da1f9425284b7018603b44204099894a31c417380c317e1023602d808c80ff01fc02c408d80b206c403fc5fd0509016e02d807e811308bc12e407f850a020c0e381e500b217fc134834504a9016e67081e509e9004e132801304b900fe1a289808027006c11e848300b200240c780130536048402d803f03fa07fc10381c7050a0cfc03c82b304aa181400a8359036100fe2dc822f07f6328c0058121007d016e252807b05a2004c14d801b00b2012c090800900b607f40ff81c7067e172403c81b10566181412a405b8242063c01fc06f01b604ec404833f0311004e0c780590b72065c00d823d07f6129403282bb002603ac3c187890e9a1dc408981cd18e208c4061803f04f2068403f82d103be06c402d8551084605c203fc279007e0164075878519921e0c3a681970026063c00d823d090601bc0ed81b30016004412a80db017604ec0a4880880eb072c3b1873f0085016600482968087012c03b404187aa219a010c03704b9006e1bd80178042006c1a48009052e016414285af07f6005c24482bd0ea603c402184a504ba02e414d833f119608c414f842b008202547758118802f010c0108059050a002414b83fb0036129413282f9109a053411881e900a6005c0d883890fda1efc3db87270f86106c157854908a2138c12e8009052e08bc70381cf0bfe079412a8f1306f2361475286e10e110166010806f1012008400d8009052e01d413282f9046221340f48053002e06c41fd83d506920574265806507121fb43df87b70f1a1c9c39d87c3055e01640e7825d045e16e40c780eb00ee1f340fd80e3090e051203ac0430042006c1ea848900ea097424480f100120a5c1fd83d506921294032822f0b7204643eb82310f1203b47a9829b016a075203ac03d0096002414b83fb069201941c4839103d206c421980a10462073c04a825d0b723572021cce10043006c01e802100ea0fec03f8f550746020c5b985af01122da41c4804316160be46b58af108a21fb46be82ae80870f541a48065091205a408c87cd0f8a2bc43c689ef01da010c1ae408996e616bc00d83fb07aa0d24032845f109a10cc58581c515e212242158095057a1d1c3a987e5017a12dc072847d056101fe010888d00ea008400d804b01060224585848900fd022617c884d15e2005c5b4407f8042006c01e80750722020c1fd83d506920194044807f06b90226010801b00ea020c1ea842308562bc40768b4f000e0aa45b44075804200d600488828043006c1ea83490012132c03286731a2e3adc0108ac5174a2f245e683f50712332c28787b719561f0c157841b08a2152c6b58b1d09121d1c2d88035170e3c9c19f8b0d160500d624486a7022a00d40d380e301c203e2010ceb71a2e19cc025801b07aa00845d18bc7002e2c0417c805f963612240bc402187f63adc68b801b07aa0d242d7804f1f2a0e2401087c50f7205a43f6821a809f17f45d040218b5e0fec00d8d171f2a0e2415784511ad62c6408c8aff1e4e041200dc04f04f6013c0378809003600840e78009052e017c039c5fd0361017e0048297050e01762ff82548043002414b801b007617f40d88021029a0be424e80f7023608c41ec84a50536030c353821104f2017440587a905c20b8c1558321020e062c04880e50ea101761d082970b5e172c2ff85d704aa142433e83790b4633f42b2402181ee07a4004829700360d2c2d783fb07b2019413284890f321c9c688825c8037002414b805f050a06c41f183a10a560dac00d824b039e00840f481a90462057c2528073093a053408081070536030c155827919c20d640fe805d0bba1e1434d82a080e70d2c025806f04ca2024036c24b039e06a411885c90536018e0e4825c80bf0a1407b81e904a21f143c08083038e018c02f826504a21f143af84a5067e232c118829f012a072c0ba803904a21f143a580bd091a108c17381ce80c703dc04181c7023607a41288083038e1f143c0805f8536097407587dd039d) (ReplayFast.packedGroup 6 0x3cb40e340119c8e0a5c008860d135d0046011815100863cb4011845f009200d4376815102ba132c0258011003e07640f583a5051629145158a3f147a09343fc87f710521da4736829300b1007e796801f009200d475a83bb1dba162c0184011803e01ac01f804f0346126c0088e12807f00fc027c3bb1d6900fe02480351e5a012c011845f02a2391c01f81eb06ce35cc47e81b08097008c0a8846d1d3901260a8898f1d3a147c18e804909c500d60a88023006a3a7475a804988d63a5a01ac023006a0544021c4671d3900d60118151006a007c06386e108a6240c01fc46b1d3900d67968edd1d1e01ec70a805500461144723814f039a091c14b826503d209741f984890712244c04d402382a22222010c15b1aa9007633e83a10a5606e200dc31f063a01f2002c06f0106013c002804b00ee008400d839f0746008c7ca8048800b001403c8022800b006c68b8083009e020401e807f000a01d4029807700420f64024850f19961edc045803f006a01a42d9861106ea010c00e86e3010a1eec104807100a1021603b802100ea014c34d86a70e2e0d04028408380360e64037408190fe006a03fc01b00fe0e8c037407f80ea014c03b802107b2006c02480790046332c3db807f00de0e640278081007e00d469580690b66052c1ba801c810301dc30a802080ff012403b80210c22010a03cc27b003501de339801a80eb309c00d406f8822006a032c48304520972031c1c704020972030c06b0325016e27b8d8a801b003404b864f0a3a09b2002c00515990166002814680a7001456e4051800a2b52027c00515b1012e0028ae4809300145704043800a2b9a01fc00515a500d60028ad08047001456b4021800a2b8a00ec00515bd006e00281ae802f071c172828480270a04275823c80171b641fb84ef0e6900261c1819d0515001604180050016071c00980090bfa3cd45b84005802e001411e80130012006c2ff817704a9006e0398012802f309c0054009801600246138296801700240058bbb0016004c00e800b002d001600280130016006c0108023048e073417680728047001400d800b138e2e3c06b89cc8043002414b89c7172d006e0028009001600845dd80d70035008600983d7069201bc2d7802100463ba43db84030102332c7cb40238042002c0de837b000a008c3254021800a002c01080d7048d008600280130016035c01f401d8bfa2eda00bcd17048d001600b80130012002c00e8297048e00d40028ce10bfe17f412a80850361001600582470026002414b8021039a001414d812f04660172002c021039a099400582470026002414b84cb0222001474481b10eca1d843ba87c704a207a416b891d009214240e7827904223452010c2650096122c0a1801300120a5c1fc834907ae008408b403586f6007600e80350106004c68b85fd16e100760098009001600745dd803f9d6e2e7468b8bb71f2a09ec5c7401d802e00740278d17007e0d14208827b0052004c2d783f900a20d241eb804302863ba460587b70222332c5c1404380260f5c1a485af07ba014c58c80431dc23892029c5fd002500fe00e8d17002e013c3548411073e020401f404f8012013c68b8bc8809f004c00486a9174a0f741c68081166e104413d8b971996013c3db87c116961cec655873900a6111c08481231d122c7200ec013001200745e88d170c222f22029c0090072020459b804b01ca11c40308e2503ae2c740a18e891cce04441138261170d013e0098ccb0f821ce41c88039009600240ef813900c23c645c3401d802e00742ff801280870fe4084812303062c6201fc01316522ccc017cf951655007601c8d170d52007413d8b98803b004c1eb8ba71796014c437850f070e380a00bc013001208c45818d170bfa2bfa009c01700162ee46138012802f19cc009c013050a338400e8255002e009e059823c802f005c09d800b048e020414083e5004e048c712829106320c342718467030d009e00b813b0016091c74181e906960204140819719ca08c44ae829b0096018c1324017803a002c12380810502002414b801712ba0a6c02582b504b90076040828100120a5c00582470d7a1e74073825d1e36142414d80c90461005e11e80b304a9004e0098017050a01bc404800b048e002414b82150162095400e8605036100765ee83e504e205ec00a40178ce6002c6138bb8802733743398b488023126c34880fe80170024040801100162cdc00b8bc2801700fc009808100220074013802f1f2a002c75b804e805f2ccc00b8bbe803b2ca400b8b908023009c01f83d9002600240058065090600445cb8b93065a3adc5c5401189060fe4013803f07b200241a480111792007466540118692120c1fc8081004e012c008803f07b2002c03285af057a1d1c3a087b719962ccc01785ff00ee2f2c09d814308220d140c48b190706047c75d402f804e00fc1a483d907f2019424185af0e8e1edc665822f16b900460178027007e004c0e183d9002200244d883f90906220c1a480650b5e020c3e6878d017d00fe0098011172a002c00880e907aa00440048bcd0016020459a80171a2e2f045e3848302f100de1ec84891bc60922017c01703e1009e68b800a8037020459b401384f6002a008c6730017129402c801b047a004c078800b03d20044118829f012a022465440118022))) (q (q (ReplayFast.packedGroup 6 0x37f40154053984e006a01bc03704f6006a022c15d009900f601e800b03d100f6026803d00aa00fc0fb81cc807b0d5401f805901da016c1aa803f00f6003c02a804506160a6c01e881900a6091c1328297019a097201ec03f00b60d5403d8011001e0e2401e842306ba1edc11e8247052e2f5412e405b80aa04b414681cd007e016c21f852880b70d5401f80598022005412a4057802208f202ac98700360154008834b06e200fc00787ab052e01ec11e81cf00ca091a02ac04b035200fa025c1b10036012c14b800f0c2a0a12025c60900350006000804a800b087400240538002018a028c06100090076000801c802f000400b404f800202fa026c0011b15011e3b58004808700045bb40418476001201fc00500023b7201dc00116e500de0008b66806b00045b6403380022c2a017c00116dd00ae0008b4e804f00045ba402180022da200dc001038d004e0008b708013006c0024001800200240098001004203a433980008043004c0008021004719cc5e640218002345c0098001004219cc5e34021802600040288021079a0f741ef805f1771008620780008027004c65280048033391c0024013800a00040098009003200840818bc28013345c00580088033345c0004013800a338c0008d170012008c0098027044e0062013c96d0009008e000800900a209ec0118b11163a2c647ca8b0e80470014000827b184e1e2c004856300a2122c0128019044e01f418881bf04d207b4109813502d6015a00cc48b00ce000413d8c270f16002401285af07ee00645d08b8b06923ae466540198002002413d8c270f16122c012801f0032008a012cbc9174a2d845cb834b07e237f40b1402387ee122c033800104f61e2c028834b0bfa30a45c982c3176e032c3db803d0c5a37cc2ea8040803f2ccc59b802f16510066002813b1aa9004e02880d116390026002823909fa01f2000c00b03d201341a58009050a0144132804f047a122c1f88013003208c400081cd02aa0e2412e80331bfa073c3db816d03ca3c4c0ee829a8003001402882650016013c11e8013003208c40f483f1009a0d2c004828504ba16cc00f824700020a7c05c8c3b18160a6c0e7813b1e26207c0f28073052d007e002800b03d2013c11e801300320974118805104ca122c0048285003e391c14b401f808610ec1f0801f133a0584249858700e5007e21d85b3009a0d2c084812f053608240e4808f039e1f2c21b82510361006612e81e900a2099424583f10032019c00482850b66007c0e7898700b2001400482850eda05040d881b71b36017414b401f851a09ac160824680330d2c0048285039a055401e838904ba37f425c8005039a0e24004828502aa01341a5805104ca00cc6fe8df5039e1edc3e2816d083607946cd8549052e3a9402e4013801607a4027823d07e20144132848b009a0d2c0048285050209742d98013039a055401e8389006633d46d98dc3039e1edc14d8231050605b41af821305e9004e00980ef00a20994027823d05020094004828504ba16cc0058055027e07a41f8834b008e008c12a8035003e091c17680191045008e002802314d634a200cc13103560a52009c009050a09742d9804f047a01441328281027e002c0f483f109160d2c033801308a208ac00c8231125a009c75f829b0262091c0008d9c804f0d2c3b087630f8e0edc0f383cd11ca06c200cc3f1009a0d2c028826500ce00e4200809509b21d8439084ef0f8e063c12a81e7010d004e002800b00aa08e414081e9009e08f41f8805104ca009c1c18013046210043b087c71d42152403e831f0bf5004e021805104ca0024142800b009e015412e8027074206c411e8281004a04fc0f4801307c2208c0158255052a007c1e285c5003204c416e402b8086208c715829b08f6036433c81cf0a4e09ba009c009050a16cc140823d07e20144132848b0696019c123800100b2043c00982c5006a1db43f28749053609540a084b505560d0409b81ce804f08f41408479004b108c221875d0461007e14e829b064a1a84104810d004a1e92005cce300090026002800919c607a2004c00f0016002400f8255068a0a5c12e85b9048e01441328011047a122c1fb8027039a01ec1c48119000e08c40d880ed006d009e026834b003e095402882650fba01b4029401f80120044013400b800a0024008800b04aa0d1400d8f4e8017003c14b8605002a0bc40d84009803e0974002805b048e004c11e800b04aa003c02a828100a2099414b806905363d342848009039e00ec01582a308ba0272015c0050b72091c1fb81cd00f60d245ea8e410f6e1144015835e801300147a685090d7e091c007829702ce00fc00481cd00f600f45ea87d480d3003c14b85b900b6091c11e83f705020144132806704ea3afc0e787670fba044c0e6405b847a002c12a828100a20994007829701ce14dc12e829b04ea073a005c00f00aa0144132800b003f003c00f400b8502003c14b823d002a002c1f188cf04610166123800106e9008e0028d2900463c3202ac4f70009014e002823506762fca028c005046a1202027c0210009012e3d18b348093055c002404380d6001201fc3e3043214e41738d830bc900de4c0831f031500d603380368063066c67d40238b8a158200fc00508720014339805b00230014008898f02a2031420740118022) (ReplayFast.packedGroup 4 0xa1200fc01b001e009a00bc015048d004e00f8012802b005c1f2840f0036005412940278c1a0a5a00ac02904aa0044013802d002900a601380290099009e01386730089009e0138c2700ae00cc598402787ca103c01383e50036003c14d829700420a0442f826504e60972013c3e5081e1af400d89af01660f9411e817b00a1009600980238032007e045801e8033057401e8013003e345c00c80230ce6180c5e34023805e006601180191a2e309c1648bb7004e2ee2011c019184e2eea00cceb7004a006401140259a2e0f5413d80191786120c012401f803e19cc59a401f805609ec0208d17003d01061cd8b33004e235459a403d802200ac68b8011166e00bc599402b8592345c59a80271665005e613803e800300ac00b8bc7007600bc5e680190001005e68b80168057005c01e8f8f007a1854015403d8406004a000c08b000100d60538170806700440264031807a030a017c6090025009e30a8012804300f41184013800e3adc00d4007800e0b2402c8053006a00dc0108031005e120c1f883d5069200ec02780550f6d001e00d8d17004e014c01a8031005e120c01b83d50042001c0094031806e014c01a83d5004201640098031004e01240198489000f001c015403180b2004c00d82c90076184402180410061016668b801a80ab)) (q (ReplayFast.packedGroup 3 0x120c03d80090381000e0008015007e012c0078255009a162c0188021002e0734215834900720a5c11e8299051201ec2b387e50fd21d343c68003017a00d400684268013005434d86bf006212da002c24b0039000600d80050ce60002002c047000a009c00d801900221bb44658008800b006c009801b0dda004400c8047000a0026014802a800b0054023801b0032007c13d8005059a00b40048303031a140c23a8410805b006c00c8047002200ae0048015003609ec5c78b9109d2037a014c0150ce61b4200fc01b0026011c00d8019006e007c004825714b9009e009801a803f011c37b86f914b1006e00d801f0c32) (ReplayFast.packedGroup 2 0x200340058007001218540014001800a19cc000400d804a0002004cd170001000e0018b92800b000c0008b95004600ea001c27b00030114000801105010006000803f0096000c00282548007005c01081cd00121fa4001878d14d1002600a8001007e012c12a867d0042005c0e6842b047a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24624 : (runProg 6 (evenMask 217) (s24624,get4 s24624 0) p24624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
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
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h6 h8 h56 h68 h70 h85 h89 h95 h103 h108 h112 h120 h123
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u92 := (R u95 (R u91 Z1379 91) 95)
  have u83 := (R u95 (R u91 Z1387 91) 95)
  have u75 := (R u95 (R u91 Z1388 91) 95)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24624 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1097,Z5156,Z1097,Z1097⟩,⟨(R u56 Z2028 56),Z7394,(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R u56 Z2862 56)⟩,⟨⟨(R u8 (R u4 Z358 4) 8),(R Z4164 u112 112),(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨Z1331,(R Z5610 u112 112),Z1331,Z1331⟩,⟨Z2276,Z7770,Z2276,Z2276⟩,Z3105⟩,⟨⟨Z666,Z4452,Z666,Z666⟩,⟨Z1545,(R (R Z6914 u6 6) u70 70),Z1545,Z1545⟩,(R u121 Z2525 121),(R u56 Z3278 56)⟩,⟨⟨Z809,(R Z4670 u112 112),Z809,Z809⟩,⟨(R Z1814 u103 103),(R (R Z6987 u6 6) u70 70),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2661,Z3519⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3840,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5186,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2112,Z7504,Z2112,Z2112⟩,(R u56 Z2878 56)⟩,⟨⟨(R u65 Z441 65),Z4252,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1399 27),(R Z5761 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u101 Z2322 101),Z3173⟩,⟨⟨Z700,Z4510,Z700,Z700⟩,⟨Z1606,(R (R Z6932 u6 6) u70 70),Z1606,Z1606⟩,Z2570,Z3321⟩,⟨⟨Z904,Z4732,Z904,Z904⟩,⟨(R u108 Z1858 108),(R (R Z7005 u6 6) u70 70),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2693,Z3593⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1202,Z5376,Z1202,Z1202⟩,⟨(R u108 Z2157 108),Z7633,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z484,Z4320,Z484,Z484⟩,⟨Z1503,(R (R Z6069 u6 6) u70 70),Z1503,Z1503⟩,(R Z2377 u112 112),Z3200⟩,⟨⟨Z733,Z4556,Z733,Z733⟩,⟨Z1647,(R (R Z6949 u6 6) u70 70),Z1647,Z1647⟩,Z2590,Z3390⟩,⟨⟨Z930,Z5083,Z930,Z930⟩,⟨(R u101 Z1898 101),(R (R Z7028 u6 6) u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u101 Z2732 101),Z3641⟩⟩,⟨⟨⟨(R u4 Z165 4),Z4120,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R Z1248 u72 72),Z5467,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2222 u75 75) u123 123),Z7694,(R (R Z2222 u75 75) u123 123),(R (R Z2222 u75 75) u123 123)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u27 Z528 27),Z4384,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1525,(R (R Z6897 u6 6) u70 70),Z1525,Z1525⟩,(R (R Z2432 u103 103) u112 112),Z3240⟩,⟨⟨Z780,Z4618,Z780,Z780⟩,⟨Z1736,(R (R (R Z6969 u6 6) u70 70) u85 85),Z1736,Z1736⟩,(R (R Z2644 u83 83) u123 123),Z3445⟩,⟨⟨(R u4 Z1008 4),Z5128,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u101 Z1936 101),Z7133,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2802 u120 120),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3813,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1104,(R Z5165 u112 112),Z1104,Z1104⟩,⟨(R (R (R Z2058 u103 103) u112 112) u120 120),Z7426,(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R (R Z2058 u103 103) u112 112) u120 120)⟩,(R u56 Z2866 56)⟩,⟨⟨(R u8 Z363 8),Z4178,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R Z1354 u89 89) u92 92),Z5669,(R (R Z1354 u89 89) u92 92),(R (R Z1354 u89 89) u92 92)⟩,⟨(R u37 Z2285 37),Z7774,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z671,Z4466,Z671,Z671⟩,⟨Z1551,(R (R (R Z6919 u6 6) u70 70) u85 85),Z1551,Z1551⟩,Z2541,Z3283⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z4684,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R u4 Z1822 4),(R (R Z6991 u6 6) u70 70),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u56 Z2665 56),Z3525⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1152,Z5195,Z1152,Z1152⟩,⟨Z2134,Z7523,Z2134,Z2134⟩,(R u56 Z2884 56)⟩,⟨⟨Z462,Z4272,Z462,Z462⟩,⟨(R u27 Z1404 27),Z5774,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2342,Z3181⟩,⟨⟨Z707,Z4520,Z707,Z707⟩,⟨Z1626,(R (R Z6936 u6 6) u70 70),Z1626,Z1626⟩,Z2578,Z3327⟩,⟨⟨Z908,(R Z5014 u112 112),Z908,Z908⟩,⟨(R u37 Z1876 37),(R (R Z7010 u6 6) u70 70),(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R Z2698 u120 120),Z3602⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4052,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 Z1208 56),Z5403,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2161,Z7650,Z2161,Z2161⟩,(R u57 Z2952 57)⟩,⟨⟨Z498,Z4332,Z498,Z498⟩,⟨Z1507,(R (R Z6884 u6 6) u70 70),Z1507,Z1507⟩,(R Z2381 u112 112),Z3204⟩,⟨⟨Z752,Z4568,Z752,Z752⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6956 u6 6) u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2594,Z3412⟩,⟨⟨Z934,Z5092,Z934,Z934⟩,⟨(R u101 Z1903 101),(R (R Z7032 u6 6) u70 70),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z2748 u85 85),Z3647⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4132,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5481 u112 112),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2257 108),Z7703,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u4 Z579 4),Z4404,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1532,(R (R Z6901 u6 6) u70 70),Z1532,Z1532⟩,Z2438,(R u95 Z3257 95)⟩,⟨⟨(R u8 Z786 8),Z4626,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1760,(R (R Z6973 u6 6) u70 70),Z1760,Z1760⟩,(R u56 Z2648 56),Z3460⟩,⟨⟨(R (R Z1037 u83 83) u92 92),Z5135,(R (R Z1037 u83 83) u92 92),(R (R Z1037 u83 83) u92 92)⟩,⟨(R u37 Z1959 37),Z7151,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2806,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1113,(R Z5175 u112 112),Z1113,Z1113⟩,⟨(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),Z7449,(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120)⟩,(R u56 Z2870 56)⟩,⟨⟨Z406,Z4186,Z406,Z406⟩,⟨(R Z1358 u89 89),Z5695,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u101 Z2304 101),Z7811,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z677,(R Z4488 u112 112),Z677,Z677⟩,⟨(R u95 (R u91 Z1585 91) 95),(R (R Z6923 u6 6) u70 70),(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,Z2554,Z3303⟩,⟨⟨(R u1 Z842 1),Z4692,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u4 Z1834 4),(R (R Z6996 u6 6) u70 70),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2676,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1170 u31 31),Z5221,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨(R u108 Z2145 108),Z7543,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2931 121)⟩,⟨⟨Z471,(R Z4288 u112 112),Z471,Z471⟩,⟨(R Z1469 u31 31),(R Z5842 u112 112),(R Z1469 u31 31),(R Z1469 u31 31)⟩,Z2350,Z3192⟩,⟨⟨Z716,Z4530,Z716,Z716⟩,⟨(R Z1631 u31 31),(R (R Z6941 u6 6) u70 70),(R Z1631 u31 31),(R Z1631 u31 31)⟩,Z2582,Z3351⟩,⟨⟨Z918,Z5065,Z918,Z918⟩,⟨(R u37 Z1882 37),(R (R Z7014 u6 6) u70 70),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u37 Z2708 37),Z3616⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4084,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u56 Z1216 56),Z5432,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2170,Z7661,Z2170,Z2170⟩,(R u57 Z2956 57)⟩,⟨⟨Z506,Z4348,Z506,Z506⟩,⟨Z1511,(R (R (R Z6888 u6 6) u70 70) u85 85),Z1511,Z1511⟩,Z2392,Z3208⟩,⟨⟨Z759,Z4586,Z759,Z759⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6960 u6 6) u70 70) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2613,Z3418⟩,⟨⟨(R u27 Z947 27),Z5100,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 Z1907 37),(R (R Z7036 u6 6) u70 70),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u56 Z2766 56),Z3665⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4144,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5496,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2264 108),Z7742,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3074⟩,⟨⟨Z618,Z4428,Z618,Z618⟩,⟨Z1536,(R (R Z6905 u6 6) u70 70),Z1536,Z1536⟩,Z2449,(R u56 Z3269 56)⟩,⟨⟨(R u8 Z792 8),(R Z4650 u112 112),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1765,(R (R Z6978 u6 6) u70 70),Z1765,Z1765⟩,(R u56 Z2653 56),Z3491⟩,⟨⟨Z1044,(R Z5141 u112 112),Z1044,Z1044⟩,⟨(R u37 Z1969 37),Z7239,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u56 Z2815 56),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1139,Z5180,Z1139,Z1139⟩,⟨Z2086,Z7464,Z2086,Z2086⟩,(R u56 Z2874 56)⟩,⟨⟨(R u1 Z417 1),(R Z4226 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1395 27),(R Z5736 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u101 Z2313 101),Z3155⟩,⟨⟨Z684,Z4502,Z684,Z684⟩,⟨(R u95 (R u91 Z1592 91) 95),(R (R Z6928 u6 6) u70 70),(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,Z2561,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨Z894,Z4708,Z894,Z894⟩,⟨(R u108 Z1849 108),(R (R Z7000 u6 6) u70 70),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2683,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3875,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1184,Z5321,Z1184,Z1184⟩,⟨Z2152,(R Z7606 u85 85),Z2152,Z2152⟩,(R u121 Z2942 121)⟩,⟨⟨Z478,Z4304,Z478,Z478⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z6029 u6 6) u70 70),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2355,Z3196⟩,⟨⟨(R Z723 u70 70),Z4544,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u95 Z1640 95),(R (R Z6945 u6 6) u70 70),(R u95 Z1640 95),(R u95 Z1640 95)⟩,Z2586,Z3359⟩,⟨⟨Z924,Z5073,Z924,Z924⟩,⟨(R u101 Z1890 101),(R (R Z7024 u6 6) u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u37 Z2716 37),Z3633⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4104,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1228,(R Z5457 u112 112),Z1228,Z1228⟩,⟨(R Z2195 u44 44),Z7683,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z510,Z4362,Z510,Z510⟩,⟨Z1518,(R (R Z6892 u6 6) u70 70),Z1518,Z1518⟩,Z2404,Z3219⟩,⟨⟨(R u95 Z766 95),Z4598,(R u95 Z766 95),(R u95 Z766 95)⟩,⟨Z1729,(R (R (R Z6965 u6 6) u70 70) u85 85),Z1729,Z1729⟩,Z2626,Z3437⟩,⟨⟨(R u4 Z1001 4),Z5117,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u37 Z1913 37),Z7077,(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2797,Z3706⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z4154,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1324,Z5587,Z1324,Z1324⟩,⟨(R (R u108 Z2271 108) u112 112),Z7746,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,(R u108 Z3090 108)⟩,⟨⟨Z640,(R Z4443 u112 112),Z640,Z640⟩,⟨Z1541,(R (R Z6909 u6 6) u70 70),Z1541,Z1541⟩,(R Z2460 u44 44),(R u56 Z3273 56)⟩,⟨⟨Z796,(R Z4662 u112 112),Z796,Z796⟩,⟨Z1801,(R (R Z6982 u6 6) u70 70),Z1801,Z1801⟩,Z2657,Z3509⟩,⟨⟨Z1067,Z5151,Z1067,Z1067⟩,⟨(R u37 Z1973 37),Z7371,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z2856 u103 103) u120 120),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1099,(R Z5158 u112 112),Z1099,Z1099⟩,⟨(R u8 Z2029 8),(R Z7412 u85 85),(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u56 Z2863 56)⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z4166,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨Z1350,(R Z5637 u112 112),Z1350,Z1350⟩,⟨(R u37 Z2278 37),Z7771,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z668,Z4458,Z668,Z668⟩,⟨Z1546,(R (R Z6915 u6 6) u70 70),Z1546,Z1546⟩,(R u121 Z2529 121),(R u56 Z3279 56)⟩,⟨⟨Z815,(R Z4672 u112 112),Z815,Z815⟩,⟨Z1818,(R (R Z6988 u6 6) u70 70),Z1818,Z1818⟩,Z2662,Z3521⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z5190,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z2117,Z7509,Z2117,Z2117⟩,(R u56 Z2879 56)⟩,⟨⟨(R u65 Z450 65),Z4256,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1400 27),(R Z5768 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2325,Z3174⟩,⟨⟨Z701,Z4512,Z701,Z701⟩,⟨Z1621,(R (R (R Z6933 u6 6) u70 70) u85 85),Z1621,Z1621⟩,Z2573,Z3323⟩,⟨⟨Z905,Z4910,Z905,Z905⟩,⟨(R u108 Z1861 108),(R (R Z7006 u6 6) u70 70),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R Z2694 u120 120),Z3595⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1203,Z5377,Z1203,Z1203⟩,⟨(R u108 Z2158 108),Z7634,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z485,Z4322,Z485,Z485⟩,⟨Z1504,(R (R Z6071 u6 6) u70 70),Z1504,Z1504⟩,(R Z2378 u112 112),Z3201⟩,⟨⟨Z739,(R Z4562 u112 112),Z739,Z739⟩,⟨Z1648,(R (R Z6950 u6 6) u70 70),Z1648,Z1648⟩,Z2591,Z3403⟩,⟨⟨Z931,Z5085,Z931,Z931⟩,⟨(R u101 Z1899 101),(R (R Z7029 u6 6) u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u101 Z2734 101),Z3642⟩⟩,⟨⟨⟨Z194,Z4124,Z194,Z194⟩,⟨(R Z1249 u120 120),Z5470,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2251 108),Z7695,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u27 Z531 27),(R Z4396 u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1526,(R (R Z6898 u6 6) u70 70),Z1526,Z1526⟩,(R (R Z2433 u103 103) u112 112),Z3245⟩,⟨⟨Z783,Z4620,Z783,Z783⟩,⟨Z1737,(R (R (R Z6970 u6 6) u70 70) u85 85),Z1737,Z1737⟩,(R (R Z2645 u83 83) u123 123),Z3446⟩,⟨⟨Z1011,Z5129,Z1011,Z1011⟩,⟨(R u101 Z1937 101),Z7135,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R Z2803 u120 120),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3814,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1106,Z5169,Z1106,Z1106⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),Z7435,(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩,(R u56 Z2867 56)⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z4180,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨(R (R Z1355 u89 89) u92 92),(R Z5691 u112 112),(R (R Z1355 u89 89) u92 92),(R (R Z1355 u89 89) u92 92)⟩,⟨(R u37 Z2291 37),Z7789,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z672,Z4468,Z672,Z672⟩,⟨Z1552,(R (R Z6920 u6 6) u70 70),Z1552,Z1552⟩,Z2545,(R u56 Z3284 56)⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z4686,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R u4 Z1825 4),(R (R Z6992 u6 6) u70 70),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u56 Z2666 56),Z3538⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1160,Z5198,Z1160,Z1160⟩,⟨Z2135,Z7528,Z2135,Z2135⟩,(R u56 Z2885 56)⟩,⟨⟨Z463,Z4275,Z463,Z463⟩,⟨Z1447,Z5776,Z1447,Z1447⟩,Z2343,Z3186⟩,⟨⟨Z709,Z4524,Z709,Z709⟩,⟨(R Z1628 u31 31),(R (R Z6937 u6 6) u70 70),(R Z1628 u31 31),(R Z1628 u31 31)⟩,Z2579,Z3337⟩,⟨⟨Z909,(R Z5041 u112 112),Z909,Z909⟩,⟨(R u37 Z1879 37),(R (R Z7011 u6 6) u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2699 u120 120),Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4072,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u8 Z1209 8),Z5405,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2162,Z7652,Z2162,Z2162⟩,(R u57 Z2953 57)⟩,⟨⟨Z499,(R Z4342 u112 112),Z499,Z499⟩,⟨Z1508,(R (R Z6885 u6 6) u70 70),Z1508,Z1508⟩,Z2382,Z3205⟩,⟨⟨(R u95 Z753 95),Z4572,(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6957 u6 6) u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2597,Z3413⟩,⟨⟨Z935,Z5093,Z935,Z935⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z7033 u6 6) u70 70),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,Z2753,Z3651⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4136,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5487,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2258 108),Z7733,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z588 u44 44),Z4412,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1533,(R (R Z6902 u6 6) u70 70),Z1533,Z1533⟩,Z2439,(R Z3258 u123 123)⟩,⟨⟨Z787,Z4632,Z787,Z787⟩,⟨Z1761,(R (R Z6974 u6 6) u70 70),Z1761,Z1761⟩,Z2649,Z3465⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z5136,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨(R u37 Z1960 37),Z7192,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u56 Z2807 56),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1132,(R Z5176 u112 112),Z1132,Z1132⟩,⟨(R u57 Z2067 57),Z7453,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u56 Z2871 56)⟩,⟨⟨(R u1 Z408 1),Z4188,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1365 27),Z5705,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2307 101),Z7812,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z678,Z4490,Z678,Z678⟩,⟨(R u95 (R u91 Z1586 91) 95),(R (R Z6924 u6 6) u70 70),(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,Z2556,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u65 Z866 65),Z4700,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u4 Z1837 4),(R (R Z6997 u6 6) u70 70),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2677,Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1173 u31 31),(R Z5270 u112 112),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u108 Z2147 108),(R Z7570 u85 85),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2932 121)⟩,⟨⟨Z472,Z4290,Z472,Z472⟩,⟨(R Z1470 u31 31),(R Z5851 u112 112),(R Z1470 u31 31),(R Z1470 u31 31)⟩,Z2351,Z3193⟩,⟨⟨(R Z718 u70 70),Z4532,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u95 Z1634 95),(R (R Z6942 u6 6) u70 70),(R u95 Z1634 95),(R u95 Z1634 95)⟩,Z2583,Z3352⟩,⟨⟨Z920,(R Z5066 u112 112),Z920,Z920⟩,⟨(R u37 Z1883 37),(R (R Z7015 u6 6) u70 70),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u37 Z2710 37),Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4094 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5441,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2181,Z7663,Z2181,Z2181⟩,(R u121 Z2973 121)⟩,⟨⟨Z507,Z4352,Z507,Z507⟩,⟨Z1513,(R (R Z6889 u6 6) u70 70),Z1513,Z1513⟩,Z2395,Z3209⟩,⟨⟨(R u95 Z760 95),Z4588,(R u95 Z760 95),(R u95 Z760 95)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6961 u6 6) u70 70) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2616,Z3420⟩,⟨⟨(R u27 Z953 27),Z5105,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u37 Z1908 37),Z7053,(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u56 Z2768 56),Z3666⟩⟩,⟨⟨⟨(R u8 Z309 8),Z4148,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1307,(R Z5544 u112 112),Z1307,Z1307⟩,⟨(R u108 Z2265 108),Z7743,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3075 u44 44)⟩,⟨⟨Z621,Z4432,Z621,Z621⟩,⟨Z1537,(R (R Z6906 u6 6) u70 70),Z1537,Z1537⟩,Z2450,Z3270⟩,⟨⟨Z793,(R Z4652 u112 112),Z793,Z793⟩,⟨Z1773,(R (R Z6979 u6 6) u70 70),Z1773,Z1773⟩,(R u56 Z2654 56),Z3493⟩,⟨⟨Z1063,Z5145,Z1063,Z1063⟩,⟨(R u37 Z1970 37),Z7302,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2850,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5181,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u121 Z2093 121),Z7465,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u56 Z2875 56)⟩,⟨⟨(R u1 Z424 1),(R Z4228 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1396 27),(R Z5737 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u101 Z2316 101),Z3158⟩,⟨⟨Z687,Z4504,Z687,Z687⟩,⟨(R u95 (R u91 Z1596 91) 95),(R (R Z6929 u6 6) u70 70),(R u95 (R u91 Z1596 91) 95),(R u95 (R u91 Z1596 91) 95)⟩,Z2562,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z896,Z4724,Z896,Z896⟩,⟨Z1850,(R (R Z7001 u6 6) u70 70),Z1850,Z1850⟩,Z2687,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u95 Z1194 95),Z5361,(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨(R u108 Z2154 108),(R Z7611 u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z480,Z4308,Z480,Z480⟩,⟨Z1500,(R (R Z6031 u6 6) u70 70),Z1500,Z1500⟩,Z2361,Z3197⟩,⟨⟨Z724,Z4548,Z724,Z724⟩,⟨(R u95 Z1641 95),(R (R (R Z6946 u6 6) u70 70) u85 85),(R u95 Z1641 95),(R u95 Z1641 95)⟩,Z2587,Z3382⟩,⟨⟨Z926,Z5076,Z926,Z926⟩,⟨(R u101 Z1891 101),(R (R Z7025 u6 6) u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u37 Z2719 37),Z3635⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4110,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1229,Z5462,Z1229,Z1229⟩,⟨(R u108 Z2197 108),Z7685,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z511,Z4364,Z511,Z511⟩,⟨Z1520,(R (R Z6893 u6 6) u70 70),Z1520,Z1520⟩,Z2406,Z3225⟩,⟨⟨(R u95 Z770 95),Z4612,(R u95 Z770 95),(R u95 Z770 95)⟩,⟨Z1733,(R (R (R Z6966 u6 6) u70 70) u85 85),Z1733,Z1733⟩,Z2632,Z3439⟩,⟨⟨Z1002,(R Z5120 u112 112),Z1002,Z1002⟩,⟨(R u101 Z1932 101),Z7080,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2799,Z3708⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z4156,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1327,Z5596,Z1327,Z1327⟩,⟨(R (R u108 Z2272 108) u112 112),Z7756,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R u108 Z3092 108)⟩,⟨⟨Z642,(R Z4444 u112 112),Z642,Z642⟩,⟨Z1542,(R (R Z6911 u6 6) u70 70),Z1542,Z1542⟩,(R u57 Z2490 57),Z3274⟩,⟨⟨(R u8 Z797 8),(R Z4664 u112 112),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1811,(R (R Z6983 u6 6) u70 70),Z1811,Z1811⟩,(R u56 Z2658 56),Z3512⟩,⟨⟨Z1068,Z5152,Z1068,Z1068⟩,⟨(R u37 Z1974 37),Z7372,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z2857 u103 103) u120 120),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1100,Z5162,Z1100,Z1100⟩,⟨(R u56 (R u8 Z2030 8) 56),(R Z7415 u85 85),(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,(R u56 Z2864 56)⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z4168,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨Z1352,Z5661,Z1352,Z1352⟩,⟨(R u37 Z2281 37),Z7772,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z669,Z4460,Z669,Z669⟩,⟨Z1548,(R (R Z6916 u6 6) u70 70),Z1548,Z1548⟩,(R u121 Z2532 121),(R u56 Z3281 56)⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z4676,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1819,(R (R Z6989 u6 6) u70 70),Z1819,Z1819⟩,Z2663,Z3522⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1147 u70 70),Z5191,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2122,Z7510,Z2122,Z2122⟩,(R u56 Z2881 56)⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4264,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u27 Z1401 27),(R Z5771 u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2329,Z3177⟩,⟨⟨Z703,Z4514,Z703,Z703⟩,⟨Z1622,(R (R Z6934 u6 6) u70 70),Z1622,Z1622⟩,Z2574,Z3325⟩,⟨⟨Z906,Z4980,Z906,Z906⟩,⟨(R Z1867 u68 68),(R (R Z7007 u6 6) u70 70),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R Z2695 u120 120),Z3598⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1204 8),Z5379,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2159 108),Z7635,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z488,Z4324,Z488,Z488⟩,⟨Z1505,(R (R Z6093 u6 6) u70 70),Z1505,Z1505⟩,(R Z2379 u112 112),Z3202⟩,⟨⟨(R Z747 u31 31),(R Z4564 u112 112),(R Z747 u31 31),(R Z747 u31 31)⟩,⟨Z1652,(R (R Z6951 u6 6) u70 70),Z1652,Z1652⟩,Z2592,Z3405⟩,⟨⟨Z932,Z5086,Z932,Z932⟩,⟨(R u101 Z1901 101),(R (R Z7030 u6 6) u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u101 Z2738 101),Z3644⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4126,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5474 u112 112),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2252 108),Z7696,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z565,Z4398,Z565,Z565⟩,⟨Z1530,(R (R Z6899 u6 6) u70 70),Z1530,Z1530⟩,(R Z2434 u103 103),(R u95 Z3246 95)⟩,⟨⟨Z784,(R Z4622 u112 112),Z784,Z784⟩,⟨Z1754,(R (R Z6971 u6 6) u70 70),Z1754,Z1754⟩,(R (R Z2646 u83 83) u123 123),Z3447⟩,⟨⟨Z1028,(R Z5131 u112 112),Z1028,Z1028⟩,⟨(R u101 Z1939 101),Z7137,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2804,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1108,Z5171,Z1108,Z1108⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z7439,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,(R u56 Z2868 56)⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z4182,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨(R (R Z1356 u89 89) u92 92),(R Z5692 u112 112),(R (R Z1356 u89 89) u92 92),(R (R Z1356 u89 89) u92 92)⟩,⟨(R u37 Z2294 37),Z7804,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z674,Z4476,Z674,Z674⟩,⟨(R u95 (R u91 Z1580 91) 95),(R (R Z6921 u6 6) u70 70),(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,Z2551,Z3291⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z4688,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨(R u4 Z1828 4),(R (R Z6993 u6 6) u70 70),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2667,Z3539⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1161,Z5214,Z1161,Z1161⟩,⟨(R Z2140 u44 44),Z7529,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2915 57)⟩,⟨⟨Z466,Z4276,Z466,Z466⟩,⟨Z1455,Z5780,Z1455,Z1455⟩,Z2345,Z3187⟩,⟨⟨Z710,(R Z4526 u112 112),Z710,Z710⟩,⟨(R Z1629 u31 31),(R (R Z6938 u6 6) u70 70),(R Z1629 u31 31),(R Z1629 u31 31)⟩,Z2580,Z3339⟩,⟨⟨Z911,Z5061,Z911,Z911⟩,⟨(R u37 Z1880 37),(R (R Z7012 u6 6) u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2700,Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4078,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5409,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2163,Z7656,Z2163,Z2163⟩,(R u57 Z2954 57)⟩,⟨⟨Z501,(R Z4344 u112 112),Z501,Z501⟩,⟨Z1509,(R (R Z6886 u6 6) u70 70),Z1509,Z1509⟩,Z2388,Z3206⟩,⟨⟨Z754,Z4580,Z754,Z754⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6958 u6 6) u70 70),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2600,Z3415⟩,⟨⟨(R u27 Z941 27),(R Z5095 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1905,(R (R Z7034 u6 6) u70 70),Z1905,Z1905⟩,(R u56 Z2755 56),Z3661⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4140,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5492 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2259 108),Z7737,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3052⟩,⟨⟨(R u108 Z604 108),Z4416,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1534,(R (R Z6903 u6 6) u70 70),Z1534,Z1534⟩,Z2443,Z3264⟩,⟨⟨Z789,Z4646,Z789,Z789⟩,⟨Z1762,(R (R Z6976 u6 6) u70 70),Z1762,Z1762⟩,Z2651,Z3488⟩,⟨⟨(R (R (R Z1039 u68 68) u83 83) u92 92),Z5137,(R (R (R Z1039 u68 68) u83 83) u92 92),(R (R (R Z1039 u68 68) u83 83) u92 92)⟩,⟨(R u37 Z1961 37),Z7196,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u56 Z2811 56),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,(R Z5177 u112 112),Z1134,Z1134⟩,⟨(R u57 Z2080 57),Z7457,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u56 Z2872 56)⟩,⟨⟨(R u1 Z411 1),Z4212,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1374 27),(R Z5710 u112 112),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2310 101),Z7813,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z681,Z4492,Z681,Z681⟩,⟨(R u95 (R u91 Z1590 91) 95),(R (R Z6926 u6 6) u70 70),(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,Z2557,(R Z3312 u120 120)⟩,⟨⟨(R (R (R Z878 u83 83) u85 85) u89 89),Z4704,(R (R (R Z878 u83 83) u85 85) u89 89),(R (R (R Z878 u83 83) u85 85) u89 89)⟩,⟨(R u108 Z1846 108),(R (R Z6998 u6 6) u70 70),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2681,Z3568⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u95 Z1182 95),Z5274,(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z2148,(R Z7593 u85 85),Z2148,Z2148⟩,(R u121 Z2933 121)⟩,⟨⟨Z475,Z4292,Z475,Z475⟩,⟨(R u95 Z1476 95),(R Z5852 u112 112),(R u95 Z1476 95),(R u95 Z1476 95)⟩,Z2353,Z3194⟩,⟨⟨(R Z721 u70 70),Z4536,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u95 Z1635 95),(R (R Z6943 u6 6) u70 70),(R u95 Z1635 95),(R u95 Z1635 95)⟩,Z2584,Z3353⟩,⟨⟨Z922,Z5070,Z922,Z922⟩,⟨(R u37 Z1885 37),(R (R Z7022 u6 6) u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u37 Z2712 37),Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4096 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5443,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2188,Z7665,Z2188,Z2188⟩,(R u121 Z2974 121)⟩,⟨⟨Z508,Z4358,Z508,Z508⟩,⟨Z1515,(R (R Z6890 u6 6) u70 70),Z1515,Z1515⟩,Z2401,Z3210⟩,⟨⟨(R u95 Z764 95),(R Z4594 u112 112),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1712,(R (R (R Z6962 u6 6) u70 70) u85 85),Z1712,Z1712⟩,Z2621,Z3432⟩,⟨⟨(R u27 Z954 27),Z5106,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1910 37),(R Z7069 u85 85),(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2771,Z3668⟩⟩,⟨⟨⟨(R u8 Z310 8),Z4150,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1318,Z5548,Z1318,Z1318⟩,⟨(R u108 Z2269 108),Z7744,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3076 u44 44)⟩,⟨⟨Z637,Z4436,Z637,Z637⟩,⟨Z1538,(R (R Z6907 u6 6) u70 70),Z1538,Z1538⟩,Z2451,Z3271⟩,⟨⟨(R u8 Z794 8),(R Z4654 u112 112),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1787,(R (R Z6980 u6 6) u70 70),Z1787,Z1787⟩,Z2655,Z3495⟩,⟨⟨Z1065,Z5147,Z1065,Z1065⟩,⟨(R u37 Z1971 37),Z7335,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R (R Z2853 u103 103) u120 120),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1143 u85 85),Z5182,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2096 121),Z7467,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u56 Z2876 56)⟩,⟨⟨Z429,Z4230,Z429,Z429⟩,⟨(R u27 Z1397 27),Z5751,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u101 Z2317 101),Z3168⟩,⟨⟨Z690,Z4506,Z690,Z690⟩,⟨(R u95 (R u91 Z1597 91) 95),(R (R Z6930 u6 6) u70 70),(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,Z2563,Z3317⟩,⟨⟨Z898,Z4726,Z898,Z898⟩,⟨(R u108 Z1852 108),(R (R Z7003 u6 6) u70 70),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2688,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1197 u83 83) u85 85),Z5373,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u108 Z2155 108),(R Z7629 u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z2946⟩,⟨⟨Z481,Z4310,Z481,Z481⟩,⟨Z1501,(R (R Z6041 u6 6) u70 70),Z1501,Z1501⟩,Z2374,Z3198⟩,⟨⟨Z726,Z4550,Z726,Z726⟩,⟨(R u95 Z1642 95),(R (R Z6947 u6 6) u70 70),(R u95 Z1642 95),(R u95 Z1642 95)⟩,Z2588,Z3384⟩,⟨⟨Z927,Z5078,Z927,Z927⟩,⟨(R u101 Z1892 101),(R (R Z7026 u6 6) u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u37 Z2720 37),Z3637⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z4116,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1232,Z5463,Z1232,Z1232⟩,⟨(R u108 Z2198 108),Z7691,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u27 Z518 27),Z4366,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1523,(R (R Z6895 u6 6) u70 70),Z1523,Z1523⟩,(R (R Z2429 u103 103) u112 112),(R Z3233 u31 31)⟩,⟨⟨Z777,Z4614,Z777,Z777⟩,⟨Z1734,(R (R (R Z6967 u6 6) u70 70) u85 85),Z1734,Z1734⟩,(R Z2641 u123 123),Z3441⟩,⟨⟨(R u4 Z1003 4),Z5121,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u101 Z1933 101),Z7119,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R Z2800 u120 120),Z3713⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),Z4160,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1329,Z5599,Z1329,Z1329⟩,⟨(R (R u108 Z2274 108) u112 112),Z7763,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,(R u108 Z3095 108)⟩,⟨⟨Z643,Z4446,Z643,Z643⟩,⟨Z1543,(R (R Z6912 u6 6) u70 70),Z1543,Z1543⟩,(R u121 Z2516 121),(R u56 Z3275 56)⟩,⟨⟨Z804,(R Z4666 u112 112),Z804,Z804⟩,⟨(R Z1812 u103 103),(R (R Z6984 u6 6) u70 70),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u56 Z2659 56),Z3515⟩,⟨⟨Z1095,Z5154,Z1095,Z1095⟩,⟨Z2011,Z7373,Z2011,Z2011⟩,(R u56 Z2860 56),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1102,Z5164,Z1102,Z1102⟩,⟨(R u56 (R u8 Z2031 8) 56),(R Z7418 u85 85),(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,(R u56 Z2865 56)⟩,⟨⟨(R u8 Z362 8),Z4172,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1353,(R Z5665 u112 112),Z1353,Z1353⟩,⟨(R u37 Z2284 37),Z7773,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z670,Z4464,Z670,Z670⟩,⟨Z1550,(R (R Z6917 u6 6) u70 70),Z1550,Z1550⟩,Z2537,(R u56 Z3282 56)⟩,⟨⟨(R Z826 u112 112),Z4682,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1821,(R (R Z6990 u6 6) u70 70),Z1821,Z1821⟩,(R u56 Z2664 56),Z3524⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,Z5192,Z1148,Z1148⟩,⟨Z2124,Z7519,Z2124,Z2124⟩,(R u56 Z2882 56)⟩,⟨⟨Z459,Z4270,Z459,Z459⟩,⟨(R u27 Z1403 27),(R Z5773 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2341,Z3178⟩,⟨⟨Z704,Z4516,Z704,Z704⟩,⟨Z1625,(R (R Z6935 u6 6) u70 70),Z1625,Z1625⟩,Z2577,Z3326⟩,⟨⟨Z907,Z5003,Z907,Z907⟩,⟨(R u37 Z1875 37),(R (R Z7008 u6 6) u70 70),(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R Z2696 u120 120),Z3601⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3951,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1206,(R Z5402 u112 112),Z1206,Z1206⟩,⟨Z2160,Z7644,Z2160,Z2160⟩,(R u57 Z2951 57)⟩,⟨⟨Z497,Z4328,Z497,Z497⟩,⟨Z1506,(R (R Z6099 u6 6) u70 70),Z1506,Z1506⟩,Z2380,Z3203⟩,⟨⟨(R Z749 u31 31),Z4566,(R Z749 u31 31),(R Z749 u31 31)⟩,⟨(R Z1658 u92 92),(R (R Z6955 u6 6) u70 70),(R Z1658 u92 92),(R Z1658 u92 92)⟩,Z2593,Z3408⟩,⟨⟨Z933,Z5089,Z933,Z933⟩,⟨(R u101 Z1902 101),(R (R Z7031 u6 6) u70 70),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u101 Z2740 101),Z3645⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4130,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5479,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2253 108),Z7700,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u4 Z576 4),Z4400,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1531,(R (R Z6900 u6 6) u70 70),Z1531,Z1531⟩,Z2437,(R u95 Z3247 95)⟩,⟨⟨(R u8 Z785 8),(R Z4624 u112 112),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1759,(R (R Z6972 u6 6) u70 70),Z1759,Z1759⟩,Z2647,Z3449⟩,⟨⟨(R (R (R Z1036 u68 68) u83 83) u92 92),Z5132,(R (R (R Z1036 u68 68) u83 83) u92 92),(R (R (R Z1036 u68 68) u83 83) u92 92)⟩,⟨(R Z1957 u70 70),Z7140,(R Z1957 u70 70),(R Z1957 u70 70)⟩,(R Z2805 u120 120),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1110,(R Z5172 u112 112),Z1110,Z1110⟩,⟨(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),Z7448,(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120)⟩,(R u56 Z2869 56)⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z4184,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨(R (R Z1357 u89 89) u92 92),Z5693,(R (R Z1357 u89 89) u92 92),(R (R Z1357 u89 89) u92 92)⟩,⟨(R u37 Z2296 37),Z7810,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z675,(R Z4486 u112 112),Z675,Z675⟩,⟨(R u95 (R u91 Z1584 91) 95),(R (R Z6922 u6 6) u70 70),(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,Z2553,Z3294⟩,⟨⟨(R u1 Z836 1),Z4690,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u4 Z1831 4),(R (R Z6995 u6 6) u70 70),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2675,Z3540⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1164,(R Z5215 u112 112),Z1164,Z1164⟩,⟨(R u108 Z2144 108),Z7540,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2929 57)⟩,⟨⟨Z469,(R Z4286 u112 112),Z469,Z469⟩,⟨Z1467,(R Z5838 u112 112),Z1467,Z1467⟩,Z2348,Z3188⟩,⟨⟨Z713,(R Z4528 u112 112),Z713,Z713⟩,⟨(R Z1630 u31 31),(R (R Z6940 u6 6) u70 70),(R Z1630 u31 31),(R Z1630 u31 31)⟩,Z2581,Z3341⟩,⟨⟨Z914,Z5063,Z914,Z914⟩,⟨(R u37 Z1881 37),(R (R Z7013 u6 6) u70 70),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u37 Z2703 37),Z3615⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4080,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u8 Z1215 8),Z5431,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2168,Z7658,Z2168,Z2168⟩,(R u57 Z2955 57)⟩,⟨⟨Z504,Z4346,Z504,Z504⟩,⟨Z1510,(R (R Z6887 u6 6) u70 70),Z1510,Z1510⟩,Z2389,Z3207⟩,⟨⟨(R u95 Z758 95),Z4584,(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6959 u6 6) u70 70) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2604,Z3417⟩,⟨⟨(R u27 Z945 27),Z5096,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1906 37),(R (R Z7035 u6 6) u70 70),(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u56 Z2764 56),Z3663⟩⟩,⟨⟨⟨Z300,Z4142,Z300,Z300⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5493 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2263 108),Z7739,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3073 u44 44)⟩,⟨⟨(R (R (R Z612 u68 68) u75 75) u92 92),Z4420,(R (R (R Z612 u68 68) u75 75) u92 92),(R (R (R Z612 u68 68) u75 75) u92 92)⟩,⟨Z1535,(R (R (R Z6904 u6 6) u70 70) u85 85),Z1535,Z1535⟩,Z2445,(R u56 Z3266 56)⟩,⟨⟨(R u8 Z791 8),Z4648,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1763,(R (R Z6977 u6 6) u70 70),Z1763,Z1763⟩,(R u56 Z2652 56),Z3489⟩,⟨⟨(R (R (R Z1040 u68 68) u83 83) u92 92),Z5139,(R (R (R Z1040 u68 68) u83 83) u92 92),(R (R (R Z1040 u68 68) u83 83) u92 92)⟩,⟨(R u37 Z1962 37),Z7199,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u56 Z2813 56),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1136,Z5178,Z1136,Z1136⟩,⟨(R u57 Z2083 57),Z7463,(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u56 Z2873 56)⟩,⟨⟨(R u1 Z415 1),Z4220,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u27 Z1377 27) u31 31),(R Z5735 u112 112),(R (R u27 Z1377 27) u31 31),(R (R u27 Z1377 27) u31 31)⟩,⟨(R u101 Z2311 101),Z7849,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z683,Z4496,Z683,Z683⟩,⟨(R u95 (R u91 Z1591 91) 95),(R (R Z6927 u6 6) u70 70),(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,Z2560,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨Z883,Z4706,Z883,Z883⟩,⟨Z1847,(R (R Z6999 u6 6) u70 70),Z1847,Z1847⟩,Z2682,Z3572⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R u95 Z1183 95),(R Z5297 u112 112),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z2150,(R Z7595 u85 85),Z2150,Z2150⟩,(R u121 Z2939 121)⟩,⟨⟨Z477,Z4296,Z477,Z477⟩,⟨Z1483,Z5854,Z1483,Z1483⟩,Z2354,Z3195⟩,⟨⟨(R Z722 u70 70),Z4542,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u95 Z1636 95),(R (R Z6944 u6 6) u70 70),(R u95 Z1636 95),(R u95 Z1636 95)⟩,Z2585,Z3357⟩,⟨⟨Z923,Z5072,Z923,Z923⟩,⟨(R u37 Z1888 37),(R (R Z7023 u6 6) u70 70),(R u37 Z1888 37),(R u37 Z1888 37)⟩,(R u37 Z2714 37),Z3632⟩⟩,⟨⟨⟨(R (R (R Z139 u68 68) u75 75) u83 83),Z4098,(R (R (R Z139 u68 68) u75 75) u83 83),(R (R (R Z139 u68 68) u75 75) u83 83)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5452,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R Z2193 u44 44),Z7682,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2976 121)⟩,⟨⟨Z509,Z4360,Z509,Z509⟩,⟨Z1516,(R (R Z6891 u6 6) u70 70),Z1516,Z1516⟩,Z2403,Z3211⟩,⟨⟨Z765,(R Z4596 u112 112),Z765,Z765⟩,⟨Z1726,(R (R (R Z6963 u6 6) u70 70) u85 85),Z1726,Z1726⟩,Z2623,Z3434⟩,⟨⟨Z989,Z5116,Z989,Z989⟩,⟨(R u37 Z1911 37),Z7071,(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2778,Z3670⟩⟩,⟨⟨⟨Z326,Z4152,Z326,Z326⟩,⟨Z1319,Z5574,Z1319,Z1319⟩,⟨(R (R u108 Z2270 108) u112 112),Z7745,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,(R Z3077 u44 44)⟩,⟨⟨Z639,(R Z4442 u112 112),Z639,Z639⟩,⟨Z1539,(R (R Z6908 u6 6) u70 70),Z1539,Z1539⟩,Z2455,(R u56 Z3272 56)⟩,⟨⟨(R u8 Z795 8),(R Z4656 u112 112),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1788,(R (R Z6981 u6 6) u70 70),Z1788,Z1788⟩,Z2656,Z3496⟩,⟨⟨Z1066,(R Z5150 u112 112),Z1066,Z1066⟩,⟨(R u37 Z1972 37),Z7358,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z2855 u103 103) u120 120),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z5184,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u121 Z2106 121),Z7474,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u56 Z2877 56)⟩,⟨⟨(R u65 Z437 65),Z4242,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1398 27),(R Z5754 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u101 Z2320 101),Z3172⟩,⟨⟨Z698,Z4508,Z698,Z698⟩,⟨(R u95 (R u91 Z1598 91) 95),(R (R Z6931 u6 6) u70 70),(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,Z2568,Z3319⟩,⟨⟨Z901,Z4728,Z901,Z901⟩,⟨(R u108 Z1855 108),(R (R Z7004 u6 6) u70 70),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2689,Z3591⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1201,(R Z5375 u112 112),Z1201,Z1201⟩,⟨(R u108 Z2156 108),(R Z7630 u85 85),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z482,Z4312,Z482,Z482⟩,⟨Z1502,(R (R Z6043 u6 6) u70 70),Z1502,Z1502⟩,(R Z2376 u112 112),Z3199⟩,⟨⟨Z728,Z4552,Z728,Z728⟩,⟨Z1646,(R (R Z6948 u6 6) u70 70),Z1646,Z1646⟩,Z2589,Z3386⟩,⟨⟨Z929,Z5082,Z929,Z929⟩,⟨(R u101 Z1893 101),(R (R Z7027 u6 6) u70 70),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u101 Z2729 101),Z3639⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z4118,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1238,(R Z5466 u112 112),Z1238,Z1238⟩,⟨(R u108 Z2201 108),Z7693,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u27 Z522 27),Z4368,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1524,(R (R Z6896 u6 6) u70 70),Z1524,Z1524⟩,(R (R Z2430 u103 103) u112 112),(R Z3234 u31 31)⟩,⟨⟨(R u8 Z779 8),Z4616,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1735,(R (R (R Z6968 u6 6) u70 70) u85 85),Z1735,Z1735⟩,(R (R Z2642 u83 83) u123 123),Z3443⟩,⟨⟨(R u4 Z1005 4),Z5124,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u101 Z1934 101),Z7123,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R Z2801 u120 120),Z3716⟩⟩,⟨⟨⟨(R Z352 u103 103),(R Z4162 u112 112),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1330,Z5606,Z1330,Z1330⟩,⟨(R (R u108 Z2275 108) u112 112),Z7766,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,(R (R Z3100 u92 92) u123 123)⟩,⟨⟨Z665,Z4448,Z665,Z665⟩,⟨Z1544,(R (R Z6913 u6 6) u70 70),Z1544,Z1544⟩,(R u121 Z2519 121),Z3277⟩,⟨⟨Z806,(R Z4668 u112 112),Z806,Z806⟩,⟨(R Z1813 u103 103),(R (R Z6986 u6 6) u70 70),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u56 Z2660 56),Z3517⟩,⟨⟨Z1096,Z5155,Z1096,Z1096⟩,⟨(R u56 (R u8 Z2027 8) 56),Z7376,(R u56 (R u8 Z2027 8) 56),(R u56 (R u8 Z2027 8) 56)⟩,(R u56 Z2861 56),Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24624 ok24624)
