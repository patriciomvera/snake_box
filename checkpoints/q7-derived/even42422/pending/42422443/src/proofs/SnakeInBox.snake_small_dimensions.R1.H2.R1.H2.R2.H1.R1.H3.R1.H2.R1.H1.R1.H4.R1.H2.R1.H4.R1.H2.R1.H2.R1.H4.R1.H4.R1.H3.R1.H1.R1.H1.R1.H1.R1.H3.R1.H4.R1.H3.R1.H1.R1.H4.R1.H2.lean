import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s33543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391763) (lf 8781388857392947822624) (lf 57349)) (node (lf 88253503491431971867082756) (lf 138552693776508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472877) (lf 9298023796645367906344) (lf 139101174472877) (lf 139101174472877)) (node (lf 68727060930667) (lf 1071946878650048548) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 900812293645844612) (lf 3293509) (lf 8781713137456840015942) (lf 900812293645844612)) (node (lf 3288702989) (lf 139648580960286) (lf 3288702989) (lf 3288702989)) (node (lf 2654212) (lf 116561655840826) (lf 2654212) (lf 2654212)) (node (lf 16175194289) (lf 8781280757807751200776) (lf 16175194289) (lf 16175194289))) (node (node (lf 14429642899) (lf 3187075) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446953) (lf 16644636792) (lf 62126769446953) (lf 62126769446953)) (node (lf 1549304248956272664) (lf 1112477078017802248) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2056315) (lf 8707502790911056789516) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915351) (lf 837756401438113822) (lf 52228882915351) (lf 52228882915351)) (node (lf 8120705081) (lf 6641602571436743295004) (lf 8120705081) (lf 8120705081)) (node (lf 15772459235) (lf 806232303759261710) (lf 15772459235) (lf 15772459235)) (node (lf 70927023808577) (lf 6493992582353198022670) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1204363) (lf 3227941) (lf 9445624766435030515744) (lf 1204363)) (node (lf 8412526040113757855876) (lf 1117019164512288870) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228341807) (lf 954865387127128108) (lf 4228341807) (lf 4228341807)) (node (lf 139104396091621) (lf 1071955129416925232) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171471) (lf 3227993) (lf 1171471) (lf 1171471)) (node (lf 59926403915789) (lf 14228488236) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646729) (lf 138552693817468) (lf 1646729) (lf 1646729)) (node (lf 2023669) (lf 7305604282303086018568) (lf 2023669) (lf 2023669))) (node (node (lf 101715631349897) (lf 10470121500) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080969475564880044) (lf 138553498501216) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8389402653) (lf 999897532694511624) (lf 8389402653) (lf 8389402653)) (node (lf 8389615725) (lf 8191075021639542636556) (lf 8389615725) (lf 8389615725))) (node (node (lf 122608365592731) (lf 1144021519011135528) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228358203) (lf 7084387479601361141788) (lf 4228358203) (lf 4228358203)) (node (lf 134706081079461) (lf 1112477079225761818) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002361) (lf 8781496933888400261134) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074084997) (lf 3440943) (lf 8781496945983028166692) (lf 11074084997)) (node (lf 26940786647049) (lf 13423018008) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 9150395804158429397038) (lf 1581121) (lf 1581121)) (node (lf 110620845065368920025317422) (lf 1153024870713393212) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1728659) (lf 3391845) (lf 1728659) (lf 1728659)) (node (lf 1062952877763625100) (lf 131953073193006) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731087) (lf 1144046260975550576) (lf 7449731087) (lf 7449731087)) (node (lf 8389599349) (lf 8191093033839028895752) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618171440365453450) (lf 1638539) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11363716797751741530148) (lf 954857689203441688) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123710025195679) (lf 1112473779751305228) (lf 123710025195679) (lf 123710025195679)) (node (lf 139104664527037) (lf 9445525676248111906828) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 53330676293661) (lf 1008913530995081268) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504349) (lf 9371909845535072895004) (lf 33539064504349) (lf 33539064504349)) (node (lf 16712081639) (lf 1112519960179884058) (lf 16712081639) (lf 16712081639)) (node (lf 141303419248833) (lf 8707583863400931000346) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 8781650074967428808752) (lf 11208351879)) (node (lf 11342749833) (lf 123155772080156) (lf 11342749833) (lf 11342749833)) (node (lf 141300197728433) (lf 1080980470479323182) (lf 141300197728433) (lf 141300197728433)) (node (lf 70926084202545) (lf 1071986465699643500) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 954848893111255172) (lf 3375473) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 131404458745999) (lf 125356808634426) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 135802974158899) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 8707754990291166740488) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 103914654638235) (lf 16913031292) (lf 103914654638235) (lf 103914654638235)) (node (lf 1466535) (lf 9372026936926361485336) (lf 1466535) (lf 1466535)) (node (lf 6510338081) (lf 999876091076919308) (lf 6510338081) (lf 6510338081)) (node (lf 141304358887615) (lf 5903651735997144842254) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 864779649745649816) (lf 1116998270033264704) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 95509714830349899919687708) (lf 8264979101420431556638) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1117024664420122792) (lf 1062947929088426016) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3211529) (lf 9445579727140221845530) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286727) (lf 3244315) (lf 8191147090228696973344) (lf 286727)) (node (lf 99517145063587) (lf 1144031966183538774) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971869) (lf 1080980470076669992) (lf 139100905971869) (lf 139100905971869)) (node (lf 62129722662957) (lf 846773490995847216) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1155211) (lf 3227975) (lf 9445795937305731367006) (lf 1155211)) (node (lf 7315234853) (lf 102265856147496) (lf 7315234853) (lf 7315234853)) (node (lf 1468229559387799623) (lf 1080973874617516096) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 17248952557) (lf 6051171642093026263048) (lf 17248952557) (lf 17248952557))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124835161333661736) (lf 15302557796) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 778331) (lf 1112479277041090568) (lf 778331) (lf 778331)) (node (lf 8523833403) (lf 6051225687487578062860) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357615255) (lf 963857191004717086) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953526453) (lf 8486276978811053899804) (lf 12953526453) (lf 12953526453)) (node (lf 8634112179769926238370) (lf 792711603165724686) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590897) (lf 8707601871202370748430) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1597587) (lf 3375401) (lf 8781713116566119088160) (lf 1597587)) (node (lf 6912598055) (lf 1135039056821846128) (lf 6912598055) (lf 6912598055)) (node (lf 8523341871) (lf 963886880033259564) (lf 8523341871) (lf 8523341871)) (node (lf 1135039063399416036) (lf 891816085010481203) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1216014783430770703) (lf 3195229) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 130304007577765) (lf 136350985551916) (lf 130304007577765) (lf 130304007577765)) (node (lf 181426532859982) (lf 1117024662405972080) (lf 181426532859982) (lf 181426532859982)) (node (lf 2007219) (lf 9445426594857286320136) (lf 2007219) (lf 2007219))) (node (node (lf 32437539397651) (lf 11275427880) (lf 32437539397651) (lf 32437539397651)) (node (lf 434227) (lf 138553766936676) (lf 434227) (lf 434227)) (node (lf 191323345469468) (lf 1062924286836965384) (lf 191323345469468) (lf 191323345469468)) (node (lf 70926889492541) (lf 6493992581253686394892) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8191075032088930599054) (lf 109964250415148) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138001394393243) (lf 8264979100320919928860) (lf 138001394393243) (lf 138001394393243)) (node (lf 61029808136231) (lf 1112485875318915098) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304358969569) (lf 8781541969884674048014) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1105927) (lf 3326257) (lf 8707863092075386617892) (lf 1105927)) (node (lf 10920724719606218145800) (lf 131951596797976) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 70922862469153) (lf 9150422825756193669166) (lf 70922862469153) (lf 70922862469153)) (node (lf 132507192090799) (lf 1062958375723958342) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147957907) (lf 3457383) (lf 12147957907) (lf 12147957907)) (node (lf 7449485359) (lf 102266661453876) (lf 7449485359) (lf 7449485359)) (node (lf 1966280) (lf 9371954913417183887446) (lf 1966280) (lf 1966280)) (node (lf 8389566517) (lf 6936768480020026228744) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477275) (lf 14362435670) (lf 33537319477275) (lf 33537319477275)) (node (lf 16443220149) (lf 963880281621315608) (lf 16443220149) (lf 16443220149)) (node (lf 140202699612375) (lf 1112477078286237708) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153060609606910140) (lf 8781496932788888633356) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10625756967207516225560) (lf 1116999922052169780) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570860061) (lf 9298194926834138529820) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503794345) (lf 1112479278651703328) (lf 15503794345) (lf 15503794345)) (node (lf 9482770506746634698944) (lf 8191093043734633545754) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 7305658333200028598407) (lf 3309885) (lf 8191246184813662093372) (lf 7305658333200028598407)) (node (lf 12416524425) (lf 139648446742556) (lf 12416524425) (lf 12416524425)) (node (lf 141300197695649) (lf 9150620984139798331438) (lf 141300197695649) (lf 141300197695649)) (node (lf 1657386792662171696) (lf 1153057310131617900) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 954862087519273092) (lf 3539313) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1071961176731410574) (lf 138550948364346) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609976631495) (lf 630578722608611336) (lf 122609976631495) (lf 122609976631495)) (node (lf 2040055) (lf 8781650052977196253192) (lf 2040055) (lf 2040055))) (node (node (lf 10805813389) (lf 864774700667502616) (lf 10805813389) (lf 10805813389)) (node (lf 2023615) (lf 7895918118056491204636) (lf 2023615) (lf 2023615)) (node (lf 794657) (lf 1062926485860220940) (lf 794657) (lf 794657)) (node (lf 9445881521099734106334) (lf 7305604285601620901902) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1008911880453062808) (lf 1144019867797536832) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557187757) (lf 6641611585233067819048) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925227) (lf 1153009474127421472) (lf 1925227) (lf 1925227)) (node (lf 3178765) (lf 9445624763136495632410) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 7305757417884556427296) (lf 1138821)) (node (lf 125906229469349) (lf 1135030260728823904) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808194401697948) (lf 9372062974519473537064) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429734148749317144620) (lf 891811144321777712) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 147336437276676) (lf 3195211) (lf 147336437276676) (lf 147336437276676)) (node (lf 33538393350181) (lf 136350717116456) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023044231) (lf 9298239982621621616704) (lf 127008023044231) (lf 127008023044231)) (node (lf 17248952497) (lf 8190993954647226564616) (lf 17248952497) (lf 17248952497))) (node (node (lf 2214797321) (lf 3383707) (lf 2214797321) (lf 2214797321)) (node (lf 106114751783081) (lf 16913170556) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376087579) (lf 1112485874110955528) (lf 6376087579) (lf 6376087579)) (node (lf 16980598971) (lf 8191048000041778364428) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357582479) (lf 1134993976845107230) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526441) (lf 9371720694350722990108) (lf 12953526441) (lf 12953526441)) (node (lf 7315693605) (lf 891790796242968590) (lf 7315693605) (lf 7315693605)) (node (lf 70926889525313) (lf 7305703364793423233038) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 872488965) (lf 3522857) (lf 7305703376888051138596) (lf 872488965)) (node (lf 15503532199) (lf 1135043458626453624) (lf 15503532199) (lf 15503532199)) (node (lf 12953575583) (lf 1135023665873649708) (lf 12953575583) (lf 12953575583)) (node (lf 1135039063399366828) (lf 1112511166368432188) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 95667109314694) (lf 3342685) (lf 95667109314694) (lf 95667109314694)) (node (lf 103915460010125) (lf 102266258800686) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794187) (lf 1144052857240010876) (lf 1794187) (lf 1794187)) (node (lf 2056419) (lf 7305631303900850290696) (lf 2056419) (lf 2056419))) (node (node (lf 10404369013426501156891) (lf 11678081070) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1482931) (lf 136355548954736) (lf 1482931) (lf 1482931)) (node (lf 53332690001951) (lf 1112519958971924488) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389500989) (lf 8707601870102859120652) (lf 8389500989) (lf 8389500989))) (node (node (lf 8191210140077751713934) (lf 1035935128222482476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126003273486450842) (lf 9298023790048298139676) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16040911047) (lf 999897533902471194) (lf 16040911047) (lf 16040911047)) (node (lf 141304358772929) (lf 9445732842930482954254) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 7305757426680649449520) (lf 4764852231)) (node (lf 97318121824393) (lf 86871887822876) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691421857) (lf 8265006131814288850990) (lf 106115691421857) (lf 106115691421857)) (node (lf 140203773485231) (lf 1153030368271532102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537345157) (lf 3260781) (lf 10537345157) (lf 10537345157)) (node (lf 61026049777679) (lf 126455917625396) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 9372081028500401651824) (lf 14430150867) (lf 14430150867)) (node (lf 16712114389) (lf 8781442887394336833544) (lf 16712114389) (lf 16712114389))) (node (node (lf 4093878299) (lf 15302418532) (lf 4093878299) (lf 4093878299)) (node (lf 417831) (lf 1080980469002928152) (lf 417831) (lf 417831)) (node (lf 1144037465621479638) (lf 806241099718197260) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023825007) (lf 8781541968785162420236) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 123705863954589) (lf 109964250579008) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738221912093) (lf 9298275991627431346204) (lf 35738221912093) (lf 35738221912093)) (node (lf 16711983305) (lf 1112485875721568288) (lf 16711983305) (lf 16711983305)) (node (lf 3227907) (lf 8191147086930162090010) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740061028098481635332) (lf 3408193) (lf 8707863105269526151228) (lf 9740061028098481635332)) (node (lf 1342104577880981538) (lf 102265185058846) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 9445602264933595545760) (lf 9297996781644673400884) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141303419363565) (lf 5682227753418909384712) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080563219) (lf 3539315) (lf 2080563219) (lf 2080563219)) (node (lf 26941189365801) (lf 117660629778496) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553853078) (lf 639585921863368712) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 9445804897225986129928) (lf 2039929) (lf 2039929))) (node (node (lf 846764701413228684) (lf 1116999920173121560) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9076653869361316282518) (lf 6346436651858344083484) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101321377) (lf 1071933685114978316) (lf 15101321377) (lf 15101321377)) (node (lf 9408965512754617893054) (lf 6051252710184853962766) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11208532131) (lf 131954818703472) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 9297942731852075089960) (lf 139100906021045) (lf 139100906021045)) (node (lf 909419) (lf 792723702357032996) (lf 909419) (lf 909419)) (node (lf 3293453) (lf 8781713113267584204826) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3178785) (lf 9445579730438756728864) (lf 1138823)) (node (lf 8412526040113757855906) (lf 1080989267981631588) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564735) (lf 6862999537914772619308) (lf 1564735) (lf 1564735)) (node (lf 132507057873069) (lf 1112511165563125808) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 774704907278172292) (lf 3342667) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59927477755949) (lf 98967589650476) (lf 59927477755949) (lf 59927477755949)) (node (lf 1035945575395639430) (lf 117661972889686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 958563) (lf 5903651732698609958920) (lf 958563) (lf 958563))) (node (node (lf 88520954929289) (lf 3539327) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607913) (lf 138552827412566) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569883) (lf 891787497708085256) (lf 14698569883) (lf 14698569883)) (node (lf 16846250171) (lf 6051252709085342334988) (lf 16846250171) (lf 16846250171))) (node (node (lf 87421577519247) (lf 878300894658461736) (lf 87421577519247) (lf 87421577519247)) (node (lf 16711622825) (lf 9150368772665060474908) (lf 16711622825) (lf 16711622825)) (node (lf 130307497681061) (lf 1153019920428040206) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926620958785) (lf 9445525677347623534606) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 106501) (lf 3260715) (lf 9445525689442251440164) (lf 106501)) (node (lf 15503581351) (lf 1144052856904466556) (lf 15503581351) (lf 15503581351)) (node (lf 17114325179) (lf 9371954890327439704108) (lf 17114325179) (lf 17114325179)) (node (lf 69826572574767) (lf 1112518862949941308) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5570256915) (lf 3277151) (lf 5570256915) (lf 5570256915)) (node (lf 846773498580074636) (lf 117659421818926) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731143) (lf 1117019165653139558) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 9445453616455050592264) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 12483387450) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 139654620758136) (lf 1482805) (lf 1482805)) (node (lf 105784551419033653416149022) (lf 806222408020246540) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067180221) (lf 7305703363693911605260) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 35736342749209) (lf 109964250431534) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026797) (lf 1080980469271363612) (lf 35738222026797) (lf 35738222026797)) (node (lf 9076870067985174806694) (lf 1062934182441615386) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224686273) (lf 6493974574551758274586) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 8707755012281399296048) (lf 10134560903)) (node (lf 97318121808009) (lf 102265050841116) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197744801) (lf 116561655742510) (lf 141300197744801) (lf 141300197744801)) (node (lf 1144046262788341934) (lf 1071978764487606323) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14295670937) (lf 3260783) (lf 14295670937) (lf 14295670937)) (node (lf 105015240155279) (lf 139650057355316) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 135800423866400) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 8707709954294892953608) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093878285) (lf 16107724912) (lf 4093878285) (lf 4093878285)) (node (lf 1515687) (lf 8855401009271242670104) (lf 1515687) (lf 1515687)) (node (lf 1144036915530088606) (lf 1112492471449255948) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 115457138711704186634616894) (lf 9445732841830971326476) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 106113677893785) (lf 1026927930309902400) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570810925) (lf 7895981169550786134046) (lf 68723570810925) (lf 68723570810925)) (node (lf 16712081577) (lf 1112492472791433248) (lf 16712081577) (lf 16712081577)) (node (lf 3326211) (lf 7305757414586021543962) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261111943) (lf 3178821) (lf 9445795918614033694780) (lf 110512261111943)) (node (lf 1342130966965370914) (lf 117658348077086) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1630403) (lf 963880283500363828) (lf 1630403) (lf 1630403)) (node (lf 1974511) (lf 6936606350433440595976) (lf 1974511) (lf 1974511))) (node (node (lf 10671562903) (lf 3424633) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446959) (lf 136352327729216) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120885273) (lf 693629117391912968) (lf 8120885273) (lf 8120885273)) (node (lf 17249018101) (lf 6493893502061884063756) (lf 17249018101) (lf 17249018101))) (node (node (lf 34636831121435) (lf 116558702665756) (lf 34636831121435) (lf 34636831121435)) (node (lf 3825639449) (lf 8855193845887406506012) (lf 3825639449) (lf 3825639449)) (node (lf 6913040483) (lf 1152998479011700748) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841377) (lf 8191075022739054264334) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 29140078370853) (lf 117661972848726) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138605) (lf 7084387486198430908456) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040943843) (lf 1112497970618089508) (lf 16040943843) (lf 16040943843)) (node (lf 3244303) (lf 6936714450018637217824) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3522835) (lf 9445471644047699640352) (lf 155653)) (node (lf 88255274378863047984037892) (lf 139652205404286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472861) (lf 9371810772940340330536) (lf 139101174472861) (lf 139101174472861)) (node (lf 68726792478821) (lf 1071955128611618852) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7379454317793297612932) (lf 3342661) (lf 9445795924111591833670) (lf 7379454317793297612932)) (node (lf 7315267629) (lf 94569274638376) (lf 7315267629) (lf 7315267629)) (node (lf 21744091140) (lf 1080980471284629562) (lf 21744091140) (lf 21744091140)) (node (lf 17248952557) (lf 9445363544462503018504) (lf 17248952557) (lf 17248952557))) (node (node (lf 10671546503) (lf 3219847) (lf 10671546503) (lf 10671546503)) (node (lf 91882494649641645491191848) (lf 16913072252) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1549304248956272664) (lf 738665109102297096) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8523849851) (lf 8781289767206029213708) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882915343) (lf 864777999202385950) (lf 52228882915343) (lf 52228882915343)) (node (lf 3825541145) (lf 6862963500321660567580) (lf 3825541145) (lf 3825541145)) (node (lf 15369789603) (lf 1112477078420455438) (lf 15369789603) (lf 15369789603)) (node (lf 70927023743073) (lf 6936714440123032567822) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1335435) (lf 3260709) (lf 8707863089876363362336) (lf 1335435)) (node (lf 1368103) (lf 1144040762276560998) (lf 1368103) (lf 1368103)) (node (lf 4228341791) (lf 9297996777246626889772) (lf 4228341791) (lf 4228341791)) (node (lf 132507057823917) (lf 1153018270220443696) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1215997190170861574) (lf 3277145) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 59927477723149) (lf 117659287601196) (lf 59927477723149) (lf 59927477723149)) (node (lf 745551) (lf 1080987069293920352) (lf 745551) (lf 745551)) (node (lf 2056437) (lf 8191047997842755108872) (lf 2056437) (lf 2056437))) (node (node (lf 828750302635278472) (lf 13087506460) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1080969475564880040) (lf 139653010145376) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 191323345518682) (lf 1112511162878771208) (lf 191323345518682) (lf 191323345518682)) (node (lf 8389615677) (lf 8707583855704349605900) (lf 8389615677) (lf 8389615677))) (node (node (lf 122606218043535) (lf 878300894926897196) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094124059) (lf 900822190524940316) (lf 4094124059) (lf 4094124059)) (node (lf 1099008066820260004) (lf 738675004706947098) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304359002353) (lf 9445579720543152078862) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1155205) (lf 3178801) (lf 9445579732637779984420) (lf 1155205)) (node (lf 31338833158153) (lf 14228324376) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738221944865) (lf 9297969756748374245422) (lf 35738221944865) (lf 35738221944865)) (node (lf 110621361578709332567638062) (lf 1153024867290767420) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488437388) (lf 136351119769646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16175079625) (lf 1135043459767304312) (lf 16175079625) (lf 16175079625)) (node (lf 8121131109) (lf 8707601867903835865096) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618172539877081226) (lf 1638595) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685090997) (lf 9150395792063801491480) (lf 12685090997) (lf 12685090997)) (node (lf 140202833862871) (lf 720652909616037900) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153060609606975724) (lf 7305757406889440149516) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 53330676293657) (lf 1026927929504596020) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860085) (lf 9371954881531346681884) (lf 68723570860085) (lf 68723570860085)) (node (lf 16175128777) (lf 738678303241830432) (lf 16175128777) (lf 16175128777)) (node (lf 9482770506747171700960) (lf 8781370839695903424538) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 9445732861622180626480) (lf 13355835527)) (node (lf 101716705222793) (lf 131951865233436) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728417) (lf 1117009267498352686) (lf 141300197728417) (lf 141300197728417)) (node (lf 70926084186161) (lf 1112519965682810988) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 954862087519273106) (lf 3441009) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 855780697969049742) (lf 126456320278586) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839151175) (lf 135805658841139) (lf 5839151175) (lf 5839151175)) (node (lf 991351) (lf 8781541966586139164680) (lf 991351) (lf 991351))) (node (node (lf 10537361549) (lf 17046790270) (lf 10537361549) (lf 10537361549)) (node (lf 1466519) (lf 9372062965723380514840) (lf 1466519) (lf 1466519)) (node (lf 8657838175) (lf 1112511163147206668) (lf 8657838175) (lf 8657838175)) (node (lf 141304358756543) (lf 6051225688587089690638) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1008894837821505688) (lf 1116999922857476160) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 95509714830349899919622172) (lf 1080980469405581342) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1080990369708572840) (lf 1112518861070893088) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3227913) (lf 8191246166121964421146) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286739) (lf 3277083) (lf 8707655924293503942688) (lf 286739)) (node (lf 99517413499043) (lf 1080987068958376032) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905906333) (lf 1117009267095699496) (lf 139100905906333) (lf 139100905906333)) (node (lf 68727060930605) (lf 846775148047990832) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171595) (lf 3260743) (lf 9445804944504986124382) (lf 1171595)) (node (lf 4094009357) (lf 105564391079976) (lf 4094009357) (lf 4094009357)) (node (lf 1468220762757849094) (lf 1135017070146060352) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 141303419347121) (lf 6493893499862860808200) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 15436775526) (lf 97318524526761) (lf 97318524526761)) (node (lf 745555) (lf 792708304630841352) (lf 745555) (lf 745555)) (node (lf 17114833147) (lf 6493947545257412608012) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615247) (lf 1008893187278503966) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416622761) (lf 8855211860285916020764) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 806241099852414990) (lf 1876069) (lf 1876069)) (node (lf 70926889590881) (lf 8781388847497343172622) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1597603) (lf 3408169) (lf 9445795903220870905888) (lf 1597603)) (node (lf 11342766243) (lf 1135039060579942512) (lf 11342766243) (lf 11342766243)) (node (lf 8523341855) (lf 1008922876307046444) (lf 8523341855) (lf 8523341855)) (node (lf 1080994218402152620) (lf 999902477677985843) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9961593105864873598982) (lf 3244381) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 103915728511117) (lf 138550008840236) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794243) (lf 1135039060915486832) (lf 1794243) (lf 1794243)) (node (lf 2056439) (lf 6051252706886319079432) (lf 2056439) (lf 2056439))) (node (node (lf 50031738707987) (lf 13087604776) (lf 50031738707987) (lf 50031738707987)) (node (lf 483379) (lf 139653278580836) (lf 483379) (lf 483379)) (node (lf 191323345518620) (lf 1112518859460280328) (lf 191323345518620) (lf 191323345518620)) (node (lf 8658067517) (lf 6936714439023520940044) (lf 8658067517) (lf 8658067517))) (node (node (lf 8191210140627843104918) (lf 116561320181804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855787295844221082) (lf 9150422815860589019164) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 13208400242012121219110) (lf 846761396367941658) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 141304358969537) (lf 9445624756539425865742) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 8781650068370359042084) (lf 1006706695)) (node (lf 97318121824421) (lf 136349643374616) (lf 97318121824421) (lf 97318121824421)) (node (lf 96718788228421268288241712) (lf 9297996778346138517550) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140203907735783) (lf 1071965570347876403) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295441555) (lf 3178861) (lf 14295441555) (lf 14295441555)) (node (lf 61026184060943) (lf 105565196386356) (lf 61026184060943) (lf 61026184060943)) (node (lf 1966304) (lf 9372026971011221946454) (lf 1966304) (lf 1966304)) (node (lf 7852564533) (lf 7305703361494888349704) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214830107) (lf 14362894422) (lf 2214830107) (lf 2214830107)) (node (lf 16443154597) (lf 1135017067461705752) (lf 16443154597) (lf 16443154597)) (node (lf 122610245099679) (lf 806234502648332300) (lf 122610245099679) (lf 122610245099679)) (node (lf 1139548161054703804) (lf 9445579719443640451084) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10625756967207516209176) (lf 1144021519816441908) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221977645) (lf 9150666010240467468316) (lf 35738221977645) (lf 35738221977645)) (node (lf 16712081637) (lf 792721498770374688) (lf 16712081637) (lf 16712081637)) (node (lf 9482770504547611443392) (lf 8707601877799440515098) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1122313) (lf 3326269) (lf 8707755018878469062716) (lf 1122313)) (node (lf 6789194545579406164104) (lf 92369580261406) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197630113) (lf 9298194936729743179822) (lf 141300197630113) (lf 141300197630113)) (node (lf 1657395039200722992) (lf 1153052355081388083) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715618958) (lf 139650460008506) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108007568553951430) (lf 1112466082901360648) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089207) (lf 9445732839631948070920) (lf 2089207) (lf 2089207))) (node (node (lf 12684894365) (lf 963853892469833752) (lf 12684894365) (lf 12684894365)) (node (lf 1368215) (lf 8264852999531353325596) (lf 1368215) (lf 1368215)) (node (lf 8657838113) (lf 1112518859728715788) (lf 8657838113) (lf 8657838113)) (node (lf 9445881521099734106302) (lf 8191048001141289992206) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1335331) (lf 14228717707) (lf 1335331) (lf 1335331)) (node (lf 106115557187741) (lf 7084333443002902364200) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449976939) (lf 1153057305031344160) (lf 7449976939) (lf 7449976939)) (node (lf 3195149) (lf 8707863086577828479002) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 8191201133424225517600) (lf 1204357)) (node (lf 99517413499013) (lf 1135030264486920288) (lf 99517413499013) (lf 99517413499013)) (node (lf 9298023808194401632412) (lf 900815594528817196) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13429788193594314407980) (lf 1112497971423395888) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 147337511018500) (lf 3244363) (lf 147337511018500) (lf 147337511018500)) (node (lf 26941055082509) (lf 138549740404776) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789314) (lf 9298276011418640646208) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1974449) (lf 8707502788712033533960) (lf 1974449) (lf 1974449))) (node (node (lf 3825410057) (lf 3408255) (lf 3825410057) (lf 3825410057)) (node (lf 132504104607919) (lf 17047388286) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967070931) (lf 846751500763291656) (lf 14967070931) (lf 14967070931)) (node (lf 17114816747) (lf 8707556834106585333772) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014166282383) (lf 1144001176099864606) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526425) (lf 7084333436405832597532) (lf 12953526425) (lf 12953526425)) (node (lf 13134604257418382426148) (lf 1062947927880466446) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926889394241) (lf 8191147080333092323342) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 8191147092427720228900) (lf 2483101701)) (node (lf 11745419427) (lf 1144050654123114616) (lf 11745419427) (lf 11745419427)) (node (lf 17114341567) (lf 1144030865128407084) (lf 17114341567) (lf 17114341567)) (node (lf 1957999) (lf 1062952873400696883) (lf 1957999) (lf 1957999))) (node (node (lf 95668115988618) (lf 3162463) (lf 95668115988618) (lf 95668115988618)) (node (lf 130304812884133) (lf 105564793733166) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925259) (lf 1008923978503028822) (lf 1925259) (lf 1925259)) (node (lf 2056403) (lf 8191075019440519381000) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426366930962) (lf 13087653934) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1532083) (lf 138554572243056) (lf 1532083) (lf 1532083)) (node (lf 69825498701855) (lf 1153019920025387016) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658419772) (lf 8781388846397831544844) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1318945) (lf 1080971124496269356) (lf 1318945) (lf 1318945)) (node (lf 1126004372998078618) (lf 116561655595036) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911015) (lf 1112511164086730778) (lf 16040911015) (lf 16040911015)) (node (lf 141304224751841) (lf 8781713106670514438158) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4764917767) (lf 3408183) (lf 8191201142220318539824) (lf 4764917767)) (node (lf 11879653543) (lf 92369446043676) (lf 11879653543) (lf 11879653543)) (node (lf 141300197744829) (lf 8486367060699206123566) (lf 141300197744829) (lf 141300197744829)) (node (lf 1144046262788374758) (lf 1153057307581481030) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12147990681) (lf 3309933) (lf 12147990681) (lf 12147990681)) (node (lf 91277957943850287122137102) (lf 131953475846196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698586323) (lf 135798813253640) (lf 14698586323) (lf 14698586323)) (node (lf 16712114357) (lf 9445525674049088651272) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537319477261) (lf 15436177510) (lf 33537319477261) (lf 33537319477261)) (node (lf 93696104730989123072213014) (lf 1117009266021957656) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008928926708973726) (lf 792710508217499660) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023726687) (lf 9445624755439914237964) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 106113677910169) (lf 963875882702389312) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311917) (lf 9372062967922403770396) (lf 68723839311917) (lf 68723839311917)) (node (lf 16711983273) (lf 846764694902824992) (lf 16711983273) (lf 16711983273)) (node (lf 3252619) (lf 8707655920994969059354) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188972293469052934) (lf 3440961) (lf 8781650081564498575420) (lf 1188972293469052934)) (node (lf 1342130966160048162) (lf 105563719991326) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 9445602264933595480224) (lf 9150449850652492824628) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16175194349) (lf 5903588682303826657288) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838659603) (lf 3252619) (lf 5838659603) (lf 5838659603)) (node (lf 62125695688749) (lf 123158187999296) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798001593970114710) (lf 1112467182413004808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034805) (lf 5682236762817187397644) (lf 8658034805) (lf 8658034805))) (node (node (lf 1302559) (lf 1134990678310223896) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 6420223628153316507676) (lf 1515577) (lf 1515577)) (node (lf 141302345490593) (lf 1112519959240359948) (lf 141302345490593) (lf 141302345490593)) (node (lf 2105473) (lf 6493974567954688507918) (lf 2105473) (lf 2105473))) (node (node (lf 15235063971) (lf 136352865214584) (lf 15235063971) (lf 15235063971)) (node (lf 103916399599773) (lf 6862999535715749363752) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040960235) (lf 846766893926080548) (lf 16040960235) (lf 16040960235)) (node (lf 3326221) (lf 9445795899922336022554) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 8191246169420499304480) (lf 1204359)) (node (lf 8412490009117514285188) (lf 1117018065000661092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592315) (lf 7084360466799689891884) (lf 4362592315) (lf 4362592315)) (node (lf 139104127639781) (lf 1062947930162167856) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 85771370446980) (lf 3162451) (lf 85771370446980) (lf 85771370446980)) (node (lf 59926672416781) (lf 102266124582956) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646791) (lf 123159531028576) (lf 1646791) (lf 1646791)) (node (lf 958515) (lf 6051225685288554807304) (lf 958515) (lf 958515))) (node (node (lf 10805780617) (lf 3309953) (lf 10805780617) (lf 10805780617)) (node (lf 864788446912544936) (lf 139652339056726) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846119067) (lf 891811141637423112) (lf 16846119067) (lf 16846119067)) (node (lf 16846119099) (lf 6493974566855176880140) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606218076311) (lf 878307491728326696) (lf 122606218076311) (lf 122606218076311)) (node (lf 16711622809) (lf 6862999529118679597084) (lf 16711622809) (lf 16711622809)) (node (lf 16443613413) (lf 720660606197432346) (lf 16443613413) (lf 16443613413)) (node (lf 70926084087873) (lf 7305757407988951777294) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 303109) (lf 3309867) (lf 7305757420083579682852) (lf 303109)) (node (lf 15503515783) (lf 92369177608216) (lf 15503515783) (lf 15503515783)) (node (lf 12819226783) (lf 6862999539014284247086) (lf 12819226783) (lf 12819226783)) (node (lf 61030076833839) (lf 1071960072789655603) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10109185075051814371347) (lf 3318163) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1062952877965025444) (lf 123156980039726) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5302181903) (lf 1135033564162654310) (lf 5302181903) (lf 5302181903)) (node (lf 1728691) (lf 6493992579054663139336) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 13087752250) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11363464596172608782372) (lf 139654889193596) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 105785658228184424664121374) (lf 639588120886624268) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719085) (lf 8191147079233580695564) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 53328528793625) (lf 116561320198190) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026781) (lf 1117009266290393116) (lf 35738222026781) (lf 35738222026781)) (node (lf 16175128805) (lf 1112518860668239898) (lf 16175128805) (lf 16175128805)) (node (lf 141304224555201) (lf 6936696432321592819738) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 8781541988576371720240) (lf 11208302727)) (node (lf 11879653541) (lf 105563585773596) (lf 11879653541) (lf 11879653541)) (node (lf 106115557171377) (lf 1080973873409556526) (lf 106115557171377) (lf 106115557171377)) (node (lf 1974385) (lf 1071978769118249054) (lf 1974385) (lf 1974385))) (node (node (lf 14295474309) (lf 3285391) (lf 14295474309) (lf 14295474309)) (node (lf 131404458762415) (lf 105565599039546) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569875) (lf 135800692301860) (lf 14698569875) (lf 14698569875)) (node (lf 16443547861) (lf 8781496930589865377800) (lf 16443547861) (lf 16443547861))) (node (node (lf 10478020867438799962124) (lf 16644137080) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1515671) (lf 8855446045267516456984) (lf 1515671) (lf 1515671)) (node (lf 1843297) (lf 891811141905858572) (lf 1843297) (lf 1843297)) (node (lf 115457138711701987074490430) (lf 8781713105571002810380) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 123705863938201) (lf 1035935129564659776) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570810909) (lf 8264916051025648255006) (lf 68723570810909) (lf 68723570810909)) (node (lf 16174882985) (lf 891800691847618592) (lf 16174882985) (lf 16174882985)) (node (lf 3547567) (lf 8191201130125690634266) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261243017) (lf 3195205) (lf 9445804925813288452156) (lf 110512261243017)) (node (lf 1417261) (lf 123155906297886) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 9150449853951027707962) (lf 1728707) (lf 1728707)) (node (lf 16175194289) (lf 7305541231908302716936) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268893319) (lf 3449251) (lf 10268893319) (lf 10268893319)) (node (lf 35737416605737) (lf 138551351017536) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967193) (lf 720650710592782344) (lf 8120967193) (lf 8120967193)) (node (lf 16712114361) (lf 6936615359831718608908) (lf 16712114361) (lf 16712114361))) (node (node (lf 52229017165851) (lf 116561320050716) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639541) (lf 9297915703657241051164) (lf 8120639541) (lf 8120639541)) (node (lf 7181475939) (lf 1153057303689166860) (lf 7181475939) (lf 7181475939)) (node (lf 70927023841345) (lf 8707583856803861233678) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 55528357437477) (lf 131955624009840) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138589) (lf 954865386858692648) (lf 106115557138589) (lf 106115557138589)) (node (lf 16846282987) (lf 1112511164757819428) (lf 16846282987) (lf 16846282987)) (node (lf 3260687) (lf 7305649331493499338784) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 6936768493214165762080) (lf 286725)) (node (lf 88255274414894044026257412) (lf 1008923973604081750) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103915996946589) (lf 963880282695057448) (lf 103915996946589) (lf 103915996946589)) (node (lf 68726792478765) (lf 1153019921904435236) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 900812294652502150) (lf 3162439) (lf 9445804931310846591046) (lf 900812294652502150)) (node (lf 4094009381) (lf 95668786282536) (lf 4094009381) (lf 4094009381)) (node (lf 21744091140) (lf 1117009268303659066) (lf 21744091140) (lf 21744091140)) (node (lf 1974509) (lf 5682236760618164142088) (lf 1974509) (lf 1974509))) (node (node (lf 14429708439) (lf 3375485) (lf 14429708439) (lf 14429708439)) (node (lf 11216124826914795126824) (lf 14363033686) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 189124053827608) (lf 806234502379896840) (lf 189124053827608) (lf 189124053827608)) (node (lf 8389615723) (lf 9445372553860781031436) (lf 8389615723) (lf 8389615723))) (node (node (lf 52228882882575) (lf 109961767116830) (lf 52228882882575) (lf 52228882882575)) (node (lf 8120639529) (lf 7084324429206577840156) (lf 8120639529) (lf 8120639529)) (node (lf 15504007331) (lf 738668407637180430) (lf 15504007331) (lf 15504007331)) (node (lf 70927023743041) (lf 7305649321597894688782) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1597579) (lf 3309861) (lf 8781650066171335786528) (lf 1597579)) (node (lf 3154452519) (lf 1117024658312331376) (lf 3154452519) (lf 3154452519)) (node (lf 8523341883) (lf 9298023798844391161900) (lf 8523341883) (lf 8523341883)) (node (lf 139104396091565) (lf 1153019922709741616) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1216014782356905990) (lf 3342681) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 103915728511141) (lf 123156845821996) (lf 103915728511141) (lf 103915728511141)) (node (lf 876623) (lf 1135030264822464608) (lf 876623) (lf 876623)) (node (lf 2007267) (lf 8707556831907562078216) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 10604339230) (lf 1269787) (lf 1269787)) (node (lf 1080969475564863656) (lf 126459138850916) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 191321466421276) (lf 1062924286098300936) (lf 191321466421276) (lf 191321466421276)) (node (lf 8658067573) (lf 8781370831999322030092) (lf 8658067573) (lf 8658067573))) (node (node (lf 122608365592719) (lf 878304193461829676) (lf 122608365592719) (lf 122608365592719)) (node (lf 94905178124558541550665754) (lf 954865386053386268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 792718200235491354) (lf 1892455) (lf 1892455)) (node (lf 141304359002337) (lf 8191246159524894654478) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11074117765) (lf 3211569) (lf 8781541981979301953572) (lf 11074117765)) (node (lf 10920724719606218145828) (lf 123155503644696) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 70922862567473) (lf 7084387489496965791790) (lf 70922862567473) (lf 70922862567473)) (node (lf 110621361578709332299202606) (lf 1153057306910392380) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161240211) (lf 3408231) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 138550143057966) (lf 1433647) (lf 1433647)) (node (lf 16107962568) (lf 1144050659022061688) (lf 16107962568) (lf 16107962568)) (node (lf 8121131061) (lf 8781388844198808289288) (lf 8121131061) (lf 8121131061))) (node (node (lf 1286173) (lf 1736843) (lf 1286173) (lf 1286173)) (node (lf 12416622757) (lf 954868684319883288) (lf 12416622757) (lf 12416622757)) (node (lf 123710025162911) (lf 806232303625043980) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345131196) (lf 8191201122429109239820) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10625756950164884652056) (lf 1035935128759353396) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064438813) (lf 8855473069064303984668) (lf 33539064438813) (lf 33539064438813)) (node (lf 16175128745) (lf 806234503990509600) (lf 16175128745) (lf 16175128745)) (node (lf 9482770506747171700928) (lf 9445453626350655242266) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13355901063) (lf 3178813) (lf 8781713125362212110384) (lf 13355901063)) (node (lf 12416589993) (lf 136349911810076) (lf 12416589993) (lf 12416589993)) (node (lf 106115288670369) (lf 8855446057362144362542) (lf 106115288670369) (lf 106115288670369)) (node (lf 1657395039200723052) (lf 1153051258992459884) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 954862087250788484) (lf 3457393) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1071961176731410598) (lf 131953878499386) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376054855) (lf 630578718045208584) (lf 6376054855) (lf 6376054855)) (node (lf 1040503) (lf 9445624753240890982408) (lf 1040503) (lf 1040503))) (node (node (lf 12684861595) (lf 17047249022) (lf 12684861595) (lf 12684861595)) (node (lf 1564839) (lf 9372080980121890029592) (lf 1564839) (lf 1564839)) (node (lf 6510338081) (lf 1062926485121556492) (lf 6510338081) (lf 6510338081)) (node (lf 140204578824415) (lf 6493947546356924235790) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1008911880453079196) (lf 1135012668542779456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 95509714816837451367415836) (lf 1135023664934125598) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1117024664419893416) (lf 1071944679626792992) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3260681) (lf 8707755000186771390490) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1161947396767268868) (lf 3293467) (lf 8781442900588476366880) (lf 1161947396767268868)) (node (lf 99517413531813) (lf 1117015862219309152) (lf 99517413531813) (lf 99517413531813)) (node (lf 7084401006900703232156) (lf 1135023665605214248) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 68726792429613) (lf 1112492473865175088) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1269899) (lf 3342663) (lf 9445804952201567518828) (lf 1269899)) (node (lf 7315365933) (lf 14228455464) (lf 7315365933) (lf 7315365933)) (node (lf 1468229558850871302) (lf 9371981922920320254016) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16175177905) (lf 6936615357632695353352) (lf 16175177905) (lf 16175177905))) (node (node (lf 18143619768329) (lf 3473789) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783085) (lf 16107864176) (lf 106114751783085) (lf 106114751783085)) (node (lf 1007707) (lf 806241099449761800) (lf 1007707) (lf 1007707)) (node (lf 16980599019) (lf 6936669403027247153164) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014166282395) (lf 1080950781316562974) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416622745) (lf 9150359765465805717532) (lf 12416622745) (lf 12416622745)) (node (lf 7315693667) (lf 846754799298174990) (lf 7315693667) (lf 7315693667)) (node (lf 70926889590849) (lf 9445471634152094990350) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 9445804910420125663264) (lf 7158066364012550996100)) (node (lf 11745435815) (lf 1144046259834699888) (lf 11745435815) (lf 11745435815)) (node (lf 12953575611) (lf 1035944474071318572) (lf 12953575611) (lf 12953575611)) (node (lf 1135039063399415980) (lf 999902483382517820) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 96217938911367) (lf 3277149) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304812916909) (lf 139649520484396) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925315) (lf 1144046260170244208) (lf 1925315) (lf 1925315)) (node (lf 2023651) (lf 6493974564656153624584) (lf 2023651) (lf 2023651))) (node (node (lf 10404224882845128286226) (lf 11543863340) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 417827) (lf 136354877866086) (lf 417827) (lf 417827)) (node (lf 1826911) (lf 1071931485487259656) (lf 1826911) (lf 1826911)) (node (lf 8389566573) (lf 7305649320498383061004) (lf 8389566573) (lf 8389566573))) (node (node (lf 8191210140627843104910) (lf 1008913530458210348) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1126004373065261234) (lf 9297996768450533867548) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 13208400238163494748198) (lf 1112492472388780058) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 141304358904033) (lf 8707863079980758712334) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 9445732855025110859812) (lf 4764803079)) (node (lf 92919941079177) (lf 138548666662936) (lf 92919941079177) (lf 92919941079177)) (node (lf 96718788228421268019740704) (lf 900825490267832366) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 140203907735727) (lf 1071965574978715718) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12147990675) (lf 3195245) (lf 12147990675) (lf 12147990675)) (node (lf 3154436111) (lf 13423247412) (lf 3154436111) (lf 3154436111)) (node (lf 16107962568) (lf 9298276037806919712880) (lf 16107962568) (lf 16107962568)) (node (lf 16980582645) (lf 8191147077034557440008) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537051025421) (lf 15033524320) (lf 33537051025421) (lf 33537051025421)) (node (lf 9002857885867424759972) (lf 963886878691082264) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202699612319) (lf 1112479277309526028) (lf 140202699612319) (lf 140202699612319)) (node (lf 1153060609204256956) (lf 8191246158425383026700) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 88521357631641) (lf 1144021520219095098) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738221977629) (lf 9298239962830412316700) (lf 35738221977629) (lf 35738221977629)) (node (lf 16175112393) (lf 806241101060374560) (lf 16175112393) (lf 16175112393)) (node (lf 9482761497348356702400) (lf 6936768489915630878746) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1188963496369373188) (lf 3350935) (lf 8781541995173441486908) (lf 1188963496369373188)) (node (lf 3959808045) (lf 94568603549726) (lf 3959808045) (lf 3959808045)) (node (lf 7121298999747529801888) (lf 9298276001523035996206) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1657395039200706608) (lf 1153052358504087662) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 2080579607) (lf 3473779) (lf 2080579607) (lf 2080579607)) (node (lf 1071961176664227982) (lf 13423345728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 639585917299965960) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023655) (lf 8781713103371979554824) (lf 2023655) (lf 2023655))) (node (node (lf 103914654638221) (lf 1008889888743620632) (lf 103914654638221) (lf 103914654638221)) (node (lf 2023591) (lf 8855148809891132719132) (lf 2023591) (lf 2023591)) (node (lf 8657838113) (lf 1071933684510515212) (lf 8657838113) (lf 8657838113)) (node (lf 9445881521099733975230) (lf 8707556835206096961550) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 303139) (lf 14228717763) (lf 303139) (lf 303139)) (node (lf 139101174472891) (lf 954858789788827688) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315742819) (lf 792723697793630244) (lf 7315742819) (lf 7315742819)) (node (lf 3244301) (lf 8781650062872800903194) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 8707709967489032486944) (lf 1335429)) (node (lf 125906229502117) (lf 1144037459983581280) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298010295745849426076) (lf 954858790057263148) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13429788191944845590572) (lf 999895880608145456) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 147337511141389) (lf 3260747) (lf 147337511141389) (lf 147337511141389)) (node (lf 59926672416805) (lf 139649252048936) (lf 59926672416805) (lf 59926672416805)) (node (lf 963880284776317062) (lf 9372062987713613070400) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17248952497) (lf 8781289765007005958152) (lf 17248952497) (lf 17248952497))) (node (node (lf 10805780631) (lf 3441023) (lf 10805780631) (lf 10805780631)) (node (lf 106114751766697) (lf 123159664394326) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846151899) (lf 846775145363636232) (lf 16846151899) (lf 16846151899)) (node (lf 17114816731) (lf 8781343810401557757964) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606352326799) (lf 1144021518340046878) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711688377) (lf 8264925057125391384604) (lf 16711688377) (lf 16711688377)) (node (lf 15906676963) (lf 1071955127135223822) (lf 15906676963) (lf 15906676963)) (node (lf 70926621089889) (lf 8707655914397899292686) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 73733) (lf 3195179) (lf 8707655926492527198244) (lf 73733)) (node (lf 15503515811) (lf 1144050657881211000) (lf 15503515811) (lf 15503515811)) (node (lf 12819325103) (lf 8265105209906579554348) (lf 12819325103) (lf 12819325103)) (node (lf 69826572574823) (lf 1062952878165819452) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 783713206178758790) (lf 3211615) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130303739076749) (lf 13423198254) (lf 130303739076749) (lf 130303739076749)) (node (lf 128657491771530) (lf 1117010369560117334) (lf 128657491771530) (lf 128657491771530)) (node (lf 2056371) (lf 8707583853505326350344) (lf 2056371) (lf 2056371))) (node (node (lf 87421711769747) (lf 12080734260) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466531) (lf 139654083887216) (lf 1466531) (lf 1466531)) (node (lf 69825364418591) (lf 1153057303420731400) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224768237) (lf 9445471633052583362572) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 18144022470681) (lf 1135014320024813612) (lf 18144022470681) (lf 18144022470681)) (node (lf 1548349) (lf 963880281889751068) (lf 1548349) (lf 1548349)) (node (lf 15503777959) (lf 1062934181702950938) (lf 15503777959) (lf 15503777959)) (node (lf 141304224751809) (lf 9445795893325266255886) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 8707709976285125509168) (lf 4765048839)) (node (lf 11342766217) (lf 94568469331996) (lf 11342766217) (lf 11342766217)) (node (lf 106115691323553) (lf 8855301942174068244526) (lf 106115691323553) (lf 106115691323553)) (node (lf 1080995317913796782) (lf 1062971569863491678) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295474329) (lf 3342701) (lf 14295474329) (lf 14295474329)) (node (lf 97318524477583) (lf 136351522422836) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 135799215906830) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 7305757404690416893960) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214830093) (lf 15436636262) (lf 2214830093) (lf 2214830093)) (node (lf 1515699) (lf 1135023664531472408) (lf 1515699) (lf 1515699)) (node (lf 1144037465621479582) (lf 1112485874379390988) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023726655) (lf 8707863078881247084556) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 123705863954585) (lf 1008911878976176192) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311901) (lf 9372080982320913285148) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369576617) (lf 846775146974248992) (lf 15369576617) (lf 15369576617)) (node (lf 3293443) (lf 8781442897289941483546) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188972293469052932) (lf 3522881) (lf 9445732868219250393148) (lf 1188972293469052932)) (node (lf 1342130966965370924) (lf 13423067166) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 9445602264933327044768) (lf 9298023803242437673012) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507192107185) (lf 6051162634893771505672) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838725143) (lf 3375481) (lf 5838725143) (lf 5838725143)) (node (lf 35737416622121) (lf 126456722931776) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967255) (lf 693629112828510216) (lf 8120967255) (lf 8120967255)) (node (lf 8658034745) (lf 5903597691702104670220) (lf 8658034745) (lf 8658034745))) (node (node (lf 18144022454295) (lf 711654512359882780) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362543157) (lf 954855490448588828) (lf 4362543157) (lf 4362543157)) (node (lf 17248821409) (lf 1152998479011143692) (lf 17248821409) (lf 17248821409)) (node (lf 70927023841401) (lf 6936696425724523053070) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1017911383462019235) (lf 138551888470140) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100906021037) (lf 7084360464600666636328) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906726115) (lf 846775147242684452) (lf 15906726115) (lf 15906726115)) (node (lf 3162383) (lf 9445804907121590779930) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3277089) (lf 8707755003485306273824) (lf 1335431)) (node (lf 8412526037914533249156) (lf 1135032463510175844) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592303) (lf 9297969755648862617644) (lf 4362592303) (lf 4362592303)) (node (lf 130307900350637) (lf 1112518862144634928) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 94567463469188) (lf 3195219) (lf 94567463469188) (lf 94567463469188)) (node (lf 33538124849165) (lf 105564659515436) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512009) (lf 131955624050800) (lf 13490512009) (lf 13490512009)) (node (lf 811059) (lf 6493947543058389352456) (lf 811059) (lf 811059))) (node (node (lf 12416458905) (lf 10201686040) (lf 12416458905) (lf 12416458905)) (node (lf 8855301943827497320616) (lf 131956428636256) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1126021967331868826) (lf 1112497968739041288) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9372081034554964132026) (lf 6936696424625011425292) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014032031887) (lf 116561320149032) (lf 105014032031887) (lf 105014032031887)) (node (lf 9150449853405299277976) (lf 7084360458003596869660) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15906676901) (lf 806232304564568090) (lf 15906676901) (lf 15906676901)) (node (lf 116061638510497148122693696) (lf 8191201123528620867598) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 9463472261) (lf 3326251) (lf 8191201135623248773156) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 98966247473176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325167) (lf 7084360467899201519662) (lf 17114325167) (lf 17114325167)) (node (lf 69826438291535) (lf 1071960077420576828) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1237139) (lf 3342687) (lf 1237139) (lf 1237139)) (node (lf 1062946280693858444) (lf 125356003328046) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 1117024663211278448) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 6936714436824497684488) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043492070650799079562) (lf 12886040640) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 93091568025198314593337380) (lf 6862891440528599253016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 105785658228184424395685918) (lf 1112467182681440268) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224719037) (lf 8707655913298387664908) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 53330676293663) (lf 878307492533633076) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311931) (lf 1135023664799907868) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504023753) (lf 1071941381091909658) (lf 15504023753) (lf 15504023753)) (node (lf 141303956250849) (lf 7305631313796454940698) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 9445624775231123537968) (lf 13355786375)) (node (lf 101716168319113) (lf 13423050780) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115557171361) (lf 1135017068938100782) (lf 106115557171361) (lf 106115557171361)) (node (lf 70926084202605) (lf 1153043562411065438) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14295670941) (lf 3309935) (lf 14295670941) (lf 14295670941)) (node (lf 131403519221903) (lf 14228602938) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 135801497608240) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443547829) (lf 9445579717244617195528) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805813403) (lf 16644595832) (lf 10805813403) (lf 10805813403)) (node (lf 2023609) (lf 9150593950447406153752) (lf 2023609) (lf 2023609)) (node (lf 794719) (lf 1112497969007476748) (lf 794719) (lf 794719)) (node (lf 141304358985967) (lf 9445795892225754628108) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123708011454621) (lf 1080969473014235200) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570745373) (lf 9371720695450234617886) (lf 68723570745373) (lf 68723570745373)) (node (lf 16711753897) (lf 1112497970349654048) (lf 16711753897) (lf 16711753897)) (node (lf 3383707) (lf 8707709964190497603610) (lf 3383707) (lf 3383707)))) (node (node (node (lf 756688309476966532) (lf 3227973) (lf 8707863110767084290118) (lf 756688309476966532)) (node (lf 3288703013) (lf 131951999451166) (lf 3288703013) (lf 3288703013)) (node (lf 1859779) (lf 9298023806540972556346) (lf 1859779) (lf 1859779)) (node (lf 17248952559) (lf 8190984947447971807240) (lf 17248952559) (lf 17248952559))) (node (node (lf 14429659287) (lf 3473785) (lf 14429659287) (lf 14429659287)) (node (lf 62125695672361) (lf 139650862661696) (lf 62125695672361) (lf 62125695672361)) (node (lf 189124053827670) (lf 806232303356608520) (lf 189124053827670) (lf 189124053827670)) (node (lf 17249018041) (lf 7305550241306580729868) (lf 17249018041) (lf 17249018041))) (node (node (lf 18144022421519) (lf 756691608145297438) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543145) (lf 9371702679952213475356) (lf 4362543145) (lf 4362543145)) (node (lf 7181492323) (lf 693632411363393550) (lf 7181492323) (lf 7181492323)) (node (lf 70927023808625) (lf 8781370833098833657870) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 55528894308389) (lf 136353670520952) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472885) (lf 9297996775047603634216) (lf 139101174472885) (lf 139101174472885)) (node (lf 1126030764565946594) (lf 1062947929356861476) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3293455) (lf 8191093047033168429088) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155655) (lf 3195163) (lf 7305703374689027883040) (lf 155655)) (node (lf 95119098552483) (lf 1117010364661170262) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905971885) (lf 1035944473802883112) (lf 139100905971885) (lf 139100905971885)) (node (lf 68727060930661) (lf 1153057305299779620) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 900812294652502148) (lf 3211591) (lf 8781713150650979549278) (lf 900812294652502148)) (node (lf 3020201997) (lf 98967321215016) (lf 3020201997) (lf 3020201997)) (node (lf 1630279) (lf 1135023666813173818) (lf 1630279) (lf 1630279)) (node (lf 16175177905) (lf 5903597689503081414664) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429642887) (lf 3391869) (lf 14429642887) (lf 14429642887)) (node (lf 11216124835161333678124) (lf 15034122336) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1794139) (lf 738665113665699848) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 5903651734897633214476) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614550798358) (lf 116558836883486) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120639513) (lf 900814493943431196) (lf 8120639513) (lf 8120639513)) (node (lf 15772442787) (lf 806234502782550030) (lf 15772442787) (lf 15772442787)) (node (lf 70927023611969) (lf 8191093037137563779086) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335443) (lf 3326245) (lf 9445732852826087604256) (lf 1335443)) (node (lf 6912548903) (lf 1117024662070427760) (lf 6912548903) (lf 6912548903)) (node (lf 4228243487) (lf 963880282963492908) (lf 4228243487) (lf 4228243487)) (node (lf 139104127590573) (lf 1153057306105086000) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1216014783430647814) (lf 3178845) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 97318390243469) (lf 131952938975276) (lf 97318390243469) (lf 97318390243469)) (node (lf 876635) (lf 1135032463845720164) (lf 876635) (lf 876635)) (node (lf 2007251) (lf 8781343808202534502408) (lf 2007251) (lf 2007251))) (node (node (lf 32437673631771) (lf 13087522846) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466419) (lf 136354743648356) (lf 1466419) (lf 1466419)) (node (lf 1567320846489042972) (lf 1062947927477813256) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 8658067565) (lf 9445453618654073847820) (lf 8658067565) (lf 8658067565))) (node (node (lf 7010483411371519295630) (lf 878307491996762156) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 105016045559963) (lf 7896044218846057807900) (lf 105016045559963) (lf 105016045559963)) (node (lf 61029808365639) (lf 806241100657721370) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002305) (lf 8707754993589701623822) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1351813) (lf 3309873) (lf 9445624768634053771300) (lf 1351813)) (node (lf 10920724715757726105608) (lf 126454038577176) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 70922862567457) (lf 8264979110216524578862) (lf 70922862567457) (lf 70922862567457)) (node (lf 140203907735787) (lf 999907975236206643) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537345171) (lf 3424615) (lf 10537345171) (lf 10537345171)) (node (lf 3288719375) (lf 139649654702126) (lf 3288719375) (lf 3288719375)) (node (lf 1835208) (lf 1144052858045317244) (lf 1835208) (lf 1835208)) (node (lf 8389566565) (lf 9445471630853560107016) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236557) (lf 1736899) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058213) (lf 8265006119719660945432) (lf 12685058213) (lf 12685058213)) (node (lf 140202833862815) (lf 720652914179440652) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153060609606975676) (lf 8707709956493916209164) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10625756967207516225564) (lf 1080971125033140276) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860077) (lf 9150620974244193681436) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711999689) (lf 738678307805233184) (lf 16711999689) (lf 16711999689)) (node (lf 9482770506747171569856) (lf 6493992588950267789338) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13356032135) (lf 3277117) (lf 9445795912016963928112) (lf 13356032135)) (node (lf 11879653513) (lf 138548935098396) (lf 11879653513) (lf 11879653513)) (node (lf 141300197695665) (lf 9298167915131978907694) (lf 141300197695665) (lf 141300197695665)) (node (lf 13577380161132323242032) (lf 1153051255569834092) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 954862087519223940) (lf 3482023) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1071953480082833550) (lf 136351925076026) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839052823) (lf 806221308240166920) (lf 5839052823) (lf 5839052823)) (node (lf 974951) (lf 8707863076682223829000) (lf 974951) (lf 974951))) (node (node (lf 103914386186381) (lf 711652313336627224) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564823) (lf 6862900449926877265948) (lf 1564823) (lf 1564823)) (node (lf 1056865) (lf 1062947927746248716) (lf 1056865) (lf 1056865)) (node (lf 140203773386943) (lf 6936669404126758780942) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1008911880453079192) (lf 1135014321366990912) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557187765) (lf 954857690277183528) (lf 106115557187765) (lf 106115557187765)) (node (lf 1117024664285675688) (lf 1112519960582537248) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3326217) (lf 8781541976481743814682) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3326235) (lf 9445525687243228184608) (lf 1106053)) (node (lf 95119098552453) (lf 1117015865977405536) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298023808194401697964) (lf 1144030864859971624) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13429788193594314408036) (lf 891809487940640816) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155085) (lf 3162443) (lf 1155085) (lf 1155085)) (node (lf 7315234829) (lf 131952670539816) (lf 7315234829) (lf 7315234829)) (node (lf 127008023060679) (lf 9150666030031676768320) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105585) (lf 7305550239107557474312) (lf 2105585) (lf 2105585))) (node (node (lf 1677910025) (lf 3359103) (lf 1677910025) (lf 1677910025)) (node (lf 132503030849709) (lf 16644735096) (lf 132503030849709) (lf 132503030849709)) (node (lf 745499) (lf 792708309194244104) (lf 745499) (lf 745499)) (node (lf 16980599003) (lf 7305604284502109274124) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606352326811) (lf 1116979578335592478) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622837) (lf 9297933718055750565916) (lf 16711622837) (lf 16711622837)) (node (lf 7852630117) (lf 846775145766289422) (lf 7852630117) (lf 7852630117)) (node (lf 70926889525345) (lf 6936768483318561112078) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1089541) (lf 3457321) (lf 6936768495413189017636) (lf 1089541)) (node (lf 11342766215) (lf 1135043454868357240) (lf 11342766215) (lf 11342766215)) (node (lf 12953575599) (lf 1117009267364134956) (lf 12953575599) (lf 12953575599)) (node (lf 1135037413930598572) (lf 999902479355985980) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86871016292486) (lf 3293533) (lf 86871016292486) (lf 86871016292486)) (node (lf 130304007577741) (lf 98967723868206) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925339) (lf 1135043458961997944) (lf 1925339) (lf 1925339)) (node (lf 2023635) (lf 6936696422425988169736) (lf 2023635) (lf 2023635))) (node (node (lf 10404368998033204142098) (lf 13087637548) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 417811) (lf 138553901154406) (lf 417811) (lf 417811)) (node (lf 69825498701911) (lf 1071955126732570632) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389566525) (lf 8191093036038052151308) (lf 8389566525) (lf 8389566525))) (node (node (lf 8191210140627843072142) (lf 1026927928967725100) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9224227824150620029082) (lf 8265006121918684200988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911075) (lf 891797393312735258) (lf 16040911075) (lf 16040911075)) (node (lf 141304358904001) (lf 8781650056275731136526) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1543626759) (lf 3473717) (lf 9445795905419894161444) (lf 1543626759)) (node (lf 11342766245) (lf 139648178307096) (lf 11342766245) (lf 11342766245)) (node (lf 106115691421873) (lf 954868685796278318) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407411994799) (lf 1112519963132674118) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14295474323) (lf 3244397) (lf 14295474323) (lf 14295474323)) (node (lf 7449468943) (lf 14228553780) (lf 7449468943) (lf 7449468943)) (node (lf 1522266157846519826) (lf 9372063014101892137072) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16712114405) (lf 8707655911099364409352) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946378253) (lf 15033983072) (lf 1946378253) (lf 1946378253)) (node (lf 466995) (lf 1008922874964869144) (lf 466995) (lf 466995)) (node (lf 140202699579551) (lf 792710503654096908) (lf 140202699579551) (lf 140202699579551)) (node (lf 2089087) (lf 8707754992490189996044) (lf 2089087) (lf 2089087))) (node (node (lf 106113677910173) (lf 109964048818240) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311925) (lf 9372026939125384740892) (lf 68723839311925) (lf 68723839311925)) (node (lf 16175112361) (lf 792721503333777440) (lf 16175112361) (lf 16175112361)) (node (lf 3162371) (lf 7305703371390492999706) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188972292462395396) (lf 3375425) (lf 9445624781828193304636) (lf 1188972292462395396)) (node (lf 7181033517) (lf 95668115193886) (lf 7181033517) (lf 7181033517)) (node (lf 9445602264933595545776) (lf 7084387492795500675124) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175194349) (lf 5239505895649074839560) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838675991) (lf 3506547) (lf 5838675991) (lf 5838675991)) (node (lf 1450033) (lf 14228652096) (lf 1450033) (lf 1450033)) (node (lf 1108003719927611542) (lf 806222407751811080) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023639) (lf 9445795890026731372552) (lf 2023639) (lf 2023639))) (node (node (lf 12684861581) (lf 1116976279800709144) (lf 12684861581) (lf 12684861581)) (node (lf 2023575) (lf 9371657643955939688476) (lf 2023575) (lf 2023575)) (node (lf 17248821471) (lf 1071955127001006092) (lf 17248821471) (lf 17248821471)) (node (lf 9445881518900173848766) (lf 8781343811501069385742) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 319523) (lf 123158725681248) (lf 319523) (lf 319523)) (node (lf 103916399665325) (lf 9150368779262130241576) (lf 103916399665325) (lf 103916399665325)) (node (lf 893035) (lf 806241101328810020) (lf 893035) (lf 893035)) (node (lf 3260685) (lf 9445732849527552720922) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 8781496943784004911136) (lf 1597573)) (node (lf 6641602578041397330052) (lf 1144037463741677664) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808193998979228) (lf 9297942734051098345516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139104396091627) (lf 999897535378866224) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1206988891270258692) (lf 3293515) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 33538393350157) (lf 95669054717996) (lf 33538393350157) (lf 33538393350157)) (node (lf 1035937878814244998) (lf 9372081002112122585152) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1007733) (lf 9445372551661757775880) (lf 1007733) (lf 1007733))) (node (node (lf 10268893321) (lf 3473791) (lf 10268893321) (lf 10268893321)) (node (lf 132504104607917) (lf 131955757547606) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070875) (lf 846751504722788360) (lf 14967070875) (lf 14967070875)) (node (lf 17114816699) (lf 9445426597056309575692) (lf 17114816699) (lf 17114816699))) (node (node (lf 122608365609119) (lf 878296496611885096) (lf 122608365609119) (lf 122608365609119)) (node (lf 12416524441) (lf 8855220867485170778140) (lf 12416524441) (lf 12416524441)) (node (lf 15369789605) (lf 1152999578522771470) (lf 15369789605) (lf 15369789605)) (node (lf 70926621089857) (lf 8781442890692871716878) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 8781442902787499622436) (lf 2483134469)) (node (lf 11745419399) (lf 1144052853146370172) (lf 11745419399) (lf 11745419399)) (node (lf 12819325087) (lf 9371909854331165917228) (lf 12819325087) (lf 12819325087)) (node (lf 62129856897071) (lf 1062952874139287612) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1204243) (lf 3244383) (lf 1204243) (lf 1204243)) (node (lf 130304812884109) (lf 14228504622) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989319) (lf 1117015867118256224) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 8781370829800298774536) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 13087703092) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466515) (lf 138555109113976) (lf 1466515) (lf 1466515)) (node (lf 105785658228184424664186958) (lf 639588116323221516) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224768189) (lf 6936768482219049484300) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 35736342749213) (lf 1144021519279570988) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026805) (lf 1080973872201596956) (lf 35738222026805) (lf 35738222026805)) (node (lf 131407143297191) (lf 1062947928685772826) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224686305) (lf 6051252716781923729434) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9597689991) (lf 3473719) (lf 9445579739234849751088) (lf 9597689991)) (node (lf 101716705222821) (lf 95667980976156) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197744817) (lf 9298023799943902789678) (lf 141300197744817) (lf 141300197744817)) (node (lf 1144046262788374702) (lf 1112518865231642718) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12147957893) (lf 3211631) (lf 12147957893) (lf 12147957893)) (node (lf 131403519221927) (lf 138550545711156) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 135800021213210) (lf 14698602707) (lf 14698602707)) (node (lf 16980549845) (lf 8191201120230085984264) (lf 16980549845) (lf 16980549845))) (node (node (lf 4093911069) (lf 16107266160) (lf 4093911069) (lf 4093911069)) (node (lf 1564857) (lf 1144030863786229784) (lf 1564857) (lf 1564857)) (node (lf 1144037465621446814) (lf 846775145632071692) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 115457138711704186634747966) (lf 8781650055176219508748) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123708011454623) (lf 1008913531800387648) (lf 123708011454623) (lf 123708011454623)) (node (lf 33538661785629) (lf 954857689606094878) (lf 33538661785629) (lf 33538661785629)) (node (lf 16712081609) (lf 846764698862321696) (lf 16712081609) (lf 16712081609)) (node (lf 3318163) (lf 9445525683944693301274) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001325703) (lf 3547567) (lf 8781713131959281877052) (lf 92919001325703)) (node (lf 1342130966965354530) (lf 14228373534) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 9445602263833815416992) (lf 9371810779537410097204) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17248952559) (lf 6493884492663606050824) (lf 17248952559) (lf 17248952559))) (node (node (lf 10268893331) (lf 3408249) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688745) (lf 131954281152576) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510272537) (lf 806229004821676040) (lf 6510272537) (lf 6510272537)) (node (lf 13872528070710259515448) (lf 6051171644292049518604) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18144022454287) (lf 109961632899100) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825639465) (lf 8486258964412544385052) (lf 3825639465) (lf 3825639465)) (node (lf 140752589668512) (lf 1153019920293822476) (lf 140752589668512) (lf 140752589668512)) (node (lf 70927023841393) (lf 7305631307199385174030) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1351717) (lf 139651400097918) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 9297969753449839362088) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846266603) (lf 891811143516471332) (lf 16846266603) (lf 16846266603)) (node (lf 3211535) (lf 6493992592248802672672) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597575) (lf 3326241) (lf 8781541979780278698016) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1144039662764933220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 7084387488397454164012) (lf 8523358271) (lf 8523358271)) (node (lf 139104127639725) (lf 1071953475719815216) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 94568470126730) (lf 3211609) (lf 94568470126730) (lf 94568470126730)) (node (lf 59927477723173) (lf 13423181868) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512009) (lf 136353670561912) (lf 13490512009) (lf 13490512009)) (node (lf 111830139851395718072385586) (lf 6936669400828223897608) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393353) (lf 13087473688) (lf 12416393353) (lf 12416393353)) (node (lf 1080961229026328744) (lf 136354475212896) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8389353501) (lf 999873890375589896) (lf 8389353501) (lf 8389353501)) (node (lf 2072701) (lf 7305631306099873546252) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 1026927928699289640) (lf 122606218076303) (lf 122606218076303)) (node (lf 1531963) (lf 9297969746852769595420) (lf 1531963) (lf 1531963)) (node (lf 16443547813) (lf 720660610760835098) (lf 16443547813) (lf 16443547813)) (node (lf 116061638501487749844697152) (lf 8707709957593427836942) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1122437) (lf 3408175) (lf 8707709969688055742500) (lf 1122437)) (node (lf 1384489) (lf 105563317338136) (lf 1384489) (lf 1384489)) (node (lf 17114325151) (lf 8264952088618760306734) (lf 17114325151) (lf 17114325151)) (node (lf 69826438291503) (lf 1153024867290284083) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269907) (lf 3514795) (lf 1269907) (lf 1269907)) (node (lf 1062952877965025420) (lf 126455514972206) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989263) (lf 1135039061720793200) (lf 6375989263) (lf 6375989263)) (node (lf 2007157) (lf 7305649318299359805448) (lf 2007157) (lf 2007157))) (node (node (lf 8043618172539944263818) (lf 13087801408) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11363716799950966136882) (lf 8264843990133075312664) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 140202833862875) (lf 806229005090111500) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224653501) (lf 8781442889593360089100) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 35736342732825) (lf 109964250480692) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064504365) (lf 8265105201110486532124) (lf 33539064504365) (lf 33539064504365)) (node (lf 15504023721) (lf 1071955127940530202) (lf 15504023721) (lf 15504023721)) (node (lf 141303956119745) (lf 8191075029336124031002) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10134610055) (lf 3440955) (lf 8707863098672456384560) (lf 10134610055)) (node (lf 12416524453) (lf 14228357148) (lf 12416524453) (lf 12416524453)) (node (lf 106115557105825) (lf 1008922876441264174) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129856946225) (lf 1071986461069115443) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 810733705035399300) (lf 3342703) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 131403384938639) (lf 123157785346106) (lf 131403384938639) (lf 131403384938639)) (node (lf 16376307922) (lf 135802302988339) (lf 16376307922) (lf 16376307922)) (node (lf 16443416757) (lf 8191246156226359771144) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521223397517) (lf 16912572540) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564851) (lf 9371954879332323426328) (lf 1564851) (lf 1564851)) (node (lf 8657838175) (lf 999897532962947084) (lf 8657838175) (lf 8657838175)) (node (lf 141304358887647) (lf 9445804899425009385484) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123708011454617) (lf 1080971125838446656) (lf 123708011454617) (lf 123708011454617)) (node (lf 95507501207548606221221916) (lf 7084387480700872769566) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1117024664420122824) (lf 1112511164489383968) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3178761) (lf 8781496940485470027802) (lf 3178761) (lf 3178761)))) (node (node (node (lf 900803497552822404) (lf 3260741) (lf 9445732873716808532038) (lf 900803497552822404)) (node (lf 4094042157) (lf 138549069316126) (lf 4094042157) (lf 4094042157)) (node (lf 2654308) (lf 9371810782835944980538) (lf 2654308) (lf 2654308)) (node (lf 141303419363505) (lf 8707493781512778776584) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671546515) (lf 3539321) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446957) (lf 15302459492) (lf 62126769446957) (lf 62126769446957)) (node (lf 189122443132952) (lf 720650715156185096) (lf 189122443132952) (lf 189122443132952)) (node (lf 1153058410315284664) (lf 8190993956846249820172) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52229017165839) (lf 783713205909569566) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543129) (lf 6420241642551826022428) (lf 4362543129) (lf 4362543129)) (node (lf 15504023779) (lf 720654009127665678) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808609) (lf 9445453619753585475598) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 55528894341157) (lf 138552693317756) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557073053) (lf 9150449844055423057960) (lf 106115557073053) (lf 106115557073053)) (node (lf 1941613) (lf 1112518861339328548) (lf 1941613) (lf 1941613)) (node (lf 3326223) (lf 8707601881097975398432) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p33543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25a44b68a0512d6275447c87ab09f228324b5c7bd0046125a4b4c49712ce06cc3de898912d6008c4b488f90f5613d44b74989892e070c2b684fb09ee45ac50387ab13a5259e3de84b10aa6259a24bc7bd036612c4046808b092e15440d48967a2fa26244c584f712cd125e24b87bd036612c48ac8555139d4566046808b086204140d344978f7a1c7c0d984b1011a022c0dd81a912fe1544082849722871a3c3e444978dde009400c916b13d245dc35384ef0936125c2e084c4837706ec4ea915912d906ee0dd915b12d106ee0e181ba946f008c49e49cf8366023404581a9139d26063de81b3096245ac47c855522fa262c3bc89928f7b26043de893c930326040d98a37228611ca4a4c4f91291450e4c6893112420ffc1f5892d04da24e251bc08b085e450a4eec9830ade45f24c0c9810ade273e8be8924931b0234044814b02aa3c2a1d2c32b024e0e924c2c32b074926060d9808d011606a42b781b322821ef438f916b11f228dc4ee84c3139d25fe046808b12fb0d6c1ab81a691f3023404591708f7b1ef48b5877b11f206cc8a0896291f31ef48b58791230226023ded18103660234044808b0ee615bc0d4918511f2264c4bf87bd08960ed41ea817112e91ef6046808b0ade06a41be838112fa263c3de85dd099125fe38186e5011a06cc045856f035246143b9886f1222243c3ab863305ce25fc31c8981931a130c4c248f9a30a1dcc89f87a91302263c1de86e307021b04225887311f623e437b51858836107c4c0913f1325460e488890ea30345f42b7916b0f22255c8bfc4c3128145f6046808b22fa3f440bb8f92a2fb0234045817b02fe3d928bdc36708e945e60ee8472a2ef1bfc4f45175811a022c07c80d3034e24d421b843112722d0c49e51738fee21ee481887aa2e310c423a835b034d45be85087e8a2d745ac0448f4122db00e48b38090a2d702347eb8089029e3d028b4c09322cf12048b2c7f310da220a8b1c43b05c645861b581a6a1eb222447987f8a14b4504492454f8976014404a90a50149008e0d9808d004a008c00880190116457c0d4854f087e069c87a894d038624728afc925037a25328aec92503722472426c8fb1099216e488885aa2b706f44b351598372070c4c549739422070c4b95149924245244925157829e3a628aac93d12b61e044b151538b2a1af28a8d12f067d453e36a86210e8544ce3598746946710f432a49e993d228ca85ac24506a642d441450fd8b3e087240ac18706a643f440a49e9a26627a289fc439227d0cfe194833ea29b24f43cb8956a2971bac3858768a29306dc49e512383ba02340449122a28f0234044802100220384072840902e1451648888f4945328a43c6878913b928a6514879713c944c68988248905f239c417514388ea0d641715141811a022c2a381a8a27f023489ec3330e2e0eca89dc6250e9127a64f48799142944e6439913791f623e289ac6d50e8d06ee0dd8982a2671dfc3c089d4a24b02341999124a26320bc47388fca25f212c47b512d81f210fc0d341ad81f210c40d341a983520d9c0d6512b8fd644a6481881a836310fc0d85127a0260e8c7df48758db21d1a3edc7db10e9449621683aa8363023404581050361232647388c890e321c4425c9091095214638b876c8fbb1f744288352905b23ec41648e591ce2392891c40302e1448635a8370946f28dc3c8877713d128de4f28785146d06c62a781b0a23f0cc41a6511d850e0a2479e511ba06a0a3c794511983f60912174c28f0bde184a173c2e706ca0ba288bc1f104791d3619983ad0d560dc23a4c74d0d461d2288ac3330e220ec2667c6ef01fa13442764ccd86660eaa23bc6d70e9511ce23b835708e5323e6478ccd0ef6333a889ceff02b23e72888c7b108661db2887c04521d54436091816982d24422885c0d522130224021809aa20f048c0cb8370a20b0e4c0e98122a207119c22b8370813b022415a804501394406467887d91e621f287fc505113f21ec481889e90830b4c1a9884121fb23ec42a50fb88f2125a519ca33141a1e1c4f050f98d461acc26f50f7854e027287ac0f901ee154c258802c96a72d4c5a78b4d89ea2d32879c08b016143c62b88556a1df00dc149809321db0c143f58903108943ae044809ca1d3240441950e781261f4e3f687d310fa120a872c38908e1438e3f790e191b622b286fc5910076120a41dc6d50d791f5e3eb883aa1bb17cc25a50db8d1a132a86cc03b0906081486bc881104b22ec41250d58a261af2869c6730be618aa41ac9031069434616580a6a19f029c84fd09f1069433628b84b4a19719e426450c98d0a18aa863c03b0482013403750c58be20b2413950c38d9a1bfa860c01d002a42fe133808087330e6413550bd872611d285dc90911d522164808884a173197c30850b78bde184285ac91110a1096612c8080a16720cc48087e8a163014405350af84c20202856c6730991034621f870b01a142ae154862aa153029c853c4a504e542963f490a392021fd208cc11906e142864808804a13f240c3fb509d91a622ec3f8509b8fda2086479882081a31bac2a387a50ed9031e06380d100594266376823106e1425e21c8717075d425611c85b8a12715e42c9509181fa13b2847c26504a60dc25a1c375076e112a107c5790b55081e103820f00590dfe1ba837f1685) (ReplayFast.packedGroup 6 0x22404c476f8dd61dba84ac6ed212916e637685b8892b11e424a458988fa16220fac33503e902ce04580b2815f022c057409b8112026a848c6ef212113ae37784ea89e71bbc27944ed8dde13b2278c6ef09e147b6321853b11b3236445cc8db117147ae1b8811d068a037a8f4c87b0fc1086e12d821aa3cf1394254848b1122240c44351e585aa0dc246ec8bb11b9478e3a98642a3c30b7432a51df808e086a873c0390542164487351d980b247628eec28f0125476e22a82db0645476602d8370a16b262403683832169475e1478096a3ab120c8808610a3a701b43f3c86d0fcd021e1338085810a003c04351d18e62149a8e7c04d1311072e08885690395462e02691a4a1770d4c34f90bb10a545568aa82f92315455625191548443097c1b842198442005410c40b18116018416f80b0a39b1b543a551cb89a614728e4c19906e1471e0058132a38b00e487351c382e229528e0c26906e1461e3eb880c90b30d4c43b8858a1871f2486187ca900f240c403481da30e20728dfc39108d944a629381cb115344a445451bd8bce17942bf85b8a37701041308220a35f022c28b819f235d46e68db8f1d02963c328dbc155029e3eea8dac7e10fd7240c3f551b388921c9c57d51b195da2bca84bc333212d22b645688db10fd46be09e801b015d46b60ac81511e2146ae38a83aaa2e31cc43094833a2e220ca8d4c057007e01f28d3c76105c2195a1d7c333086e0eba8d2c11100d9468e0ab815902a23c1a8d0c73115f5467e2b78920a33b2bf4579877f15f1466e2b58526a3330ccc1d7519788860c1a463c8fb118d21264368848a32b134435e51938cee1bf43e248eb91d61a7a8c5c4a3231546368c68132a323010c0b180bf01cd463e00e821a902f22fc40b518d801609da8c5c3e30262428443251898b1618428c3c8db0fc946162b4852495db2bdc2618aeca3030444039517f822207123f1c01f096901d647987e300e701d40008072a2fb0d9c236510581f244128bbc7ef13ca072a8bac679098945c64808878a2c708b4172515f90f6206a1d6c3330759201640289011031457602b90f2903f21b440f515b8bf617e435e51598886071a8aac9cf074620e44058130a29b11a41b886fd0f99451610e834506e1450e15f8b84908f1fc445d884705920c1a8a0c2830c2544b62b385228e7b15cc39e51238d4a1ac43a550c38d9a1d2a5fec71107592fde23e86bc946f2ff41db8bf6945f0e4c2364a29906624044324a258abe149a4e7c4a5139d285687488ca942315d44904a0d823601fa503c565038d28162b784ca93d323441f1886791b6219a3f9c86d0fe5279646d881c93c3240c45449dd8a2613be37784ee93ab23444e9d0e10a4d273e1d18274931f02244c7499382ae149a4c8c08b131f015c057498d8062024a4c5c67b0ca92626018806e9017236c405473d8ebe155239bc7370e7a1af24c3c29b130725cc049431b854a0c6a4c0d09d012925fe46988ae88d31164234837092eb0cdc19a802c92e74274309496f848208023e3c7cd0c9a1f1a4b6c8bb108d25ae134811f010525a60c8819306e1234e45d88d292cf0e5c0914851895e154a323c64709691db608084ec87df1bac21c885087571bac3b6434d86660fbc1a683ab008e082c05f802c92931c0c37287770c721d5a466c3331199248633e84ca923b28a44f08a2f0f2228923fac0a500da1fd448087de92231a3c265490f829e3c6a47cc0930fd6240c3f0806c9133226425448cd886e0eaa437c43308dd1bfe37486fe8f7b23cc3f141ad85c608e43294023835a257c43780230366100c23987bd00461ee426547bd835a257c3de802303661eec47c89248f7b1ef4437c98d12411ef68be8023035a1ef40d987ad12be100c3d384728f7b008c0d6912312bd1eb6258855522b21542011c1ad0046257a24bd145121d070e3fb81c192062332011c0230366125c4bf87ad0f7a06cc046808b096206a42a88105034e10dc20c852d129a24f44b189390382070c3728709124224743ac89190fb645d23dec7730f5e27a23d6c1ad12be1eb424b808d0366022c0d4854512fe008c3de916b0f66256c4a4891c8f7b1dcc8aa87af8dd2430a3d6c02312c6125c0d9808d011603e40d3843712721c2437281ad12be10641b481a90a5a1eb43ac890f131a2444490886f22e91eb63b981b122a91e8e046808b22c5125e0118497127a45ac0d684b10f4645f42ac89630f021bbc8ae895b0362257a3d1c99313221e044c786e90362457224bc0230962125c2aa917d22be260a24bc9dd22ba15bc8be898d12ea03544c341bb90e20cfa011c1b30046450451b4023837606cc24b9141035a008c3d2856f22fa2642011c1ad12be45ac37581b1004645344ad44978996008e0d681b3011a022c01187a30f5a279450881bd12e644b44c841bba2ba24f2011d17f22d615b401189d483630e6c86141ad8f7a06ec0d689d5004606ec3de81ad13aa132c50a877b0d1e45aa0d6c1b30f7a06c4265808d0116125c3d781ad03761ef4258898b0aaa45f224bc1b1072606cc23a8433130106ee4b581b10f7a1c7c0d9808d011606ec0d480f9034e1d8c2189142837724943de84b122fa15543de81bd12da24f20d8c7bd092e259c0d881bb12d225b63d784ca92d325a44b5c56d22d525a63de894c92cf125c3de81b312ce)) (q (ReplayFast.packedGroup 6 0x872994d32909014cae0058272a1a313048685329915a0482993c727264b15ac295532386f61bda990c36b05c920ce4198482a63f00344418482a63b10dc0a0531b91661cca98cc2af21d54c5e0b981c4a5ef067c28b80af016612d400d82d925ee050a98ad0e109514c4e09092d526231ffc45852df80964b7a2c2c2350b0a07d2987c59121714c3608284f0a17317ac85c489f8902227c27f51c184aa4702918c50f25e215848509230a61712f442951e5815e479487953098fa6025a983c15522d94c1616f82e106e14c0e00490c4a603068c0d28370a3cb10ec8f252ff89b213ba090c56102414bf605f8140a5f7482c8c5523da316013425b84e524794be625a814125ef1c641d6520b8fc21fac90552f5847e179a979c35703554bc60bd8511025d4bbe2f88272a5db017c975c06106e147260ce91c8900b143c0bb812f100a0712974c11f23b1484e90987f6a5cf007410e52e58bde0a3c13b90b301294b8e84f80a8a5c311e486e52df82fe159496a92dd838a1fee4f287faa5b71f7c85192d4a5b3045c1b852d780ce0dc296ac4bf02fe0292969c6870c554b462f990cd811a4332967c38d02454b36088920ea5971f4c04852c98abe148a854c2c703da42a2963c03d01354b162d885e2a5870ad40228098a5830a4c04952a58da64a9295fc0df0dbe038295ec19513214aee1c5911ea57317dc95bc5f50d794ad606f80e10dbe447a959c48d058a169432a52b1911222aa957c4e5091548862f881ed24414ab614085f1131a1fcc44c528d80624a32955c58b09054aa642b88b4a54f17c442b51ff8be619bc8ff52a5871e1bfa951c0c109b946d68da91cea1eb123487a90b0a51b120444187f3251903a68b3898c81c703a400980e2a54309bc8fa529f8502024a94ec28701254a6e13d8092a533186c25a5297850e263294ac5190d794a4e8fc82dd0162064c0c88969211e119419148c5918a228c2c952918316488a947c43510d94a36140898ca4e717cc1549272a5170a4c86391b5a36a2632944c98d0fd24a1e85191f6a50b094403e49038fe21fa43eb90a312054a0e00480a6a50323ec3fb87eb0129152626b854909d949fe38f86288e2f1fa404b443988721c5c3b851538b36454a93ec5931182224a8fbc4c123ed0d4e4648352a4f742cc1395279815e017c1b8527789a213b293ac5f324e719d43155229898248a2938c04d24df00344418480a4db47a4240526ba422229a934c50f0265048628485248233048408c52478a12491a933c7f3012149962409263910a21e2930c68724bf1674315525d8a72496e45c888aa4b31b5c3a35257806a494292ac59103da185450a8272a4a7017403f525190fa120239ec6770e7a1d7c913524f8ebe1542926c1ed04e5492e35b85a2a49316c424952478aba1492922c05d0059490e39386630c254906163923f0fee029a91fc5ef10ad48f63ef88850915433e16390cf220d48ee0028480a473214c4655237801e02ba91ac59123a948ce9168272a463229c292522fa3b201f2916c83d113148ae23581e4a453012c8685227895e194a2c4c2c1064907ce0f98588a44b11ac0f348bb91762312911c15d241948861678272a43f1fa404a521d8bba1f1290dc2d9075948662848898a42f07c401649198a1e04c2431c863123147ce0ae91f2a3d7011c8f5521591ba1902909c50910ad48462878852a41f012c036520d817e04f2905c0310121482616e90f2a40f00e42405205a11e0c8a901c4e5121148062f78852a3ff16c432a51fd853626328fdc115023a0dc22c4c5970b5e16228fcc2dd016547de02582cf014d47d602580a6a3e702fc07051f1858e02a2883c5ef21ef0b1c13a50b58aaa2ff638b843907592d3616590b09687001c052496b804e037a48dc5eb0596190a131c5b121f50946128826306e12426028848a920f018c0574903814e00241394901a14623ee16390b091e7138424548f1809623be16380a691db00c485a48eb81f2441a473c03f12d5236e13e911c9187022487b48bf89f62d32107c6e7041d16b637385ac8b571b9c2d546f78dc61bda3acc6e50eb11d6e372875a8eaf1b943ab433b86520cea19ec32906790d06194834090ef106c5a1486d86662ff205dc8770175218e43b8862906321dc418480391f6200a006c86d001921ae436886a907b21b441e482790da209a407c86d101d1ffe43687fe899f240c26748579206215a409c8bf1025230647388c29177242447547d992121f62459c909120d228e48488c090bb242442e48a19176246a434c8bb10d1227646d88a28fa323cc3e8489b91e62282444c8f311112246480889090a7240442947cf92021f3a44bc90111651a7e478869e912b23bc34f489391da1a7a267c89d099d224644d84ce89532254254488f912612a242bc8910951215644b84a890a7223c254435390ae0d4a401c85506a5200642983528177200c05d47d9900202ea006c7d900191f563ea800c8fa31f4400647cf8f9e00328f7c15f013542c625d90b083631ba40d84949885225223b6c4d90ed944463759110827f023409f413b811a04ea0a0c08d0281050e0468142893311e424c449388f2124a05ac08b01691da6375876886ff0e041bf43b386660eca1d8c33307611dc637587708ed71bac3b5413d811a04f226ec47b09b9027e044809e8133) (ReplayFast.packedGroup 6 0x3c8c754a98ffa237432154a7897251c2a52c64111bf20f446f54a3893a528602e90faa93f130c58f549d917a1ffc052549b808643aaa4cc03d21d5525e39583e2a92b1f5c13b549387460544099549182ee071c40d8819100e428c05480a30946001c097548f8186062409e548d82ae4562a45c347042d52260318262a90f05948d7548582d6118c20b45a1829e04ba2ccc5a10b321af28f6c0af21e605cc16291ec86830dec1a049738e6217ac4b954838656108c42c45ad844e16b2a40c047068e0874013833503e247aa2d6c5790b5951fe200874893170b744c5490989762422a3ec685099151ee2ce82b521a54ace02890a3110a4acc05354798bde0a341d184a910aa202c3eb813300164f52a3bc2b7013d4cfe9018051267e2232a3ac04d09ca497424554738a1e052c09751d182ae158428491d0a7ff4284874813104e24e060b99380a673142444b90a30ac24b540bf80492671242644290a300a2242405284e127fd07be0f7820ea8e30134246546f848201baa36c29b01254bee018815525f551ae24088ad0a4511a605781e700be018423454699102234c307546782aa4d6aa32c59d0c61518e0c58906a8c3149c933d2671161517e2b78689098951760a7916ca8b7065448354599156515e43e847ea8ab423c1b8845b0639514e39f8630a8a3116c12b8324a7fb4ff404a52d780ca4b5aa27c19f02855136013801501c9512e01a92cca89315b42b19022a88f09149ce8340a88b0eb40a0544388f212d2a20c1fb1ffd50fe0318494a87b0e4c238543b81fa13baa1cc36706ae048a451c8a311ed4b9e00792e691f3012c01888f8a86f011c0729435804e0872a19c3b9159550c625d890880eb01d43f6542f853a025a64cc4e5193150b636b8742a857151c21f876ea8531b8c1c380ed1005508627688be983307c425584b10082016c01643c587a20f5c1e28c6e878330641dd8b81076e2e121ddcc1907760f0460d4c1f85524eba60ccb8318320f3460f5417a842505aa13d4191e79308ea138c25183a0edc6115427a84e307c1e18c1aa84f0ef41e78c1881ef03ec07b802ca84b00d403654238072024aa10c29b283119c633893aea83f012c0288e7aa59700e4965541d820200b2a0dc2a3054240baa0cd41920aa0a7481a5419852e0a4c81f5417a81e3d1ca0ac2911e612a8e5528aa309ea2aa207fc0ff0059504e02580a2a823014425d80aaa81f0a6c14a82991e55503625786710c514c8e3629322a81744dc471540990b624128b4c03922d1501e37686eb0ca55016025806e996f019487d4cb5808e037a659c0bd01bd2d4e25584b106c601a44ba48bf96a622fc65a84f7196d22fe45f84f919654da602380e301c20cc49b45403a3b2020aa00c67d09894ffe0b98552a68f4d1c3f74b43968604ba9fed0e30a494fee0a59184a7f3014424653f788760b929fac10301f201fa9f9c039271d4fc6870852aa5ef067c97b801f015d4fbe01e9318a7db225c43c497392e6025a9f5c517031e154a9f4c2c521e54f9e4568528a7cb1274263486b90d622c2954c5f125514f8e24093e1915a14929efc18b015d4f760c58990a7b700c402591f5014a2624036842701da0bc411288eca7b3047c9ebc34301bd4f562f78276a7a7013424553d1829e4f3e01c8090a79b145c09f51118a8644443599090a79700b44ba823306e14f26386870f09694f1e1cd8122a78b10a43ab53c3801e007410f53c185c24efe0c980b2a77b0b2413a53bb893e017413153b98e1226129dbc42d23314ed60ee83fb08e14ece03190f2a7631c0c3ab464b8c961dba323c6470ed50ebe09b83aea75f17cc31653ad8e160eaa9d5c685098928962848a24a75319d432a53a5a74a214a95bc43f0ee1137626e92b6a74f012405753a58bd21c7c31653a389ba4ae29d0c8531196184a461c045118507be0f7822904e54e7e2f98628a73b20bc427531da63a48329cdc245105720ac2c952938cf64a4a9ccc4af0c5520ae451882aa72f017c88151398dee44e422553958a2e4e4e0b1920ca72300c49c7c15501214e3625490e10a454e2e0ae818f24194e2637485e0a56f18c4315870d256d4e1e12d82a906494e163e887eca70706540575315a48e142498a5381858a02ca413c82711a91f663ec8800840707b4101537f838218428add2a322b54df60188611213b4274049537ba146210a9bcc2c7214643a4868800926654dde43c90a326994dd628b81aea6e70a0c0259107058e1f5c3fe80a2a6e300d424050cf850612ec867536f90f612029b6c5f30cad4dae3ff8898a67b1b7499e5369817a0dc290ad21510a94d9e004806ea68700d49a15365875a1c6425a5363a55214e29b0c2c926554d7e4299348a6bb139429c535980764d62995c5ef1132203c41e932aa1af435c101535b806a4d668c288ad09014d5e11f831ea54f12e49535355834602ba9a1d343218d4cae995812ea6a717bc1419351a47218429a7c50f23094d3602884bb014948c6994800324614d2e444888ea693229c8c25347a1c246129a2d185114e22ac850887d025e000c24053438fc2164443d8482a68315940bf84bf00a2139429c88bd267f1ffc96a533d842a447a96fc11125bd4cee0d2898ea67314e42708494a66f0b2c0545335858e09c2999c5ef050609ca998c2c7265f17bc139532d84c2))) (q (q (ReplayFast.packedGroup 6 0x4cc000815f253e35b20afc133009634b402482c704f641e43eb87fd2162392c01e849d21f613242e28080826709ec83c8837065e0cb43e8827b20f21f5c3fe88ef094604cc01c8d6c826700bc13d90791072219c40582c705de0284173809b04f60cbc1958329028a04cc5588dbd07e6057c71d8de52503110c1ef507986560cb499a5075809a5092837c295261d415e0b083a7031a04ea80cc18f0a2e058409e4fa3856e43aa76ec56509ca12dc29c4e4580ba390624e8a0d807e2832134c57109950966020825880e701cc76e84a11c8a390401f826911b23e8a7a5c4a1099109a683c8f4b00e63b7401f84a120ae406408d808500fe0984134801b256a05148b65057a0f23d2ca9490572a7a01cc76e93f30fe21fa43eb90a3250241bc9dd9074a50341e47a5952920ae0554a9e9280aa8326449fb915caa7b54a482b907905023d2aa99c2670942017401f8080aa5301cc76e9527894254a2981c39b0dfd41ee01c929ea0f301cca938edca0eb41ec98190d0830b208441b407380e640640c295329fc312fc16291f4830b01cc80c803520f215c483a916d0902053c43c8fe1214622140c28fa30316241c057906f00924abaa9dd16910f2220c85187e727b541e683c93178d0a132a83cd07920870a3c8b4489b819200b2074d08f064901ce98b8f4b006a03a4821827b01261fb43de889b2a76162c08891a5231601cc024906f047e126c2f384c5092a1bc42ad84e10a054b5602592d4aa774c5c7a5904304f64712821d53b20f24c5c7a5828f238a54ec83c93171e9600d414780930fda1ef4074858b0b22410c088918b00e641bc11f849b04324a942f3553baa764c5c7a58281050e415ca9e9042aa7755048218035262e3d2c04987ed0f7a1fa485187f10fae54ec2f891f703da3e8c13982c521e6550e02491a4aa8300d498b8f4b01261fb43de87f10fae54eca9e9057218a00248d2553d8b3a03a40d982a904b608649c3831f085e4392074c68520f24c5c7a580352a7a03a2a9fd2570fd954f698b828f1e9554ee83d867920f64c5c7a5953d2a7655044414bf788f62fdaa9dd53f20f217cc98b8f4b006a120c2c5862b04f6024c3f687bd2a7554f683d953f20f217cc98b8f4b006a550c44184830b1618ac13d953caa874c5c7a595418fe64e42a9fd3171e9600d414780930fda1ef4a9f953b893654eaa9fd3171e9600d4147953d81261fb43de944b1f465224a9dd18b20dd4c5e98b8043022215a404d8a4501aa2c1aa9cc8830fce462a96dc04b25b6469298bc1110ab6010c01a848110fe220c4f287e7234a01240258fa3013602bc0a29316aa6f058c8d75357858a4d5aa7bc68109914ce628484b710a5486e0c5851b0166486ca90529d8caa196421f85fb0a8e0eaa86bc517271542a602692ae9c8712fc99c4e3f8d1a1322408d0d70905200e120827d009600cc8544185806a49b425f804b014e02940c2842702e614b4a7b80351c7e390c037806d07060894401881126e221fc44190e10fe6042c7f0901902ba52b4923804702b64a74821549d82fe12fc2b08509293954d605f8142a9ef028483a94f7097e0292854c06f0fbe428c3f088352151429e16390a711dd54ce0b48f4aaa6312fc477552f8d261332a96c4d109d554ae284930aaa4f1284a9395298d261322a93ce411c8a00f425088d9219641ec82b8fa305960b9c55a48d980ae264446c915caa4b074ca1e550b87ea4a3a897d50b225e4c8aa91d2370135548605f813aa42f11e40339216a55f12dc957551f8aea132aa8ec76f07de10cc209551b8ca212d219fc6cb067d46e68d191b8841f08a431b820eaa3312c43d681d30aa9545e1c286f6835b12cc04581ad05cd54563f88092aa270d1c10f551186fa1b143cb9138aa1f1b0437b550d8d920cfaa85c6c50679542636c911e8f6b1ed41ca87aeaa0f03e40d3550585123c8aa81d183276154060ef8324a9ff1c1c4c254fd887a1dbaa7dc41129f310d41d954f79f46060c83a54f5886a195aa79c14b2921471e87490a104ea09c425391c6a5c713049719220a9531304a54509b8126426c10245a18a1e16848b780948eb31c243ac520b8062012c905806e983f19d460f54f18b164b2aa77c49b04c553b62188470871f0e3c369911ea56712ec95954eb812e0f94a74c8670fdd539e1d58652a9cb0b1419154e38d161cfc31654e185024a02a6fc87d111d253e23c847b287525364a7894d00594fd61ca87ab10dd236621d807f01024fd408f822d06e1065e3b181970aa9191632288d90a6d5276a4e8538917b1ffc45e51878a1e0e8ca499187277953761ff8472a6bb14249ae54db82aa0252a6cc30506fa0c1aa6bc1ed2189535601b92c08b6b093c2da9116861309041498308a7d3018c9f454d38316058409d80b3074e0b92a68c06321f5533e0b18098a6f748a4165937aa99b23bc9bdd37b0609530602294c0a99705bc88454c982c64422a63c045056243aa9ffc50f0746524c00593fea98b011404d54c38886055c0e554c185620262a5fc06105c9525e2229496a77b17c49de54bd82e602caa5dc063120e12540b984e10a7152e62b884c691bf17c40f682870c82237c13954a9a952029aa5bc05d010148462f89210a96b12b401654b385ba4ecaa58c287012d52be08d8084a95b02fc911851929574afc26f80e0a31f) (ReplayFast.packedGroup 6 0x616346818499af1b7488f496992d249e2415c0af00924c7a34ec6ef020a0dc234dc40f026e105a1a8c73f27590d3e3769388830b0614177834f06a21a6c34e832b0bfe20ac0c283271c760cbc19680391bca0a2c04987e90f9e012487980390516024c3f887d706560cb41628270905707dc2ce825b0c620c7c16c886d15362a24570882b22310616a4591f3064e38ec66b91f3064e061418f8321016a094c227845f00be3364a2a4185a91647cc1938e3b06560cb41948039058a0b5416c8dc308be0c9411f949319c6336c2f88279050e0614100549388be05ac8fd81e099af0c9c66b831f0642113c22f8cd9211e35b40cc8d9a99af0c9c16282d91b86117c0c8818b064a423c6b68cd6a91716749c3825b0c620ff410c51f3a3e605549d3d3a704dd47ce0b981b31b5e132c71f855b23e6067c2bb873f08c218c42ea8324a3e70cbc195803902aa02443f487ef2142279409681c5022233d271dc2dd0be6501c9048657063e02cc081843f211d0f8622383e09bcb0cac19680391c7637cc2f8828723e5370e195832d0072370c6f285f1050e219c13c51e3897a478aa3ac45b064950960ac92ca902300ec408497382ba52b2151c2a312e549c601a9270a4ab0a2492a480582962012a0dd14b2a394fe61809510a5c70b3c971518784fe461a2d0c14f0b414cfe25b9474878b12ec99f43bb878a0eea867c051219d4f6601a91a49237197c48d50bf894242fa4b7c03312dd44be1bd912ea7a3143ca4941978ae6065a9e3c7892a1d480e25d9202a7730a6ca0d53b5807e4f625a9c36116a54e1e3439386a70b0e249da52618552498205dc32f0175441e14191069c97128486045878b0e392a9a3c4312a494cd625d93f88eb310943ac43418d8a0d02987c0fd278d4b9621293b8a5a71ecc0d841f38bf207ca3b6c6ef0ed94b0633993aea50b1a343165281868e0862937c5f104ed426e1968329050e426a153c039054d49a659c8afd0f1a2cea917c45f064947ce04990b3a16609da12cc05d093a0962720c49b28f938a695285e09c1f17a46edc32b065a0a2c13b4daf894251f268fc0f9035d34662b890da99c312742644a298b164b4a1efc449060d0d261409168854f4b0414987f1104a0f7a084c039065e0cb490388790f9e014402490a10692220c3f993f302120a9c6cd8e411b5d0a9e90388810fae0a9c05f8109007e481c44187f3279e05640a293f300720cbc19688790f9e014402483271452376c7078ce11c52046c22f9057250a06260c481e09453042490388830fe64fcc01c832f065a21e43e78049093a47ca084d20711061fcc9e7815927e600e4197832d10f21f3c025805121420d24084800d19ea346467d8d1321ae347c2848a28a3e700fc506808104ce372a8b7c261010945964658614a0f3142429c4e6b893a38fa72fc26103e9392e38c85fc9c8f0554669d34727e528a60ae80bf011a334c2608327065a415c4738d030be20b3c143923291cf011c5144349829e28ca084cd6d1c96397c2508e6b021245949e741099ada00e4735826f279e01243f887ef10d2438433c93bb1b5e283401f88e71bb6391c0848e2902be42fc7074109a77633840b281090691391e12a85b32556178a084c0bf022e41e4084819b1c8d0d260b2832706920dc42fc85af031d41e6082920d0a2e391e0908e46869302fc01f832706560ca49ec8371074e05045cd851b0a320d2435e4e6b828a05640aa93bb064e33846d78e291bb6283401f80bf20ae4f648ec4e5f80720cbc1968e5e9c9700e4197832d1c96397e02887cf1cb321e49034e4b9ada00e41938e591a32334c67a80bf0936098c007804900ce09bc0a2815902aa344c67d8e4b20ae39aa72cc32f065a012c937415f852e057a725c01b064e34646698cf51a2633ec82b92d69b7b0a1c86c4d6d829e4f448b78a329a5b00fc08d91f294670cbc195926884df0cbc1968039270a4f3a0c7ca330ca504ce25080870d26099ca8084cc801b04cc6b68039065e0cb400693cf0fd21f3c0288e4b009634b424e907928fa397a006c1331ada00e4197832d245e1f3c3e887e90ff24a046de800d02e6029425f8e59031e4fcc6f2400da50236f40998d6d00720cbc196922f0f9e1fa404987d10ff200340a2920d0a0e145c72c84bf113209bc0535281826635b401c832f065a48bc3e787e927a148be0998d6d00a2012c7258d2d093a00fc6718327028a053c0ac81551b7a38ec6f280bf20ae046c9ec91d900fd41e6195832d25c939ae8fd93d69c03011ca454a29868e485c8fd8cb487bf0cb4194803704090a9e14090788267526c1ef8d2d009604cc70f827b065e0cb41538d6d00624e1404942a784f60cbc195832d054e0abc7008e5f006617bc13b87d1106d219e3eb951487bf04cc70f92811ada338c19388671c020f7c0a2815902aa053c71d8de51b7a117c08d803f017e07849ec905703120944917486784f60cac19682a5055238ec72f93d51452219a1efc1331c3e4a046b6827b06560cb41948037012e1fc441287d710d2080411f930f1cbe0ab471d83e507be09c43958441058a39ac3458322a61f1f5c13d832b065a4f52940c27b06560cb419493ef054e397c70093d50b2220dc410803b040925be196832912dd219e195832902b21cc41f2415f86560ca40a99280826709ec83c87d70fe2)) (q (ReplayFast.packedGroup 6 0xdc2857c041215d567e03190fb2b3b4ecc11c8e0eab0b56148f7559b8a1e0544accc7312b2f4f9c9b8559590f24dc2ac9d3712b2322b4923558f80124cbaac5d3710a1e562aac6c0c109bd562eab08878ab130e8c9de5587801648ca90ac5eb2429561600793deab0702bc00d80df07120782ac0c34501c555fe2879278aafb1bbc3758556aaf70b242f881ed246555e61a1839caaef470408c8084aaeb215c46b5573a47e22d2ab8d0d71e1555be39881510a4d27e627289f8aadb1db424c556b885e0b92ab4c48322021852ab3c885215142462f5952a89a3134484880dea5e3201c978556582de0d1c8e89563804e32d2ab0c5eb0972214a9b3c03521be164414a8241110620443f39366aabf052caaec50f26b5556e14c873124f15566219876ea7ff05449ff555792ce0872a26d44d042d4fc69f8887eaaab1c641d8432982920e8c1945553817e06aaaa8c87b26e1553e01a918aaa9b220c3f39180a28317bc8a0554b847e08724f4c44513d155262d88498aa8f17ac3095545843a009c073553d8df6178297ec16325f923162bc88c50b5554d63a587c4aa53437c9558880a7ef047c9fb523ba46621e491d5525a1c24d3aa8ec003214251ca990c36726414cce8749332aa231644408550f88620ffc23652558bde4952a80c3cf225d030e061802ca9e300ec2c8829523a953ae1988335043953a619b833101c9534e0019472a95b05bc04c424d84ba09341b85493873e09e245dc58d1175522e0b28140a8ab13948b3542581f20dc29fbc3451969465e14c9196886f10dc20853a78592316a9d0d0df11021f5c9c4c5ef051249329b1c5eb23a94d16287814b26894d56287815128f14c9621a82e4a63f009c10b530b82924562955c591052a234c2f792ab216d4bbe14c9170a16f0a0c85b52ab8fae209410182f72499479628791e4a4f317ac32f93a093d30a64331872913d2184a8f2c14b0a4947461588e008443093c11051b78b66445a50ac2c9050628528d1c8d30c29459e0bd85110a7144660e08844900321744004e3b817e059465a4e238a1215849b14a15905628548374e158a2e54d2707c90727ee4eca704c43108d937ce0b195209bcb055c2b091d1115245626edc2d9016610c41904dc386620cd410f4dab893642526d2c08f234646da6d1d53502e1365e01c814f1b12364687180969b1b017c9aa4d898a1e053c2934d85895e18b26bfc06123c935f616c80b29adb018c483819123c9338e37686ef00c612624b7c2a90d0e167412d834f04320cc44b74cdf82b2405a66ec4d109bd33568b3809697070a1c14590409533143c2848ea292df25bc16a82d912d228362328265064925be87980b3063e017c0c9908e905707b4977412182aa04823e8c4b927a50fc6288885287cb14242f8930a87c31a1ca3243298a2205ec0984327866e0ccc0a0426f829e3eda0c2c0af033247920afc27b22d104260cf80ae818b0314084815f1b1206146c6829706560ca401c8159012e1fc4434949707ca365c38f868919c618b20c2c10902be06140628d89065e0cb401c8d6d1afa02340ae8281017e024c82b87f10fd220943e7804904de33b4153c4a1141909be66a8327009a25bc6c888e71b090616084815f018a36246bf81851b1a0ca46b681551afa05941408b8317020d1c6c282a70b1644620c2c0390309057e1f0815f018a0fc4415858b04de4b2c6b681591b5509be2c582a7065e0c9c1968039031602bc00d80490fa209bc3f68145012604f409d82970a321c6c66f85991be520ae062815f07c20fc441580af03163794317871f1ada376c6d5482b87c20cbc196803900921f443f68dc287e338246d2815903164e9a1f0c3f1018a057c1f0858b054e20ac6d18329068e0a0454c482b87e2162c0af832f065a00e40c5882a87e303140af83e107e233746d18de50c5e1ce41958329068e4f0c5648de9876610d48794da39ada368a66ec15f018a062c91180af017e4e64030867329a50fc619583290526446454c83f115350f861938cdd1b4a05840c580bf015e415c030896923f611740f0415f9c2a00e41f08e0f01221fb443e92ab007202443f888690656057c6e982971bb6525c38f8de91c3f1a24318415f807202443f790e10fe221a40af8de50c5618bc344871f264a01ca707c15902aa374a1f0c0c51c2a38246e5815927e61fc43eb88691c1e53c419583290c5618bc344871f07c2388a70ace1f0b16031471d8dcb1b4a05549f981650fde46bc87092471c29387e1a48e1ea3e702fc0b28047068e039a5c1c32b06522e041f88b82a23318bc6f2c5e91bc9387e0628e1f1b9542ce34286309c3f03146d293f302aa05948d787e90fde385487085090ac2149c38f86310c5e19cc2f4930b1c3d426e28d92949c7700e43e9907a9b87031401c8dc3012536966b68da49bcb0cac1968039050242cc94f4ddb86560ca401c829702b253aa6e1c281051638220c2c29702be53a404940c58d1a061408480c51b1a338c315858b2849338e01c85e90516219c6ed43eda15a175493a40c5830a042401c80c50b16167484d8d84818b04240c2868719c6335419393990c6218ac3a0873f257235b46be80c502ca05041d383ed06420bb41ac822d1b7b08e43d785e099c7061493a8109065a0ca42c5859d1b7a361266dc1950165336600b802b042d) (q (ReplayFast.packedGroup 6 0x10b419143ed8be25722048c09122d10c6e395852a81230a2c04841338b721782062c4a11c7d0246983827b012203140998dd91baa099c34984a1063e0c9421792e8826709ec09940c581220c6c062825b2c7d031613d80390d26250412d8d192baa03141f6963d26ae4dc2062d26501890c6e048831b1d5e410c04890151eea375c6e9827b007258fc0fb859d24ea3f2c80b431b84f61a4c506831f064a115423584dd1282167418d49418d26410c01c8f9f1db24dc48b6814f26ae3f7425f90d720e1137613d8693064a11ac22a831f058a283401c963b2baa3464af6831b0b16120c43c90a3110a0fb48fa8ed724063b521f6c4bb097e41a218dd2750c6236f417640c5abae3a32048c0c50121062626f80e2818b00fc13d826702661a4c2508e4b217e0c94b158e01089e116c8ec82871b89024618d818907da05140b580c504b602421f6c189063609ec1f680c504b60244129825b0d2625da062c69304f6590c9178091a59609ec06282ef0b1649d414380391d56371c048900087db062418d827b239e096c7b4825304b61a4c22f83ed06425754af282ed06ce0da421d843500d207840f28413081a035c2b887390e82032406c84f117ee13742ca85d503ea250401651cf83120c6c349827b2c8648bc7b4cf69050e023413d80c500723aac6e391cf0b16120c43c887b2146579c8fb84bb097e40047fd8ffd0be6145ca2151cf9b8e09ec062803924ea40047e5c4c126de579a7b4c28704dd37fe1438dc883130c6c8218189028a05ac75a920b259608fc2c581fb25023ffa0c4c31b0d26410c0c491cf047e096c9059638831309ec8218f6904b63f2c05f964508be415caf28189050e37fa0c4c253211e47ec0c44fcba086053c7e55611829e3f02a20d1e926e13da67b4831aa39f09ec821922f1d6a5844905944125953da6349827b208648bc75a96112c890c6e821831b1ed205ac8e7825b2c6d3da6821831b239e3da4821831b0d2609ec12d82532c6e25de22f95d507da579419082ed06ce0da421d843500d207840f28413081a035c2b887390e82036406484f117ee13742ca85d503ea25dc01644dda73213727b4d04306361a4c13d8f69017e473c12d82532c6e117c82b83ed05da0c828e7c69304f6590c91796369ed31a4c13d814f1ec23a1422f95d5064a3da49b8823f23d2473a18dc27b1ef60c6cb194fcb850e3f2ab22c2871ffd590e2ce9280ac83220c3f391a4ac7f0a1c7fc535790f2220c85187e726ad58f61438ebcac77410c143903eabdb0a1c7c1431b868e011c12d821703e205acade831b08be103433d95eca6af50149ab91f4ac730a1c7615637850e3dc2b1ac6af09bd58ce1438f88917705fc9a641ef917607ba974c03f01024ba4042561f8866195aae0c8852b810b5e16b961eac63015c01f90beac5f0594906562d8ade1332b15c6ed0dd21792b14c17302ca589e283920cab9300e4ae4562588c20c92b11c331066a085aaffc4612bfd58860b9934cac3f0b6c1b8561380be10c4b09561da16218dc99a561b8d265752b0cc03902aa3352b0bd08f063d584e1a79612a28b011ca75801d00be4512b0ac45b0645584e10e95a186625682b08c03925020d1c700858b004e120c65a888302161f9c907560f83da4f528dbc061236d58363ba912eac171d3c8ce87810f0e2c7aa9ac6a10d561baca9a560982c20782afcca112bf1581e35086ad0dd2168c2ef56058a360eb409d471787ca056438b5603aa565652b00c3e52b2957fe12d8691064947ae0ae91eaabfb1ca4aec55f98d2657e2ab3d56726e157ee2c89568a4374a440ae921a8637117c18d55f985ba47e486584cb03ae4a742e48322abef0f94465509da13a18426e0cdbf1b820dc2afac4bf10a553963eb88250b225392af9c7272bb112a625495f1a1c214a2052c6b30e8502460528090abdf494441b55ed886a0bb2af5c5eb0cba183a3fac04b0fe919663758658abd30d0c1b85563868e558a00ac027002a039aaf3c7e10fee4f6aaf2c33106661032af1c4a70a45578625094f6a58b126c96250fda54a43f437f51eb817e47aaaefc1df0995577625094aeaac7558c70055db8ae21332a72d38929ca080a043c4a10236021aaecc65d2a8d575e7cd90a91f39575624d84c8aba716449b1c65d26c556f622f95bcaba31ba437587caa5030a9494055cf8fe60b46147898c814b130402587e90fda428c3de80a5014e0b44036509d80724272ae6c6952b8d572e34a951eab771d3c3e44615910221e444188d310a61fcc30a851f012d098e34885b104c632dcadd908eab93130416789039206024a131c69104c5571e2ba84ccab1f024c3f887e90fae428cac755c589421332ae1c7f91112480aac7d58f014d57062f185a5266952de24f94b6ab7f00e40ac8cd4ab7b0a9419242a382b20a8a131c5b104c6179465b80670dfa0dc4addc2db0ec21962476c5e70bca15fc2d142d181da109c16888ecab73164430a5567aace21e28e3c3a3029a471c38b54e5847e5392adbc59f0b2e1af2adac15523371c9c8cd55b3807e2362ad8cce300c611e4045803f12ea236271dc3471c7556be02b90aea90305aca404075848201d4a6a55ad8aca5152ad5c147038956a6162932eab4f0e8c8e35553817a554aad2c8d50fe653521efc66307bd43b6876946cab470ef418355a18712) (ReplayFast.packedGroup 6 0x404c22496c09daf38b47a28f4b1dae132424d906926e2013444187e727b205a480951138942432a839c18f05c5414e329818f235540f6039868f09913f6e91495510fed3e763938b029c6311240394e2fa1f24962716c34908ad38ae0aa967927e5115e82980ef88ae41c4077965d1e8903be0779307202525be34a857688af115c81e88c320863d1222bc4571dae58c47ce93a1059e57848394457807625bc34a828901de404c7188e2d2742437c162888129ca590423384571f3a02cc879810325d525be03987270bfe1d240fb85ef051225bc39380ef202653247ed814b0a1e466c45788d32b7125be1608aaa81df03bc0b48f4481df1a4c04896311dae00c4821937120e2220c4b787f32baa40f483480ef2961205624d9174884f130499b4383a4da483a077ced702aa053c9b888830fce3f6c809808f009a00d407784bb00da444c085923681df3f6c809804d006a38ac71788791106428c44287e709161234036898901de042c1138383246e3e74858934d084e205291bc18b246e25ca104c20925755b6e25095c78d1e571ab6cd6ad01c95b5e1808a82adab046c0b581e0ada70a5cadf54198a1e15740c1925ca773193421e876a99a34ee4a0c4c93ad620b92648c6bb09dd323e9348c93191e33446484c938efa1e143bb8c9299a31e5c3c08cd099231df43ba8c9099a31e3466856d186c61aec27656cf80724c22b66c03f12e55b2e0b79476ad931fb443e9206a3e31fdc8f853ed89ca157490393ed20f14c4e0908155262622c400087f3271d522e28d948aab1f4abc92d8edca79b0a6c163958e9b47368c9e656c7a13e09e2b62c109033e596c030932501654bbe2f5865f25dd59069b8803500965902b61c2b70ce31cfc33856c18e9211cc57d55b58536536c3f887ef11a6438492184a72b695afe2b79400a4fb0a0c163924322320f7a382c907098e1514a1f41cb93ca072a301c145221115ee2bd86030e0a49f2b5ec67309955aee0b394c0aaf709f4abd525d897e139492e9430aa031e34a80539d867a4e741235445817e4fdc04696351b5a43e402091d9288a036408b8371049a07c410e802d0db62fdaa22c0bf21f24afc71d84df09a65112b1ac6a12c6936b635d86a909bd0f060a78dac87770f041dd96bb17360ee45ce56bb87960efc5d05513808e544ab5cc55d1abd03ee07c80fb015d5ade3ba8afaad6b582c59156b3851e0fb207fc1f501fe0dc2b58d0f3087602bab57c53f09695ab636886fe95172a3c54582f915095aae14094daa31b203c41e918cad5310cc216871c908303bc42056a780ae0d841af82e521e55a9619983370316057409d56a38d521aec19883372d43137c073567f866a0cc413d967f1be95a7e0b583330662117c156840cad3b0aa412d859d04315a6e19a8331008e08720b6c16d28ed5a6614083ecad2f0d7c17156958502359ab49c2c92d25396e1648e5aad270b1c6ca56918e7e18a28ddc2b30b3a46eab47c04705715a36221893eacf70d541b18331066e59ea4d3c443134d5a2e19983312d132b2c56d83c315f54dd669782411c052bfe2c88afea48b022401e9244864f0d7c1b18333066e04ec9ba8326ad0f0a2c1f64df5850e0a2c6fa53a985ba17cc9d45245866a0cdc23c924483770edc0dd887697632ec41e18ba0ad0b010ca74568386aa0d8c0915681822228f2b3fc047043d59ee09180deac7303841c680e68e2f0a2c38b5211ac723cba6ead0a1051a3754908548b817e0ea4a45564f82ae593a39bc7372cf559f6a9587e8acf71f343e486fd0ec60dc2b3cc7ef21c215a4295567790a63962079c58b08fd02ee07980bb0b4e1a7ab3ac0bf02e159ce142924cace3011c152825b068e039c0138e0092d725ac70042ab80860aaab21c25b2c8559be2c59539090559b612d9622acd7096c2ce8dc6acd317dc1d951d3a3a6220ab33c28b012d59963eb932eabff0a94aff56638972139485487531173222c45c8536acc307f42415657850a595ab2fc517033e04f2b2ec2af2935596e0cf8e14acb302fca455657874649bab2ac50f0296466ab29c50926974d2c85456518e4e57aab27c7310a5559362b78f26ac971a4c26556498a124cfa29ec4b90ea6158c272853ca85f00dca17486790ce09cab23c8cb0c2152962f894a51055268e4d181fd135d03f607e84f0ac7f0b14415526f83da49ba8e7c2ad28e90aae15594ac84070a2410151678a124f8a45bc4e502f6459c2888149116a22dc4038889239e04bab1ecd411a7e0dc2665c753199520ce01d8833105558ee35681f4ac731d4c79a53e18902143c9f0426f82aa09ba95ac0f92569398e7308e6306e158260c59608a2671a9c8994de19bc2378c1b855ed855a57b2b1bc0f9035558ce0a1813d02c20eb2af6c68b2c49579e2a284eca2431aac89055e58d4a17f2aebc3cf171d57262b790daa2af05548ab412d825a04c400584a704ed56460ac814f1fb9095e9ba81408497095c1258370a8a705640aa9014a887564490353578a1e14a2905c889106d47d602e849d0929473e00392ae9f974f2c11b83709ed30a2cb1e42ed86b20bb26eac3a31b89371e34386310c5649d4192831f0bea1ed484a85e085db0d5c1764dc5894612948c64dbd873e38526c8c03902b23644512c72b1449332627285630ea633224bbc30b0bc12506156945289bb))))) (q (q (q (ReplayFast.packedGroup 6 0x23f4472866b11fe1f6c41788f50dc643ac15580ff165e18dc31a8ac516760c2c5fe8a9315d2089c195887708361f741248ad7089a043442040ff85de1a4c599804301361b2c59b8c3911fa2394335863311fe1f6caea94c921d60aac4618253158a0c2c84a84dd0d4a2ba443b841b15ae112c22680d3223e29341ab81b901fd094e220863316660bbc162863906462cec129826517fa16e457486a510ee418a61cd32320cd1a6611486370d312ca63728a7f0a8615da34cc66b11c6231c89b85ab0d321bda07fc0ff14fd1376666843509b91b2e58188c305560e3c56b82ef0ba230e43658b28987317742e885c715262ca4597837703fa089ca23484181a629322a1d4c900860aac6668ae912c2026c87588c302d2022459984cb099215bc2a18afb108201cc3c2879716762cdcb5787130bba1dac32883228a870c3418a9385287a11c45628a9315ae29341b98395044a03b459b86e3290623fc991877d09f22cec2a18b1890830edc56b80d3071e293459b81b90f2e30e207fd4c900860ed46668ae9013605a407f916b15f503fe19590eb11860bbc1da8089062e0c3418a8ac51526089421086e5020603fc8798a0503511b9659981ab034e132c050856f0a8e1514a76934716762c641b98a4d0dca18e4420516b876e419e56b80dd162103fe4b083b506b60d8c1b5836f020611c407f8afb0d4a0edc831d11f15ad417666683ad017e146c7cf500f86ca0d5c1354fd7857643aa769c16918363b4c75c803500863f5ca64809b1f8a051428786850996156c9f14fd782d240ac60d8ed31d72010ca64809b29963f140a280730a1e5662769c169258e5324a6581451f8a01cc2878daf20561cc429488af11a63b4c32d8f4a9da71cc48a04e27a31a2352413c203104e42da40ec16f013520168c688b0838b052c40281770006071440e92cc9c4b145c9c992fd03425aec9b24c2580764f8a60dcc1b02d2403c712814502c63f5c7138ed320aa309471b503982e62642713cc1b1c4a058c7eb850f028a05a49ad900e9c4b442460dcf412d923d049e78c1b20c60554807814f21ae3f5a1ebc571032a363405984cb07a20f5c2774c1b8a1214b4712900f0aee306c769946726b6180c7a04c1b98364f9482e4e258aba4fb48338c1b20ba14247228ed302d23d040188e2522d6389c9f1814f02b23f5c03980bf20ae239c8739038a7fb415c47353ed9836390482e53db89364eaa9e3c6792ba93e66a1c96369837306c7a08169201e3e6445a84b7299256b47eb4f9993c2306c7a08f99258e05149234f9990f64dc47694c1b896e306c80792371da60f147cc899102e64fb291bc0312479306e01c84e522da1574903889f029e21e40858fd7110a48dc60d53b9921212bc959531d85124882612c17313223e6260ec2a12d9d306e9018f9889ab1354269814087af1acc28993b90aa90f462a985570a2a4ee21e6c3cd07a20f741eb8c7487a30f3461283db18350f361e883d5079a307297fc8c711c54546a05866aa23b1c1c39994091309446e35886b309e60dac2dc4c718716542261cc3a31f8930de198838b06e10f661ec83c718dd30d62728c7897bb1b148a8932297b7447488d4bd997b230d45ed853518712f6661b8bd90a5e2f7261bc5310a6630da1dcc3b907a60f2c63852f986b20dac09151b78322503c6688f36a15f0a2c857424f849e46da962c67925894bde24e95b0a577073ca8751ed854a51426b6cce31ad9246e260891aa1df09f4a6b5077817e4c724a0c68b128141ae25095ae99bb1b4466e43e185520f8280ac385278d040608092fe9fbb12f48f648e782d6239a7cfc08d25f1191625e86449e8f1c4c25a4ed9a33e01ca71cc56927f938cea51803d1e961714a5b4191832238cc7a394531c6645b47a34e33832240547198ed9258e05147ee8f9f1c7241560bb8e369fbb4b1c0a29015132205cc71b8e39a9923f7271bc5690a1e46149f1951d114d38ce0c89015299244247ee81452ab906460c88f9f1c723b6497b9055006a38dc719937110f2220c85187f30fce05a4a028f47048245a495d93db097e115a81fc0bf263a511271cc4a1295e1284a5c84570a124bdc82a81911f3e432c83b82cb2db601cc2b18661047e098481f803b21de3d1c9638e35828a4f8a0c8ce391c6a41ac76c89910942064c0c884c723820754042506ba6e241ac44184570fe64aecaa8506ba8de3b649b8887f21c221e444290a9248e41ac483818b2b2255460b48f46a8df264495e817308ae39140b4906b1e8e12dc9f652f7a8de3b6401a92f726e221e444187f30fce55447a38169202a04442b4889f09c2483c7cf95e1893650faaa8c0912722018c80a920928b641dc1f28456a5ef4bdc76c946fac623e7c0488f471186526481f827b0076120444087d72442578483b52f7a5ee3e7c048946f1e8d4bde045906b2ace115c01a964b0ab615c480a92f71fba143ca72c14b27c552c62988456a1eb01443af86570ca60b142d290f4a8df59040b49014a5774aec9e75397893654ba99bc0b1278225a2975c56f08ad4aeea2990d72b2149b67e696311ecd42be147828120a9429e0008005214d41c602e90aea0d300cca375013a412017c16e867b1bb6585a7a2d20901624e5a76bc5eb247242e2716c2b50c55115e7168f4502d23b5c347868500e641c4393845705de) (ReplayFast.packedGroup 6 0x274c76493910fde43845198191233640f2519c84b10ee51f24e9c84b10ee383470595b290ef115c43b84a11d91245ea44959e91c3212c22b94c922123f340a292309097008c48b814511c23f34287935b109638da470c8e10211245e98391091e6d238600f88e090a3187c3a44651895e15644288651087a15bc3b548e18212067cb2d851700c202cc9928435075a17ec25a48b7806a48f243bc035260e4ca43018f3690e71a240c84871897650c487a84e1095e493a425d0391d91210601c8155265120260b4900481a317cc16e93a90b7a02cc32b80d10c511f8e27288b924051ece9c8815522ed1d6e0bf84268d8708ac01646398d861bda24bd30d0eda13ac26b8142885318e43be84290dee125c3ad472f8e261da2391c5ef29291c362b393e28d97164460e46998ce61312292c03902b24c22194c08b21b905e648380af00be13c2075c49b2b3d02e607580ef0e6202e20bad20324c6437a05cc16900864c6415594c921d609ec04d814501d603bc34c80b90e563fcc34a84c9099628142ad8feb0a1205d47b6870d25be4974752849d1fc905d6284963126b63a9205cc0432632532404d814501d603bc0b482ab21d609ec34c83290d9614940f683a304f60224395850f0e5e1c8c05c8131101a20243eb888924de09c413b87b3058a17a40ba87e3266a169432a908d140a421a0bac4cb0166094c87981030a8206ac84391a7211102e628783a304f605cc0bb817502f21f8cb1880b3015e47e4162830f05b20b5402f8271106e20e4444880b27a228cc05c88411cce39a47328eef211a0dc4a5383730b4e16a485d4841940a4d6c773452584f6143c292817302ee1cac3f180b3120e0c3c8418a0520f91f8e7d685431f69149636583a30262203485087d7114e49bc39587b30996156c29247b38d2a1a0484646cb918641243958543209d0ca607780432632532404d814501d605a415590eb04f61a6436583288e1f12dc45b470d9fd605fc7b6469991861cc47ff8fc1089a1cac8158695140a408c0f6869912321b2e85088a7248d1a660b981831ef658c405989071d6a0b1480e8271241642a2077c0eb0086026c0a294c905564c644618169032203bc7fc8fbb0a1e1c9c03986950996156c61240ef8556010c075931903221c9c03986952baa0aac021809b028a4c640c894c901d61a64287872700e61a5450280ef02f61b2c386935b1da91c3634a8f4a8d9712dcab98edc8d330bbc34995d50e4e17bc7ec8073140a03bc27284b71c46594c0bf926d1d3d1a5e2b2851102f612dca2a958f116a001c97845838b0607d22a1c69514091376af888d0889b06441d18fc086eb51642954341a1be0cfc43f84a713a50cfe01d95fa867712dcb29430b8d6e1a9426f42538fc643ca0ddd1510ded03aea64804321d60aac98c82ef011203ac3a491150ee61a5422681bb067e1d2c12989592791094e17787490ee60cfc3a5827b06760c2c129433f8daa1b341a08ae7164e0dd419f42538e921c2c38084dd0ee6150c12989652791150e49993c889bb106c20e8ab0867711043a4869505de0c8c19d83410e9613744ae93c886831b3436c8ad486771d243b9837506761d2c36a86cd15ce2c9c19fc877076e21c419f433b86ea0b143a48773068221dc1db88730322213419f833b03da4cbc2f790e922c90d0649d93c8821b18d408641bb889a1104155804326321d2434a87732992445446182ef0112150c191869703762a2499188f710960d040fe8ae10daa1d2c35885a28d2f445434b83810d32106c20f8ac915d61b64385874a8d331d243b98699126e1b2c3a586a70d7e1a9437b88fd11ca19ac31985fd099612d42b7851c8d9724dc9e446998de21d243b986d90e961ac4380870f0e1a1c2c25a847912ca168c2f0810d0c66425234bc7490ee62b944ac81bb15a61b649e4874a83770e040dd4543889a0e04155804326321d2434a87732992445446182ef18e2150c5728ad303771b140dd454391860aac638804321d60c2c226838126321d2434a87732992445417785430f4a1c2c266874b0b921afc37b88ff0fb61a5c43b8aaf0d322b4234bcab10d322b8a2a1c3810a861a5c5ee83b715d618e45584697955e18e456c45438cd6238c470913723061bdc9918697155e4f1456c444d8556010c98c87490d2a1dcc87588c305de1134185831518e22acc57b8acb0a862be499188fd11ca19ac31c884115f91136155804326321d2434a87732992445404d88c305de05a4044844d15b60c8c2a18af90d9623d48c187b310831e9426547b395ee24fc3b98afd0f961094384856f021a18d457a85850eb21b94578853514e606a421d80ad2aa600b2372c76d005a124408384f08d974c8c56580dd15dd150e3a484dd8f66132a226c2ab00864c643a486950f76132a129c639021b1d5c33588e5122d03fe035812281d7010ca6490eb05560bbc0b486cb166e1a4c59980ff01d61dcc3be87970f2a2cec57d8b2117fa10cc186831515d211c45628a93065610841ad8225165103fe1c0838515f60c5454940eb8d262cccaea86cb166e1b8c021809b299243ac15582ef02d230e447a88fd11ca19ac31980ff15f60c3418a8ac51526137434c8639044a2ba45978b3b0656108421987dd01d61b9453f854301ea1dc488d8b1881ff0bbc3498b330086026c3658b371872)) (q (ReplayFast.packedGroup 6 0x2e3480a8b8e920b24148c18331071a00941fe83e707f60fe406c877308a61ec45d28ab114ba2e445b884252762426431a8b8895632dec5ea9099084a1c243ab8635179129764829183004a0f9c1fd80d90ee61ec45d28a5d16fa2ac421293b111e618d45bb4a5d871a00941fd807b14b92ac61368b7295031c2442d9183074a4b943ac8a8117c901ee03d874c950304942968ad4928b06142e8894484df0a1c1374a7788660eaa534c4330f5611d244dd0b11e3d21b67ac829b211114867a087271e79061606c818484af0b1ca79422f8bde49f20d6c5211765061606b802507f20fec04c8347045e06141fe8b09035a226c79185911e3106b61c6802507ce0fec1fc818510da08bc1a380d701322c2412b8331019206b452e814b1e26164478442579ad616446a641adaa42596412b91c9095606b2533c28317b5258e01e809891b30554b0847a7851e5912117c38d045e077c091886d004a0fec1fc8aa1045e077c4b1818507ce0e3419880d701920d1c3d382572a4229740aa826f054258423d3c8d908a61f043d348d9ac6211d41b488d892c721b44a2c6d30dd200941c683310dfe118c22981232b420954974492589421d32117c02507f60ff4117486d804a0fec1fe886d1137077c117486d871a128409147b9acb2522c94a44b3896652d23d3c5e72132177a317d5051e3114d61408bda88b3077c96743c1868e07d444d423d86da35fa0d6c061035908be11e8a5e835b0d941b681ac845712b431741ad81164f2c8794185804a0ff41fc90b2804b0f040c280d9045608bc06b80c9004a25140164025804a274a0c2c38d10da0f041b2846d03b2074c0c280d9066229a453b950901ae03240d69521221211620d6c36508da074c0ec952103e211bc3dc87a703be0db40d68a79124a4b5c4b1853514ce155a29ad5210a69258e29680fd0a5d24964a6802d011254644b189250a66267253cc95912660bdc49541ad86ca0db411b81ad128e4f2a53bca69071a21b41e0836508da077c06c823c874b108c1d24a6990da0f041c6836508da07645584a6789de144c2aa43c181a603641e08a5e929f01e414181908a63299c534877514c9091e1c28225048d0f760c8827f1e790f061e08431030a0514a9083dd03be46e40a283c1258e50e21eec145078210c40c283dd2a4214c48dc4521993614846504531828a0f741c692c7024508f611e8b1088b301e40ac81511e150f760c2897b078210c422c80d90a6254642ab894f07ba148458893c910e90f769528adf163e2c8c2aa851510ea2c841e483dc8a630514a9085310a6b05a44ce4531960e29dc2998b128a5f14d42988a810a5e29e24ced1ad08ad14c6298853316350f061c6886d08da56840c281d303b254840ef897b01b20f04abe86ef13390f060b483c095c302bc1714ad98516471a56ac1d314ff10c40d5499d974a29fc4ce83a31b65095e0e9825695a30a2c52a4acb93761e243ba8bce90db034c4368ab181b2297a436c69310d90f06558815907812ac61b683692c7a05446ac4aaf82963d9a436d5df028a21b488491b890db05140c2838d06620324884886d15965684a9081d31afe095a128c12304a24ba229acb23162a14d453d4a038dd21bac3e149fd8b3a179a4ddcbcd17a21df45ea49ab8c5a36149d142578862095a4cec55714fe115a4bdc6eb08665682479c42f0dda08e4ad0425784ae069a436c43108aa54848dc474d83be048a214d04303210f763ba807284af095c09d4185871a10b40c288f3223d0d060ab829f0e620d020c2c42d071a0cc40698aaf075a1aac0c291d9220908f62908b06830b0f74892838d085a0eb48908ab108da034c5578ccd06621aac1258bfd10da50f43a6889b047a1a441c6846d066203644bd833104960e340c281af0a5a28044fe86c1133a27ec50189bb070a10a24bdc46d0496171c974812287bb0e3421683ad22422ac4236871910da034c3a6912501b20c3411b8313113618b44bd8a01135627ec1ee860b03212b2e5658d4902ae3562565c15502b23762558c1d303b22abe2168aaf241a3332557c4ab20b92a2621683ac94ff29fc5448bbf0a6a2f0a544c5330a622f0253fcb6b16d214bc5b74a4d80c202ba519c06105aa02d24e9c0d9128e226a479c6a30759123e24784ee8e9b07c43a6489b81ae226a361c22f0d85212e45986c10e0e20fe144873290131c1c21293b112260a0c98d460590ba20fa294d24725624aba03cc52908ae142403c8ec9006a4dc42ae8879110621f49f190a30fe60514302902f10123e3c25f888f298a3cdc950898c901301e4764852908ae4dc443c88852152414428480350aba4f8c425900500c64f7c7e6814f02d23cda302c84b200a05a479b81f700f23b24294845726e221e444290a920a2220c3f9898d1c8246da294c84b200a05a479b90d728ba3f32153c8f327d501e64048f370072120443f888310fa43843f98079109640144048f3700724af47c790d71c8a3f34828850f029e12ec6d7888f0a52025c302819080f301e442595dd200901e6130807910960a9c802407980ba414403c805908ae202427884e51b5e0b0c8db8c269013212c40448e182365b32425c84b260e3cda425c8e110963e3c96394c9028a41547e648e190963e3cb208ec890ef131c264868f0aed212e42584570a1221dc4708f3702aa) (q (ReplayFast.packedGroup 6 0xf0c361c2272739091e3618afb044a0ccc198824718e631ec1bb86c907864e72123c6c1048e1dd441888ff2a2d1b0e199833117ea2fe45ff8c010786583231fc3c109220104b1186230b160ac433c865b0c7e36546c98d390be2427231fc6790cb609246b78d670be24de4b2342498cf2196c12483ed1cc11166b498e21059e362a1e0c6790b8a08fc32d86b50d520d7c1aa85cf0bb61a3c342845904c20f047108e6d1a5e18fc2378745024b049471e463f9c4218f46b7898d0fe225b4b4983048c7b01141588dc28bb311143948c568783196c33c85c50b9e176c347868508b20cc436190fb278617641e082b10c7d0f061e08e1a8bb3196c33c85c50bb2176c34786850d8643ec024823f06c20d7c175863c8dc70b2c26094cc8c7b0d7c35a876b2d260c145618abf158e211431e81c1299a364c6cc877522811b0e32d86790b8a173c2ed868f0d0a1164130836106be0bac1b1833700d21b0cb4989331262081c54b46c386c20d8c03483371b1618fc16780891372081c609463f9b160fb46a8445986c20d5413594a306be1ad43b5823f05d60d8c36184591cc62bfc70144598c7e1b8c2c88d8708b237da371cd9308b23922361ce211bde386c2c8863f964a2af431f8b2a8b07164441344b3a0de361a248c04129d511862c88dee88b3014425d82cb2999114e1bd8bdc889f0ccc1988a3706660cc41de83cf17e5109685b81c311dd0f0660d86b50d520d7c1aa8333066211bc3a28e0b0e5204acb454313807251b2124d0b71196235485190e90fe6429ca364223906a49320d6c04529d506163938cae82572b5c1db8ae8824b1114b4540f582564f5203dcb1f16421dd4591407788fa12b42d1868304910096012818500f601dc06c85cd07f60ff40d640d78e3a2fda03dc4cb00ef0e340c280770b9e01ec264407784461a140ef8077024a03d401283f907f60f9c06b8347013215dc13782518a2e5962111c38d124a00941a381850dba088c2bf85a3030a0e3403b81df004a0ff41fc86dd01b20d1cb15825108ea10bc111857f08660d9406480d706624db42c1862d135616e424884b284a30094198838d03be113c18986ef04a10c4e0128347019203644a281850dba0fe41fe833111da58ac4d5426f84de18bc0a58f0905123c4a155c7751529092631685a2844725142f24125824a00941fd894514c9049601283fb01b22dd401283fd07f6036412480f5177a00941fe83fb128a077c06c82ab071a01dc217847505de049447983e7076a0cc418986eb12f60b5c111876b0e020f043c48bb887830e1417783b52a2e23f447b882f116620fc1224313870a0aac5659517174a23f447b882f116624345e2822710960912124c02507f6295c07a802507f60f9c12442ab8d822ef2124c26d14b106063bb8bd281eb00941fc83fb01ea2952092c42f062611d207ac02507f20ff4555807703be03644a2802507f20f9c1da838d17ce30bc61083850e0e03d46198775024a0e949728bd70296053c2188f27055611d2092c85d12261d64296857681eb036401283e707f230841958945185e1b8c03b83b512f64444092822318522f5c21183a501ea2002092c4330a8e0eaca458ad480ef077c06c8945004a0fe41f3877308c21f043d88181024a01dc1e082490dda114c5f38c33185e30846169015084a18d4a8188f488a70fe41f383fd076a182c3848e1d0eae3614b2c8da884930f040c08077024a1ec4012845308c21dcc0ef80d9128a0fe41f383b52b42088c22c806b0492182c38487570d862fec6429015070a44c2361c7330d82331436192e51972217447989131292318a399c7070e6644744858425226e331480a8c0e8eaf052c0a78f1b2d96402a384c2fd05e6302c6078bfb17da1b0447988090c6a301a124cbe7186630bc6109015070a1c0c360842511ea23f447b9183105e22cc3ab82490cbe1cca1e0c1df071a048c1c6802508a60cc484c80d9161600941fd83f9071a01ec2298331030201dc09287b10ee6077c06c83e7076a47044b183c116263204361c4250c6a4b9443193b08783052c0a78d4880ef0094229846101b206141fe838d13fe28043848c0d0422035c06486c32b4209ac356807707811c2601283b507fa077c06c877303020f9c64387b1198e2a04414894519860fe4618812508a60e3417e8385024601ac1248223044e56843768cba824b06043d887c10ee603644a2802507ce0ed465e87dd11ea216c8c18cc119061c249728759074a04942968ad517c51f763e080d9071a1f74604807b19391f7601283fd01b21f043ee87732a2d1f763608cbe830300941da83fb0ee6118422987c1071a0ff41f383f9128a03643d88ba5120a2f2c5c58bcf179a1c1c0c088f50d82545c5bc807b176d060621286e30656216c8c1826d25ca1d643ab8b97024a14b43198ad505ca2db4111822d03022de41c287dc920b0e3401283fd07ce0fec1fc894501b21dcc3d88ba5120a2e345c78b910d821c1c2128a5d11ea460c3ab89490c6a2dfc4798b8894bb2e34a8b8b7100f62e1a482c905004a0ed41f383fb128a03643b98ba515be2436383860b0e661b045dd4905804a0ff41f383fb07f2251406c87730f622e94485890d226e23944828a5d15be40541368b9911e62ac256fc02501b20fec1fe8bbc95630bf480a860b178e2f4c31a866694bb) (ReplayFast.packedGroup 6 0x124619983370a2e513a230c75f21850f460888a4a8493002c264824909423432124c2491bde011c1e88d5122da0514b514459801657521e8c06b06aa0d8c8868dad2d090f0625095da866b09ec910424984920c260058f4a8493002c12495d51c2109261b186bb090e13bc686824900660d840fb835504d60cc41848e17215230d42728887180a21ecb3043099a1a0134019937111061f9c00591a504d23732124c49b1c2209246d68d0d009a0d541b1937110f2220c44287f3255e385c2b88dcd02464e44b428d508493132c005c69306121a1470d800b04f609246f7828f051a354403c80450c7a173cb11424986121a4c34282491c350c26342800b05060c24005827d1bf90c26342800b066a023c1844335801609ec19a833107a2173c1e0821e87a3002c13d83350662085c1e0c0450506359a184c29b2d290926144800a848f04e40d541ad80c650fc2e1849880171a4c005412585ca02ca005c685024a19e432d86b506be1aec1b1800b1cc206b4347876b1cca091c124819519b615c427783d08493392435d83631caa13cc3a984e51635091e031945b2766126c9ef8e55058a5344a1f8db70a221d4c2d284e10abe19120d6c679001639840d682471ace0d7c1b1836106aa378432d868f1cca112401c88470125002e092835f0cf20d8417282471c1e02cc0b983090782143c0a7812506be19e41b082e522ba17bc0d6800b049234ba005c1ad0cf2196c01891fd13061fc42d087270fae002c862868f1cd90f0633c81ad1ade356c25c850f24f21c9c22c43098cf204940d6824706be0d84172915d01660c24879800f0cb61ad419983c11ade34fc164965b0ee2357c563875308b31a3c6bb43c18bde0ccc1e08d2f19ee33f4b2d96ab2cfa34821e0c3611c1e17bc1af82e506aa0d8c19991fd0fe21fa4469896d216e162c1e082c91b82596c72693391cb50f0619a8331152e0c14aa582bc86130d841af835506c606540c58db11b7e33dcb1e8253897a14249564247824a022c33c86b90d6a0d841af96a705ca17f4129812506be19e41b082e5016643cc007809b02721ad435d851d0a96150412342498492346a123c247098d092625c9360848f1aa41aa86bb06c6175c26f910d117d06b6092867906c20d7c12486850cf2049418482471aa206b4686865b1c360f046f7803323a90f0670d8e2101161ae435a836106be0114a6382e50bfa383c04d8e0b0166094c70881450a0e04e425c94791b4d06b604586b90d6a0d841af86bb0d0a386c0d684c70b2237bc02282e50bfa026c05982530a8204e428e41ad8b16176c0d643098be23882123c1250cf20d841af824704930b948ae4247848e196c686868526fa386a123c2470d0a386a123c125048e41ac23042478b16091cb4d8460848f3434092823f0b8a176ca6891b51c21049633c83c1024a38846c58685048e3434124830925123542184c58b1c3606b60d68460849304946c582471a1a012c33c8e210d0a386c2f584c10cb61164053937f0fed091e33c84590cf2049471086851c3617ac6c584c10782196c1248e11294616942dd86410922235c6f78591048d092670d85eb0492232c308858b0b2212446f7424986660cdc85195612822141c0b981430a1e369a123c5eb26fd049609283c106c20d7c33c865b0d721ad42dc85c10b761a3c342876b048e36546cc8d93049233bc18481ad142a361a184cd950bd634e4018898d13061fc44b6870904820c243bd878d1821092692284911a72361cad284b2848f19e41b086b90b721a142dd85a50782196c12392450922092473082c71ace37f426088de849319e432d85831ade380c2c882488b070b2c26085eb0c82235c3f581c1062641bc6a542478cf21a142dd85a50782196c1238d2f1a4e0b2c26085eb0c825acc46b8ce7038206b48378d04848f0d7c33c868f0d0a0f041b0865b06aa0d8c3618e631cda091c6b7898d0fe2234c2f79242848f0d7c342836306c20d5473185bb0cb606b49ba8e03006a160a092c68f048e0f041b0835f0cf20bac32d83550c7e1a1436285cd08de1ccc0928d2f05961762092c6a90d6a1d1436181251cd91b1631f84c3048e0f0433c865b0b9a126c2eb87330d8a349c3618e608d8b1b1469785eb2d6653c467394c71a091b161b186bb09de1b0c55186c526ce0ac470146c5a2d235ba361c04b05961b8c361830704821b12399cd951b2617aca788709ad36361a362d2290fee1ff43f581c111ba26343628e052be637f2362c6c50bd6246c3848d77231206b2384c77b2bb11b167328d67088a01140c882b12c4517666938d330d6a1aa41af83551a2a11bc3a285d88d87012c1af836106aa0d8c42288430382428c91480a71cc639b425292428c7f19e41af836105d6116455a4247848e19e422c835f0d0a0d841758a97057a0aec311c16f258d113e15e8a96848f01ac1e0867900821244b1186230c7e07dc1b0835f05d61ad4354835506660cc434785cb08de1d14123844f17d630f46228c5318ae0ddc3648708889f0ccc198844f06fa1ccc6218c4b18da31ac1db86c50d851cce1be833306621ccc6348c491882089c1de86c927391cce19983310f1a540403983bd1875113e5f48bef2a022fc2123c24705ea113c71e82cb1b1d091e1af86b50ed60ccc1988247192a31dc64b8c7f191a300c1c286c10e13)))) (q (q (ReplayFast.packedGroup 6 0x145c09e47339c821cca3eac29b2172232c46a90a30fe64344000946c8f83017424f80828f4f1eac3b547458f4e18ba321c04504fe0642022c27b05023c8c13e8fff008a52b22dbcd8319c637722bdc5130969092e342859b0e8a18b2089c6c70af5043e08781131f720a04141827f1e0e092c7e043ed98b653f46564303ad6206aa13bd0a92562491a0e0c0670b6e43ea087c10f1e0e070474c803501261fb443e87c0821f070474c810f1f6e011413b8fc1221e0ac404d8fbb07da3f0c1819257119d0fb60a286790996156c1bcc73127e24dc2181c11325de3ee213bc10f013a3eda0e0c10f1f6e0c0c13b8fbd02263ee483594991ec2444c04e82b106f23f0c7e08fbb0fee1ff432f85eb0592433c0e0896d2b46184a1bcc11311f63ee2181cf070072024c3f490a3021e3edc13b8fbd02263ee483588fb1ec109de0878fb704ee4eec7e1906b1c660c0c7b042778226126c13b89171ec109de7208fc109363a6413b804b02263ee432f85eb245220a426082cb29521fdc3fe823f038225b446e90b90c260c1c320858b0ef616947e2868f0bc509de8658fc2821f044c4138fc1021e3f0c33785f304ee3ef48ff849b0b6243eca44818f00ce0b8a13bc10f1f86209c7e0866f1e963a644138fc1021e3f0c0898fb9048200cc9458f072d7a156ca6591091f7605149b893e3110221fc0f684a7104a1f5c870820104ee0f0c295410f904e3f040898fb9021e09041bc410f904e3f0408783799b5e3a62181c3ed1e0d043e4138fc1021e39047de410f904e3f0434281131f72043c3308fc5140a559c7df410f82263ee46cd8d9f0972013401982c921de07b42f894a5106e1f5c87488350faa16a43de88211112210c46b807104021f44181864306f2043c271841f0fb120a632f937a904f044c7dc859121be220446990b91f86209c8898e98904f044c9b38fb890031f5c87747dd8bde0a348b8424bad963eea089c1131f82410c3ee41138fba092c7db8e3f10023f0c34682870936044c11f8827063e371c162858b1065209e1258fb7050e0ab4adf8fba8227031474c8e3f04963edc14381ed09363ef402688011f8617c40198d9b1b3e20243f0888700e2529c3e88113021e16a4271951524e21f5c3ec924d084249ba404c87b240d092e71f824b09423a62125c8c31e0e20241258f609013230c4008fc323ee1fdc43d87c09003034434690db0ab6024478382af013e4ebc93a81450e3e162c1ba47dd81723c1a068c68d21b6034426442d5a6e24a1c43c424b85521a340478da11b3a58c474c8ddb04960b5416e8fc32c023efc6c6837123da3eec8dc817115a11f069038f068eb300e40a793e08eaf1cc4a3047458e721af2399c2a92cd51c8e16e824f0cf6096c90480b30646003c00e9612849743cc02f831f1bb6092a384ca5314c60c0452d46c58f424eb2361c3950f7e5ab235dc43323551ae61a380472a8918fe21d9424871f477c1c745d98da24c0a204c40910e904de09b88cc8b8b041ca0e45639182213a259c72f229618b2248c005012d11ae13f93bc88b3099ca5b4255894e157429141198232016c02c9576823301fc040825502310c262b196628313124412480b90312092422c8d670612346401a969f1aae11ac6af803506660cdcb5c850926e24f8c43c814502a20f9469f8d6f02760754b5e446b9abe1aa435d833109be5ae407185091c690c260c4830906aa0d8c0918491006a12cc6a2846b1abe1aa435d833109be038c0a2932888d706241b1830906aa048c25984911a8a044435486bb0662137c07193710ad221fc5a7889d0ade14142358d768923062418482490172339a235c00b16a21ad435487890f2e2d545a284030e8d062601c845906120924005836106be0d541b181891a4e02442358de12baa392491b918b1caa1f8424887eb11b24f3a235c0910072002c19983312d4a36dc9b8814f0a1e220cacb870d27c61fcc38f8e650ab6025c235827b081e1f3419285d32cfd06262e2800f0bb218fc18482490d520d5435d83630662436c05786b90246062235cc6a90d760cc40ea81888bb3171402385d90ab6051400783090c7e02bc0e886b9092200e490393e31106143c3f98cf72722367235cc14500720d7c1b181ab02ca37d466a463f812209222ecd0db0491171635486bb06620cdcb50824906120d541b18dad29d2048c0ed90da8b7717c425c889888b3092405c83090492002c22c85bb2086339c6a280350bb2126c31f848311061f9c35c943f0b8a5b4235cd2cd1a7118fe198858b0b2208646a545d9a08617646ad463d8efa2d622ecc5bb208635141848ce708b217fc00586b50d520d5435d83630996048c26f8111116e2d045a88d5f0c1615bc3a18b548b8b241ca1f8545099916ee124904308b20cc42e282190b75171612484590bfe1ae435485a3008e59b222cc2490d721aa42ff84590b460a942c5827b0612410c6738d57006a17bc398956888b3092422c825b2d3511661248459208616ee6a585910b8a126cae685ba8b8b0c248218ce7006a120c43c88850016356c85482691abd17062f584c1113116ee2ff86b50d521d0c6bb8727194d116618484592086339c6a58d451ab600d4a9c90de8433096c10c45a1851a07b42c885ef21be0cfc86c888107861c8a2c1c28707d9152e1678037050e240a259c0b90491) (ReplayFast.packedGroup 6 0xa7460d85631d064d0c79a8283061e00ac55f82131e4e544c4a5483198360a6c187892e853b11e455f8f5300720c3c256884518360a74a1187ed10fa410c2418a2921050a7623c8abf1ea60a741479082853b211460d84791ca62afc7a98e51095a20c4930882f208e0a74039484588f2394c1099021157e3d4c72882ef134e2b1c149829b208e21148414ac7842611e48108abf1ea60bbc4d38e531ca20c3c256847d08f62b1c841824b21912b1e23c8abf1ea6084c81082ef134e0c3c0158ac70b161644a899046958f11e455f91c51ea520c6187883084e712ec139412d874604b24d3ca531297306c1878213129601ca2b1c5631585252e23989a68ac7005c00f8563217e306a2b1c30f0426250c49784c312b20bfc17982fd127e24cc49583910ac513d623d847912ba13ec27a891f2876252a551c02b002e007c014894c861f057c55f82131e4e11e47a98947061e3a0c4dcc0352882462a187c15f157e084c793856908f23d4c18784ab002e11ec01484df15ae4afc085892313722a8c83b8173288a3cd401d8481113e21e427290a31eb24d345638f0495af05140b28f171c6e41540b989911e092b1e0cf8aa389562a8a3efd1530c510c3e187827b007201cc3ef815319a91f7e00f8ac70fbe0c3c56b865b012202bc01c84cb058a01cc13d8213238e3f140cf85768fbf007c879830f01222b1a187cac7002e007c85f8abf158e2b5c32d847d003e11e4741830f1e0a43cc057920909964254a158ad11ebd0c3e1878ad715c61f7c56f4ae38cb62afc25690a3110a4accb0e8f5e95bf2afc109944b1e4d2b1e0398abf04262b1c60d4ad795ae306c349895895af01cc55f821305de2b1e239815f2d1a3c9a187c073042611e48108ac715ae11e455f8f5301220c3c4ac4ac7842611e48108073158e2b5e239968d18352b5611885b8958f196c23e801f08f22b1c87980af2412132c84a942b210a2b464aa863512c92b1e23c8abf01223d4a187c01f061d2afe1098abf158e24fc00b90eb01364c64a6e4ac7957e211c15782b715a12afe05c8213157e005c04d90eb29ba24fa55fcabf158e531c0394ac791862b1a55fc0b9157e2b465638072957f005c55f94ac958f306c2218ed2957f02e4a6582ba90db005c87583ff013521162ce88448a5f4a940724213928e05a4109801708f600a487c84df0dae1b7c56392bf157e14bc0ef8ad08a5f11e401c848111061fcc23d943b09961a4c33c868518362b4422881d30ed643c4049852f10d92b460af8416957f01cc0ac8abe958f05140b58abf80e625c601c848111061fccb3342138426005c23d802908f23d4c741804d006a25c426f92bf26e2042c8e94971828a084c741803508f23d4c026847b09be03540ae86d126e214a478b88791eb2143c44283d727c63c14a1884f709ea25c2109cac3157e084a561c4a1098d2afe0ed857108f2005c00f807d00fe177423d84eb123e257427c894a8427005c23d8029023652aa105c20b042600b255ec35b22f52ad65d883b7079e2eb2558cb812bae2e12551c029027a0fcc0a14a958ff64562387c5650e1d2a06071958d01bd299e344951e92d7011c1a382b302d625aa532c5090abe51aa52ec50928d5296628a859894a701cc14b8c1a946f5b5c55349ff954e2a0c17b8a9693733c5c0a58f2693571d9c32b498d897e1424920452f83ca14bc2318a768dc7197c14d86e3059600048764987abc6490a31fc3970c7d0dee1bd8638930b110432d83011515260e5a084fb185d030e1418f1a808b01148054059811a0164061497da8ae223a4bdc4d309bd258e218842f0165158e217831108e90cf619e85632125112e3c883010895253e08295e6928b1edc89d49318c4e473248bc3f3026d0c561c8831508d9240e1c483f908d918de31b820f25fe19aa323cf470c8d23de0938186816b4bb405a48f58042004406f46bb8a7e1aea426c84d2a19236e1c483f908dd009608a802490cf25f470447358ca608e432b466f8be619bc329431b8ad60c6a341c6830e6a18a2139c29b058e4f342f78005000209cc84f88ee907f457411695408a6b299c29a88db1e611f36146894e864305148ab81591d3e00e43e690431206117c75282ad21b60c842ad88670e3e18b420985f729f11f363e688f50f9a241439387cd0cb63a7401c89870bd623da3e6ce9d0f9a3aa441f8ea5051e198c39380390bde260a41fce9d02b23a7c48b883f1d362496149916890cf09a454c946a907f3a74159925f050200e42f485f30c363a9c41f82c903d6219a48bc14522ae056474f8917068e0acc20b84150c5a1144b3449179d3a3a6c14980392a2a1f5c8e2858b0c5217cc489d0ef1d4d1f3674e915702b23a7c48587cd1d49243639f8347056652123e6c4630aea1cfc3e684c522d2174413d885c921700e4b64946c8c7f08b431f49058d0a3a92481c68d20863a9247bc6791d4d23d63478ea891e707acaa54015868e005441f48df868e0acc20b48b38bd6214a431c6ef0dda124a430c675275d217639f8e1e90b70d6c1ab81ae909f14642cc484ba53618b2423c01721d5211641782b3045520fe159951290671b5c26f4831895a4a12417c7390e822fda414c5090e4e4b2240bd00f237d061e2118985030e205c4304827886206ba410c509097a4e323fec5092be90c3e18790f28fb3)) (q (ReplayFast.packedGroup 6 0x238c1889137127e0e0431c437d8c0e2542086c2ef12562584076810d12ba06ec34a89588377405447f87db11fa239432d86c1070a03b43b984cb099206ec336856f0c66181c4a885bd15a21ec421c893f06fa24ea086c0ed0ee60bbc3488959099613243df87a90b8e24fc4b2810d12a9106e23e86bf0d8e1b042d18a1a86fb0df420d83bd08950436381841f0219108e3988f1c8437054410d40d78866035a1ecc6cf13510f4e2fb8682874b58c441f43a184fe56221bbc47b0af50cae15694e286330e4c3a6431787a60f62187c03909050b7e2058944849f0b7c127430d80ce16d216bc7b10d7503b638f80ec853b12ec87a422b823a560a10fd0a127fd086e8748dd4842f01848a24213ac5646f20ffc14b20a907ee374953483c72584076c21301da078c0158017003e00a44ae878b1299078e4a184c303c6084c3c4895883c703b410d8a2683b3520c47f40ed83c627cc0ec83950dd203b42b1847d08f207fc292847106be0d94219842d134a2fdc95289cb139a16e435f86cf078627dc2ee81fa83ff07641ca80ed0ac6084c25683b5099217742e385d1254a1bfc4d386290d7e1a8c0fd843314d21e9c32a898b061a0244436821703f307e44cf899903fe265a10bc7271e6107ee51689a11446287c4e5860706ee07f419e41e3842607ec18780ed03b20e54109856303f60c5c53482ef031210cc37484ad095611ec23c81e328761bfc2e386a314ee1dac2a9865501f20b5a0f1c1d9072a5ab407682130ac607ec18b843308e2005c01481e3042e0fec070421793821e3c4e341e386721e320ecc29d042e076410b829d03c626f4364821313ce277c4e885dd0ba2171c4cd89d913b60ddc0fe82270c0e15e49cd86611189085e109829d13e1060e0c1810e83c70a7495289e304261e2c4d889d683b3275c109878f13be175c4e840ed845203b40ec81dd0da200a400b81df01c107660768563095611ec23c81d906ce0d7c2198431085a035c2288a17139a26542aa86d309e6272c50483c3296107660ec80ed072a11bc00b802903c6085c1ff88db13e9085e0b5856301da07642e5822b042e4a9420a4217908e00a438882170a6a26dc10f870083c707640768319108e084c19584ad0c5a078c29a432b935a1e3c4d9431983b203b41ca846f07fe236c1d041d983b2132a18bca2d0f1e285a0f1d2a5042d076622f80ed072a00ac00b80290b960c5c18c838f2db203b42e5845f00560c5c18c838f03a607640768017005221140f14229853a24fa076c29d127e084c4ae878b0ac600ac00b801f00522534109878b0eea05140d984ab0052075c0ef813d124e259448f80ed0e0224ea076c0ed0866084c3c4895906561c1c1e48423074a23dc42f852d28525564325864d12aa08a44994775954607744914711885a0e241f3846e8e0310cc89e45cf8a8a06aa06bc4ad09560da421680d68ac7158c109874f0e021dd441784c30b9d1c063be87771461158e10981fb0da228043bb89fa853b084c22087110ac61c4410987010882130c14e47118e221b44500471184261e4c388879b0e221b444f784c313d927be109879113f51e6e3cd85d713dd1b4623d86d093eb039c2ec80de8f3727d4515879b142527d63c8879314150fbe2f792392281087e80c83ee842f00ac00b8217043d27ce261894293e30a744f1878b13ae279e26189d0937f177410e47118e22084a4d8c29d0986158a4d7c6dd0b451b4636884de935311f42d185d319b11dd65138a2d0eea28aa1d0c213002e00a406f80e703be17641d049a78056005c1ca90fc87fb0ff487249a5895a268e217961e9297181c4d748458bb2039a418ca190c1a28aa417c82f1062285c3ba8a1290631dfc3c58a38905f28c451a8779141d07ee2eb894283f3268c0fc81fb13851f4e34286288e031c04518879914251e3600b802901c91c463c6895c8e031e343c98a0e8b9f27cc4fa877513ed085e2e982168ac727444f9878d13e9149625684ab072a5aa4238429d853a28ac513878d13bd0e861d08a0f14261e2450543a1874228ac3ca8a3087431e3c3c58a26861f27bc4fa878f13e10a7614e89e70f12278a14ec7970f2228c210dc21312ba1e244b0421384360a742b1830f042600ac1d085251dde40ac2e78c1b134e4a2c1da904f2a2638041a385d50ba626fc22989f28b9f173c1d0821b0a4a39a47328479061e11f400f809121e6404c2658959106202ba2e7c693043614941d0829d0ac6084c8158eef061e00ac60d89a72516413ca8985cf1c01149634283a100720c3c256862b0b161f4c1d08525183612b4187862b0b3a18b401c94d501263814703882f14a5149626482ef031212b4187862b0b3a162c31683a10072158c2de8483012222048f087d70e221c0469a8ec7105e0a1c29247118426007c801902d21e60a1cb1f4701874200e4256830f0c56162c24188830fce462c14e43a184360c3c55f8213095a11ec7938d771af63d74422862b0c5a16748a9882f1e6a1c04388870b00e60a144a589a9136626944db82ef0b7a0e8408689b0908b2afc10d86851eb920c684a908d28562b42292c52500e5086e8218831061e2afc0158017108a162c2c8821b1e69211655f85631d0600d424188830fce2afc14e85631d0600d4109918b1e4d20c614e8563157e084c4188f271d0600d4b378abf1062) (q (ReplayFast.packedGroup 6 0x1ca1c0c151070119b6239844715e517ee28a85fb08e1199e40f94c281e7096c079466582c63dba32cc2b310b9088e11188fa888f172c60d844700f1192e3bd8b34844709f416382230fed191e284936b117518e639889928c6f058c305c0bf08f741dc23d46099d824e5474d431b82ae0c6a2e5c4431c611716a0390d508e116fe0ab8aae8b6b055c0a58e9e830f0a94b1240f18f9e03c40c3420b8956147200bc0170415016600b80588b27005c94c457b802e191a2bcc0171f95158e00b85c48aa7005c71240f7802e03da194c017065114ce00b86e48a4b005c96844f5802e5aba25ac0172a3512b600b89748957005c9e4447d802e4f2a23dc0171f3d11e600b90cc88e3005c25a40c7802e031a103c017040d00b600b802c88df053c087444ba56621e220fc2b328c910768dc91c281eb00ec07a441ba7ce11fa1fdc39f04a103ce079928087f34a9c3fb43f382e6589a1f3c5f1059209fc8c3850f2b0d0f6621d916105d50ec638d83b0871f0994b0a43818be2143c1d1918d0b750dfe376865886fb4c0405a437b8506190a1a6c6a70a390cf6287810e865f5324087432d82ba5482188c5f1059255d48f1423b865a0cbc3e742358db6465207ac5ef03da437c44088790fae214c07a87ce8463156c32d84ca835f143c10f93488207005c05f804325fa04f483b81af10b603e408192bf069a037a114c77b0f022cda10ac4e123e9084642d92b5035d07f61d1810e83f3005c11a823b0059078e00b843d1f9506ee00b91ab1e8e0eaa0a0c50923cd04ce0aa890f021d04361ad917c81db143c92040d78a1255ea03bc40b227500ae14c864280531a3c3428748803f0d741b4846c802f005c23d8833128d005e00b89610d1e03b200bc01f002e00a42ff837f042a0cf2014c10d003e07e40148229099615bc23c847b09d612b401586dd0dbe18a482c89f920bd00ae23d84df128d005e0148229099615bca8f84c9041e07e400f833100ee043425684ab08fa00ac00b847b21d618b409987c50da6174435e838f06221c741d480d6826700a411484cb03f201dc3d481ba81af402c79e905f007223649944029895a007c06b83f90c5a0f9c01484ab07f6050443681f9021a04cc4b0837b1246402c79e81471fa504ce23181e281af007c1c4810d01ae547c437844a81af007c1c4833100ee043423e847908da0d9406b89a50dba1b4c09941f980ee24ac4b0801f00ee0e041c4810d095a256453c82fd085e24bc48183f9267a18a411881f9032224ec1e4892301ba251a0fcc017199a47bc15f401f92c203b43b981f912ba24dc229821100ee24ac4ac82fd125e0e0453c842f126e258408684ad003e0ed40fe83c312762ff448b80af15c21cd417342f983be42f2108c1f900ee06ee495896112b206ec4ae41fd92c224dc1ed892283f30df40fc80770056005c10e84ad0c5204340fe837f206907f603b81fc83f301dc0158017043a12b431481f9076a04341c0839527ea112c3df8211057e026c95d82f903fb24ac49b81fd12a10be6256862905f20dfe118896085f312ac2aa801f0056005c014904912ca25342998926842301dc0158017043a12b4314810d21d60c4410841f980ee043425682f90c5a33641ec8311099607e481a83810f7e078a17cc961095a0dfc26485d10c52132c3748077021a11f423d80ed0f521efc1c0824900f20be437c86bc85f3043425684ab002e0be438e438192562564180893e86ff01dc0158017043a0df62e884c886f72564305892e867b11f44d742f987e6026c15e4211925e06446689415284d083e37486eb0f8901de4b080ed00ee08b4292810d003e132c2648575041e0be42ee87c50dd610f410896830c7e2b82108c52512c213242e4820f0baa17741be821103ee11bc10684710d8e03b43b9833d13b6278c4de909311460dea19ec6c706fe0e0451089c9079e0cf21c0c6c701da1dcc37b950111fa27144609092842307dc188820d0422181c238437d8a4a256429284c90bba257403b822d021a0be4135837312c2149426480ed0bba12b42ea86290836083c3e2843d099615bc3b986f711fa23941c090f90ee218cc1be8664870301dc116810d05f209ac1c5835512c2149426480ed0bba175410787c5087a1bac23e847b0dc21af43ae82e485f314947a5423192a2181c4ac421193be289ca8089c6841f1494265896101da01dc11684c90b920434256842f0f62194c17240778a4a12b4118865705f204344b08965126625644aa80ed0eee252448a88c7226e083c4a885d30f8a1f0c4ae86c10dee4c8c1c38937123e0cc410886dd03be01dc06b89028463258407682310f621eac27a42f988fa11e456a423192c203b4292893f0aa608c43d484ca846324cc4ac82f9083a03b43b984ad12ba1b041c085630caa08c42e485bf0dee502c20f456387021b040768773087224ec1de91388aa7149450280ec89df13bc082855489eb00ac00b801f005213d2292c5db128513d627a894c88e328744ec8a1b2a02270a237c2290ee625844aa895d12a224fc49786c1070218342bc86f71146164a225c0ed0ac628e2188c311136a252c4d943119062182c3048a1c821b04341888960883f2564076877308fa11e44a885df0c0e16e43198666862303b434a89590ee60bbc26485d50bba17244a8895d12aa181c31b866d1266) (ReplayFast.packedGroup 6 0x27460a68320939b17bc9009164885310a473c49cb829e054473c49c9a6420c0a33bc75f0cee194a4e3c2d9277d1a1e1d1828d1b89078e37581e281d31a1c074476d8bde1db2403c145029646bc7874805850e07b493d942288731444ac744138872506c39f84128edb052c287828d100912660ab8151021d08e6990806319c6022c1728359047212643b685788e3739e473893551cfd0bb63f5880729a64e3a14bc2ed0af1060e0c182968a9717c42a547198e321c6a499c3ad0e3224ca475c0e12c724be4475447b8a2e11ea341c7270d05201640286388c6f145c31b49c58a1e17c49169656930717bc4c14805874620124e1c3a723f5264e28492008e371c6c2384415868e0acc8f9816508665114185909b074e1d0420a4433868e10ca46ac9932c5d212632f92ef05962354424919690bf1cc42c890df10be220425391a290bf4f9c86f449f893e528402e885e936f055c2b089b6885b10b42188e149383015c045933b22ba44241729163235208cc06349bd8a2e368a4dbc17f152a1d6a4dad2010fd2475a4d9c7ff2c410936020824d00f9185630a90de8193032437b49b18536013c04949af850642bc1ee49ada57e25ec070404f8fe2013c3f449abad0e01e239cc7390c5926a6287957a87f32d3428783f88d8f00ec3638b4c8f9f1394665412980a2120444088790fae04a43e749a78e92522c3a14737aba21cda4d2c45d08a20dc24d1c03b2a511f0602087c093430f9443c499f806a4b6a4cdc0010a5126669008878932f09842f14995914e0ea2027c96d11ba428c02742979d0e05ec7424153807205fc14b844302a6024c3f789e5140d264e83b8d1f1c75262e25f85110292262a3e0c2610f81262e435930a930b17aca784983896e4d2a212c42511960024999497580762596932920292c3523c83b88d892bb142425f895c8b8317043ad495d82fe48fc8f8495980a212dc9018141256209524aac5c1169925460318e0f2b3a55b490b4179a61a05e2268c76d09a2039a4a6c17f1bc9252e08888f8929317acb3e48bd852a25223eac5090aba1cc429147658a121d92303c60727191b8e45e90788027009c00945338b0a14ca2d6c17726150d4e24f9070809f0a6c32f85eb059613043ea86e321a2246c5a6842729b2190411385ad009e10ac1a941cb809a055c22181cb20d1252685c88cb21d243ba4a3c4270b831ffc2e0494591a64502096c28b02591cbe39787690e2a11c21d0c7d7074120ae4158f2e8623198425e831092870f9472c493f930630aa2fac5f50b7124ee6448ca90f0232b248fca8b1276261448f493b95ee0bd4560493795ca2ccc1e18ad29267231c666808d08e124be17089aa8f07022c110805f040d1dfe497878316621dfc59a492f96462c7c3be8b1c91fb555447e4133811e04ca26cc15519bd004e00984d88f1b16743c642358dde08d211ec3610479092e2ca824a9257280c8a647cd8bfe1f3211ec36b0479249e3788aca8aa702342a943d7a8b60f5a491ca770cad1eae3d58c1a923f0bdc55946b1923e05640a88f0e8d4b1a943588746923f3d0c0a78fd88ac717cc04485c489e71bdc65a44d989b2158c279491586b21e9a32bc9a30cad243e35990f928411e662b387588a27144c52c4795a33a582cb5a879916710bce0c5813c85e327fc1798a8f05e22b023c1c7950f062ce2179c2fd05e62a12325caf70c962cca3cbc013263d19d633a890f0f2e1e1459c490f96621e0459a48ff845204ac03948fd97fa53d466643bd956a2e6c5cf83bd173908a693482292d6e2be2155ca9305562a4247bc43f0375239601c8cd491b3011c04680bf242e47aa1e5d60b24d10efe1e583bf28650f2e56483cb15b523266238c67078630fa33acaf715f21df457e46578e6a0b8c32b412bad1204ac1de83cf159110ee02394eb043a009c0f880df27ee4b621dcc43f0876195a18ed09b02790c5e1dc8c23062e31d41df8c7c85b719d416d831c877311041dc8c22886702fc023903f01cd0c769b684330639231e38d83ac918b2ff4a7a83ac80cf019c3d348c18086533a45dd37123d241a2451c04b2a6121be270924890db495c41b4303860602ba090c7ef21c20482435c81b1032201c8518b428a4f49fc2934865807e1ea242fc03f10bd174eaf685d30f89217e2c287a890b70ae431848478746211a08ac047068e05ac08a8cb2908f09fc0a894972b4e2192422c159285e20fe87192469067496c9574831812239ba0c6c041023634b40ae8973031a5112138ca2510d6525a094c12904e1060e0bf8182905f0acc38880272a251f960c5832c8b8b17ec2e247db889215ac0e3476582aa38e23aec7650eba15da3dfc0c1017e14723d8c70b0f4a1d1a3d5c92912ae0c0449e47a9811a02fc01647a7a0e619521a6c34d0e8d1afe02380e52cea1afa0e5c1cb0fc91e6e3af856f0aa91e3e84390d71fe11e3615990d28f17053c190477585023b3a3a6c28100f102d62bc80b48e3b558c03c4711868e05ac65a4707992643ca380c4e127d50ea6287956e827f05841d4813e8def004ca1a46918bee1a42372ce812c623c0a370d0d71ce11b7e33d82dd06fe4a4a36ed0d71e111b4e86b8fc68da30e7c9ea46cf88c60ae2230c5fb08c11b2610f88a68b5723242d546c7a6de1fda35fd58126d11aee86b8e9c8d23145423846838e62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ff403c468b862200e405389650aba0284235808f01ae0d4c0c69699143d029e05080a701e211ac1888daf0d151486933924688d703c40508311011e1ccc06b4311862258040788521013a0c4403588dd014e24ea188c8dd01e2029c2608521013a22cc73e8e770a1215742f8831110424c5442a8e830fae243473c83c908d5237607887330a4306cc05081690a411a2e3458ecc901312849d5463b9dce3f6c82f40f182d22374b4c80a7101218ec46e80f112fa5804767497d91ba246e050809091bb18ec40480a712f903c60508ee701e2024482f4809ad66202246cc115017e415c46c48098c7620242f580a7098224ec284855d2a5621549c6887911ba1c7c393873126e23a0c73c8e770aea1a3c23195bb123524ee73e8fdb1e75202631d85eb0142035c349825b2b7a20242ae952b104221e4398937108512026821863b0bd6029c26089d700964dc443c90a310a6141c2878f11244605cc501471d894245ba31dc1b3014218ea35dc4c10bd61cc425440a782d2029a26ed2ef0e621372078d22910121fda053c1b30142029cb4c893b1a3206cc05080a7007203c490388830fce1c740d980a1014e24ec68c945d11661aea49dc0a10366029c04888b3240e21e485191f709823b3c2f588530a1e1aea38ec04b22da45a40368989028a056413d810b047e1c7246ad6b31d9d22ce0d980a102d218ea07ac28901e9217e0b288d48fc74fbc4e0410382c6040a39bc1152901191614f885e879b0f34558414d896e4d72096c14d0259158e339856289d30bbca0b43f985de26ba1f7c4af20a508f61ac823c802700840094141896e0502081c08d0205092e12590c8861b130445940a78232130431980a705de0b2c30a857107f2126c9ed88631fb6339c73f865f05ce0c34322830b21ae39c438d850f242a0fbc2d28727196e124c74189a509d21a3c39b464598c2317c34785671d050fe67ed8e7b21ae0fe473840a7898218ec0538a211cee15c49ed93711e7a21e42f588530a1e55c2053c4c1283e287479c8e7726e221e4851888521ae4cd4785850f014e214a31dc1190c2b0984aee454b89561d0a09fc51b027d046629080d70231148607880d71e323c8429096011ce51486790803b12ca3c7c28484c12a6655ec78d43ed898217ac50c4309a012259480340f181ae03c408cc58301220462078c52d01ae130478c803b061239cc0259371110221e43eb90a3059e17c40f6967304f202ac429850f0a1a03c2184c0d71e3213041848f23018a3c6c2f8957b0446143c78f849f021d0c262508a150b22437c78d88810d26234c26696512c990466b4c8ff681af152c18496990982148408c8fdb01ae39f208cc2cb0982285406b96db094218cc6af8d631eb23d54330868507da327462d874f007e04641ab842f2d5a24ea290c2cb09823cbc284855d1fb639d4b6d8f352422198429091f50c8a528a290c7e31e590c26184854b0982148431d858313f10a8601b85eb0542164430a49f99d7637c46f6953b26e118ee29085830c75148679d8f290076259479c85212c0239da290d6db1c82306c79e865d0a4118ee01c903312ca27e22a5c5710a96288cb4c863a8da7454c864463b9fb639d401d8a151cfe4f6ca0f848122e643422a5c3090982288c31d854b0da518ee2b884c11cee012c9b888792146221486b8f0b0a1e214c2f58f3d27b63ce499a80a78c76029a511c5711585148679485211e7a17ac86f859128d11b4e8b6814f0da5287e3ac8fce93f33914818464589c21912184c09106111b762ba9224866b1a54134430985de062436e8e4106121b7404389f9066a580450f43359a321a342608e7d1eb20cd401d93710ace21e486d8a23274a51aa511cd630a0e143c788815d244641dca4781d701d1287e4ba8e7a866b39f443683348dbb0c240438a1f14421b744becf552c0239fa36eca210bd6130436e849b2b9a4dc42c8897d1102142446996511eb11b762c886dd1cf928862b89396943f28740ba8a1f1e9e3d342f59602943f00cc50f89651ea9287e4fd9370943b1a4c1344a1b9cfa3a0c284872727191b76284897c86131b7468c8f2f010e390473a8f2d0aba1424a0c8309267e3c2479a817302ba15d491546dd9e6217ac0438e750dba1a4c50e8f2d09364e5cae695db0ab63cd450d8f2e943b5584aca46dd8a1e142436e4a1b8e4e208236ec6dd1e5d2866a6f90de942f05cc509c4c10be20b3c0f696c70151283e0bb8a7493c7278c8184a0b876a06cc0bb8a6f10ce2aca37dc69304b6010412c8e4b094242fc8b784cd00b615bc10990fd0df64c0a504c03b0512574a31aca47149218d452740f781ee048a503cc8f062e01ca500c17f1401280e16780aa940305dc78841759cfe39ec0ba8e7c93ff437c73f49fb91021f5c98e49f98aea436a4c2ceab1d6a261475649f7ab862d3232cc59d0cb127d66718d5c93e705cc6de49f180f21cac60d45a382ae217a219c16508650d3e35086ad0b460d3a4f7c2831e1527b60bb95aa93cf1eec19249e39f8e1c3c81949df90524182212c2c7084a42da4edc3a32319270e28b8470928316c49248cb709d9105e38f8416845702bc007822a8d175a6474846458b4a191233dc19f120d174e33d9204865b270c1964413855a104c39f868b0ba625024ecd10301d116d624c85b51d5d275e73e90431dcd) (ReplayFast.packedGroup 6 0x38ea109c4c124261d6a103c0230ad21ee4165805b00da130431980a1040e46e40b886412d323c44786844305ce2e542e08b92840f15a401182cb00b601b431980a1260e0b9c10982150c120c32079c0f318a20ebc0d089031191020e01f849d00ba517c103808308e6035462742158ad20852186c30d00464c1c319805b01420b9c109808d0596130422b85f104fe110c0ab935f0a0e11c454b863300b6028417380230596013c30e8619101212841308c4d18b21b0c2f3430d8c66016c05082e700464c1c16584c105720c344db85092af63caa186cf2f08ae0a4454b42138ad20b2c02d806d0c12084a10ac9f7136e1b8c10a8f4284270b5402d8e79136e24ea011c56900b6008c98384c10b05008e109830d00b609240278023082a58d48f940238c66016c050804f05ce0c34011806d098201e40ab83ed059e190479d869107e6306c23984470e56313c92c8c5687e71284a2f42138ad2016c260821307e6160e78585f101ad0fce2b4805b0eb2160c7e3421380b602fc1f98165260e3ca4109830d00b63cec2f8864687e7013c2b4805b07e63ca401d863a8c8305fc9239311015118ee02d807902ae0b3c2b4806d0c6602849948f3b05ce18263048abb0ade111a1f9c07902ae4fcc96587ef0b164384295831b0e3e306c344885a861b016c16a93071ced03c62508a0e809f0c3402780f10596016c0368633014215a43dc83f30c76184ca63819105ce110c4db86091fd518ee1f9830d00b64b1ca4c816f0575184e0b192c687e703c42b487b9061a013c16a805b1d4a0fccb5d8191136e154c31d43f3861a010c02782d501e215a43dc8ea502c6026413d84c11d864b8c1f9957a8a3f1984320430d809e03c42b487b9061a5a64789430d8a3e0c34027806d014202fc3098191068e10cc0b291f3291638ec9da85170a323064193963506161af408b86d706e20e9ca9088270821184e2b4804f01e20b2c02d806d0c6602841da8443136e0fb47aa82e70c132aec55985c18ade11ca28fc0a10c66016c3d980f087db055c8b6430d809e03c416a96991cfd013e02780f10bd60b5402d806d098215a406b83ed142a2124165863301420c34963816f05ce2aec1178310861b0c34a638e9f0aa6115a186c043011234146848e9b1d82182475e8163017e522c28b88eb0c8a11c2027c0f10cbe17ac165805b098218cc050856901ae0fb4027969905ce08bc78b846b0d1e3192027c0f107da013c01f805b0a3e05942e08433068e141c28b84d1061a25548fa87e927e63d322e0c2cb0c660284227451f90aa03c21f6c5090b81013e2f580f105aa13042b480d7009e39c467a8cf907d9013e16a80f1009e15a402d80a1059618cc05f81652916184c3ec817305ce251c52b8abb156e147c2b7942d1589184e16a804f02ca285402d80a100da0b2c319861310be0b9c2838a570b82055473e461385aa39d49898ec087db00e44d840f180b603c41f682d51d9e4b1c0ff81631fa50fb607883ed00b62354a4c92c704f605bc03c85eb0ad21cc4b2788af11a657f43098c1b0cb6281246ac0f107da010c2f5805b0046092416a806d098218cc688856901ae3a740b19395017e145c475847121f2191618585fc87db19140a282d500b64b1c766850902ae0fb403c94c11d751916260805b0bd60b5445992c702c605bc03c8e330c8a18cc02d80a105ce12848b7910b059e2ada322c05b0c8a278a459d3151d9914868ec886481e322cc02d93071e7a15a42f586471e7614840788f288a4313042f580d71e16145c21980792c9e229c85182cf25061482323c05b098205fc3238e23042a3ce2459c2d500b6235473b4899ad9618da23dc0bf08f51b8e260817f0dc61d6a42ac2cb00b618cc05082e7057e0fe454b404f909239e46898d170536013ca6d47b982ee479498884268f670b2c227c2e70a6a113a39cc163017e04f44638df28d175acc805442f8d1e58b21f0c1110ad21eca14bc2ad0e71016e48d805a84eb0c7c192842f052d096628c851b0b324e6202dc2d500b503ce28b90b51c29016e02d88c304b215a4a9380f30d1a0aa42ce969d07c2590c930939906961c7c73c85e90bee1d1c41081571cfa14aca2f856f114e126c4848e7a815715a406b8e711cf2055cb27828d0a424c5445788a7001239f43eb90a3015609d40b9839f137903ce02d825b1186549c26082590ad239fc2f580d71ce233ac1778189059e162473c82a523e603cc9408e010616220436d81eb0fae524c3dc4589ac9e1484455800524a1096602d88c300da18cc73982591e3e01442f881410df63c82290d64f051a5994457405b8172016a042c5912ca1016e26080a1023215a402d8e75010a39e42f882cf01ae39c42908e7d02fe142444c87ff015114860b280bf042709443ec839f142d021602d8e7500760a14af7922080b71a4c17781890c661284133803f08b20214b15808102164ba402d82130de2031405081190ad201b4290803b21fe1202290cf2d078a07fc7978f09014e10b42c4446b9e2215bc78b4311a5d601ca078c9fb21bd035e93591e4814f0e9c12884c712de1322036c0a101e20c4404780d708d600e4053804b26e23f6c8b6888302b21f9c03c898900da08fc085896a814f0c4401c846b0142023c06b8047014e25943458521028a05643c596a32d3202fc0468ecb1a22)) (q (ReplayFast.packedGroup 6 0x15bcb5f85570aaa135c247922684eb0fe48898119045e14b402c84110b961d2457d856915e619e457b82750cc61cac0c8427584ea3bba208c0890cfa15bc23043f9823208bc02c82ef03fe467c23941ff823208bc02c919f0b9607fa1d3c2ef07f2450a0ffc2ef074d054e0b891b914b50466b208118824315a41a04119845e10440c880590242046477394c90aca05fc4c5842682334b1c0b18119093a07fc2124121845e10440c8805902423b9c0a98e7e82431404117819100b2055c2818f4f20fa0484b554503878a53847aa4501845e064402c849d0ad21164260d3071ea911660bf8e431032523221dd4db0242115a208c22f00b20b1c4ae84570ad21622117d4cb045d099e2b48758845f4c1c02c911308b2099c208822f233e10ea208c0a103522804208849b14e9099e22c80bf02ca4f1c13382510fb20e7c0b99373219e39ea133d64104ce39f222cd6411cfd10eeb208e8288670af452a4411882228049a244298296595445487da8233131c08c84c8884f3fac4cf8ea4884b3fac1e28fe488233c441e28f0e87f705dc28785ad097621aa1f9c7311c550fb62958901114d0ea61d488a90b590fa653e8a6b060229ca1f3c3e915110ebe07396392a110e9e15f83f915390c4e2b691b0861b15bc40a42b18536252a111c8791106428c3f9831311f63d32103c3c51ea102ae50080ab022200d44cf87f509763d3202dc4e500b502ae73e8e7b1ce214449a04059a60e008c02c80ab1e7e53240ff8fd48157444cb20930700b202ac76780432c8215a405081ff1d3a058c04c82231d760ac42a982068447010c0b1809904f6437c1a0888110f201e43eb85ef03da1ff49ea83fb1d9902aeb208e7703fe3c2c79e8569094219e49dd8f39078a3cec28b80ab0866098403c81570e62593c1ba8223114d02ae79e8f2921be0d0444080790fae59641cf85352c1d016605c9307031202ac01180a1061a00fc0ff8f1500b23d5c1e284591ea101666b986fb00b10c369838189222602aa183c4bf1325098e7a688291ea502ae05c96410ad2008c73f8e81015639f425f826719d6126c13185ef143502aeb2080231d0202ac166c49b29ed02aeb2081ff1ce2145c0468e7b097639fc0118e8119ca33a42b489c30bd217e41838e7504b608d421480ab02ae1cc4b2782cd26be0dd4453850d0a16163c2c68885112616ac99a4307a1be0d0414481ed110210a43eb86d12cb10be64bf932685ab23448709654838b04440e2429d8ebe15bc14e42cfa5ba4d3211ad48b0a2e0d1c71d91f32c5e0a9494091050db608d434d87430ade493a14ec29d10e212bc44689b30aa909d639887270621099ea0f8e7b09ca5272111c58b2b81046633e8576814f12848ba4059807e02fc04684a104ce1a4c86092e900b2029c160827480db098c9878cdd0a5d016e245888b113a140a027c17705da206c4f64023804601b42608223009e016cb658119258e058c04e810f0a1e0f9cabd8ff885971a245024119809e016cb65822300460b5403684c101423abc10983e7021d016e02782230596008c03684c100b64b1ca4c816302de09ec087850f07ce06442f592012475016e027822300460b5402d806d1d6a197c9bc88cb130a4bbca638eae809f088c01182d500b601b4260863301420464173804f2d3239cc167810f07ce0be478e42cf80da008c16a8e73014204641658d451a92105478e827f017e023402386330d0a167413084a10bc607e416785b906163162167c4a10b3a098434285e70de201748fa93db0f822194270855b021607ac28090c5107a2292027c63300b6028417380230232011c11182cb05aa01b426096991e4639cc06185eb0cbe013c1a382cf021e143c9a992330b1607ac99642cf80da016c011822301420b54b4c8f23018639cc1678118809f3c8c06182bf0846013c60a42cf8cbe352416584c1084a4de42c588cb10864bbc8a0830704c23c7438f844102ca0d1c20883a70875088e01182d500b601b42608ead04464b1c0b1816f021e01e4167900b013a27147fb42cf804601b411182d500b63ab49638163021e143c0b78079028a1aea111c06d0046016c2608f1b0be2088c087850f2ced088e036802300b63c6c050811905aa3ab46e88249044610544d5422380da008c02d868b1e35013e87c8477182d008e111804f00465b2c02d806d098218cc050856905ce0b3c16587b9061a4b1c0a2809d0c1219047198fc90d8e3f8a186c569059e1ee4165863300b602841738223009e008cb6582d500da3a7c4db86091d450b3e011805b044615a402796cb00f2055c31980a105ce01b426085f1059e035c98a86091fa1088e027802300da085605082139182058cb6592c71132081e05f81630086040c4d694391a3e1ce2011c023009e0b542b487b9040e4c1c10a8e710426088c78482f9868e46ea111c5690f7217c416a8e710596013c260822321de3c3c41a94a3093a4eac46b85a50a3e11aa10ac04f260e081c01182cb00da028404680bf02ca0c9c10a93b504260be428b825113861f6483b8433073e17a40b984270fee20d450982791a9a07ac29042138be2084a17cc4c11ac61054797827d2af658a497142158c66016c050820702ca0b9c05f93070ad2008c16582d5157617c4109893b0a2e09443ec856f20ee0e7c0b98e831426112473a8ab305f2) (ReplayFast.packedGroup 6 0x89c0be901503b224e20fcc069009e19cc2f981f90a7e16c432941c5838a01a42b7808303fd07163a082ad038907fe92c81712372297a0fcc04f25c20064a7740ab8ade17cc3399407015643e492c82ad0802069c8a4417f82fe05c2055c0112cf600848a380e711d650e41fe914880d3013cb5e804f0156444c05081f928f615dc2f9808908e202e40218673215a07fc2de85b30b0a18a41e987a50f7e4db401682e306ce01a20ffc6530caa1e9c3ae823704661efc01641f9809e17cc055808908e2126c4a084d7249102ae9e3808322264c1c05541c58ce617cc27a85c52d2e4db20d3c6730be615042a384710f464db20bfc6730be6434c205862882ef3b440d38eda828f19cc2f996c328be15bc3af86770822171c3e541198ce617cc31485d1215903ce48a86fe81a7082c23840a98ce617cc2ea85bd05b6539a041c0d30152020c062d3070046590474040838152013c08c8147260e013c04689c30a2e0ed430586910152008c050856901063d440628f3f05ce110c13f82c711f62a5c3fb861f01e627842b7831b1ebd020e01180a9009e02341da80bf014239ac79f82e7093e110c13f82c701062a5a0a3d3070a2e00fc05f808d004635cc6b78f49082a0594b178f33276a41dc0b9819b00760dc40fc94a31ea24ddc24041198152013c08c9307004615a40ff8f571cd6127422c8f3e823302a40279307007e02340118d731ade07fc7a491f52946105429941038be60234238851b0a4a19cc05f8163118a040a054c0a901a7085402740a981a6013c2f9808d08e2141c29281570152051c6698118828f013c29285f3011a11c428380d302ae334c02780a902ae19cc2f99185114e4eec9598f4c8153055c0bf8569230a229c25f86732146225c054853b058a1d3c9b640d3809e028410980d2820737cc1dc821081a7013c292810301a6115cb5e85770ce209ec8b48119ac8239f2069c103009e17cc04684710a32146c33994070a4a028406993132c8239e2081c04f0be6023423885190a36149405081190206115a08cc04f0ce60f1408c8ce126263d0a08cc04f0be6023423885190a361494050810382ca0c9c2f98673280e029c8a996910aed034e0b283272d7a15dc39f9153281901662bb96bc809f008c02c80d3009e04640818147088605dc2b481c504ae3fc20e2c56900460ea4b208ea682ef0164069804f0232040c0a38023258e38cc0a2856902ee3fc41fd908082ef15a4963814507521cc42b4802307da3f9a0a3c0231fbe06442b48147038a3b6a0a3c50f004638cc0a3906c82070464027816308f6046402181630132081c02c822f0886034c01180a10ad2040c28382511dda05dc84342518046253431c8ee90cce22c2117c119009e01640c8895d0c6e115a103c6130231069e17780a105ce110c75382c7141505de088856502fe4b543fd81c88233013c0698059004604640d38207045e3fc42b4817705da206c2d6422f80b2008c069804f0232069c1f9820784ce3f7a0d3c0231eb63c547a485690751046602780d300b2046401193071eb63d242b487310532055c2958157088622bc4588869103e0f8c4f9948c8233013c06980590046046414084d90876069c3b29086834f15a404a87ef21c2593a08ccf5b1e9225347ab404fa996013c069822f004603c402c81190ad2069c3ac856900463fc475395b502224b7c7fa8a450ade3fb20d3c56900463d6c78a8e8102ee044496f8429040e291208cc56900460164069822f009e00fc08c80f1034e45b40118f5b1e2a3d440bb83c514f610a4103cf570ade3d7a0d3c04f007e0464069822f004603c402c8173034e1d647f88fe70536153a0d3c03f0232008c7ad8f151ea2143c0a3c4bb00a2490208cc49d24a503c60a581551e29013e08c822f01a6016405080f12872541c2b48023028e013c7f88f1505623a9a0a3c27304a103c611780d30046051c07881a6809f05dc0a2810b009e11041f583ff292229c41368a6c834f4c1c78a404f94f629cc2b784491ebe013c7fa41478232045c0a38145021608bc069805905de008c05083d9034e10c42b48173059e0b1c55d8ab30892081a0a3c22f01a60164011814704e615a4128427382ee052c52842519fe23c540aa95b514c215bc7fa4147845e034c02c82ef004602841ec81a7086215a41638a5715762acc0a3856f08923d7c13982068233008c069822f023202840d4805905de028417382c714dd08be0b2910904a238ec069822f00b109460b2948b017e02340698059014209d416182510fb2066c882812312ce0d0c1758047138617f42c3858104390bae17782bd0a6a113c54e82f515050b0e05080d300b20bbc13a943925f20bac0b28d1f058e008c5378a5702fe06dc7ab83e11dd109d6a45808d01a609d418582c30bfa270a161cccf23ea4c1c0ff427581a601648f9822f85de0284163844e840f15bc2a291f5210907fe01182071ead051e7ad81471fe104660bb817f1fd9034e02c82ef014208bc08c80d308220bbc239856f0ebe1eb433e801f085a28bc236835907120e543e181ff0bf611da0ffc2ef23221afc27482c3127d034e02c822f04ea04648cf81ff0c6e02242fd87490b9604440359109147e034ca1c919902560644039856d0cc646c213ac119045e016417780a107f218dc13a841188e60434433867d0ebe))) (q (q (ReplayFast.packedGroup 6 0x220443c87d7110a08ec1838f4d1ac2115c25d943128e217bc900828d0e62138c28680c52ad105d62b38ca481eb126c07a817512810706508800480d3444c03481ef208601a20bac6a7249503d624d81c10b6219e496283990bbd01a60349113000a39fc73a81f91cf6507c0ba84bb13fe15c443c8885091613849f580f51ce107e603491131cfe39d416689a31ced0716393912c81571a04134406980d202ac0e281ef814202441a48ece83b31c9c2b38986838b410c03441c3800a15c440a41778072001482c8c1b09760144240856710f21d6444282a71fa5056e82c896520bd051e33c83c0825339140024119800a06cc284896512b214a40a094192406139400187310e5a1c840ad85ed110e133c409889480d301a473f80051c8a021c7a78f3d058e063403b8f13032250644238f55233e3d72034c00500d202ac73b86790232126ca778049131a13142b88e7c823317bc0028e7b283e12ec0a092411cfa143c37040ab8c2a001203bc11b008e05ac08a83470e225a8c0718a81003658d436b824d08a210dcb6a4069800a1a0404385ef04b656f41668e7b283e12ec0a0871b21ae275a027c03502d60d1c279810b07050016011804f000a01a405080771d6e012c9b8887911061f9c0558f250172403483490012586531c1098145202e043c163827f2b4d01de6d78069809e008c002902901563c9403b8eb7006a4dc443f888321c21f9c05c900d280a4d9c907823f2002042cab290170e621f54034902480ef008c027800501563c9481492c7293212847198145203e01442949025085e3d2c81680771f3902ae0278023000a028404883492019028ea4f8cae810719f414e406d8cf216c424d84930ca632dc2a44005809e01b400280890be611c4283808302ee19cc05080a326e221e405588032566019c7fd40aba6e221e433985f3009e028403381188147013c0369113000a02242f984710a0e020c0bb867301423aac756827d007607b416380671d6225947598525021e051c094870d1d71019e2d8806729dd020e04485f308e219cc17794f721b60abc0c490d310c2166c2ca85d50b7a158c19287bb07dd01a62a9810f09324d5a002c0832226001402780691ffe3ad4401900a80d3013c01185ef00d2028c9b8888110f2234c41290a301560b1c4d1837b2162490c7fd830d200502ae01a85ef1fee16440f685a105120cfc408861101560812051ceab13463ab2034c5ef009e070c9b888790ffa40244d18ffc800b020c0369113000a013c75a900b00964dc432182c7110221e43eb90a311e2028ca6384a5097e05cc87b9023272a1132002c08300da444c02785ef038a00149b8888111a61f5c034837b2486441ca638553021e0e8c76c4069a6e2220c2f7804f298e154c03c810f093201a2002c5ef1d5a0dec0ec8481000a000ca63855326623abc087883910164f420ecc679110221e4469888524863ae4b5f856f093621c475841c58bde013c0e1803526e2220443c88830fae428c3fe87e720125014163837b2662441c11f941303d60e7c0b991d11be6449a0e1c5ef1d5a3acc163837b097e14243fe923a82ef19cc2f982b5258638b49d781450b161c7c20d4083817201b6036804f010605dc01c96bd0ab61d64903810f110614943f9907b1c82013c18441778ce617cc0278f1b058e05dc7398e4126e2112c78f4177809e12849dd8f1f0976014495990b110f21fe4240847f111200ec2c5848d1e3216944cb4119a566401a041c06d009e020c08c920711061fcc83d8ead05a2402a08cc04f1ce63c6c9b882c710f2428c9e3889a810701b40418039009e481c44187f320f64774805408380da013c7918f1b018617bc9dd8f1f00a2050479093bb1e3e12842f796bf1e4e23ec0e1924280db0284048806d0be6444c02786811ce64dc443c82cd25663c7a036c06d009e1d14050911301060bbc821804f004639cc78c85ef006a07b42c89511067e168486c91d50157090c393866b109a238a036c04f05de062434080a1222601b404185f3183e0aa493994070e3e162c0bb810f0a1e02ac19591b9083502ae287804f0232053cacb80aa82ef023412c8592815700e475c856714ca1d640558eb2823339cc79380350ace2994a358f210a1e02ae292810e80db444c027802300da246c6a18d471e3e39cc05585ef097600d49b884231e3a220443c828d0fae2214900956928e2143428580c58b1e07ba055d11303e6096c02785ff00da0bbc0c48f1f1ce612ec9b8956710f23c849008235067901b612d82ef03121a042d894ef09361794249801b001e218c036408381223c8a034c28d0a1e276a027c0690106013c01180ab018a5b2c05c964102ed031603480c5015736bc0274069809e5af4034804f0ade444c33985f3010602840fc80ab0112010cb6580b908e217ec1bb8b530822111c08c862924b22bba08cc5f30ce6501c8a940ab809e17cc33980690142020c889811921a618a40bf80ab0a7e194c39a8515096216bc0e240ab8be602ac2384119809e01a433985f3023214fc329817d8b7a42b208cc04f0232189c2f984710ce617fc01190ad0baa16f42e889290ca6254c4ab895b214a24b417e8385227e1b9c113866902fa24e4a4188e88233013c2f98471009e046433985f3215a17542de89290ca6254c4ab895b214a257c1c2913f0dce) (ReplayFast.packedGroup 6 0x14011809d1e7e483c2ce810b008e20bc1638f4911e2504c13f89cf02e625cc78a402180324dc443c8885001a00143468d1902d257540104019802200140118169004a00647628e81009e2494768404f802200140b480231d0200e4006868d1a323ba42ae8509108a3b6c156845f02d648bc2098e3f09661774778946b0e3e323a00cc04f010e00147228025001a014401c80a1240e21e444188850fe6535400c40a18022008c82589652089013e0028e45001a013c028c5711011013e012800502d200440118f331ea225d47ab4025800a05a40088023009e3a0401283491da10096008800502d2008c0278e81007234c469781f7001a1a3468c82a91dd225942ae8ee30eb23a9c12c8024809f36bc00640218022008c7a892031ead003600681690009003600680210142008c0088091208602a2010c00d00421c7c0088005004604a4027908112b203ca027d04300190066008802320b6480c830400d80220014011800d00321a4c0ad4019801a196c00880231eb6008438f8e8126e22204469869322823cfa006c01100463d6c6b88005009e3cfc00c8f51097601440068f5721ae03b478a4019804600440278f3f1eb6008438f80051c8a3a0400c803526e221e424d80c51eae435c78a850f014a565a027c01100463d6c6b88005009e3d4425d800d1eae15c486b95c51e2a3a04287899926e1013e0118011000a39149cb80198ae215d400c40218042004400280230072013c0ba908112ca03ca0bac01100460014050809120ca39149468eec809f410c010c04f002200140118d711eb600847a88693001a3d5c86b8f150a1e056c740937110fe438434781c51ebd056e79f8f5b02365b6c38e8f5f1e661c9c08cc56700760a540ad400d80a2008c008800d0231008600880231eb6013c010849b0d1e3d7c393817481e745b40a7878e81a7088439b40c58aba1424afa946b0c02328a027c4cb0043008400285710aea013c48d80390022008c062908712ca4202062c039240e0044011887f110643843f9946d13be306a043c0870009013e00880231eb63d5c7af8f510e4e2562010c0050ae2008c00880052baa130c2ba804f025200640088023004202a6776928d20c900868b480211605013e0088005004602847228091003100966978ea71d8a05744b040218e4e0a6c60d40199d023d6c7ab8f5f006a0312008c00502d2013c33985f3000a028400880210d9a006486d86990b8e070407940218022013c33985f3000a18a400c85d10d3100662b881ff215900460278673000a09a402796bd00321c7c02780050aea034c04680110042444c33990ad004a05ac0ed81dd1c5e0394204870b0cde16f4869827b22d2081a012c04f215a0064002857501a60094869859d0b7a070c0be4025809e034c0028575003242b405480112d46444c33985f3280e028401290f924b2248c1da81c3080e16cc2e488f523f6106449a895712b624a49fc893c804b09ec38f808d0022008400280e701c21b64012840702161ec44bc820711f21e2a054c6730be649840be82ad052e02a4869417d8022008471783ae8033013c33985f30c5216749d780050aea034c00c94ef0022008488980a1215a16f4337818f075643e40be814502d6077415c891d01223a0c7ac82771ea505f633985f30c5242b42de866f0b3a4ebc073963901c2009466b82ad03f1034e02796bd009e05f425585f308e200142ba80d302ba05ac1a640d3800a013c0be85750be611c4102867307de16cc85685c90b7a434c06984ab0f7e082c43a968f01cd082e002804f02fa15d42f98471040a19cc1f790ad0b7a434c25587bf0ab61c7c283840701ce00bca3540d3895619cc2f9940705de0ab48ed8189226621d48fd80d302ba038a0bec04f0be611c43398005275e18a42ce817d21b61a642de865507de1b3c3e3417d809e19cc2f9862908e200142ba817d07dd081e33a80731d0603d478b42058dae25ea0ffc6730be6171c2e8866f031e1b1431441f98b7a17541f7818f08e24eb448e87aa838719cc2f98653031e0d420e0c7a10b8e19ba0bbd2a5137d013e0028169009d056e2c89569094e51aa093d555076211c207ac50f02a2565a062c72714c9029687490a3058e441c093941281071a9c0524069928a22ba027c069009e4a3400280f50ae20284034804f0122070c0629059010605da07ac069009e03d41a480a1012200d4062815a81eb01a4027928d014201a4027809100d603d40028189014202440628e1d22da053c0ac8fd311b20642062d5cf11064dc2027c06900964f1c06281c1009e07e445d8f3083f300142b8936703f23cb2027c0050ae2013c0fc8f4e809f00142b8804f03f319e49dc9594809f001401a937121ae220443c887f11063c3c3eb90a321c21f9c2879405038a08fc7a9857122ea435c787804b05060b1c4779413139e05cc7a1873d0b7a013a0e0c069018a4f1c0e08f4f1eaa42a444687ff1145070606293c700d24dc443c82232146228a062c005018a07040558f3c838300140628571278e01a40e08f3926e221e443f888521c250c427093eb1e16143c0e28c1b0cfa21c20e0c005015603169e3806903de03149b8887f21c2070413195671e5e3d6439381c5094e0a2419f41ef9e9e559c7aa40c5818a3ce4ab38f3a818b19e401a804b000a008c12d95bd26e2)) (q (ReplayFast.packedGroup 6 0x112c0298481069a21fc870808506a257241c480bb06360fca05dc08506a201541f68053069a017434682e3007601dc22584810ad221fc87091e5082a145c0f6808d138617a444087d7053e0e0c15680bb0a560514b17965920ee066c1cf8279058a585a05dc2e300ee112c02a83ed00a60d3401d848111021f5c43f856921c2479402e882502160e9404283510d1a1054264808d138617a443c84b910a6143428581ed110a0a9422695c907121c9405d811989420e6205dc4b927a6529c05d9270810b0b8c02e8077089601541f6856900a60d3401d8481110220943eb887f21c2479408583a511061f9c4698085071215bc12c954f0731042e20a82ef007618cc29283510b220d040f685ef0512080c9ea93892ad2089421094ff0c0a0b4a03bc05d00aa0fb403b83511a32041a03bc077074a0174171803b00aa0fb40298481069a21e42b8888504b20e64ac587d101571c0420a407780aa0fb402e805301560d3202ec05507da01741cc804d070a22ec171405d80ba01dc02a83ed028e041e029834c80bb0e1417183a500ba01dc1c282e3007601541f6805309020d3444185710fce2024863839880ef0e14171803b00ee54a41a84077870a0b8c01d805500ee0e942408801110101de22583ed00a615a4240834d10fe149487091e508290156171805500ee112c1cc8569093600cc07ed3710222220c44f87e709c24f64024849480ef126ca3e849b05c601541cc803306a201dc1c4872701fa54bc2b88a65069903f63938119070901de1a8849b05c657344d1838480bb28541a84055807e017485f838505c61274a5085b1074a39142258569093e10548f28801115d014e2ae8509054a113427280d5000e120403b800108964abcac7888b036a227427f400789ca12dc2ae850910f221fc4428897113a43849578489029a14dc27e84ff0a46001c029805508561c0c36083872672224442c857d0d3d01deab383990aba035427284b70a12120401d82e301fa01dc20a815107e503f6470818d02e60b8c29c803b26de22d206ac50913364f8a009c01309260e62009c44b0a5a4eec1f685770ee6004c07e8c9909ca12dc2ad810b01aa036444f8bb518f200040ab845300b503f69dd83ed09ca004c01f8509169201fc0248529036a563a009c03f0a5a0a7c1c184f1002654b407e84eb06b60d9c1b5810713d6500c35b8e5f0059124e01a956702220fb4437889e892350041c442f985f257ca247c36d2c7511ee01b91d688df17bc3ee850f1c4d01a639380692ca90016002883088c300143724459800a1992228c0050b7d113e00285b6889b001469d444b800a3bd221dc0051d2510de0028e9485a700141694431800a3e9a216c0051f2910a60028f7a884f00147454425800a3ea220dc0051f4110660028f66882b00147794413800a3dba208c0051ec90ff60028e8487f700147b143f9800a3daa1f9c0051df50fb60028efc87c7001474743e1800a3e021ecc0051d190f4e0028cf0878b001467943c1800a3e0a1d8c0051d110ebe0028e86875700147bf43a9800a3dca1d2c0051e050e660028e6e871300147824385800a3be21c1c0051a790dee0028f6c86a30014780434d800a3bfa19fc0051f5d0cf60028f96865b00147be432b800a3e6a193c0051ee90c7e0028fa4861b00147c9430b800a3de2184c0051d210c1e0028fac860b00147d842fd800a3e4217ac0051eed0bb60028faa85d700147d942e3800a3bda16dc0051f150b460028f88859f00147b842cd800a3e32163c0051f090b0e0028e96856300147c342a7800a33ba152c0051a6d0a7e0028d38853b00146c04299800a33b214bc34b0ded09de6148b4109f230ba13acb05161e13e4521415ba7221fbc4f2815a84e7006c00780de84db02c416e867f1e8a02cc19182652601099e406880b0fae1fbc24893d484b31a4cae242578d2a018cb588907047a126ca1f810509da1a74881908f0d4e1acc37e83250f8a23b4152874a84a322d446b853d2702081a126c4e511724aba0e6c99100ae4b1c01e81cd074a01f2121c68f18b508eeaa39101090108de2a584ab2bc901462ff82ef03661d2423984472366014211ac6b30a2a08bc2778550845f1454389847084471adc2fe8376842b19842228c54840f17ac10340e181c2038c05e95e8842720f490c4211853e56e2105c4af0c15081e32e91e283f315a43b641c1a5de25fc31c418fac9e25fc977417d831628cc90d815d08be0cb40f04175a9be4dc20adc56922fd04a62728bbe820717c498a40f3a986457c9b840c5868e0312076c4b92af50316164865f11a625b43eb90b9060a43142c588f2816b022c05a40a9a5de086c46540a58592461c0018ad8814321b487740878bde4d42028d1a100e5013e28990d28097055423740258d0e4d52011c6d5134d00862d7909a80335b2c02188c1056a040a006c00d0901004675487291d3d00364569326800b008400c803126e2220c3f9929f00460014008800d004200648b4916d02b200c49b888830fce483c0859405047e009402587f3252e40da025c96b0e99009600c802100624dc444187e7280a08fc43c90a322d209ec8b68159001a00143468d19245e115c7f0831e804300640258011000a008c010802502d23ccc45d8f3e804b008400c937111061f9c43c90a311021f5c01a800d0022) (q (ReplayFast.packedGroup 6 0x64ac283d70a39019e00c94771f46059c007851d015e150498b40558112006423880d12d7a01540b694771f46059c007851d034e02ba02ac019215a5af40688673011211c4a64851d0a5a09a48cf84f5062211cc32985c70ce9006602a801900ce5b2c05c816908ae0c34185911301e60c22033c0550ce6149413480672d960c9c24c91130ce609a42f9808906ee501c348829d08e2141c1d78069a2a6042c314406780aa149403480890be611c4283947b2226019a034d6cb08a1019e9ad9185076222ac01d925080ab006402a833f2d9605a444c841b065a104c0a4850f00aa4d6c6d784368033015400c96cb02d2106c196815700ce10dc71992c7084a1c3c22c401980d215740b4801922260ebc01a96cb064e12648b340698ac201a403396cb036617cc04484710ce614b405c80190352444c213818307b2110c1fe83d911fa0e8c5f08bdf05ae195a034c1b32d96006422840678a124d6a02ac0b9293605a46d7805480cb001c24040558c660b9c15a82b700aa0b3c1f083c10762110c1648ab308e61a2450282b11c8222dc1634055856e015403c83d921de20dc3de8e41218e0caa02ac05504f6390417e94c90702104202ac63305ce0adc02a823f04821a1472082c907c6247c239810d140a0c2427884e515710156164863305ce0ad415b8a85102e1a147208ab3042a110c1d582f5140a17c487784b904260c2a011c0230b22008c45e80b90086008c02a8427006601942c88067076a05bc04c827b03da15a4088937110fe4d8c86c889d08a61412033c12100f1008e03280550046019c03480772abe0fea03bc06900aa008c03380651186557c208406980aa008c033806500d2230cb5d807900e3055c2b4837880d301c4011d4c90046015403483d901520ff2034c02300ca1144034955d083101a607980648047531c03b865f05de0194319802307f601a416682e70592090a03bc65f05de019431996bb00460b9c14182c904860b341ef91192be501c605c83e080cf109c46183b080cb05a405c83a900ce05a405c83a900ca058c04494c7064e082c97789c311964244185406580ca05a405c83a880cb01940b48067942a0b3a032d4c700ca05a4193406580aa4bbc46588cf10fa086c9b883fc80ab4b1c0a28e3302d205bc0b180b900aa0c9c08783a900bb143c26e40558ad217ac02a934f00a622bc25c88d306564bbc17e40558822063c20c40538a1e4d7a011c023093626e450a82c68047128450a83b08027008c1cc805500261854225401380a61a3c1c4805d06a21c9c0118399094201941c28013074a112417382830592304c62e947f1899014e01183990942004c1d2805d06a201941c2865f0175008e01183ed00a60d3400983a500ba0d4402693712b16220c20a87e727b2435c225406580ca1a545028023020e0fb2032c02307da041c02e835107121c9c00983a50cba008c1f685eb00aa01941cc825b0d2600d49b8823b110221e413d88d3110a183ca53858b0b4a38a410c406580261bec02a40238046138424d80710732019c1a68065085e0e22038c35300a901969b8887f21c200d402e83510ace071444f85070a1e044420a938b0895008e24d8013074a01741a88055053e0e0c8fa84950732006c032803500460e2432e872700ce0d349b885670476220443f946b04f6234c870850f2bd614ac20a858b028a1f648c781a10441008e8fa839900460d34033c0132c020e92011c68f093658b2009c077004615bc1a6855b00ce112c02983ed0936004a011c05d00ee015414f8383008e008c952807101061d243d786cd25a60d641ab825f09be0384072840b0f2d01c6011805d06a20e2439380670896029c65085d91696444c0888398804701dc2ad805d06a20e243938067089601540f986790aee029c14f83830156008c6508cab0cc61df41c28cb104b6151c2f3858b0b3e0dd426f81450296030418e8414804701dc033855b00ba0d441c4872708964f1c1f68679014e444c1cc803502224dc4026946b1106143c3f3841500e2008c97a40ab814e046405586d7193d0466053805d06a206141c440ab814e01743a190f9193d029e250807700ba029c87c942d00ce15dc2ad835107121c9c22584c300aa0e6401a811126e251ac006887f0a0e143c0a2889d082a483430585050a8e066c71d86f10632323a053c07700ba0d441c4872700ce112c2618055014e32fc3a491f3082a143c0a595970231029e03b855b00ba0d441c4872700ce112c02a8663070a12841cc803528d60034283850f028a1054b38860a80ef01dc053839880ef019c225807713720fb203bc03500ce112c24d84910ad603f2033c05d06a219e450883890e4e019c1f6849b27760e6426680350ab615c452e834c80cf019c2b8810680cf01741a88a1107121c9c8ba84a107324dc40298567006a21e41a6946b110a128c28780ab27a5017602a8077074a19cc02e806682171c7cacb406780ee0e942f9867300ce0fb40858525020d042e20a805500ee0e943c683f302a2143c33985f30b3a18a438f91132b2e0e6205dc2e7274d01de03b8daf073101de34285f100d600d49b88879110621f444283e50fce0d3403b857127b60fb425c87d1111e138428793eb08290216339939e80ef0e6422595d523160fb202ec5f30b3a42aa02ac05507da0b8c01d805d00ee) (ReplayFast.packedGroup 6 0x66e190916c831b063405c8e9c831b15a40d9849b1d42532c2da8e9f01aa063cb278ea31d4e22bc8cf88d31d52198c3ee41859d3e115c34b8ed483074f0499b80b102cf11740b591fb02ce15d40f4416d80c653ba0b3c45d02d647ec1a1960901c609cc87c90f3285a53ea0a4c2830bde0b54921414786d6017c3834135834a35f2098c3770fbd04b62b48ce919ca001c06a848102ae00ec73c841f1ce904660a585f100a5042e00c83988043041c98b855b020e048475980211d6e14244a18e73013a3aac01d860327c5041e083812110ed041e0108eb71d6a048475985090bd612f41d78cfb19fe041c2ad84c32baa3ac40bc84e5000e2c5c303847e820f3ad40108eb70242046473984cb1d6614242f584bd10ae042c75c8695020e3ab2090c12d024239ca096d109075e54dc09681732996043c75783a3028a008475b8919017220341d08eac825b0ebca9b810f015e241c0078eb121d609eca6580211d6e0e04757402180425324096402180423ad40988ead050639cca118e7300423ad40988ead050604b42f783af0fe21fa446992431d72051c7599339026a522475841478a2e067c3cd4131825a008475a85ef075e0b7487994b301660124758819f02823aca096c12d004204c409cd4cb008602e47eb41319ce6455c73980211d6a04b43658eaa825b043c0988eaf0746008475a828d0bde0ebc0968e7311865314756814513d23ae4490855b043e2652096c0211d6a043c1d1828d075e274401c8ad904ce025c16287f10fae52f4096413180423ad4a638e73051e455c472406d851e26041744021875e19cc06883291d5a05b40b98021021e01b404e8e73050204c475782b3275e04e4338871f1d663ae42af8d9682630274739810f0a0e0e8c4e8813110161fbc9e7406d875e0ca428386731d5601b438f84cb0ab6059a036c5f30ce618a40a4806c804319cc2f981470c5618a41d785251d6605b40cc83b90652340467e8021030602740f982211ce6426c09a86cd13f9060e068818482db0ebc19485f301a219cc6808cfd02da051c314862b030600840c2d4c90571008629287410042070a0c1c6730be605b40a3862b04f618a41d785251d660ca46808cfd013a1e340f98e731d5e426c39d8d911d71051e1d783290a32146c0a3416d82da060c036ceb30b160ebc19485f319f633fc2ce8eab00da3ac401d80070905060e1d7808b0ce617cc31484ab02da060c75c862b04f61c7c759810f065214742af9133056e365c73941838ce617cc314816d1d660ebc39f85b5120e02bc75880490a5105b63398a0502720ebc04586910be619cc49783b3021e034475683291a0233f475c816d056a0acc2898e7302fe3abc2398da5074611145d0416d8be60ebc19485070ce63aac0a486290e3e159c0b3c03b28d505262f983af01160ddc34881479a0233f48a94139875e022c2f983770d22340467e86d2826b33ec67f849b1d6204960039206824304847568281075e03bc4724121875e022c09086911b1a03bc6808cfd21b61a3411e855b11ca1d6413d810f1bb6596c1b883ad04ca473a090d0431d6904661d7916d01de250c75940558ed6069402a410b875e235c128820727d23ac2083ceb3097a4424a6581631d5e2a64aad40ef828a46bc02540ed874611ba070c4b7049902ee99080ad06061c1c09a8233005902ae21e81ba8153022401985f709561f4c01985f70112006423887150a3612ac348868528fa132c31685d10b7a0abc32980ab015215dc03087c512c601da055c019006602aca3e85d10d0a132c2fb808908e21c542558a6700e6323c0ee81d72a4502ae2fb86b50d661aac15b824a81532724879409981de01e2019d4c900661a142658e412d9602742f980990a5a09a450283112cba02a4287860300f211cc05590171ff203b480840ab80f2111c576866126b24102054c07908e63f7c0878661088e2bda04cc6850996156c7208daf2d96027488481450131029e75795672021026622b80a90a123092033d2b70ee2015621e80b280670224238805506ee1464033965d0d0a026435b8019013a02c40fa84c9011211c426d84d306ee00cc89983ef0b7a18a2019cdaf1c8213240ff80790ee6547c8848019013a115c05484cb0ab602242388507028a010c875802d04f6012402f80ab00660904053833908a603944b38a90814f07b410080a71046162c8708526815714a476a40a99d7a559c81d40a783da204204cc019011211c402a83770d4e1464033965d0d0a132426584db09a6027404c80a7001e018404d80a92a3e01dc1ab9439223e0392054d13300e61da48bc86290ba2323a053c6a72d6243cc05787070ee24c841ac830314ce075c89980730dfe323a03bc70700be06ac0924067803205b47d1800f06060dac03b868d00cd01de0b682b7099618b439f857680cf19cc3834055811211c402a80670d0a029c05486290156006434284cb1c82026404e80770aee1d1c35285410d9a02cc526909505ca403c2f040a980aa022423880670152029ca3e86850996189c2e880bb00e601dc239857709ea323a05dc68501572814a64851c8153029c3428089003211c404f90eb219218b400791352d6243cc0578a052a3e4c8412340a78d0a132ca3e82af219218b42ea89e72269026600c898f258e4fbc02b915d039a1f8c09c89c880ef))))) (q (q (q (ReplayFast.packedGroup 6 0x3af204cc099032a0354085830907b2040c508828b1b220b0a081c0d5086e042c01c809907b2065438b830881ab035410c8099032a022409f8e811cfa39c425e89cb020504fe0ca8a9914ce1e2c09f8eeb0f323a8a09fc0390395035604c818b02ba0614a904099832a019404480991cfa0c247608d211a46299c1598075068e159c3ac8ea303164f7c09f9291109e4f0a04cca6700ca0264763855f0a12341c68180891cea0ec4092814928c63afa04cc0d50132117c9c340d585de044a032c221043600ec089808b21b611c42ad850700ca0654090847929ca0042032c6850226132410d80d500ca0ab486485d5245d019606a8a670116086c23885070226436c2ad803b00ca3bac22b872b28d50196720803b011206346748ce500ca39ea0c6ce4103190356045821b08e2141c34281131c82436c0108e4701a9086e2f4803b02260bbc0c48685044a02241108e41047a086c6748ceb19ca118473d8481097221e400388531cfa143c6c681351ce20dc4847965b239e061210dc1130442436c2ad85f7007608c40108195036a086a118c155050e2392112c2190443044c002c0890009086e3c58a9927c508660688112842b05143c5818b27be02cc526801b264a04ea0e0c18b0166293499287e4825b02240098195025a04820d7c4ab1075044e720811282ff022c23841618be617d206ac08901aa39ea089c0990112044c0b081af1cf6022434284cb0ab6008404c80d5059605fc7418e81089212e433081c10e3e1cac73c841f034a39d44d48e70838312e40448ce519d204b429588af114e22ac450888510fa1e743cf84810eaa1d4437986f50002123424585a70b52138c27390ba825b02240a2814b235e39c206ac0890ab6008473e8577025a035439f81571cf105fe19480b10be602246738ceb0d0a132c04586911b1a149449781a702620ddc1b880af040a454c00d800f02fe58e20d7c09902264c1c01041618132044c01093070215044e0ca811302160a641e983e3024a0c22089c1950112058473d8ce919ca39f427280070a12120423f8001000600ec9578141110e2784267811304a9058634284cb0ab6022c0ca818d1a42348cb69875908ae3a8c0b0818b27be02cc00d800f00be415c1158578831b00e434284cb0ab61424a35920727c61c7c43c81450f1622140c593df00360124179813b255e12bc28d8519066634743ef4099884e02640c681a58a4a5b120c6cecd031a00847668089108239da0c6c099084e342c68780891cee062c48381251d950616499819d086a02ca04cc0990042299c60d81951d9a157c74e850f011239dc0a4c78b00724f8a04cce9d0a1e022473b878b19a502260448149013202e476780a9013a0ed475d828502d2532401085b5035e3a7204cc089017205a4a6594c90086008404c85b51d3a43ac13d80ed04621db20a4c0890172109a044c1690112027410a808f021602a4010860329923a6c13f81ae811305a401094cb2992010c2da801121d609ec0c681a50432008410a94cb2992010c2b480110a1e06340e081a50b6a0bbc044876d029206140fcc68f140906160108951030907067618ebd03823b120c6c0212996532402190eb04f600442da81f9031a08660d7819083f30084008856903f21db40a4c14900e507e60108011233e07e422b817b2689085610a81f7027108560b480a90522180c01080a9011e042c0d794c90021084eaa69370841705544034201a2da3c6a0cbd16905020ea20cac195032e00640098349032a28740cb80190026517486b8410832f28740ca8201085a435c2088197040f053c14788e48403435c0ca820106f60654103890b0025081e0ca8269004619e42094203aa7e47f2100c19502d2004c0a7816922da004a0ebd0430875065e0b48012832b0f5c0ca85732afa075ca2d8a4d1b1a324423489dd032e47ea0ebc335270615cc0ca85570ec6075ca5f8cda83e70e4461b831683af467c1eb41cf8d9a1d0a0e6c1cf14fd072e2ae93e28353022c4a8407580ea42240d490431eb106a603a908902d202e4a65902700a2306a03ac0751b5e3baa03ac1a9204e01d483f81cd1eb202e404e80a91836072c82641cd80ea41fc0d492fb204d06a603a907f060a022c0b48f590d0a132c2ad81cd1dd606a4238850703ae306c068908b097217c40ba41d782d20d247ac41cd860a4f743ac8fee80eb070c18280632d62241c0b993b3204e4bdc7758111039a01d47ac94c9268a3fba03acc1b060a4bdc77580631cba01d4826804729de08e20e6c0b91eb2410c720908883870c1403193df1fde05a4a2e8f58835306a483f8577204e070c2b492fb1eb2532c33641a9a0fe05a47ac81a9208642220e1c5772c9506a62f4833b039a17cc2fb81a909724dc40ba88830a1e1fcc0e19391036a409a0e6c2ed06760c120e1cfe906763fba0dac4af27be062c00d80b3028610d4b1941a9a1160cec84241a5831a008c21b419b811612bc328822f0ab1063600c843a802306342648905031a066c73881b3098e069474e84c921961a3c7538ea908923a7450a8e9b298e443ca62801108e60b7c64541a5899238fc46194f70d2a3a9474d8ea714123aa20d0c063120e50fcb5881050b9d06361fe8569031a3a940cd8e71013a02a474d81570076597424093e31d3a220428387d70652244a0c6c18d1ce2) (ReplayFast.packedGroup 6 0x338c6918d110bde347499c88cb0fd2490cb558d35020e15d40c587e502ba07941f38bd8800b00bc090806d00ca1e2c0028d2b19c6348c2f78d1d2672487a002c02f0f160484036800300ca022401b82bf000a3b3c7738ea503220e8c05282711dda3bbc33e88fd1535001601b802f0f1602dc00285ef00da2a640908087000601940448039012e26d43f887e911a61f5c85080c50e620094108801119ee3a6c0698106818b01b422b84b702da3b5205bc02f024200e40628096806f01b454c802f0f16021c001810302d600dc0858047068e134407380e3003602dc19b811d2d6202bc879933722c61cdc0b981d50472162c08a812d1dc61574094412d858a12f40368a99005e1e2c090800326563b5c74e411580ca3a947768ee1027e04ba085c16b005e0484044800300ca10ca01bc02f0f1601b40328ee702163b0423d80370fe1042e0368ea31a42040c0b58a99005e1e2c0438003008e0d1c07380e3003602dc08e96b1015e43cc99b817304723ba4097813f1dbd00de03680031d9a0194773802f006e4aaa081c021260e00ba069c24f008e060c9e09337057e47ec12f8345289900be04480651cfe17bc0368e7d19ca33a401780011cf500be0b68089000639dc0328e7f00da39f401785ef19ca33a404589a30002042c73a402f8112019473f80031cee00bc02395291ce9032e28481ca818b01b400187f10fd2234c8488ecd25de115a002c06d01123ba476d8e810a12056401c8004810f040c0a0806d00ca02240438eed1dd23a0401c829b0eca041c062883f012d031621b80891d02000c10a40878206000c0328089010e39fc21d80cb00da01940438ee70112510c73f4087810e17ac0368089018a39f425e806d01124c5473e40c5810e050432f8a1500da00e414d812d0546025c76084570fe2011c0624087820601b400180650112021c73e8309019705543c581c1020d021e25e85090282197c50a80650112021c1e282a700260ec401c829b054605543c58ed707b2041c05f858b022a415c0694087897a14240a0865f0bd6285404481491cea011c065802102ae052c73c8e711c760d1c07d82830592021c919858b03d6555a065c08919ce33946758ce9011605140818003038239c44e583f1114e20a4741857508c607940f48193019600044738e7a8293051403281550f16041c3f293df03165a94030805f016608ac21a963506e10506081806d000601940448ecd084e344473b82491d9e3b4425e8141054204b475d814502aa05640238107017e01e40c59057022a08ac05a414180da000c76684bd00ca3b3c2f580891cee1e2c001806d116504b628484bd0bd600e490c909109521fcc43c80970c1a1212081c10322d204860018065051e1dd2081c08900ca39fc0368e7d19ca33a400985ef000205b473d4001800e000424040ef8d465792036c195024215a4077812d0112000c73b801300da07e474180510892198c3938141029246bc53181030cf23a020a4c089000603bc73b806d0cc6065409084490026052457b91b30cf20fdc740965b0205052603687270112000c0778e7707fe100c1418aaa8283298457984031641040e04480ef032a04842b78e8300da004c73896550a1e229cab08e7b09360682077c06d051e0654b0c812080db0654090806501124c1c73f400380ca02240018e7f0876349c69581031dce065409080ef0ad223943ac827b1d4a404c036410380ca000c0448e7f087634a4692850902063bb425e81250aba3b8424d92a92975040e0328003020504fe40785ba820710ec16e80b302e6482402494b31dc21a04265855b10660532070c5770995000600081408007410c00140678d26133467194b3120e50fc12b894f0d66019a001c10305de062400180891cfa14240708e810dbe0b74a599209004202cc73d804902e6563a070c08901c2000c73e813f0e6239e4aff8e751342437a09fc5eb0112000c73e855d1041038608180030112410c73e8e830a12157c09f8e810bd61d4c32e8fdd0092018c0708e7a827f02248218e830e4e000c73e850919d6040c17781892966404c73d827b096e27342c585910e4639d2089c0910025040e04480d5802601940eb40058aba1d5a001c0052086000a04cc719076501b633d806c8007022400185431d05000e11e81351b1a02246758ce706e21a4c001812d01123a040ca812105f20a341448e7923da39d2001c0990006001204cc089233e0352001c23d026a1a040ca812105ba02cc0cf801102e60dfc0ca81210112052c2b596550eda229c45890a10fe651cc00191d719ce39e41c7837c80db065409080890d2602640818e7b1dc6082c0368a051dc901b6393865d00d9040e04c8103032a04842f7808920863a0409684b905f24d7c029828d0a0e39c473c819f2c5d040e04c8089099615bc06ad0431d0502666c68135047a01946938d2b06e206540448e7f01de423c4b888e5032209eca3a406582060194154811280cb044c04c802100ca0ec40448e75020609ec86d82ad01aa156c09f8ec10ade04d476389330e56596c00886c91b1104fe0328099004202244208e7482070264010806502060ec4089868d1bb613240448e7502aa34146838d091a06126c75f8e4711ca04942878f691d8200446c691af2cb60fac074410b92a239ea081c7330225035603282a9055a)) (q (ReplayFast.packedGroup 6 0x41c074c10301d1041e002958501c1040e0028101ac62559c00140f7800a423428493710aba559c25e88792106225c24d94ba81d3410c7a9404d800a01a405380ad00b608f41b8804d1cd2410c05c8d7a809b001402d823d00d2008c053876f015a0dc437486af0d42448402680e927be062c3a184df0036323ca10845f03ba5814b1940e98dde37842278ddf1bce19743e7404d809a016e002805f033202ba026c005014e02b411e912106e2001437480a700461dbc0349631000604442b680e9009a395c82180b91ac501360028ce30dde1d4c727804d096e139431e805a81d32d845ab8b630f1250b45b2406980d2029e00282d9033a02ca034c005004638fc86d806927be04040028069015e06649ef963101d20d7409186eb0dda3904399868d01a2000c07b80a71bfe2e0c0888634814f00140119631014d03de0028069015e06649ef963101d20d7409186e921e60b140118e4102f21ccc06880032c6a03dc083828504ee0abc08141078152356207bcdfb2ace37e2074c00501ee1a3403480af033208f47208733015a0dc484791cf21e60b149ef802321b60344b1880030aee440c074827b0206029e08396192b7e029a083d5bf08ad040e9b888810fae040c4158f56820700d4ab380cb1e86055c78f40f7800a01a40578199047a02b49ef802321b60abc4ec8576815b0bbc0c4406985de02b40c48068815b436c71f835d0d4202b40818733223e0044002801d06ba58c400780f7003658d407241038046040608085d52bda15da080c2ad10ba15da056c0050d56006c71f868d031658cc05682ad245e17549cc40ada4360012034c00500be006c86d868d047a0dc484791cf030a01a4533818b08ca050c09d84af0a32146c0ed91530c5221d43a386cd073901a6002868d00be08f41b8908f239e061400d802321b658c4001857722060c8c0568143027612bc28385190a360514034408b8046022a06ac111147d034e002849b0e09030e8219028816f410c80e40b5804601140454091949228fc1808a3a811b54dc002408bad8a0012036d0af0f9a0f72022c005008a022c1708517033e01b2045c67b000901b60bf819b0202050cb178932808b00140cf80b2806f521c002402f808a0a3c0614023800a067c00c8517003604d4b2f814302ca24ca00cc1090009004e00886b3044500460458005804636bc0118019002602440018011005e00140118019002600c403687e1110e462c85483a9032a0c32017c005004600640098031251601b43f08887231642a401b878d2da600ba036c0230032004c3f5887b28460c3c13d858b21a5001605b800500460064009806d05fa034c00180b522d20bd4149808d058d034e889800480db01b40114005804617fc6d78004816f390401140b580460064009920710fe438433980b4811b008c2f98195011a00640098673016e1c7c0af862c816f06540118019002600e4acb946b02b215742b38457063e24340e140b58ad20554b0c852b04f61c7c9d740a5893a000a011c0b5002605a40118429017210b405282d1298e064405b80f3000502de01180b50026029416894c70322444c719949905d65324218827b07020dea052c0b5002605a401184290ad202e4216803b0126000c05294c927c20dea049c2410425008e05a801302d202e401180b701260ea4069832c812702dc05a8013004602e42b480d5067a00ec88990df0006220c08887e7113e138483a809305f9035605b80b500260a5406980230022188c2d1841a81a7444c9b38002816f02d4009802302d202dc008832d0c464b1c2b4841b0eda116205bc1692226000c05b82cf298e532419380c5ab36043a05bd113000615a40888071016e531c9b88035113e220c27087e7006a4f648c580492a920b1a05bd371299221fc2289525083102d604880b522d1023628385090a1e11c404683f8814b05140aa80a4816b0a3c140842c814b4b1c009409389364922044cc8f123a06ea043c04b22d901b600c8112802300440099043000901960aa815a806f0ac40ca82ce805f115c0ca8326800b000c0028011002600bc01b8685097a1424018855d26e205d4a3588830bd21c7c3f9884a806f0044009803701220d241864037805e00dc0088013032a0194048819680cb4bec00140378022004c01b81951c824c1c17a40379c820c7a017c02f085a0044089402f8022004c00282810006004c01880930fda1ef43f887d704a643141838009032a4f642144011802200140118019000602e40b4842d08524dc4079888303221f9ca60918104820b42008c169000a008c00c8429000602e4216816f01e60642002c005002600641758003017205a419e832d0ad20444008802f29824d9c16d402f865a0cf4079841a802305a419680b9067a0064175814508b205bc287841b0e62110c8944005800a024419e4005a51a000e04480d5005e000c0028121010e0224032801102ca0afc5504021ad6211f48794011800a02fc04380112c72039c1988036802300bc001800500220094010815502420194044806c806f00140438011006e06740cc802f000600940108155017e048404580650112472403090f308fa01b60238432806f02fc05780b32a42003c02f8333086a58e405a402583825a940c5815d04564cda008c005005e0484036800300ca1bbc35586eb1a56) (q (ReplayFast.packedGroup 6 0x22411e91fb014e07840b98005009a436c2ad800d011e008cb18800301321ac4b24899c814f01343468a0d04f6051404cc8e50019021e0088005009a0344ae5872f0046022404c868d010e0bbc0c4823d21b625a437686a10d561abc37496350e8e447c28e8471016e038c0e881dd014d02de00880050046013404480992b961a3486d81df03aa029e50380b30c3a25da043c7330099020e0029631000600340d980310046012c9c8815b0fda05cc3de9543015d01360069043004600340438005014e020c22a8465001a053c0ca82ef0312013411e8e5712d1029e002819505de0624b188003001a00c40118db91b7636d47f581250112032c7f2823d2b22059c6b64083800a00340a7850f032a0bbc0c49631000600c4044823d009a395c9b893e32b2e25a48fd887911ca156c0b390a103ce06440b983c71231013600296310006003401880ca801b02e40028083009a0b74059817324120124068810529661a041bf800d047a008c7898d671e9e3c8c98084391ea9020e002804d2412017c16e80b3020a1a041bf802306aa0d5c034826d0ba60e3c05c80c2809b02e4002800d0046013478996310006143c9b8887f21c2020c9fd8f228107001400696310006008c789937110fe43846b58d67047a065404489691eaa059c92381510321013600280232c62000c0418195009a3c5479280f12ab9013604190db0ab61a340268005032a008cb1880032baa3c3c78f8807006a4f82026c083032a008c25c804d1a9204646a040538296014a026c011000a0bbc0c48083032a1a3486d8e3f009a04d4ae486910ed6008c04c8d8d0ab608f41b8908f239e029c3528747226a36aca9e40a7802206540b891b90d2204c42f480b7014e3c5c0298f26816f05c48dc92a5072a0ef478680d71e39029e49389bb03022f2a041c0050d1a008cb1880032baa020c053810301ed029e7a68f0f1e3e05ec05b4083800a58c4001808305de062434695d5047a008c0448969141a09ec1568109014e3d343589592814f001401196310006559c78883811ead020e00289f52ace358a006c00d01121a4c04140a381461e046454089938e0012041c0b9000a003426480a708ca0d741ad84cb0aea17fc082819505de062411e8023141a57548478101022a03bc35386b7010617f4044817f254a0e6c2e8897b02150456008800506ba132c2ba819521f212ac04492a50736174408540ef802200141ae84cb0aea065428e817f01de08dc2fe84df01121604952839b021750dc0b382c0814f00142ff800d020a0bbc0c48195047a008c4b486ab0d5a1abc28e80a68203003408281008213115cab38f42820b57e4002400d8d2600342654101800a008cb1880031e2e3d4cac58f5e818750f4084400d800a02e40808d8d026a15bc34982ef03120414085855b018617fc0119631000600d49b8888110fe234c8708115021e11ac78a80712be6003478691ed04dd045628791e5038a3c9a085c00505de062411e80232c62000c1b8963d13ea562c6b9404d800a0bbc0c481351b1a08f401180b3009a05cc08493012c7a4d146a44109800a43cc11e802306ba09941c7832302e256841394105800a04d46c6823d00460b741bf92090ba601341be95a108b605c413940b7816e3c3a080c005018602e40119631000603de788955f1e41030e00280230a5a030c031890706060414af040c3817203dc0618f1f02f602da07bc00501861444b1889830005030e00280b90046040478740b7a68a3c7a053c5fd02fd01a61ad92f280cf003c00d816527ad013600296310632259c1914023809a008c03480a70936019a056c3bd07aa0f6c1e48c6e80cf0014a1f96d100cd029e05c8005014e02b402686950046016c0349631000602dc0d989670246119c19182c5018603dcab38f55274201c4797818708ad03de7a881091e99030e98380b7809a1a5401180692a3e02da053c005009a008c02d8069014e08f4b18800301ee02e405b810b01864bec002963100060bbc0c48f551ac6440c1b8807104ca1bf4abc8456821700140348023009a02b407b80b9016e58c400181090216044eab38f5082170014b188003246e410c8404109800a58c4b008002816f042408180b71e3d0426084902281ef00140c586dc815b0014026869500b6029c11e82dd06fe02b488185d28187030c83e404d85de062402680050d020b7402d823d06fe029c1b8838f202602cc03480b90992132c160929d0b7a1c8a074c72b0e4e0642026c693000a58c402680b90046029c3b78069015a042c03a8003099203dc24d80e882170014008802300b601a405396310992132c18c857727be062c0ed801b016604f409d88c70216423c2ee86a10a960222085c005047a0c94ade950b069e323c1cd89688213410c79040c3a0863d32026c005021201340348023014e1dbc05696310006041c08580c3022615dca24939702f204542609022822b1d4c6648b5f02224072061c0050046041c084804d06ba01a4053876f015a030a085c0050046041c084804d06ba01a4053876f015a0454061c17d000a58c40018577018604442b6810b16be1df43c28b5d072a2d1a061c0c31e49045600280230cba044c2bb9397163a29240bc84f7162d044e002835d02f9042e0d981110ada15dc5ad4109800a008c03a80692c62000c07b84c90936) (ReplayFast.packedGroup 6 0xa08bc1170005047e08f800282a30974001414f84c2000a0a1c4a10005046e08d8002807b00f4001403f807e000a020c0410005015e02b800282670a0c9b040d183660342098c35703e504ae3428130824f0544237411d8ba205da06bc6d701ad041e046810680db02fc03640c38186086a012c025005d02b638f80ac82075a540c440eb832a069a03fc05700fd020602b808080fb015c03e40dda7420a242c881ed102200ec2f7923505ee028a05dc1950206043a051c01700060b140c5408b872204ba037c0470351005e0318005802e0014a6581690176156c00281692996005c05d94c900de022c2b785090a1e056a045c0052996532402190eb02d2005c05d806f0a0e0504aaa8079026a15dc42880c3011606ec64784c3043e028a061c22b00a902ee26584c70d1e00a42eb81bb026a030c1e5406f800a44240a2805f806a4f8a00bc0052212051401a86790996156c00b80bb0385005e00286790996010c87594c902d201ac09c80eb00de005c00d805f01ba0c640ef81e101c90376035800502d2532402190eb027203ac0378017003605e433c84cb0aee02c4a65818903f6037408e943902ea0394257834b22b5047602f801b031208641b8819d232605fc4984017815e068c00b40dd80de001433c84cb02d203ac2bb81390ab6010c8759109028a532401a806b0ec2037405780179f32554c00b80e481bb017c0d580b3031a02ee28393e280df02ec00280eb299258d409c86790996156c02190eb22120514a658169006a04340ef8315042a06742c5848510fe43842958005006a010c87581692996077c18a963502725324075810d042a06742c5848511061f9c87c91cb028244240e680b30c9e02c40c4837106e6012433c84cb0d86037423b85770ee607dc093863300f201bc49b866b11c644dc4169015048a089c59640bb800a442406e94cb21f211dca648127017503ae00286790996532ca64812700f205a48cf81bb0e9204d40068c8f01174a94095400d8a7e151c0c680b2800b0014077800d2ace03c2006c005032a03b404580450019022e002819501da022c006c1332aba04f2002c00d032a03ac0a1800502b6053c08e8195029a050c002820702b504760ca8143000a056c287803514ce1c340dd40eb801a00d4ab3811d000a032c0a78156801b08ec97d808f001a03aa11dd307024108e625792a325710036006814502da012a075d5670291018e03194ef01d508066d78002817b02f40014133836604cc0a5813c8337070c11a40bd8942066a05cc0b7020a08d40d1820b06da0d6405c80cd03a902ee095807880db006c05e8214801b0034100402f801a01b2012c00d005d0016002800d004901de0068077000900460068005002202ea11bc0110e31015602a800481d700340758004846b003438380048307060c00242319bd200120dac1b5000904c60088130835f00440d7422f80221a420d2c00d034a0012116c011046908ae008822e844b004411b417982f200120d3c00d034d049e0088126844727d40024221801a27ba10fc00d13e10876006956a8437004439741a9800a00340d442198f06001210bd337000908561818004842700342234211802217120f1c01103c504ce0068132821b0034086401f801a007a00bc011002d082e006916283f3003455e41f18022164a0f4c00d0a69079e008857a83cb003446d41e1801a240a0efc9630009075e008837683ab00442bc41ad835a00120e8d3df0009072e00889d283870ca40024079801a01e20e0c00d145d06ee0068c1a81f703ec00241a3ad6200120d0c00d2649067e6c68004833b085c002419bab6600120ccd43f0009065e98280048327003495d418d802212d20c5d15d0009061e00694dc830b087c0024181802212b20bfc011095505f69e0800482f7241c00240b1816200120bad1a7000905b68d7800482d700346e54167801a354a0afc00d1a9d05760068dce82b700347e8406180c2001202fc05f0009055e0068fce82ab003479e4153801a402a0a6c00d20bd05260069008828f00346aa4143801a38620a0c01108e1031e00880c6827f0034172413d801a3c2a09dc00d08d904d60068472825f003423a412d801a0afa094c00d0571048e00682ba82430034803411d801a384a08cc00d04d5015e02b8004822b0034819410b801a3fda016c011005902ce0598004815f02bc0024105a1e60012081c19f000904060c5800481ef068c00240f1801a3cea077c00d1e7103b60068f1a80c7018c00240d780221edc2a540a3814632c2068c00d08e6172c0a940cf800a09cc06f9553015d030e00880050e5e08d402a4021800a004401040b9800a003410e92e703e21c1a055c00501565ac406e92e6816f0014006814681570014008837100c2445c067847c814f405c076902881334074076901081130014030822d21e5021e006835906ca11d2041c011000a23dc05580b2809b0dbc1b481aa80470af4006c0050046020c0438195021e143c006804b009a436c2ad9631000600c49f140878106021c002804d21b6156cb188003001a00c4011810f0a1e012c9f14087800a0bbc0c4823d009a1a3471f8089010e0ab49178a0d0baa25a4318871f000a013486d855b2c62000c0068031004651ac3ac85091b65021e0438005009a1a342328a0d04f60d7417781892c36)))) (q (q (ReplayFast.packedGroup 6 0x1a672093c709363d6cae387271ebd0186b00801d8036007202ec0350ace51aa00dc0350036559c9b8888110fe234c870802f00ba284403a405d9eaa0a0c0ec402f8cf2299c0e1947d2d7a141c1f7855b28d616f402e401b890e00bcab380691eaa4dc4ac588811e22234c0e8810125de006c03080b308ae415c09f40698972559c9b885f110fa223c283850f02823c442fb81b480c7018c78f80452ace3c82031d3c71e4a0114b008f20808b004c0ca80691e4a00cc0878053006a005c03180451c823c6478f84b91351018e009819500d23c94019810f1e46562c0318f1e80d306540098033021e352401a93710a1e21fc87080691e4607148cf8f2680d3002c11796bd0be6156c095871f28d5017638f8084809f013c0e140458d0a196420f8f270e3e159c287946a806700dc0294013a51a005a005c05d008a05146d6800b0d6a1aa41aa80690996004c019806f032a15d40ed96d10dfe09d2037c35506c603fc521811122da3512009c33315ba0cc456783b707862bbc58881dd0f76004a034c009008a0514034916d1acd01a60c48dad00162c34331865f00ba01140a2803522da35bc6bb80cb233e357a02ec057007e0602022cdad06c20d5419880452d46038c0078047007e02bc03581d30312002c586805d151901166d6835506c60cc419b804480a3187c0a0404581c6039c07f803e805f044c7ab401d80c63d32009c35506be04ba004c0f3002600bc00c93711102220c3eb87e727b2002402495a90209004e00986790996156c079806302d200bc00e919f01ba00a4a6294c7028a040a014cffb2ace3ff200ec0130cf203cc0b4802f0272132c2ad94c5298e0514083801d002e198c08781450ab6143c037401d86f201ca009c043299605a4079809b0026007400b810500c2006c05990eb016e00bc028868f140a13240b180690356073407f843f123e00a4056817f08ee0392014d21d123d0076a65802f02d203cc00b809b028a004c0598173003a00a4022801907461cc4093915526a9011680b850f097204ca014c169065d00760b48063002602cc04d814501e6005c0178019203e285432f8ffb298e026480880bb25de57dc80d40138026026c00e84c90d1e196c0a294cb02d20cbc0b4806301e6005c0178019014e026425c86832afd004e04d801d09921a3c0098061043a056c05b80f302d203fc0b7821301a9007609c80b702d203cc0ad80ff0026018409f843d06be0da410e81a10136018c01794c7003a130c34785d70b8617342ed8029079602ac0398045018a22fc0468496803b531c05b816901e6056c07f801300c204fc21e821d003a026c0a2802f0996156c06681038206142402f410386f2115a066d4c7011a28143a4811d191e01cc062804582220112009c15b013643ac05b806302d202bc0d182350302245c008819304160db41198013004205bc09c80b9019a56dc2cb81af045608b42b790fd11fd03ce02b8157007a050c0d190cb0103082c040406f8d0627548a04045802e110c51f402f82d25324022802f2996064400c810f030a5652022c02f299606440798016805f532c01e90eb029e048a012c11f02a201f200cc27b293600640f482810261006601781e90032040c6b58045004a06540c18f551ad235947ad85f107ca000443c8f4f26e201040d4404583d200646b48d65005e03bc0228f131eb600dc2f88f55000201bc7a74045803215a40d98d6b005e07a413d80ef1e2601147aa805b0a12011c1a38e3b02ca02fc078803502aa105ca3540f180ae047c01040ef8a1e4d140a5817326b6015c0574019803200940ca82830bde062400b814702be059c0774019850617bc0c4814702be059c00b8057015e05cc9a28221003203be078800101dd04c600b814e821b103c07bd3c3046e08c207ac39b01fd036681693c7204102b61c5820d00d501c61ae80b100ae00fc08f80af00fa00bc096838b026204dc1e6405d86022bba029c0b5032a05c48dc805300ba01c40a18ba280e3015c46680ae80bb06548dc8071015a017400b40ada12e06548dc8f1d021e00d428780f527c61c7c39584230ab63c9c791822f0d124edc3e44071832a05c48dc805300e22cf4088810f006a143c9f18ba509ee13ec5d38cdd175501c60ca81712372014c0868ba1027603fc07b8b67015a01c40de856f175102b60b891b91e3a043c07a8ba501b202b209dc19502e246e41c68b9b02763c7408783cf01e904ee0ca80710ade15a45d4410d821a0552038c13504262e82029c195237205c4029810d026a04ec0aa856f00e204442b48b3e80e30654038413b832a015c01f81a3038204ec1c8807c80a7014c0ca817500ae02bc09e81731e3a4d14786413d832a015c0b891b9074602bc0ca8f15027a043c2b48443175e03ac1d34175832a01c400b8195237201720aac39301fd014e0ca805300e307f478e405d81e64d6c2878f0c80a715a40ca91b902e2014c02e8a610ade034202ec155002e0802029c195237217ac02e818901da04f40a3807900a601c425c80ef82320294077405d832a05d478e805d021d05d62f581751ab2355c78680530a1e12e49ad8f43014a04620bac569031d056e1ac8357027d053e020814f028602020abc0570209046602b803f015e041403fc0810c7e000a035c06b0231000e03f800281030204001407d80fa) (ReplayFast.packedGroup 6 0x504016c61709950006006801d04260d1c02394cb005a00dc0b291f300ea134400c9635007a1d9400680751af235d47ae85ef0002126c7a9403d801a01d40058199260e3d4cab3811880570034015402d801a007410994cb260e00ae0778f168053015c0558234803b000c00e83b5005200ac0078062805700a4946802a805308040a1800b010a00a40a7800b1b920462014c02902ae0b142f788048053007401680288057007400b802b01da00b601e881c80570ed40158153002e439c016402b801a005c0b5815d037602a434482cb01da13240a480a5024a048200ec01d002e080400b802b005b053c085402b82a601e439880a324a90076015801d005a012c028855b001202740228055008615bc0508ffc80ab0034816856f204901162848044809700ac0258051a51a018a025c01d005600b42ad80090386141c022c03500be0f54a354043806a156c2bb8045011a12649f0810e805b00b433c84ca805b00ac488801d001a40b49b888810996234c9778685205500ae220801d040200b40478057034602bc0ab812d005608d4105823300ae00fc01781cb0f52031c46683ba8057110400e8201005a023c096815902ae0b1401593cf0fe21f5c20e803f0162015c0d1805b0f52010c0f5932f1bc1010e02d8057016200fc3d48071004a448c0fa402d801200a60058d490179007600680731bae374c00e800f1e3a00a443981910596132422b80a5024a4042014c0dd029e3fe200ec01d001f02a4004400d801a00641008773001a0064007827b2582000c00b8051002e0034007802d000609ec021949b005211243b980b3009603545764043802e1dcc0068019001e09ec9608003008601460ef808700c204fc34282f080871dcc059800f000601b2016c00f001a09ec01690b3003100b6006859d0031003e0068019001e0802014c02901da0a1c0854029850209f478c400f801e000c0068017018a003c00b800d0ee60064059871f04f6002c01481a501a21d0401680430c2e0504283805c8087005c006801902fe1dcc05980031c82010c30d80510cea1ebc0ad808a80a3021c030809902c21782021c4c90ee602cc006827b001618ac0eb85d10da6032c33a402d8ce617cc10886530afe434a014c00d00321dcc00180590ad6005c22480030ee600a40ef8135010e01bc1c9807700ce08d2014c7730aee2bca007c00d003205fc001827b0ee643ac04f80a9001e02ec20483b5020a4a3c1df400d8006030c3b98029005a037c02a800d008644ec0bf87470d9a19d2021c0550ee60034028804301be01f400b822900f6132432585dd01aa0c043c88a9280fb015c0ab80e5015e323c079808080f7130c581868501d1014606f877300a1015606f87730aee020c028c07d009500b601480c30ee6014401685770ace01f403d801700aa2bca03dc7730aee01ec07283ca80fb44ec26540558ee6084c00e402d816a015402b8157007e02bc01680c1019a015c0d18157001604b4094813f041608bc1b6807d0b320322016c057015e00b4066c0eb025901563b9801701a20112028c02901860334028805501ae011400b84490625035e00b80d50892011206ac77315f61ddc0068afc80ab1dcc205840700aa06c43d780e304e60d6487c82050336073a02ac773019a0154203840b00a2067c3ca86750c4a035c0bf80e3229e03fc1cb86b900450156203840b033e002c37580d50e1601543a180b10ece1b5c36a83710046038c1cb86b880a31dcc006877301ca015c0578157033e002c02880f301ce03ae07596bc81cf00fc0738023004a065a079c3cb191e1504324814080a3039401f80510796020464740e580161ba405e408180ae068c0ab84c30101014602b80af0ee603942a08051044a0502073c6a10d561d0a072c143098d033606687730aee1e5402586cd03624a943d7840b07ea0d6c0718273042a135426f402d80ae00fc0168233046903363b9808280f703340ab406d8aee012e0258afd15f61de4579404b80962cec3c98b2280971dec3c38b208053030c3b9818703be04d40fc806f00c20794200839507260394025806d0ee615dc071802f24ee005c155807b0efe09042b681ad005101b60368cb481bf0adc004404b8ee6030c0c38061026a1004037839507260394298816d03be079404394cb04e6038c0178017055609040738a8101be1b6c14b804a81cf1dcc061818702da018409a840100de0e541c980e50a62532c0178017055609040ef81e504e6021c023804b81ce01ec025856b1e31039e05785410336008a072c00d00de0e4c1ca81f90aee243c53b40cd8ee615dc10d864d02861332061c0c3019a2ab2061c7730167020c006c0c3001a1d9c26581e70c9a153405940d581860034b5e40cd819a159c55240cd819a2a9c2618a9e819b1ddc3be878515562aa43da8a9c81970d741b4812e818b0a0403140bb880604d2056c11100c502ae11987a8814f0a04317409b81f203fa04cc39500dd022e26485dd123d02166f1811880df077c097406183be022a017c03f00f9000e0018201036605a401740038012000c0d9801900c101a600d829b00c345a400d4003828600fc08d8002805f005c00ec3490037011400b8063006a002c00d8223003a14242ae937128d621fc38f90e100c201a47a8817d016219e410b802f06b63d3c13185751255)) (q (ReplayFast.packedGroup 5 0x53a007d307000a000c007802c806f050c00540278ad2000200dc1730025005e00381a28027001c057400d800a055a003c057000b001c2ff8009001a00140138068801b005c00385ff00260024006820300c5003600385ff0012126c0ca95c70026121c01b8003000e018c006894923f9004e0d9849b01a6004c2bb84c680271a3caea4007800e004c00d8027822215a49b8887f110627943f3802727b205cc02480ae8037006c054801704fe000c9b88879030a0cba005c00b00fd003600680d8806f003403a40358016078a019c00b03a900c600681ba800300040e3402b801a3d72013c001039100460068f34801f00346f54007803245a400480070002006c7aa8561022207bc9b8817b10fe05cc4f281c8800f002400d803301de3c4a000c4410002001c00780108047009c06792bf0411007601f811701e10046347802d040207ea007c01d000e005c221800f260e014c0848569006a126c07e4007801a00ac1da80010d1e001c011873f007600dc22980310df2004201dc02b00021a3c003803d0076005c00e81b308820d0c2028709036e06fc1f4809b012100467208001059605e43478441041e51f400e8017123e002c0d986fd03fe174405b862901fe08e404881bf03721c241f480db002100de01b8016800f003400e802b000e0ed4000808900d61bf41a183970086114cb4040438056001c044806b072e0f4400e4023800e00ac000868f002e532c011403d802e0bec17f8a8e807728dc00b40238032008c51b402b800e0004347802d0402050c3769606800f00341a381f729960ed400e81b3000e053c056802b159a290407d80f5225e2c02015c00d003a06cca658007029e02b400b834703ee0ed400084410d1e00ac07d80f501fe097c018912f006f2a1c1808ad28063005c5488301166100ae0068a3d012244bc2ee8a4a802b015c057836d2c6a08d48f9919f0099001e0a7801d27221fb43de803100ca05ccaa180ae8003003400e82132996005400081bb001600f46bc8d751e6a024c01d8119014a00ac2408f53006e001c03a403da60e0072016c00b0179005600693071af5000601e801d042600041a38441008a00b401e8001003a084c00581b300860054310851301c100561598347008e002c9e1801521a602e2021c2b3068e011c00584410386010a016c03d003a084c00082b3068e011c0058441005a013c0228205008707c402193c3017101161598044805b00f400e821300020acc1a38441005a01162ce810c805b0074000803d21f2472c0a081b30aee00b2021c2b3068e237c20681f101ed00f6000801d042606cc220803702ca47cc2bb88df040a) (q (ReplayFast.packedGroup 3 0xfc3d4848f002200ac00380050006005c009803f0f5202fc00e8021005e4f5c01140018012002c01e801300064f3c3f790e10002491cb6790230b223ff2004c003007a0024005801b00324f3c3f789e5004e029a00cc03d0032002c01e80130072025c3f790e1248e5b3c08a8591029900ae02d8010802702d4008c00f002600140a195c7085e013401640018016006c2b480010129002e002800b028610bc007400b8012002c0028013001a358c01b8005007d002601e80088017001401f8143001a0014009800b0dde088cb1a8c98800344ac000400f8076003c018803d001200ac4d18010807b0014100403b800a) (ReplayFast.packedGroup 1 0x2e00ac008800d000a00f4001800f0002010405f8025006600d435086ab0dd200a400a874b0cfa007c3e24001800205140028011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33543 : (runProg 6 (evenMask 217) (s33543,get4 s33543 0) p33543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h44 h46 h72 h74 h85 h98 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u110 := (R u46 Z2329 46)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s33543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3403,Z7409,(R u1 Z3 1)⟩,⟨Z904,(R Z4616 u42 42),Z904,Z904⟩,⟨Z1541,Z5371,Z1541,Z1541⟩,⟨Z2755,Z6393,Z2755,Z2755⟩⟩,⟨⟨(R Z190 u72 72),Z3639,Z7794,(R Z190 u72 72)⟩,⟨(R u21 Z1098 21),(R (R Z4783 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R Z5663 u36 36) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u104 Z2895 104),Z6729,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u91 Z554 91),Z3866,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1219,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1219,Z1219⟩,⟨(R u44 (R Z2246 u42 42) 44),Z5972,(R u44 (R Z2246 u42 42) 44),(R u44 (R Z2246 u42 42) 44)⟩,⟨Z3105,Z6898,Z3105,Z3105⟩⟩,⟨⟨Z737,Z4206,Z737,Z737⟩,⟨(R u27 Z1401 27),Z5089,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2519 121),Z6110,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3271,Z7083,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,Z7460,(R u65 Z28 65)⟩,⟨Z935,Z4700,Z935,Z935⟩,⟨(R u27 Z1564 27),(R Z5445 u42 42),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2790,Z6486,Z2790,Z2790⟩⟩,⟨⟨Z300,Z3727,Z300,Z300⟩,⟨Z1114,(R (R (R Z4804 u8 8) u42 42) u72 72),Z1114,Z1114⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R Z5759 u36 36) u42 42),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u121 Z2930 121),Z6770,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z608,(R (R Z3978 u8 8) u72 72),Z608,Z608⟩,⟨(R Z1251 u72 72),(R (R Z4887 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u46 Z2345 46),Z6010,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u46 Z3166 46),Z6941,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z766,Z4312,Z766,Z766⟩,⟨(R u21 Z1449 21),Z5127,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2585,Z6236,Z2585,Z2585⟩,⟨Z3291,Z7126,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3539,Z7520,(R u65 Z64 65)⟩,⟨Z1001,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1001,Z1001⟩,⟨Z1606,Z5518,Z1606,Z1606⟩,⟨Z2829,Z6530,Z2829,Z2829⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3776,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1146 u85 85),(R (R Z4822 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1974 37),(R Z5813 u42 42),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2947 57),Z6801,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z669,(R (R (R Z4010 u8 8) u36 36) u72 72),Z669,Z669⟩,⟨(R Z1331 u10 10),(R Z4957 u42 42),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2412,Z6040,Z2412,Z2412⟩,⟨Z3202,Z6981,Z3202,Z3202⟩⟩,⟨⟨Z793,Z4444,Z793,Z793⟩,⟨Z1506,Z5171,Z1506,Z1506⟩,⟨(R u116 Z2678 116),Z6288,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3310,Z7304,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,Z7680,(R u65 Z126 65)⟩,⟨(R u116 Z1031 116),(R (R Z4761 u8 8) u72 72),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1647,(R Z5555 u42 42),Z1647,Z1647⟩,⟨Z2868,Z6702,Z2868,Z2868⟩⟩,⟨⟨(R u74 Z507 74),Z3826,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1194,(R (R Z4843 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2170,Z5918,Z2170,Z2170⟩,⟨Z2998,Z6853,Z2998,Z2998⟩⟩,⟨⟨Z700,(R (R Z4044 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1384 91),Z5053,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 Z2439 46),Z6083,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3246,Z7053,Z3246,Z3246⟩⟩,⟨⟨(R Z824 u72 72),Z4542,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1523,Z5251,Z1523,Z1523⟩,⟨(R u116 Z2695 116),Z6338,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3352,Z7352,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3445,Z7429,(R u1 Z10 1)⟩,⟨Z911,Z4648,Z911,Z911⟩,⟨Z1545,(R Z5386 u42 42),Z1545,Z1545⟩,⟨Z2766,Z6449,Z2766,Z2766⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3645,Z7847,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1102 21),(R (R Z4787 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z5713 u36 36),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u104 Z2899 104),Z6734,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z560,Z3875,Z560,Z560⟩,⟨(R Z1227 u8 8),(R (R (R Z4870 u8 8) u42 42) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z5976,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u57 Z3118 57),Z6918,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z751,Z4222,Z751,Z751⟩,⟨(R u91 Z1421 91),Z5097,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2537,Z6121,Z2537,Z2537⟩,⟨Z3275,Z7092,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3508,Z7486,(R u65 Z32 65)⟩,⟨(R u27 Z954 27),Z4714,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1571 27),(R Z5473 u42 42),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2800 u102 102),Z6497,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3743,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1134,(R (R Z4810 u8 8) u72 72),Z1134,Z1134⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z5783 u36 36),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u121 Z2934 121),Z6778,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z624,(R (R Z3986 u8 8) u72 72),Z624,Z624⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4892 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 (R (R Z2354 u38 38) u42 42) 46),Z6019,(R u46 (R (R Z2354 u38 38) u42 42) 46),(R u46 (R (R Z2354 u38 38) u42 42) 46)⟩,⟨Z3173,Z6947,Z3173,Z3173⟩⟩,⟨⟨Z772,(R Z4332 u36 36),Z772,Z772⟩,⟨Z1483,Z5131,Z1483,Z1483⟩,⟨Z2613,Z6248,Z2613,Z2613⟩,⟨Z3296,Z7143,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z88,Z3551,Z7558,Z88⟩,⟨(R Z1014 u52 52),(R (R Z4747 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1626,Z5529,Z1626,Z1626⟩,⟨Z2836,Z6590,Z2836,Z2836⟩⟩,⟨⟨(R u74 Z488 74),Z3789,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u21 Z1152 21),(R (R Z4826 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z5822,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2953 57),Z6818,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z674,(R (R Z4018 u8 8) u72 72),Z674,Z674⟩,⟨(R u74 Z1352 74),(R Z5013 u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2420,Z6044,Z2420,Z2420⟩,⟨(R Z3208 u110 110),Z6990,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z802 u8 8),Z4460,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1510,Z5185,Z1510,Z1510⟩,⟨(R u116 Z2683 116),Z6296,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3314,Z7315,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z139,Z3603,Z7700,Z139⟩,⟨(R u116 Z1035 116),(R (R Z4767 u8 8) u72 72),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1651,Z5578,Z1651,Z1651⟩,⟨(R (R Z2882 u40 40) u52 52),Z6708,(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩⟩,⟨⟨(R u74 Z511 74),Z3832,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1198 u85 85),(R (R Z4847 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2207,Z5955,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6876,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4078,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1389 91),Z5065,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R u44 Z2448 44) 46),Z6091,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,⟨Z3258,Z7059,Z3258,Z3258⟩⟩,⟨⟨(R Z829 u72 72),Z4550,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1528,Z5327,Z1528,Z1528⟩,⟨Z2700,Z6345,Z2700,Z2700⟩,⟨Z3372,Z7369,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z7435,(R u65 Z20 65)⟩,⟨Z924,Z4666,Z924,Z924⟩,⟨Z1549,Z5416,Z1549,Z1549⟩,⟨(R Z2776 u38 38),Z6458,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3663,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1106,(R (R Z4796 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1811,Z5748,Z1811,Z1811⟩,⟨(R u116 Z2903 116),Z6743,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u44 Z583 44),Z3881,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1232,(R (R (R Z4874 u8 8) u42 42) u72 72),Z1232,Z1232⟩,⟨(R u37 Z2291 37),Z5984,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3138 121),Z6927,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z755,Z4246,Z755,Z755⟩,⟨(R u91 Z1425 91),Z5101,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u34 Z2560 34),Z6133,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3279,Z7109,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3515,Z7503,(R u1 Z36 1)⟩,⟨(R u91 Z971 91),Z4724,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1585 91),(R Z5479 u42 42),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2805 u102 102),Z6516,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3749,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1138,(R (R Z4814 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u101 Z1902 101),(R Z5788 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2939 121),Z6784,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z3994 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4898 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2389,Z6024,Z2389,Z2389⟩,⟨(R u46 Z3178 46),Z6956,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z776,Z4352,Z776,Z776⟩,⟨(R Z1498 u85 85),Z5146,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u116 Z2626 116),Z6274,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3300,Z7166,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,Z7634,(R u1 Z101 1)⟩,⟨Z1021,(R (R Z4751 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1635,Z5535,Z1635,Z1635⟩,⟨Z2847,Z6598,Z2847,Z2847⟩⟩,⟨⟨(R u74 Z496 74),Z3814,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1167,(R (R Z4833 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u121 Z2093 121),Z5871,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2975 121),Z6827,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u46 Z681 46),(R (R Z4028 u8 8) u72 72),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1368 27),(R Z5025 u42 42),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2429 u103 103),Z6054,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3213,Z7007,Z3213,Z3213⟩⟩,⟨⟨Z807,(R Z4516 u36 36),Z807,Z807⟩,⟨Z1514,Z5190,Z1514,Z1514⟩,⟨(R u116 Z2687 116),Z6304,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3321,Z7338,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3615,Z7724,(R Z165 u36 36)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4772 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1655,Z5596,Z1655,Z1655⟩,⟨Z2887,Z6715,Z2887,Z2887⟩⟩,⟨⟨(R u27 Z524 27),Z3841,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1202,(R (R Z4851 u8 8) u72 72),Z1202,Z1202⟩,⟨(R Z2221 u108 108),Z5959,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3052,Z6883,Z3052,Z3052⟩⟩,⟨⟨(R Z721 u110 110),Z4112,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1393 91),Z5073,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u104 Z2470 104),Z6095,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3263,Z7068,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z859 65),(R Z4576 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1533,Z5338,Z1533,Z1533⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6355,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3378,Z7395,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3469,Z7443,(R u65 Z24 65)⟩,⟨Z931,Z4680,Z931,Z931⟩,⟨Z1553,Z5431,Z1553,Z1553⟩,⟨Z2783,Z6476,Z2783,Z2783⟩⟩,⟨⟨(R Z294 u72 72),Z3670,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1110,(R (R Z4800 u8 8) u72 72),Z1110,Z1110⟩,⟨(R Z1817 u103 103),(R (R Z5753 u36 36) u42 42),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2916 57),Z6764,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z596,Z3886,Z596,Z596⟩,⟨Z1245,(R (R Z4881 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u101 Z2320 101),Z5993,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3149 121),Z6932,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z761,Z4264,Z761,Z761⟩,⟨(R u91 Z1429 91),Z5112,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2574,Z6166,Z2574,Z2574⟩,⟨Z3283,Z7117,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3522,Z7511,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u91 Z980 91),Z4732,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1592 91),Z5493,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2815,Z6524,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z424 1),Z3754,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1142 u85 85),(R (R Z4818 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1970 37),(R Z5808 u42 42),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2943 121),Z6792,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z648,(R (R Z4002 u8 8) u72 72),Z648,Z648⟩,⟨Z1307,(R (R Z4902 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2404,Z6030,Z2404,Z2404⟩,⟨Z3193,Z6973,Z3193,Z3193⟩⟩,⟨⟨Z783,(R Z4384 u36 36),Z783,Z783⟩,⟨Z1502,(R Z5161 u42 42),Z1502,Z1502⟩,⟨Z2646,Z6283,Z2646,Z2646⟩,⟨Z3305,Z7295,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,Z7657,(R u65 Z116 65)⟩,⟨Z1027,(R (R Z4756 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1642,(R (R Z5542 u36 36) u42 42),Z1642,Z1642⟩,⟨(R Z2857 u103 103),Z6681,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u74 Z501 74),Z3822,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1182,(R (R Z4837 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u121 Z2106 121),Z5894,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2979 121),Z6836,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u46 Z691 46),(R (R Z4036 u8 8) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1380 91),Z5032,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2434 u103 103),Z6060,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3234,Z7030,Z3234,Z3234⟩⟩,⟨⟨Z815,Z4532,Z815,Z815⟩,⟨Z1518,Z5214,Z1518,Z1518⟩,⟨(R u116 Z2691 116),Z6308,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3327,Z7344,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z177,Z3632,Z7731,Z177⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4776 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5609 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 (R u104 Z2891 104) 116),Z6720,(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3860,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1210,(R (R Z4856 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u44 Z2233 44),Z5967,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u116 Z3089 116),Z6889,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z727,(R Z4154 u42 42),Z727,Z727⟩,⟨(R u27 Z1397 27),Z5084,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u57 Z2490 57),Z6099,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3267,Z7077,Z3267,Z3267⟩⟩,⟨⟨Z894,(R Z4592 u42 42),Z894,Z894⟩,⟨Z1537,Z5352,Z1537,Z1537⟩,⟨(R u101 Z2738 101),Z6368,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3385,Z7400,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3410,Z7410,(R u1 Z5 1)⟩,⟨Z906,(R Z4620 u42 42),Z906,Z906⟩,⟨Z1542,Z5372,Z1542,Z1542⟩,⟨Z2758,Z6394,Z2758,Z2758⟩⟩,⟨⟨Z191,Z3641,Z7795,Z191⟩,⟨(R u21 Z1099 21),(R (R Z4784 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z5676 u42 42),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u116 Z2896 116),Z6730,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3868,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1223,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1223,Z1223⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5973,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z3106 57),Z6899,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z739,Z4210,Z739,Z739⟩,⟨(R u27 Z1402 27),Z5090,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2523 121),Z6112,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3272,Z7084,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,Z7480,(R u65 Z29 65)⟩,⟨Z936,Z4708,Z936,Z936⟩,⟨(R u27 Z1565 27),Z5452,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2792,Z6489,Z2792,Z2792⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3729,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1115,(R (R Z4805 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u37 Z1879 37),(R Z5770 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2931 121),Z6774,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z3980 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1252 u72 72),(R (R Z4888 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u46 (R (R Z2350 u38 38) u42 42) 46),Z6012,(R u46 (R (R Z2350 u38 38) u42 42) 46),(R u46 (R (R Z2350 u38 38) u42 42) 46)⟩,⟨(R u46 Z3168 46),Z6943,(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨Z768,Z4320,Z768,Z768⟩,⟨(R u21 Z1455 21),(R Z5128 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2592 u98 98),Z6237,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3292,Z7127,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3545,Z7521,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1003,(R (R (R Z4742 u8 8) u42 42) u72 72),Z1003,Z1003⟩,⟨Z1620,Z5519,Z1620,Z1620⟩,⟨Z2830,Z6531,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z443 65),Z3780,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1147,(R (R Z4823 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u104 Z2054 104),(R Z5814 u42 42),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u57 Z2948 57),Z6803,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z670,(R (R (R Z4012 u8 8) u36 36) u72 72),Z670,Z670⟩,⟨(R u74 Z1345 74),Z4988,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2414,Z6041,Z2414,Z2414⟩,⟨(R Z3205 u110 110),Z6983,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z796,Z4448,Z796,Z796⟩,⟨Z1507,Z5177,Z1507,Z1507⟩,⟨(R u116 Z2679 116),Z6293,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3311,Z7305,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,Z7681,(R u65 Z127 65)⟩,⟨Z1032,(R (R Z4764 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1648,(R Z5556 u42 42),Z1648,Z1648⟩,⟨Z2874,Z6704,Z2874,Z2874⟩⟩,⟨⟨(R u74 Z508 74),Z3828,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1195 u85 85),(R (R Z4844 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2172 44),Z5946,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6854,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4046 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1385 91),Z5055,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2441 44),Z6084,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3247,Z7054,Z3247,Z3247⟩⟩,⟨⟨(R Z825 u72 72),Z4544,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1524,(R Z5281 u42 42),Z1524,Z1524⟩,⟨(R u116 Z2696 116),Z6340,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3353,Z7365,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,Z7431,(R u1 Z15 1)⟩,⟨Z914,Z4660,Z914,Z914⟩,⟨Z1546,(R Z5387 u42 42),Z1546,Z1546⟩,⟨Z2768,Z6450,Z2768,Z2768⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3647,Z7848,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1103 21),(R (R Z4788 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z5715 u36 36),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2900,Z6736,Z2900,Z2900⟩⟩,⟨⟨Z565,Z3876,Z565,Z565⟩,⟨Z1228,(R (R (R Z4871 u8 8) u42 42) u72 72),Z1228,Z1228⟩,⟨(R u46 (R u37 Z2281 37) 46),Z5981,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u121 Z3132 121),Z6920,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z752,Z4226,Z752,Z752⟩,⟨(R u91 Z1422 91),Z5098,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2541,Z6122,Z2541,Z2541⟩,⟨Z3276,Z7093,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3509,Z7487,(R u65 Z33 65)⟩,⟨(R u91 Z964 91),Z4716,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1572 27),(R Z5474 u42 42),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2802 u102 102),Z6513,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z326 u5 5),Z3745,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1135,(R (R Z4811 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1898 101),(R Z5784 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2935 121),Z6779,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z637,(R (R Z3988 u8 8) u72 72),Z637,Z637⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4893 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 (R (R Z2355 u38 38) u42 42) 46),Z6020,(R u46 (R (R Z2355 u38 38) u42 42) 46),(R u46 (R (R Z2355 u38 38) u42 42) 46)⟩,⟨(R u46 Z3174 46),Z6948,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z773,(R Z4336 u42 42),Z773,Z773⟩,⟨(R Z1494 u85 85),Z5135,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2616 u52 52),Z6249,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3297,Z7144,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,Z7559,(R u1 Z89 1)⟩,⟨Z1016,(R (R Z4748 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1628,Z5530,Z1628,Z1628⟩,⟨Z2837,Z6593,Z2837,Z2837⟩⟩,⟨⟨(R u74 Z489 74),Z3810,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1158,(R (R Z4827 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z5834,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2955 57),Z6820,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u46 Z675 46),(R (R Z4020 u8 8) u72 72),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u74 Z1353 74),(R Z5019 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2421,Z6046,Z2421,Z2421⟩,⟨(R Z3209 u110 110),Z6991,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z803 u8 8),Z4468,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1511,Z5187,Z1511,Z1511⟩,⟨(R u116 Z2684 116),Z6301,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3315,Z7317,Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z141,Z3604,Z7702,Z141⟩,⟨Z1036,(R (R Z4768 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1652,Z5579,Z1652,Z1652⟩,⟨(R (R Z2884 u40 40) u52 52),Z6709,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨Z512,Z3835,Z512,Z512⟩,⟨Z1199,(R (R Z4848 u8 8) u72 72),Z1199,Z1199⟩,⟨(R Z2217 u108 108),Z5956,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6877,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4090,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1390 91),Z5066,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 Z2451 46),Z6092,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3259,Z7063,Z3259,Z3259⟩⟩,⟨⟨Z830,(R (R Z4554 u36 36) u42 42),Z830,Z830⟩,⟨Z1529,Z5329,Z1529,Z1529⟩,⟨(R u37 Z2703 37),Z6348,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3373,Z7389,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,Z7439,(R u65 Z21 65)⟩,⟨Z926,Z4668,Z926,Z926⟩,⟨Z1550,(R Z5421 u36 36),Z1550,Z1550⟩,⟨(R Z2777 u38 38),Z6460,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3665,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1107,(R (R Z4797 u8 8) u72 72),Z1107,Z1107⟩,⟨(R Z1812 u103 103),Z5750,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u116 (R u104 Z2904 104) 116),Z6745,(R u116 (R u104 Z2904 104) 116),(R u116 (R u104 Z2904 104) 116)⟩⟩,⟨⟨(R u44 Z585 44),Z3882,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1236,(R (R (R Z4875 u8 8) u42 42) u72 72),Z1236,Z1236⟩,⟨(R u101 Z2313 101),Z5985,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3142 121),Z6929,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z758,Z4250,Z758,Z758⟩,⟨(R u91 Z1426 91),Z5104,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2563 u52 52),Z6158,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3280,Z7113,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,Z7507,(R u1 Z38 1)⟩,⟨(R u91 Z973 91),Z4726,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1586 91),(R Z5480 u42 42),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2806,Z6521,Z2806,Z2806⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3750,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1139,(R (R Z4815 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u101 Z1903 101),(R Z5789 u42 42),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2940 121),Z6788,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z3996 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4899 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2392,Z6026,Z2392,Z2392⟩,⟨Z3180,Z6957,Z3180,Z3180⟩⟩,⟨⟨Z777,Z4356,Z777,Z777⟩,⟨(R Z1499 u85 85),(R (R Z5148 u36 36) u42 42),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u116 Z2627 116),Z6276,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3302,Z7170,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,Z7638,(R u1 Z103 1)⟩,⟨(R u116 Z1022 116),(R (R Z4752 u8 8) u72 72),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1636,Z5537,Z1636,Z1636⟩,⟨(R Z2853 u103 103),Z6600,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u74 Z497 74),Z3816,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1173,(R (R Z4834 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u121 Z2096 121),Z5874,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2976 121),Z6828,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z685,(R (R Z4030 u8 8) u72 72),Z685,Z685⟩,⟨(R u27 Z1377 27),(R Z5026 u42 42),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2430 u103 103),Z6055,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3219,Z7008,Z3219,Z3219⟩⟩,⟨⟨Z809,Z4522,Z809,Z809⟩,⟨Z1515,Z5191,Z1515,Z1515⟩,⟨(R u116 Z2688 116),Z6305,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3322,Z7340,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3616,Z7725,(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4773 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1656,Z5605,Z1656,Z1656⟩,⟨(R u104 Z2888 104),Z6716,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u27 Z528 27),Z3854,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1205,(R (R Z4852 u8 8) u72 72),Z1205,Z1205⟩,⟨Z2222,Z5960,Z2222,Z2222⟩,⟨(R u44 Z3064 44),Z6885,(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨Z724,Z4114,Z724,Z724⟩,⟨Z1394,Z5074,Z1394,Z1394⟩,⟨Z2471,Z6096,Z2471,Z2471⟩,⟨Z3264,Z7070,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z866 65),(R Z4580 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1534,Z5340,Z1534,Z1534⟩,⟨(R u101 Z2729 101),Z6357,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3380,Z7396,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,Z7456,(R u65 Z25 65)⟩,⟨Z932,Z4684,Z932,Z932⟩,⟨(R u27 Z1554 27),Z5432,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2784,Z6482,Z2784,Z2784⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3697,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1111,(R (R Z4801 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u116 (R u104 Z1850 104) 116),(R (R Z5754 u36 36) u42 42),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u57 Z2918 57),Z6765,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 Z602 74),Z3891,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1248 u72 72),(R (R Z4882 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2322 101),Z5994,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3150 121),Z6934,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z763,Z4272,Z763,Z763⟩,⟨(R u91 Z1430 91),Z5115,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u116 Z2578 116),Z6233,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3284,Z7119,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3524,Z7513,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u91 Z982 91),(R (R Z4735 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1596 91),Z5509,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2819,Z6525,Z2819,Z2819⟩⟩,⟨⟨(R Z429 u10 10),Z3756,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1143 u85 85),(R (R Z4819 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1971 37),(R Z5809 u42 42),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2944 121),Z6794,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z665,(R (R Z4004 u8 8) u72 72),Z665,Z665⟩,⟨(R Z1328 u10 10),(R (R Z4903 u8 8) u72 72),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2406,Z6031,Z2406,Z2406⟩,⟨Z3195,Z6977,Z3195,Z3195⟩⟩,⟨⟨Z784,(R Z4388 u42 42),Z784,Z784⟩,⟨Z1503,(R Z5162 u42 42),Z1503,Z1503⟩,⟨(R u116 Z2674 116),Z6284,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3306,Z7296,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z7658,(R u65 Z117 65)⟩,⟨(R u116 Z1028 116),(R (R Z4757 u8 8) u72 72),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1643,(R Z5547 u36 36),Z1643,Z1643⟩,⟨Z2859,Z6682,Z2859,Z2859⟩⟩,⟨⟨(R u74 Z503 74),Z3823,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1183,(R (R Z4838 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u121 Z2109 121),Z5898,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2980 121),Z6837,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z4038 u8 8) u72 72),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u91 Z1381 91),Z5038,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2435,Z6066,Z2435,Z2435⟩,⟨Z3236,Z7034,Z3236,Z3236⟩⟩,⟨⟨Z816,Z4536,Z816,Z816⟩,⟨Z1519,Z5215,Z1519,Z1519⟩,⟨(R u116 Z2692 116),Z6313,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3339,Z7348,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z187,Z3633,Z7732,Z187⟩,⟨Z1095,(R (R Z4777 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5660,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2892 116),Z6722,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3861,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1212,(R (R Z4857 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u44 Z2242 44),Z5969,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u116 Z3093 116),Z6890,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z728,(R Z4156 u42 42),Z728,Z728⟩,⟨(R u27 Z1398 27),Z5086,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u57 Z2493 57),Z6100,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3268,Z7079,Z3268,Z3268⟩⟩,⟨⟨Z896,(R Z4608 u42 42),Z896,Z896⟩,⟨Z1538,(R Z5354 u42 42),Z1538,Z1538⟩,⟨(R u101 Z2740 101),Z6384,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3386,Z7402,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,Z7423,(R u1 Z6 1)⟩,⟨Z908,Z4622,Z908,Z908⟩,⟨Z1543,(R Z5374 u36 36),Z1543,Z1543⟩,⟨Z2762,Z6398,Z2762,Z2762⟩⟩,⟨⟨(R Z192 u72 72),Z3642,Z7796,(R Z192 u72 72)⟩,⟨(R u21 Z1100 21),(R (R Z4785 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R Z5677 u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨(R u116 (R u104 Z2897 104) 116),Z6732,(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3873,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1224 u8 8),(R (R (R Z4868 u8 8) u42 42) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 (R (R Z2249 u36 36) u42 42) 44),Z5974,(R u44 (R (R Z2249 u36 36) u42 42) 44),(R u44 (R (R Z2249 u36 36) u42 42) 44)⟩,⟨(R u57 Z3110 57),Z6900,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z742,(R Z4214 u36 36),Z742,Z742⟩,⟨(R u27 Z1403 27),Z5091,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2529 121),Z6113,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3273,Z7086,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,Z7481,(R u65 Z30 65)⟩,⟨(R u27 Z941 27),Z4710,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1566 27),Z5462,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2794,Z6490,Z2794,Z2794⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3732,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1132,(R (R Z4806 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u37 Z1880 37),(R Z5772 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2932 121),Z6776,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,(R (R Z3982 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1253 u72 72),(R (R Z4889 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u46 (R (R Z2351 u38 38) u42 42) 46),Z6017,(R u46 (R (R Z2351 u38 38) u42 42) 46),(R u46 (R (R Z2351 u38 38) u42 42) 46)⟩,⟨(R u46 Z3170 46),Z6944,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨Z770,Z4324,Z770,Z770⟩,⟨Z1470,(R Z5129 u42 42),Z1470,Z1470⟩,⟨Z2594,Z6245,Z2594,Z2594⟩,⟨Z3293,Z7140,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,Z7537,(R u65 Z67 65)⟩,⟨(R Z1011 u52 52),(R (R Z4744 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1621,Z5521,Z1621,Z1621⟩,⟨Z2831,Z6532,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z450 65),Z3786,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1148,(R (R Z4824 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),(R Z5815 u42 42),(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u57 Z2950 57),Z6804,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z671,(R (R (R Z4014 u8 8) u42 42) u72 72),Z671,Z671⟩,⟨(R u74 Z1347 74),(R Z5003 u42 42),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2415,Z6042,Z2415,Z2415⟩,⟨Z3206,Z6987,Z3206,Z3206⟩⟩,⟨⟨(R Z799 u8 8),Z4452,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1508,Z5183,Z1508,Z1508⟩,⟨(R u116 Z2680 116),Z6294,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3312,Z7306,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3598,Z7685,(R u65 Z129 65)⟩,⟨(R u116 Z1033 116),(R (R Z4765 u8 8) u72 72),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1649,Z5568,Z1649,Z1649⟩,⟨(R (R Z2880 u40 40) u52 52),Z6706,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R u74 Z509 74),Z3829,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1196 u85 85),(R (R Z4845 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2175 44),Z5953,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6855,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4048 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1387 91),Z5056,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2442 44),Z6089,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3251,Z7056,Z3251,Z3251⟩⟩,⟨⟨(R Z827 u72 72),Z4546,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1525,(R Z5283 u42 42),Z1525,Z1525⟩,⟨(R u116 Z2698 116),Z6341,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3355,Z7367,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3447,Z7432,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z920,Z4662,Z920,Z920⟩,⟨Z1547,(R Z5388 u42 42),Z1547,Z1547⟩,⟨Z2771,Z6452,Z2771,Z2771⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3651,Z7852,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1104 21),(R (R (R Z4790 u8 8) u42 42) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z1788 u33 33) u36 36),Z5746,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u104 Z2901 104),Z6737,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z570,Z3877,Z570,Z570⟩,⟨Z1229,(R (R (R Z4872 u8 8) u42 42) u72 72),Z1229,Z1229⟩,⟨(R u46 (R u37 Z2284 37) 46),Z5982,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u121 Z3136 121),Z6921,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z753,Z4238,Z753,Z753⟩,⟨(R u91 Z1423 91),Z5099,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u34 Z2547 34),Z6125,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3277,Z7094,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,Z7488,(R u65 Z34 65)⟩,⟨(R u91 Z967 91),Z4720,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1580 91),(R Z5476 u42 42),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2803 u102 102),Z6514,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z343,Z3746,Z343,Z343⟩,⟨Z1136,(R (R Z4812 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1899 101),(R Z5785 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2936 121),Z6781,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3990 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4895 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2382,Z6021,Z2382,Z2382⟩,⟨(R u46 Z3175 46),Z6950,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z774,Z4344,Z774,Z774⟩,⟨(R Z1495 u85 85),Z5136,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2618 u52 52),Z6252,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3298,Z7164,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,Z7560,(R u1 Z92 1)⟩,⟨Z1018,(R (R Z4749 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1631,(R Z5532 u36 36),Z1631,Z1631⟩,⟨Z2841,Z6594,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z491 74),Z3811,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u21 Z1160 21),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5869,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2973 121),Z6824,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z679,(R (R Z4022 u8 8) u72 72),Z679,Z679⟩,⟨Z1355,(R Z5021 u42 42),Z1355,Z1355⟩,⟨Z2424,Z6048,Z2424,Z2424⟩,⟨(R Z3210 u110 110),Z7004,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z804,Z4512,Z804,Z804⟩,⟨Z1512,Z5188,Z1512,Z1512⟩,⟨(R u116 Z2685 116),Z6302,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3316,Z7332,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3613,Z7703,(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1044 21),(R (R Z4769 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1653,Z5584,Z1653,Z1653⟩,⟨(R (R Z2885 u40 40) u52 52),Z6710,(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3839,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1200 u85 85),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2219 u108 108),Z5957,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6881,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z711,Z4094,Z711,Z711⟩,⟨(R u91 Z1391 91),Z5069,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2454 44),Z6093,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3260,Z7065,Z3260,Z3260⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4556 u36 36) u42 42),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1530,(R Z5331 u42 42),Z1530,Z1530⟩,⟨(R u37 Z2706 37),Z6353,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3375,Z7390,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,Z7441,(R u65 Z22 65)⟩,⟨Z927,Z4670,Z927,Z927⟩,⟨Z1551,(R Z5422 u42 42),Z1551,Z1551⟩,⟨(R Z2778 u38 38),Z6473,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3666,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1108,(R (R Z4798 u8 8) u72 72),Z1108,Z1108⟩,⟨(R Z1813 u103 103),Z5751,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u104 Z2905 104),Z6746,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u74 Z592 74),Z3883,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1238,(R (R Z4876 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u101 Z2316 101),Z5986,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3143 121),Z6930,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z759,Z4252,Z759,Z759⟩,⟨(R u91 Z1427 91),Z5108,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u116 Z2568 116),Z6162,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3281,Z7115,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3519,Z7509,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u91 Z977 91),Z4728,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1590 91),Z5481,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2811,Z6522,Z2811,Z2811⟩⟩,⟨⟨(R Z352 u103 103),Z3752,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1140,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1140,Z1140⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z5793 u42 42),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 Z2941 121),Z6790,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z645,(R (R Z3998 u8 8) u72 72),Z645,Z645⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4900 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2401,Z6028,Z2401,Z2401⟩,⟨Z3186,Z6958,Z3186,Z3186⟩⟩,⟨⟨Z778,Z4364,Z778,Z778⟩,⟨Z1500,(R Z5149 u36 36),Z1500,Z1500⟩,⟨(R u116 Z2630 116),Z6281,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3303,Z7171,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,Z7640,(R u1 Z104 1)⟩,⟨(R u116 Z1025 116),(R (R Z4753 u8 8) u72 72),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1640,Z5538,Z1640,Z1640⟩,⟨(R Z2855 u103 103),Z6678,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u74 Z498 74),Z3817,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1180,(R (R Z4835 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u121 Z2100 121),Z5882,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2977 121),Z6830,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u46 Z686 46),(R (R Z4032 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1378 91),(R Z5027 u42 42),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2432 u103 103),Z6056,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3220,Z7028,Z3220,Z3220⟩⟩,⟨⟨Z810,Z4526,Z810,Z810⟩,⟨Z1516,Z5192,Z1516,Z1516⟩,⟨(R u116 Z2689 116),Z6306,(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3325,Z7341,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3619,Z7726,(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1657,Z5606,Z1657,Z1657⟩,⟨Z2889,Z6717,Z2889,Z2889⟩⟩,⟨⟨(R u27 Z531 27),Z3858,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1206,(R (R Z4854 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u44 Z2229 44),Z5965,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u44 Z3071 44),Z6886,(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩,⟨⟨Z725,Z4122,Z725,Z725⟩,⟨(R u27 Z1395 27),(R Z5079 u42 42),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u104 Z2481 104),Z6097,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3265,Z7071,Z3265,Z3265⟩⟩,⟨⟨(R Z878 u85 85),(R Z4584 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1535,Z5341,Z1535,Z1535⟩,⟨(R u101 Z2732 101),Z6358,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3382,Z7397,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3472,Z7458,(R u65 Z26 65)⟩,⟨Z933,Z4688,Z933,Z933⟩,⟨(R u27 Z1558 27),Z5441,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2786,Z6484,Z2786,Z2786⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3699,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1112,(R (R Z4802 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u104 Z1851 104),(R (R Z5757 u36 36) u42 42),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2927 57),Z6767,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z3974 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1249,(R (R Z4885 u8 8) u72 72),Z1249,Z1249⟩,⟨(R Z2325 u110 110),Z5996,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3155,Z6935,Z3155,Z3155⟩⟩,⟨⟨Z764,(R Z4280 u42 42),Z764,Z764⟩,⟨Z1446,Z5116,Z1446,Z1446⟩,⟨(R u116 Z2580 116),Z6234,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3288,Z7123,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,Z7517,(R u65 Z62 65)⟩,⟨Z985,(R (R Z4738 u8 8) u72 72),Z985,Z985⟩,⟨(R u91 Z1597 91),Z5510,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2823,Z6526,Z2823,Z2823⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3757,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1144 u85 85),(R (R Z4820 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1972 37),(R Z5811 u42 42),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2945 121),Z6795,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z666,(R (R Z4006 u8 8) u72 72),Z666,Z666⟩,⟨Z1329,Z4909,Z1329,Z1329⟩,⟨Z2407,Z6032,Z2407,Z2407⟩,⟨Z3197,Z6979,Z3197,Z3197⟩⟩,⟨⟨Z787,Z4428,Z787,Z787⟩,⟨Z1504,(R Z5163 u42 42),Z1504,Z1504⟩,⟨(R u116 Z2676 116),Z6285,(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3307,Z7298,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,Z7659,(R u65 Z118 65)⟩,⟨Z1029,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1029,Z1029⟩,⟨Z1644,(R Z5549 u36 36),Z1644,Z1644⟩,⟨Z2861,Z6686,Z2861,Z2861⟩⟩,⟨⟨(R u74 Z504 74),Z3824,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1184,(R (R (R Z4840 u8 8) u42 42) u72 72),Z1184,Z1184⟩,⟨Z2112,Z5906,Z2112,Z2112⟩,⟨(R u121 Z2981 121),Z6838,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4040 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1382 91),Z5039,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 (R u44 Z2436 44) 46),Z6068,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,⟨Z3239,Z7035,Z3239,Z3239⟩⟩,⟨⟨Z819,Z4538,Z819,Z819⟩,⟨Z1520,Z5221,Z1520,Z1520⟩,⟨(R u116 Z2693 116),Z6316,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3341,Z7350,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3635,Z7788,(R Z188 u72 72)⟩,⟨(R u21 Z1096 21),(R (R Z4780 u8 8) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5661,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u104 Z2893 104),Z6726,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u91 Z548 91),Z3862,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1214,(R (R Z4858 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u44 (R (R Z2244 u36 36) u42 42) 44),Z5970,(R u44 (R (R Z2244 u36 36) u42 42) 44),(R u44 (R (R Z2244 u36 36) u42 42) 44)⟩,⟨(R u116 Z3096 116),Z6892,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z729,Z4190,Z729,Z729⟩,⟨(R u27 Z1399 27),Z5087,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u57 Z2499 57),Z6105,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3269,Z7080,Z3269,Z3269⟩⟩,⟨⟨Z898,(R Z4612 u42 42),Z898,Z898⟩,⟨Z1539,Z5361,Z1539,Z1539⟩,⟨(R Z2748 u85 85),Z6390,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3388,Z7406,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3443,Z7425,(R u1 Z9 1)⟩,⟨Z910,Z4638,Z910,Z910⟩,⟨Z1544,(R Z5385 u42 42),Z1544,Z1544⟩,⟨Z2764,Z6400,Z2764,Z2764⟩⟩,⟨⟨(R Z193 u72 72),Z3644,Z7846,(R Z193 u72 72)⟩,⟨(R u21 Z1101 21),(R (R Z4786 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1765,(R Z5678 u42 42),Z1765,Z1765⟩,⟨(R u116 Z2898 116),Z6733,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3874,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1225 u8 8),(R (R (R Z4869 u8 8) u42 42) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2276,Z5975,Z2276,Z2276⟩,⟨(R u57 Z3112 57),Z6917,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z747,(R Z4218 u42 42),Z747,Z747⟩,⟨(R u27 Z1404 27),(R Z5092 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2532 121),Z6114,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3274,Z7090,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,Z7482,(R u65 Z31 65)⟩,⟨(R u27 Z945 27),Z4712,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1570 27),(R Z5465 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2797,Z6492,Z2797,Z2797⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3742,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1133,(R (R Z4809 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u37 Z1885 37),(R Z5777 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2933 121),Z6777,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z621,(R (R Z3984 u8 8) u72 72),Z621,Z621⟩,⟨Z1254,(R (R Z4891 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6018,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u46 Z3172 46),Z6945,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z771,Z4328,Z771,Z771⟩,⟨Z1476,Z5130,Z1476,Z1476⟩,⟨Z2606,Z6246,Z2606,Z2606⟩,⟨Z3294,Z7142,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3550,Z7538,(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1013 u52 52),(R (R Z4746 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1622,Z5525,Z1622,Z1622⟩,⟨Z2834,Z6581,Z2834,Z2834⟩⟩,⟨⟨(R u74 Z486 74),Z3787,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u21 Z1151 21),(R (R Z4825 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R Z5816 u42 42),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2951 57),Z6805,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z673,(R (R (R Z4016 u8 8) u42 42) u72 72),Z673,Z673⟩,⟨(R u74 Z1350 74),Z5005,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2418,Z6043,Z2418,Z2418⟩,⟨(R Z3207 u110 110),Z6989,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z801 u8 8),Z4456,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1509,Z5184,Z1509,Z1509⟩,⟨(R u116 Z2681 116),Z6295,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3313,Z7308,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,Z7686,(R u65 Z130 65)⟩,⟨(R u116 Z1034 116),(R (R Z4766 u8 8) u72 72),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1650,Z5570,Z1650,Z1650⟩,⟨(R Z2881 u52 52),Z6707,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u74 Z510 74),Z3830,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1197 u85 85),(R (R Z4846 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2179 44),Z5954,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6875,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z705,Z4054,Z705,Z705⟩,⟨(R u91 Z1388 91),Z5061,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 (R u44 Z2447 44) 46),Z6090,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨Z3257,Z7057,Z3257,Z3257⟩⟩,⟨⟨(R Z828 u72 72),Z4548,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1527,(R Z5318 u42 42),Z1527,Z1527⟩,⟨(R u116 Z2699 116),Z6344,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3359,Z7368,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3449,Z7433,(R u65 Z19 65)⟩,⟨Z921,Z4664,Z921,Z921⟩,⟨Z1548,(R Z5389 u42 42),Z1548,Z1548⟩,⟨(R Z2774 u38 38),Z6457,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z247,Z3661,Z247,Z247⟩,⟨(R u21 Z1105 21),(R (R Z4795 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1799,Z5747,Z1799,Z1799⟩,⟨(R u116 (R u104 Z2902 104) 116),Z6739,(R u116 (R u104 Z2902 104) 116),(R u116 (R u104 Z2902 104) 116)⟩⟩,⟨⟨(R u44 Z574 44),Z3880,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1231,(R (R (R Z4873 u8 8) u42 42) u72 72),Z1231,Z1231⟩,⟨(R u46 (R u37 Z2285 37) 46),Z5983,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u121 Z3137 121),Z6923,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z754,Z4242,Z754,Z754⟩,⟨(R u91 Z1424 91),Z5100,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u34 Z2558 34),Z6126,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3278,Z7107,Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z35,Z3512,Z7501,Z35⟩,⟨(R u91 Z970 91),Z4722,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1584 91),(R Z5478 u42 42),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2804 u102 102),Z6515,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3747,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1137,(R (R Z4813 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u101 Z1901 101),(R Z5786 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2937 121),Z6782,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z3992 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4896 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2388,Z6022,Z2388,Z2388⟩,⟨(R u46 Z3177 46),Z6954,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨Z775,Z4348,Z775,Z775⟩,⟨Z1496,Z5141,Z1496,Z1496⟩,⟨(R u116 Z2621 116),Z6257,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3299,Z7165,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3568,Z7565,(R u1 Z99 1)⟩,⟨(R u116 Z1019 116),(R (R Z4750 u8 8) u72 72),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1634,(R Z5533 u42 42),Z1634,Z1634⟩,⟨Z2845,Z6596,Z2845,Z2845⟩⟩,⟨⟨(R u74 Z492 74),Z3813,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u21 Z1164 21),(R (R (R Z4829 u8 8) u42 42) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2086 u33 33) u42 42),Z5870,(R (R Z2086 u33 33) u42 42),(R (R Z2086 u33 33) u42 42)⟩,⟨(R u121 Z2974 121),Z6826,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u46 Z680 46),(R (R Z4024 u8 8) u72 72),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1362 27),(R Z5022 u42 42),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2427,Z6053,Z2427,Z2427⟩,⟨Z3211,Z7006,Z3211,Z3211⟩⟩,⟨⟨Z806,(R Z4514 u36 36),Z806,Z806⟩,⟨Z1513,Z5189,Z1513,Z1513⟩,⟨(R u116 Z2686 116),Z6303,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3317,Z7334,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3614,Z7704,(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1046 21),(R (R Z4770 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1654,Z5587,Z1654,Z1654⟩,⟨(R u116 Z2886 116),Z6713,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3840,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1201,(R (R (R Z4850 u8 8) u42 42) u72 72),Z1201,Z1201⟩,⟨(R Z2220 u108 108),Z5958,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6882,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4110,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1392 91),Z5072,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u104 Z2469 104),Z6094,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3262,Z7066,Z3262,Z3262⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4564 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1531,Z5337,Z1531,Z1531⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6354,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3376,Z7391,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,Z7442,(R u65 Z23 65)⟩,⟨Z930,Z4672,Z930,Z930⟩,⟨Z1552,Z5429,Z1552,Z1552⟩,⟨Z2781,Z6474,Z2781,Z2781⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3668,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1109,(R (R Z4799 u8 8) u72 72),Z1109,Z1109⟩,⟨(R Z1814 u103 103),Z5752,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 Z2915 57),Z6747,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z593 74),Z3884,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1242,(R (R Z4879 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u101 Z2317 101),Z5987,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3144 121),Z6931,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z760,Z4256,Z760,Z760⟩,⟨(R u91 Z1428 91),Z5111,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u116 Z2571 116),Z6165,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3282,Z7116,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,Z7510,(R u1 Z41 1)⟩,⟨(R u91 Z979 91),Z4730,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1591 91),Z5487,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2813,Z6523,Z2813,Z2813⟩⟩,⟨⟨Z406,Z3753,Z406,Z406⟩,⟨Z1141,(R (R (R Z4817 u8 8) u42 42) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1969 37),(R Z5799 u42 42),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2942 121),Z6791,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z647,(R (R Z4000 u8 8) u72 72),Z647,Z647⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4901 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2403,Z6029,Z2403,Z2403⟩,⟨Z3188,Z6971,Z3188,Z3188⟩⟩,⟨⟨Z780,Z4368,Z780,Z780⟩,⟨Z1501,(R Z5153 u36 36),Z1501,Z1501⟩,⟨Z2639,Z6282,Z2639,Z2639⟩,⟨Z3304,Z7293,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3577,Z7642,(R u65 Z115 65)⟩,⟨Z1026,(R (R Z4754 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1641,Z5540,Z1641,Z1641⟩,⟨(R Z2856 u103 103),Z6680,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u74 Z499 74),Z3820,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1181,(R (R Z4836 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u121 Z2102 121),Z5890,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2978 121),Z6834,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u46 Z687 46),(R (R Z4034 u8 8) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1379 91),(R Z5028 u42 42),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2433 u103 103),Z6058,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3233,Z7029,Z3233,Z3233⟩⟩,⟨⟨Z813,Z4528,Z813,Z813⟩,⟨Z1517,(R Z5213 u42 42),Z1517,Z1517⟩,⟨(R u116 Z2690 116),Z6307,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3326,Z7342,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z175,Z3620,Z7730,Z175⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R (R Z4775 u8 8) u42 42) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1658,Z5607,Z1658,Z1658⟩,⟨(R u116 Z2890 116),Z6719,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3859,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1208,(R (R Z4855 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u44 Z2230 44),Z5966,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3074 u52 52),Z6887,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z726,(R Z4150 u36 36),Z726,Z726⟩,⟨(R u27 Z1396 27),Z5083,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2484 u108 108) u110 110),Z6098,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3266,Z7073,Z3266,Z3266⟩⟩,⟨⟨Z883,(R Z4588 u36 36),Z883,Z883⟩,⟨Z1536,Z5350,Z1536,Z1536⟩,⟨(R u101 Z2734 101),Z6366,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3384,Z7399,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3475,Z7459,(R u65 Z27 65)⟩,⟨Z934,Z4692,Z934,Z934⟩,⟨(R u27 Z1560 27),Z5443,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2788,Z6485,Z2788,Z2788⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3726,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1113,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1113,Z1113⟩,⟨(R u116 Z1854 116),(R (R Z5758 u36 36) u42 42),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2929 57),Z6768,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z3976 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1250 u72 72),(R (R Z4886 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u46 Z2339 46),Z6009,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3158,Z6937,Z3158,Z3158⟩⟩,⟨⟨Z765,Z4292,Z765,Z765⟩,⟨Z1447,Z5125,Z1447,Z1447⟩,⟨(R u116 Z2582 116),Z6235,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3290,Z7125,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3538,Z7519,(R u74 (R u65 Z63 65) 74)⟩,⟨Z989,(R (R Z4740 u8 8) u72 72),Z989,Z989⟩,⟨(R u91 Z1598 91),Z5514,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2824,Z6529,Z2824,Z2824⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3763,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1145 u85 85),(R (R Z4821 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1973 37),(R Z5812 u42 42),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2946,Z6797,Z2946,Z2946⟩⟩,⟨⟨Z668,(R (R Z4008 u8 8) u72 72),Z668,Z668⟩,⟨(R Z1330 u10 10),Z4914,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2411,Z6038,Z2411,Z2411⟩,⟨Z3199,Z6980,Z3199,Z3199⟩⟩,⟨⟨Z789,(R Z4432 u36 36),Z789,Z789⟩,⟨Z1505,Z5165,Z1505,Z1505⟩,⟨(R u116 Z2677 116),Z6286,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3309,Z7302,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,Z7679,(R u65 Z125 65)⟩,⟨(R u116 Z1030 116),(R (R (R Z4759 u8 8) u42 42) u72 72),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1646,(R Z5552 u42 42),Z1646,Z1646⟩,⟨Z2863,Z6701,Z2863,Z2863⟩⟩,⟨⟨(R u74 Z506 74),Z3825,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1193,(R (R Z4842 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z5910,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z2982 121),Z6851,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z699,(R (R Z4042 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1383 91),Z5041,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 Z2438 46),Z6082,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3245,Z7036,Z3245,Z3245⟩⟩,⟨⟨Z822,Z4540,Z822,Z822⟩,⟨Z1521,Z5247,Z1521,Z1521⟩,⟨(R u116 Z2694 116),Z6332,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3351,Z7351,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3637,Z7790,(R Z189 u72 72)⟩,⟨(R u21 Z1097 21),(R (R Z4782 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),Z5662,(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨Z2894,Z6728,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z550 91),Z3864,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1216,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1216,Z1216⟩,⟨(R u44 (R (R Z2245 u36 36) u42 42) 44),Z5971,(R u44 (R (R Z2245 u36 36) u42 42) 44),(R u44 (R (R Z2245 u36 36) u42 42) 44)⟩,⟨(R Z3101 u108 108),Z6896,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z733,Z4198,Z733,Z733⟩,⟨(R u27 Z1400 27),Z5088,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2516 121),Z6109,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3270,Z7081,Z3270,Z3270⟩⟩,⟨⟨Z901,(R Z4614 u42 42),Z901,Z901⟩,⟨Z1540,Z5370,Z1540,Z1540⟩,⟨Z2753,Z6392,Z2753,Z2753⟩,⟨Z3390,Z7408,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33543 ok33543)
