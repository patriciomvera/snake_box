import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s25727 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309885) (lf 57349) (lf 57349)) (node (lf 6912598055) (lf 963880281621315608) (lf 6912598055) (lf 6912598055)) (node (lf 106115557105825) (lf 107762474844186) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266164902) (lf 1153043558988234832) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783713206245908614) (lf 3219847) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12819243183) (lf 9150620980841263448104) (lf 12819243183) (lf 12819243183)) (node (lf 1053962173398220994) (lf 122060555403356) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 860241)) (node (node (lf 837756402579759250) (lf 1026927929504596020) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564851) (lf 12013830180) (lf 1564851) (lf 1564851)) (node (lf 8255168603) (lf 6051225688587089690638) (lf 8255168603) (lf 8255168603)) (lf 8389615675)) (node (node (lf 8191210140627843072142) (lf 1144001176435408926) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187765) (lf 98417297195044) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051105) (lf 1153009474127659040) (lf 53332690051105) (lf 53332690051105)) (lf 8658034785))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 9297915703657241051164) (lf 128104447402149) (lf 128104447402149)) (node (lf 1614019) (lf 127554087092256) (lf 1614019) (lf 1614019)) (lf 136904835915945)) (node (node (lf 10109185075051814371347) (lf 107215269789760) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1450033) (lf 9371954890327439704108) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 8190993956846249820172) (lf 16040714439) (lf 16040714439)) (lf 2023651)) (node (node (lf 10478020867438799962124) (lf 1144021520621748288) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8120639529) (lf 2023504) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 8560136005003482988558) (lf 68725987057693) (lf 68725987057693)) (lf 8389566557)) (node (node (lf 106113677910161) (lf 1008900884195442732) (lf 106113677910161) (lf 106113677910161)) (node (lf 103915996946589) (lf 1112519962998456388) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345490653) (lf 1071946878650286116) (lf 141302345490653) (lf 141302345490653)) (lf 9482770506747171569856))) (node (node (node (lf 4764852231) (lf 3244381) (lf 4764852231) (lf 4764852231)) (node (lf 15772115119) (lf 8265105201110486532124) (lf 15772115119) (lf 15772115119)) (node (lf 12027736550504854511682) (lf 11811815472) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1958123)) (node (node (lf 954862087250788484) (lf 878300893853155356) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 106114751733905) (lf 9150539925943575281722) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832804051) (lf 8191075021639542636556) (lf 14832804051) (lf 14832804051)) (lf 7852433461)) (node (node (lf 121508719763613) (lf 1117015865977405536) (lf 121508719763613) (lf 121508719763613)) (node (lf 105016045559963) (lf 1112473779751305228) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053717709) (lf 792718202181648410) (lf 139103053717709) (lf 139103053717709)) (lf 2089087)) (node (node (lf 8265006124671490523280) (lf 1116994971833925690) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8523341871) (lf 1112519965414375528) (lf 8523341871) (lf 8523341871)) (node (lf 6778806341) (lf 8191345257408394657840) (lf 6778806341) (lf 6778806341)) (lf 3244303))) (node (node (node (lf 95117487743109) (lf 3244397) (lf 95117487743109) (lf 95117487743109)) (node (lf 12685025453) (lf 9150539910550412492830) (lf 12685025453) (lf 12685025453)) (node (lf 745551) (lf 120959433146436) (lf 745551) (lf 745551)) (lf 8523735087)) (node (node (lf 2214797335) (lf 1008913530189774888) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 9150593983432754987092) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 8117414146134136815628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089207)) (node (node (lf 122606352326811) (lf 954848892573876252) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064438813) (lf 1153019920428040206) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424664186910) (lf 8560280126788628873242) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 2105473)) (node (node (lf 99517413499043) (lf 1144030863249358932) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862567473) (lf 87970459942926) (lf 70922862567473) (lf 70922862567473)) (node (lf 1044961022799544484) (lf 1153029265336959044) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3375401)))) (node (node (node (node (lf 155655) (lf 3440961) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 8265096191712208519192) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695665) (lf 122056126218266) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500755045) (lf 9445732885811436437596) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 927837191354310790) (lf 3539325) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131403519221927) (lf 7084387488397454164012) (lf 131403519221927) (lf 131403519221927)) (node (lf 120960037978252) (lf 127558247841886) (lf 120960037978252) (lf 120960037978252)) (lf 663601)) (node (node (lf 981886983952621714) (lf 109964250529850) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564823) (lf 16577331248) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 9445426598155821203470) (lf 16846135515) (lf 16846135515)) (lf 16980599003)) (node (node (lf 53328528777241) (lf 109962438246440) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399665325) (lf 96762392371248) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332689952801) (lf 9445804910420125663264) (lf 53332689952801) (lf 53332689952801)) (lf 141304359002361))) (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 900814493943431196) (lf 128105521160357) (lf 128105521160357)) (node (lf 1613893) (lf 103365099356196) (lf 1613893) (lf 1613893)) (lf 136904835670185)) (node (node (lf 10403111059) (lf 123154966773771) (lf 10403111059) (lf 10403111059)) (node (lf 3288719401) (lf 954873083842953262) (lf 3288719401) (lf 3288719401)) (node (lf 16040714383) (lf 6493947545257412608012) (lf 16040714383) (lf 16040714383)) (lf 2056371)) (node (node (lf 103914654638235) (lf 125357748936804) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622745) (lf 15570108467) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861148) (lf 1152999578523009038) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224768189)) (node (node (lf 106113677893785) (lf 837765197866680366) (lf 106113677893785) (lf 106113677893785)) (node (lf 7084401006900703232156) (lf 1153057307581481030) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140752589668572) (lf 9445804912619148918820) (lf 140752589668572) (lf 140752589668572)) (lf 3162371))) (node (node (node (lf 13355835527) (lf 3162463) (lf 13355835527) (lf 13355835527)) (node (lf 128655344107682) (lf 9150611967044938924060) (lf 128655344107682) (lf 128655344107682)) (node (lf 127008023060679) (lf 130853695766576) (lf 127008023060679) (lf 127008023060679)) (lf 1024107)) (node (node (lf 5838725143) (lf 963877533110681628) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544912) (lf 9298167925027583557696) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16443482325) (lf 738667310071709708) (lf 16443482325) (lf 16443482325)) (lf 16712114357)) (node (node (lf 121508719730829) (lf 1117018065000661092) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001394393243) (lf 1112492471449255948) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811344028) (lf 8117414153830718210074) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 115457138711701987074490430)) (node (node (lf 15235063971) (lf 1008911879311720512) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 90169349013516) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 8117450201319434911804) (lf 7852564549) (lf 7852564549)) (lf 3162395))) (node (node (node (lf 918820095555379332) (lf 3482023) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12684992653) (lf 963880282695057448) (lf 12684992653) (lf 12684992653)) (node (lf 876635) (lf 140750642741316) (lf 876635) (lf 876635)) (lf 1144045712696983726)) (node (node (lf 101165808427158) (lf 1135014319756378152) (lf 101165808427158) (lf 101165808427158)) (node (lf 12685090997) (lf 140749501890679) (lf 12685090997) (lf 12685090997)) (node (lf 8120967255) (lf 8781532961585907662860) (lf 8120967255) (lf 8120967255)) (lf 8658034793)) (node (node (lf 122606352326799) (lf 1116978479159509020) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221977629) (lf 1112510064575086618) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862815) (lf 8117360113933724549152) (lf 140202833862815) (lf 140202833862815)) (lf 8658083961)) (node (node (lf 125906229469349) (lf 1117015862554853472) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241696) (lf 107761669537806) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108203214782563847118798886) (lf 990900775847329862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440943)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 9150593950447406153752) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 90170691190816) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 66527500754985)) (node (node (lf 97317584773261) (lf 3441023) (lf 97317584773261) (lf 97317584773261)) (node (lf 11745419407) (lf 9371810775139363586092) (lf 11745419407) (lf 11745419407)) (node (lf 5436465167) (lf 140753058660456) (lf 5436465167) (lf 5436465167)) (lf 1007715)) (node (node (lf 51129505521691) (lf 1144021520219095098) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023575) (lf 16577495108) (lf 2023575) (lf 2023575)) (node (lf 14967070875) (lf 8781370833098833657870) (lf 14967070875) (lf 14967070875)) (lf 17114816699)) (node (node (lf 10625756950164884652056) (lf 1116985076229275688) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021037) (lf 1112519961656279088) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321697) (lf 8191147092427720228900) (lf 6510321697) (lf 6510321697)) (lf 141304358969537))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (node (lf 1044931881915957412) (lf 900815593455075356) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 11953940565910645915652) (lf 120957285662756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1117020816129196200)) (node (node (lf 12147957893) (lf 139651064135806) (lf 12147957893) (lf 12147957893)) (node (lf 106114751783085) (lf 7084387492795500675124) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 8117261023746805940236) (lf 14430150867) (lf 14430150867)) (lf 8389599349)) (node (node (lf 14832345243) (lf 139651400097918) (lf 14832345243) (lf 14832345243)) (node (lf 16711688377) (lf 15972810803) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218715) (lf 9445804900524521013262) (lf 139103322218715) (lf 139103322218715)) (lf 141304224522429)) (node (node (lf 106113677861009) (lf 1135002773273673774) (lf 106113677861009) (lf 106113677861009)) (node (lf 9298023808193998979228) (lf 135805658841168) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140752589652128) (lf 8781532981377116962864) (lf 140752589652128) (lf 140752589652128)) (lf 3178765))) (node (node (node (lf 106507) (lf 3318163) (lf 106507) (lf 106507)) (node (lf 3288703013) (lf 7895981169550786134046) (lf 3288703013) (lf 3288703013)) (node (lf 8486430125394151096454) (lf 12617121852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 827437)) (node (node (lf 14429659287) (lf 1135014318951071772) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 1135024767264325718) (lf 434227) (lf 434227)) (node (lf 6376054867) (lf 7305703363693911605260) (lf 6376054867) (lf 6376054867)) (lf 16443547861)) (node (node (lf 52229017165851) (lf 1135033563021803622) (lf 52229017165851) (lf 52229017165851)) (node (lf 1548349) (lf 1112510063635562508) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 891797393983979546) (lf 1826911) (lf 1826911)) (lf 141304358887647)) (node (node (lf 55528894275619) (lf 116561655496788) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325179) (lf 108861046964236) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425509) (lf 8560280145480326545468) (lf 128108474425509) (lf 128108474425509)) (lf 3490077))) (node (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 7896161319033439420456) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794253) (lf 127556637229126) (lf 1794253) (lf 1794253)) (lf 9372022478413690945710)) (node (node (lf 85232590957989897477251082) (lf 1026927928967725100) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002857885867424759972) (lf 16577036300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510256153) (lf 990868890010124300) (lf 6510256153) (lf 6510256153)) (lf 141303956185273)) (node (node (lf 105014032031887) (lf 783713206245113886) (lf 105014032031887) (lf 105014032031887)) (node (lf 33538661785629) (lf 1112519960179884058) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161194654) (lf 8117414157129253093408) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 8658083905)) (node (node (lf 6641602578041397330052) (lf 1117018061578109028) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421873) (lf 122055320911886) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777063) (lf 8781695123058330501190) (lf 131407277777063) (lf 131407277777063)) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 9371657643955939688476) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602263833815416992) (lf 108862389141536) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8121032745)) (node (node (lf 792721505079378060) (lf 107213659177000) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16040452239) (lf 8265105209906579554348) (lf 16040452239) (lf 16040452239)) (node (lf 7449862223) (lf 6936615359831718608908) (lf 7449862223) (lf 7449862223)) (lf 2007267)) (node (node (lf 33537319477261) (lf 1008913531800387648) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825639465) (lf 16577511494) (lf 3825639465) (lf 3825639465)) (node (lf 53332555817045) (lf 7305703364793423233038) (lf 53332555817045) (lf 53332555817045)) (lf 8389615709)) (node (node (lf 123705863954589) (lf 864785696119324716) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472885) (lf 107764152664132) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838161) (lf 9445615761434799013924) (lf 8657838161) (lf 8657838161)) (lf 141304224555201))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (node (lf 11745468579) (lf 900822190524940316) (lf 11745468579) (lf 11745468579)) (node (lf 8412634141899923931268) (lf 140748495257636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 876643)) (node (node (lf 14295670917) (lf 954870333587488792) (lf 14295670917) (lf 14295670917)) (node (lf 106114751783057) (lf 1026930678283665460) (lf 106114751783057) (lf 106114751783057)) (node (lf 1744981) (lf 6936696424625011425292) (lf 1744981) (lf 1744981)) (lf 8389566549)) (node (node (lf 12684894365) (lf 1008923970718318603) (lf 12684894365) (lf 12684894365)) (node (lf 1531963) (lf 17181335680) (lf 1531963) (lf 1531963)) (node (lf 123709890928845) (lf 8560009910810986151962) (lf 123709890928845) (lf 123709890928845)) (lf 9445872513900345000124)) (node (node (lf 7084274890716363292816) (lf 864793392700719162) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4362592287) (lf 1071977669606621276) (lf 4362592287) (lf 4362592287)) (node (lf 15772475619) (lf 990888681219424304) (lf 15772475619) (lf 15772475619)) (lf 3293453))) (node (node (node (lf 1206980094170578948) (lf 3408231) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4094009381) (lf 8412526032412612132894) (lf 4094009381) (lf 4094009381)) (node (lf 127556839325892) (lf 130854501072956) (lf 127556839325892) (lf 127556839325892)) (lf 7449960551)) (node (node (lf 14429708439) (lf 1116999920575774750) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 1117018065336205412) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951430) (lf 8560081960708442816524) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1040503)) (node (node (lf 52228882915343) (lf 109961364504600) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311931) (lf 1112492471583473678) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 1044919782925271066) (lf 69825498701855) (lf 69825498701855)) (lf 140203773386943)) (node (node (lf 55528894341157) (lf 138551888052348) (lf 55528894341157) (lf 55528894341157)) (node (lf 9371810785588751483038) (lf 127552744914956) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108474179749) (lf 990899676335702084) (lf 128108474179749) (lf 128108474179749)) (lf 3277089))) (node (node (node (lf 9961593105864873598986) (lf 3449251) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026184060943) (lf 9150548923247225389096) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925327) (lf 14898937936) (lf 1925327) (lf 1925327)) (lf 909361)) (node (node (lf 120407194837147) (lf 1135014320159031342) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 16577151002) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 8560280119092047478796) (lf 6376104027) (lf 6376104027)) (lf 1121531563521933496)) (node (node (lf 7010483411371519295630) (lf 1008893187614048286) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95507501207548606221221916) (lf 98417028759584) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843297) (lf 9445615759235775758368) (lf 1843297) (lf 1843297)) (lf 70926889590849)) (node (node (lf 8412526040113556504708) (lf 1144052853481914492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744817) (lf 87971265249306) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143297191) (lf 1071977664975962192) (lf 131407143297191) (lf 131407143297191)) (lf 3359035))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 11342766243) (lf 1008916277895102488) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728433) (lf 108861986488346) (lf 141300197728433) (lf 141300197728433)) (node (lf 9076870067985174806694) (lf 1071984262045827152) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 927828394321764486) (lf 3375485) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879702671) (lf 6862999537914772619308) (lf 11879702671) (lf 11879702671)) (node (lf 14832738501) (lf 127558113624156) (lf 14832738501) (lf 14832738501)) (lf 860209)) (node (node (lf 981871590655615122) (lf 1135014320561684532) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466535) (lf 16577232932) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 6936669404126758780942) (lf 6376087579) (lf 6376087579)) (lf 8523833403)) (node (node (lf 8191210140077751713934) (lf 783718703803252776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187757) (lf 1071955128611618852) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510338129) (lf 8191345248612301635616) (lf 6510338129) (lf 6510338129)) (lf 8658034753))) (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 6641602571436743295004) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630403) (lf 130852622024736) (lf 1630403) (lf 1630403)) (lf 136904835899593)) (node (node (lf 1237139) (lf 13423370384) (lf 1237139) (lf 1237139)) (node (lf 26941189365801) (lf 9298276000423524368428) (lf 26941189365801) (lf 26941189365801)) (node (lf 13893165199) (lf 8781289767206029213708) (lf 13893165199) (lf 13893165199)) (lf 2023635)) (node (node (lf 10478164998020239958042) (lf 116561655914580) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8120639513) (lf 14765416540) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 8117450176030667472910) (lf 68725718556701) (lf 68725718556701)) (lf 8389369917)) (node (node (lf 123705863954577) (lf 1116987275252531244) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100905971885) (lf 108863664291910) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025212065) (lf 1153011673150914596) (lf 123710025212065) (lf 123710025212065)) (lf 1157564759124213952))) (node (node (node (lf 4765048839) (lf 3277149) (lf 4765048839) (lf 4765048839)) (node (lf 102266259734690) (lf 9371909845535072895004) (lf 102266259734690) (lf 102266259734690)) (node (lf 12027664488512300269574) (lf 120958090969136) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1925347)) (node (node (lf 954862087519223940) (lf 878307490923020316) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 7084346957107568115856) (lf 1008916280579457088) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14295916741) (lf 8560009903114404757516) (lf 14295916741) (lf 14295916741)) (lf 16980582645)) (node (node (lf 12684861581) (lf 1135030264486920288) (lf 12684861581) (lf 12684861581)) (node (lf 138001528627387) (lf 806232303625043980) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103053717661) (lf 8117360110635189665818) (lf 139103053717661) (lf 139103053717661)) (lf 70927023726687)) (node (node (lf 1335331) (lf 1135009370343440442) (lf 1335331) (lf 1335331)) (node (lf 8523341855) (lf 78074720927756) (lf 8523341855) (lf 8523341855)) (node (lf 6778806309) (lf 8560280138883256778800) (lf 6778806309) (lf 6778806309)) (lf 3260687))) (node (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686285) (lf 8412490009113151242280) (lf 11879686285) (lf 11879686285)) (node (lf 876623) (lf 122058944790596) (lf 876623) (lf 876623)) (lf 69826438291503)) (node (node (lf 3825475609) (lf 1026927928699289640) (lf 3825475609) (lf 3825475609)) (node (lf 11363716799950966136882) (lf 8412724221582542372950) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6510272597) (lf 8560136003903971360780) (lf 6510272597) (lf 6510272597)) (lf 2023655)) (node (node (lf 88521357582479) (lf 963856091828633628) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860077) (lf 1112492472388780058) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664121374) (lf 8781641055673546145818) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841401)) (node (node (lf 125906229436579) (lf 1008923973939626070) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567457) (lf 90169483231246) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099004218327990436) (lf 8560280149878373056580) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424553)))) (node (node (node (node (lf 548871) (lf 3473729) (lf 548871) (lf 548871)) (node (lf 11745419427) (lf 9150539907251877609496) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695649) (lf 127553684439066) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731273498665) (lf 9445804943405474496604) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 88520417992845) (lf 3359103) (lf 88520417992845) (lf 88520417992845)) (node (lf 105015240155279) (lf 9297996777246626889772) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465223) (lf 130856782774366) (lf 5436465223) (lf 5436465223)) (lf 8657707057)) (node (node (lf 1286173) (lf 954870335869190202) (lf 1286173) (lf 1286173)) (node (lf 2023615) (lf 12617932860) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 6493974567954688507918) (lf 14832853147) (lf 14832853147)) (lf 16980598971)) (node (node (lf 53330676293661) (lf 1008898685172187176) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399665309) (lf 96765009854512) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329633) (lf 7231916400593078714404) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002337))) (node (node (node (lf 4630618117) (lf 3244363) (lf 4630618117) (lf 4630618117)) (node (lf 128105521225897) (lf 8264916049926136627228) (lf 128105521225897) (lf 128105521225897)) (node (lf 1459221260487139394) (lf 107763145932836) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1117020816129425608)) (node (node (lf 12147957907) (lf 123158389719136) (lf 12147957907) (lf 12147957907)) (node (lf 4362477615) (lf 963880283097710638) (lf 4362477615) (lf 4362477615)) (node (lf 184724396580942) (lf 6936669403027247153164) (lf 184724396580942) (lf 184724396580942)) (lf 1859763)) (node (node (lf 121506840682651) (lf 126457260564582) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622837) (lf 15570722920) (lf 16711622837) (lf 16711622837)) (node (lf 12839492372788973043740) (lf 8560280120191559106574) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139105067049149)) (node (node (lf 106113677893777) (lf 864786795630952494) (lf 106113677893777) (lf 106113677893777)) (node (lf 9298023808194401697948) (lf 120958292295760) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123709958095008) (lf 7231970450385677025328) (lf 123709958095008) (lf 123709958095008)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 3211615) (lf 13355901063) (lf 13355901063)) (node (lf 128655344124066) (lf 9298275991627431346204) (lf 128655344124066) (lf 128655344124066)) (node (lf 127007083520135) (lf 140749300564016) (lf 127007083520135) (lf 127007083520135)) (lf 8389484645)) (node (node (lf 10268893331) (lf 1008913529384468508) (lf 10268893331) (lf 10268893331)) (node (lf 864788446912512144) (lf 1008923977697722454) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16443416773) (lf 8117306059743079727116) (lf 16443416773) (lf 16443416773)) (lf 16980549861)) (node (node (lf 8117414157133615939724) (lf 1135032463510175844) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325083) (lf 98415686582284) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811278492) (lf 8560136011600552755226) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 115457101795695841518534718)) (node (node (lf 1368227) (lf 1116998270368809024) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 96766418878476) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 8560172059089269456956) (lf 7852564517) (lf 7852564517)) (lf 3195163))) (node (node (node (lf 918828891648401540) (lf 3391859) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915728511141) (lf 1026930677478359080) (lf 103915728511141) (lf 103915728511141)) (node (lf 12175328519692063621130) (lf 13288210502) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1076488969238724782)) (node (node (lf 1269787) (lf 878300894926897196) (lf 1269787) (lf 1269787)) (node (lf 12416622757) (lf 9395658764) (lf 12416622757) (lf 12416622757)) (node (lf 6510272537) (lf 9445615748240659480588) (lf 6510272537) (lf 6510272537)) (lf 113643749955258445950943288)) (node (node (lf 122608365609119) (lf 1134992877669023772) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311925) (lf 999897533902471194) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 8191147090228696973344) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808609)) (node (node (lf 125906229502117) (lf 1135030261064368224) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288176160) (lf 108861181181966) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 131407277777123) (lf 1071965570347958342) (lf 131407277777123) (lf 131407277777123)) (lf 3457327)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 15503515783) (lf 7895918118056491204636) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545760) (lf 96767761055776) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8121032805)) (node (node (lf 792721505079378060) (lf 3473791) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16040452263) (lf 1008916279237279788) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 140753461313646) (lf 6375989319) (lf 6375989319)) (lf 111830139851395718072385586)) (node (node (lf 33537051025421) (lf 109964250579008) (lf 33537051025421) (lf 33537051025421)) (node (lf 9076653869361316282518) (lf 13288128563) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569883) (lf 6493992582353198022670) (lf 14698569883) (lf 14698569883)) (lf 16846119099)) (node (node (lf 10625756967207516225564) (lf 1134999474738790440) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021021) (lf 1112496872717058108) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010313297) (lf 8781442902787499622436) (lf 70925010313297) (lf 70925010313297)) (lf 141304358772929))) (node (node (node (lf 13221601413) (lf 3211601) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 6862999529118679597084) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 125908377215173) (lf 122056797306916) (lf 125908377215173) (lf 125908377215173)) (lf 1117020815994978472)) (node (node (lf 14295441541) (lf 878287699444989976) (lf 14295441541) (lf 14295441541)) (node (lf 97318524526737) (lf 9297996781644673400884) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698602707) (lf 8191048000041778364428) (lf 14698602707) (lf 14698602707)) (lf 8121131109)) (node (node (lf 103914386186381) (lf 963886881576763476) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416524441) (lf 15973376110) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766869) (lf 6936696432321592819738) (lf 139103053766869) (lf 139103053766869)) (lf 139104664395965)) (node (node (lf 123705863905425) (lf 837768496401563700) (lf 123705863905425) (lf 123705863905425)) (node (lf 1564735) (lf 140749501890640) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 9445615768031868780592) (lf 6913040483) (lf 6913040483)) (lf 3195149))) (node (node (node (lf 122891) (lf 3342687) (lf 122891) (lf 122891)) (node (lf 4094042157) (lf 8264916051025648255006) (lf 4094042157) (lf 4094042157)) (node (lf 8486466157489704943750) (lf 120958896275516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1024045)) (node (node (lf 10671546515) (lf 1144021518205829148) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 1117015866312949856) (lf 483379) (lf 483379)) (node (lf 6376054855) (lf 792710505600253964) (lf 6376054855) (lf 6376054855)) (lf 16443547829)) (node (node (lf 18144022421519) (lf 1135043458626453624) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026805) (lf 1112511163147206668) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690034775) (lf 8117459189826991996954) (lf 53332690034775) (lf 53332690034775)) (lf 141304358887615)) (node (node (lf 29140078370853) (lf 117661167124566) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 9395896332) (lf 12819226783) (lf 12819226783)) (node (lf 125909316706469) (lf 8781695117560772362300) (lf 125909316706469) (lf 125909316706469)) (lf 3522845))) (node (node (node (lf 9961448981879698046982) (lf 3375481) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 846773498580074636) (lf 8265096200508301541416) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925325) (lf 130855172161606) (lf 1925325) (lf 1925325)) (lf 909417)) (node (node (lf 85232590957988797898440714) (lf 1135014320024813612) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516153) (lf 12013649934) (lf 516153) (lf 516153)) (node (lf 8120868889) (lf 1071933684510752780) (lf 8120868889) (lf 8120868889)) (lf 1153058410315284712)) (node (node (lf 122606218076303) (lf 109961767157790) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570810925) (lf 1112492472791433248) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161129118) (lf 8560136014899087638560) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023611969)) (node (node (lf 8412526040113757855906) (lf 1117019161089736806) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421857) (lf 127552879132686) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608413863) (lf 9445804931310846591046) (lf 128108608413863) (lf 128108608413863)) (lf 3473717)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582308) (lf 900812294920142876) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 565315) (lf 10738073632) (lf 565315) (lf 565315)) (lf 136904835916005)) (node (node (lf 96767761850510) (lf 107213927612460) (lf 96767761850510) (lf 96767761850510)) (node (lf 131403384938639) (lf 9371909854331165917228) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989263) (lf 7231763265011608305676) (lf 6375989263) (lf 6375989263)) (lf 2007251)) (node (node (lf 51129505521677) (lf 1026927930309902400) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639541) (lf 655411) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605853) (lf 792711605111881742) (lf 68725718605853) (lf 68725718605853)) (lf 8658067549)) (node (node (lf 88521357598865) (lf 109962706681900) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557073053) (lf 1112510067393658948) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510223393) (lf 891802891542118436) (lf 6510223393) (lf 6510223393)) (lf 141303956119745))) (node (node (node (lf 1105927) (lf 3195219) (lf 1105927) (lf 1105927)) (node (lf 12550791341) (lf 1008916278163537948) (lf 12550791341) (lf 12550791341)) (node (lf 8412670170696942895236) (lf 103365904662576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1007723)) (node (node (lf 810733705035399300) (lf 963877532842246168) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 106114751766697) (lf 9298023806540972556346) (lf 106114751766697) (lf 106114751766697)) (node (lf 5704933445) (lf 7231844329804901122060) (lf 5704933445) (lf 5704933445)) (lf 8389566517)) (node (node (lf 14832378013) (lf 1008923977362178134) (lf 14832378013) (lf 14832378013)) (node (lf 11585104751533025091634) (lf 17181892736) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218709) (lf 738675006653104154) (lf 139103322218709) (lf 139103322218709)) (lf 1153060609606779068)) (node (node (lf 8264866511433774596240) (lf 109963646206010) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8523358271) (lf 1071978769118249054) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 999895880608383024) (lf 15504007331) (lf 15504007331)) (lf 3326221))) (node (node (node (lf 1206988890263601156) (lf 3424615) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3020201997) (lf 963880282023968798) (lf 3020201997) (lf 3020201997)) (node (lf 127556839325892) (lf 140750105870396) (lf 127556839325892) (lf 127556839325892)) (lf 8523735147)) (node (node (lf 14429642887) (lf 1144021518340046878) (lf 14429642887) (lf 14429642887)) (node (lf 1466531) (lf 1117019164847833190) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 8781442889593360089100) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 974951)) (node (node (lf 88521357615255) (lf 711654512695427100) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504365) (lf 98415820800014) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418591) (lf 1071941381092147226) (lf 69825364418591) (lf 69825364418591)) (lf 9445881521099734106302)) (node (node (lf 88255274378863047984037892) (lf 139651399680126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 130851279847436) (lf 1581121) (lf 1581121)) (node (lf 134705543946405) (lf 999906875724660804) (lf 134705543946405) (lf 134705543946405)) (lf 3326241))) (node (node (node (lf 81605370723245044522893318) (lf 3473785) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11142328850567662002214) (lf 9150593959243499175976) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1794243) (lf 15570108496) (lf 1794243) (lf 1794243)) (lf 7449944145)) (node (node (lf 102815008776339) (lf 878307492533633076) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515687) (lf 10737836064) (lf 1515687) (lf 1515687)) (node (lf 6241869907) (lf 8781641047976964751372) (lf 6241869907) (lf 6241869907)) (lf 1153058410315186360)) (node (node (lf 8191075032088930599054) (lf 1026907586123563038) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714830349899919622172) (lf 1112510064977739808) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510338141) (lf 9445624766435030515744) (lf 6510338141) (lf 6510338141)) (lf 8658067553)) (node (node (lf 8412526040113757855876) (lf 7822194189957278826520) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744801) (lf 90170288537626) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266394310) (lf 1153042459476590672) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522875))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 548869) (lf 548869)) (node (lf 11745435815) (lf 1117002668952191000) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728417) (lf 10335420442) (lf 141300197728417) (lf 141300197728417)) (node (lf 1908841) (lf 1153049056546455632) (lf 1908841) (lf 1908841))) (node (node (lf 927837190414786694) (lf 3391869) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16040468655) (lf 7084360466799689891884) (lf 16040468655) (lf 16040468655)) (node (lf 13758931085) (lf 130856648556636) (lf 13758931085) (lf 13758931085)) (lf 1056849)) (node (node (lf 981886983952629915) (lf 1144021519816441908) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466519) (lf 11811577904) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 693632413309550606) (lf 14967087323) (lf 14967087323)) (lf 17114833147)) (node (node (lf 1318945) (lf 837761899331797032) (lf 1318945) (lf 1318945)) (node (lf 106115557187741) (lf 891809487940640816) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838175) (lf 8560280130087163756576) (lf 8657838175) (lf 8657838175)) (lf 70926620958785))) (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (node (lf 101716705222821) (lf 6862963500321660567580) (lf 101716705222821) (lf 101716705222821)) (node (lf 1728707) (lf 140748226822176) (lf 1728707) (lf 1728707)) (lf 136904835899561)) (node (node (lf 1269907) (lf 116561319952468) (lf 1269907) (lf 1269907)) (node (lf 3288719405) (lf 9372062976718496792620) (lf 3288719405) (lf 3288719405)) (node (lf 16040845519) (lf 9445372553860781031436) (lf 16040845519) (lf 16040845519)) (lf 2056419)) (node (node (lf 10805813403) (lf 117661167542358) (lf 10805813403) (lf 10805813403)) (node (lf 12953526453) (lf 16577691740) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861204) (lf 9445615749340171108366) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 114852675792889672658288700)) (node (node (lf 123708011454623) (lf 1135001673762045996) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905971869) (lf 1071965574978715718) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490593) (lf 8781695104366632828964) (lf 141302345490593) (lf 141302345490593)) (lf 1157564758855778496))) (node (node (node (lf 10134610055) (lf 3293533) (lf 10134610055) (lf 10134610055)) (node (lf 128654538801314) (lf 9298167905236374257692) (lf 128654538801314) (lf 128654538801314)) (node (lf 12027736546106338197510) (lf 122057602613296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2056427)) (node (node (lf 954862087519273092) (lf 109964250284060) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 864788446912544936) (lf 1026930679088971840) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134705007206597) (lf 9445453618654073847820) (lf 134705007206597) (lf 134705007206597)) (lf 16712114405)) (node (node (lf 14832345229) (lf 1144037463741677664) (lf 14832345229) (lf 14832345229)) (node (lf 12685107355) (lf 1112477078286237708) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811344076) (lf 8191147086930162090010) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 115457138711704186634747966)) (node (node (lf 11208532131) (lf 1144016569598197818) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 84671790792716) (lf 12953575611) (lf 12953575611)) (node (lf 7047258181) (lf 8781641067768174051376) (lf 7047258181) (lf 7047258181)) (lf 3326223))) (node (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 12684992677) (lf 7822257249148155150376) (lf 12684992677) (lf 12684992677)) (node (lf 647179) (lf 127556503011396) (lf 647179) (lf 647179)) (lf 140203773452463)) (node (node (lf 10805780631) (lf 1035935127954047016) (lf 10805780631) (lf 10805780631)) (node (lf 11363716797751741530148) (lf 9150593984532266614870) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120885333) (lf 8781496932788888633356) (lf 8120885333) (lf 8120885333)) (lf 2023639)) (node (node (lf 122606352326807) (lf 1008892088102420508) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860061) (lf 891811142845382682) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862871) (lf 7231916398394055458848) (lf 140202833862871) (lf 140202833862871)) (lf 8658083965)) (node (node (lf 99517413531813) (lf 1144031962760986710) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862469153) (lf 96766553096206) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099005867796758692) (lf 9445777908613570691140) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3457321)))) (node (node (node (node (lf 286739) (lf 3522881) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 8265105198911463276568) (lf 15503515811) (lf 15503515811)) (node (lf 141300197630113) (lf 130852219371546) (lf 141300197630113) (lf 141300197630113)) (lf 8121032807)) (node (node (lf 97316511015053) (lf 3383707) (lf 97316511015053) (lf 97316511015053)) (node (lf 131404458762415) (lf 9150449846254446313516) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376005711) (lf 140752387571806) (lf 6376005711) (lf 6376005711)) (lf 13577380159482652917808)) (node (node (lf 18143888236557) (lf 1008913531397734458) (lf 18143888236557) (lf 18143888236557)) (node (lf 1368215) (lf 16577429564) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 7231844330904412749838) (lf 14967070931) (lf 14967070931)) (lf 17114816747)) (node (node (lf 53330676293657) (lf 1026913083681701928) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 999897535378866224) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321745) (lf 792723699739787300) (lf 6510321745) (lf 6510321745)) (lf 141304359002305))) (node (node (node (lf 4630814725) (lf 3260747) (lf 4630814725) (lf 4630814725)) (node (lf 828759099802173604) (lf 8412490002516081475612) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1459212463387459588) (lf 108862657576996) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1117020816129425576)) (node (node (lf 14295441555) (lf 136352529252472) (lf 14295441555) (lf 14295441555)) (node (lf 4362477613) (lf 1026930677881012270) (lf 4362477613) (lf 4362477613)) (node (lf 6107603027) (lf 7231817308207136849932) (lf 6107603027) (lf 6107603027)) (lf 1728691)) (node (node (lf 10537361549) (lf 136352865214584) (lf 10537361549) (lf 10537361549)) (node (lf 12953526441) (lf 15570231400) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441811996) (lf 8781641049076476379150) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224719069)) (node (node (lf 123705863938193) (lf 109962840899630) (lf 123705863938193) (lf 123705863938193)) (node (lf 9298023808194401632412) (lf 122057803939920) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1153045214564941984) (lf 882802289357127728) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3244383) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 7822176178857304195102) (lf 1417261) (lf 1417261)) (node (lf 8486466157489772093634) (lf 107764756545596) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8389484589)) (node (node (lf 10671562903) (lf 1026927927893983260) (lf 10671562903) (lf 10671562903)) (node (lf 864788446778294416) (lf 1026938376207237206) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1098999269653364932) (lf 8781388846397831544844) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980549845)) (node (node (lf 1302559) (lf 1144039662764933220) (lf 1302559) (lf 1302559)) (node (lf 16845856923) (lf 135799081926668) (lf 16845856923) (lf 16845856923)) (node (lf 9298154428528259072156) (lf 882790194729222170) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358985967)) (node (node (lf 1859747) (lf 1135012668878323776) (lf 1859747) (lf 1859747)) (node (lf 12819325103) (lf 103363488743436) (lf 12819325103) (lf 12819325103)) (node (lf 6778560549) (lf 8781532987974186729532) (lf 6778560549) (lf 6778560549)) (lf 3277083))) (node (node (node (lf 918828892453732493) (lf 3506547) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390243469) (lf 1035937876733116456) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695949) (lf 120959567364166) (lf 1695949) (lf 1695949)) (lf 1144045712696787118)) (node (node (lf 32437673631771) (lf 878307491996762156) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058213) (lf 12013633548) (lf 12685058213) (lf 12685058213)) (node (lf 8120885273) (lf 891789697402585100) (lf 8120885273) (lf 8120885273)) (lf 141303956283625)) (node (node (lf 87421577519247) (lf 756691608480841758) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221912093) (lf 1112516661644951578) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194702) (lf 8560081971703559094304) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023808577)) (node (node (lf 125905692565637) (lf 1144037460319125600) (lf 125905692565637) (lf 125905692565637)) (node (lf 96718788228421268019740704) (lf 9530114062) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108608643271) (lf 1153030364848586822) (lf 128108608643271) (lf 128108608643271)) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 8264852999531353325596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595480224) (lf 103364830920736) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7047258153)) (node (node (lf 87970662170764) (lf 3539327) (lf 87970662170764) (lf 87970662170764)) (node (lf 12819226767) (lf 8265096202707324796972) (lf 12819226767) (lf 12819226767)) (node (lf 7449731143) (lf 5903597691702104670220) (lf 7449731143) (lf 7449731143)) (lf 2023669)) (node (node (lf 51129237069837) (lf 954870336271843392) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515577) (lf 13289021510) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 8191093037137563779086) (lf 16846119067) (lf 16846119067)) (lf 9372081034554964132026)) (node (node (lf 10625756967207516225560) (lf 810742500590780460) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557138605) (lf 1112510066856788028) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332555735073) (lf 7231970443788607258660) (lf 53332555735073) (lf 53332555735073)) (lf 141304224751841))) (node (node (node (lf 1351813) (lf 3244369) (lf 1351813) (lf 1351813)) (node (lf 1044936280432255142) (lf 7084360458003596869660) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8412670172896167502018) (lf 127554355527716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1925227)) (node (node (lf 14295670937) (lf 878307490654584856) (lf 14295670937) (lf 14295670937)) (node (lf 106114751783081) (lf 9298023803242437673012) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 8559982881516640485388) (lf 14430134419) (lf 14430134419)) (lf 8121131093)) (node (node (lf 121508719730843) (lf 1008922877850550356) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622825) (lf 15972884590) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 7231844337501482516506) (lf 121510733455517) (lf 121510733455517)) (lf 1153060609606975708)) (node (node (lf 123708011454617) (lf 864790094165835828) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 1112511168515915868) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 891809488611885104) (lf 15504023779) (lf 15504023779)) (lf 3244301))) (node (node (node (lf 221195) (lf 3514795) (lf 221195) (lf 221195)) (node (lf 3288702989) (lf 8412490003615593103390) (lf 3288702989) (lf 3288702989)) (node (lf 128106595147973) (lf 122058407919676) (lf 128106595147973) (lf 128106595147973)) (lf 1639378441198141484)) (node (node (lf 14429642899) (lf 878307491057238046) (lf 14429642899) (lf 14429642899)) (node (lf 417811) (lf 1144037464077221984) (lf 417811) (lf 417811)) (node (lf 122609976631495) (lf 8117360102938608271372) (lf 122609976631495) (lf 122609976631495)) (lf 16443416757)) (node (node (lf 34636831121423) (lf 1144050657881211000) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026797) (lf 1112516660705427468) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701911) (lf 990876586591518746) (lf 69825498701911) (lf 69825498701911)) (lf 141304358756543)) (node (node (lf 55528357437477) (lf 123158725263456) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 120955675049996) (lf 17114325167) (lf 17114325167)) (node (lf 134705812644037) (lf 891820483728162884) (lf 134705812644037) (lf 134705812644037)) (lf 3178785))) (node (node (node (lf 9961593097067773902854) (lf 3408249) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1433647) (lf 9150539916047970631720) (lf 1433647) (lf 1433647)) (node (lf 1695939) (lf 140750776959046) (lf 1695939) (lf 1695939)) (lf 1056879)) (node (node (lf 85232590957989897410068490) (lf 109964250431534) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 93696104730989123072213014) (lf 16577052686) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120967193) (lf 1152998479011381260) (lf 8120967193) (lf 8120967193)) (lf 9445854497302812360888)) (node (node (lf 122606218043535) (lf 954849992085504030) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570810909) (lf 882803943993278496) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918370892693662) (lf 882793493264105504) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 8658067577)) (node (node (lf 8412490009117514285188) (lf 1135043455203901560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744829) (lf 130851414065166) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407143526599) (lf 999920069864292432) (lf 131407143526599) (lf 131407143526599)) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 10920940896786848227366) (lf 8412471988117571960860) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 581699) (lf 120957017227296) (lf 581699) (lf 581699)) (lf 128108608659657)) (node (node (lf 96767761850508) (lf 107214061830190) (lf 96767761850508) (lf 96767761850508)) (node (lf 131404458745999) (lf 9150593961442522431532) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731087) (lf 639588118269378572) (lf 7449731087) (lf 7449731087)) (lf 2007219)) (node (node (lf 51131384602653) (lf 1116999922857476160) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543145) (lf 1466448) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 8117360104038119899150) (lf 68725987057749) (lf 68725987057749)) (lf 8658067517)) (node (node (lf 106113677910169) (lf 954857688666898476) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472877) (lf 1112516664463523908) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838113) (lf 990882084149657636) (lf 8657838113) (lf 8657838113)) (lf 1157564759124410592))) (node (node (node (lf 1543626759) (lf 3178845) (lf 1543626759) (lf 1543626759)) (node (lf 12550774947) (lf 1026930676673052700) (lf 12550774947) (lf 12550774947)) (node (lf 8412670172895966150788) (lf 107763951239216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040943843)) (node (node (lf 954848893111255172) (lf 1008913529116033048) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 97318390276241) (lf 1008916280176803898) (lf 97318390276241) (lf 97318390276241)) (node (lf 6241820741) (lf 720652911562194956) (lf 6241820741) (lf 6241820741)) (lf 7852564565)) (node (node (lf 103914654638221) (lf 1144031966183538774) (lf 103914654638221) (lf 103914654638221)) (node (lf 94905178124558541550665754) (lf 1112467182681440268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928797) (lf 8191093043734633545754) (lf 123709890928797) (lf 123709890928797)) (lf 1139548161054572732)) (node (node (lf 8265006124671624773784) (lf 954865385248292922) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4228341791) (lf 1153043562411065438) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 1044931877553176624) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162383))) (node (node (node (lf 1206988891270258698) (lf 3178861) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 4094009357) (lf 1008916278297755678) (lf 4094009357) (lf 4094009357)) (node (lf 15570903238) (lf 108864805060676) (lf 15570903238) (lf 15570903238)) (lf 8523735143)) (node (node (lf 7895918115861830975622) (lf 878307491728326696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 8265105231896812109908) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 7231970430594467725324) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 974935)) (node (node (lf 88521357615247) (lf 864776900026302492) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064504349) (lf 1112510063769780238) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664186958) (lf 1153006175592775706) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445881521099733975230)) (node (node (lf 88255274414894044026257412) (lf 1008922874427998292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738222010401) (lf 140746884644876) (lf 35738222010401) (lf 35738222010401)) (node (lf 1099005867797004484) (lf 1044942872669454404) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3227941))) (node (node (node (lf 87420906365063) (lf 3539321) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122137102) (lf 8486529186987256873000) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925315) (lf 15972810832) (lf 1925315) (lf 1925315)) (lf 8657952849)) (node (node (lf 120407194820755) (lf 109964250480692) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515671) (lf 12013797408) (lf 1515671) (lf 1515671)) (node (lf 8255152219) (lf 8781650055176219508748) (lf 8255152219) (lf 8255152219)) (lf 2056315)) (node (node (lf 8191210140627843104918) (lf 1116979578671136798) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714816837451367415836) (lf 1071955128343183392) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332690051153) (lf 990879885126402080) (lf 53332690051153) (lf 53332690051153)) (lf 8658067521)) (node (node (lf 3154452519) (lf 8264916047727113371672) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171377) (lf 96767358402586) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266394278) (lf 1044957166320730192) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178813))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 90119) (lf 90119)) (node (lf 11342766215) (lf 7896161310237346398232) (lf 11342766215) (lf 11342766215)) (node (lf 106115288670369) (lf 120956614574106) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047274597) (lf 8781650099156684619868) (lf 7047274597) (lf 7047274597))) (node (node (lf 927837191354318991) (lf 3416479) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 97318524477583) (lf 9297969755648862617644) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738445) (lf 140752253354076) (lf 14832738445) (lf 14832738445)) (lf 1056817)) (node (node (lf 981886983818403986) (lf 878307492936286266) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564839) (lf 12013928496) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 8191048001141289992206) (lf 14832853203) (lf 14832853203)) (lf 16980599019)) (node (node (lf 53330676293663) (lf 864783497096069160) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472891) (lf 891809491229130800) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510338081) (lf 8781650066171335786528) (lf 6510338081) (lf 6510338081)) (lf 8657838145))) (node (node (node (lf 873787397950718084) (lf 3162443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289445) (lf 7084324429206577840156) (lf 128104984289445) (lf 128104984289445)) (node (lf 1859779) (lf 96768029491236) (lf 1859779) (lf 1859779)) (lf 128108474212521)) (node (node (lf 1728659) (lf 117660831580246) (lf 1728659) (lf 1728659)) (node (lf 35737416622121) (lf 9372080991117006307372) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972559) (lf 5903651734897633214476) (lf 14966972559) (lf 14966972559)) (lf 2056403)) (node (node (lf 88521223397517) (lf 123158725681248) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622761) (lf 16577708126) (lf 12416622761) (lf 12416622761)) (node (lf 12839366271999406669852) (lf 9445624756539425865742) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224768221)) (node (node (lf 88521223381137) (lf 1144008873016803372) (lf 88521223381137) (lf 88521223381137)) (node (lf 139100905906333) (lf 1153030368271532102) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345474209) (lf 9445777891021384646692) (lf 141302345474209) (lf 141302345474209)) (lf 1157563659344150720))) (node (node (node (lf 11208351879) (lf 3342685) (lf 11208351879) (lf 11208351879)) (node (lf 128655344124076) (lf 9371954881531346681884) (lf 128655344124076) (lf 128655344124076)) (node (lf 98531217821735768159698950) (lf 127555160834096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 876645)) (node (node (lf 5838659603) (lf 954870333855924252) (lf 5838659603) (lf 5838659603)) (node (lf 797232803100295312) (lf 1117002671636545600) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832804037) (lf 6493992581253686394892) (lf 14832804037) (lf 14832804037)) (lf 16712114389)) (node (node (lf 14832607389) (lf 1035953271707844708) (lf 14832607389) (lf 14832607389)) (node (lf 16845873339) (lf 1112485874379390988) (lf 16845873339) (lf 16845873339)) (node (lf 8265136760400524181660) (lf 7231970438291049119770) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 115457138711704186634616894)) (node (node (lf 1351843) (lf 109964048859200) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 87970325725196) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 8781695110963702595632) (lf 7047258149) (lf 7047258149)) (lf 3522835))) (node (node (node (lf 774704907479523460) (lf 3457393) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11611185293) (lf 900825489865179176) (lf 11611185293) (lf 11611185293)) (node (lf 745539) (lf 130855037943876) (lf 745539) (lf 745539)) (lf 1144045712696983758)) (node (node (lf 12416458905) (lf 1116999921246863400) (lf 12416458905) (lf 12416458905)) (node (lf 103916265447589) (lf 9150621013826612281444) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167513) (lf 8560172032700990390284) (lf 5839167513) (lf 5839167513)) (lf 2039929)) (node (node (lf 105014166282383) (lf 1026906486611935260) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221977645) (lf 98416626106394) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025162911) (lf 792721500716531744) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841345)) (node (node (lf 95119098552453) (lf 1026943870007279712) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268288241712) (lf 103363622961166) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 9445804930211334963268) (lf 1892455) (lf 1892455)) (lf 3359023)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 11745419399) (lf 9150548914451132366872) (lf 11745419399) (lf 11745419399)) (node (lf 7121298999747529801888) (lf 140747824168986) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7047274537)) (node (node (lf 97317584773263) (lf 3408255) (lf 97317584773263) (lf 97317584773263)) (node (lf 131403519221903) (lf 9298023798844391161900) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449747535) (lf 130857453863016) (lf 7449747535) (lf 7449747535)) (lf 1007733)) (node (node (lf 33537319477275) (lf 1116999922454822970) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023591) (lf 13154803780) (lf 2023591) (lf 2023591)) (node (lf 16846151899) (lf 720654011073822734) (lf 16846151899) (lf 16846151899)) (lf 17114816731)) (node (node (lf 10625612834976808796184) (lf 1035920282936459304) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399599773) (lf 1112516663121346608) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838173) (lf 8117360116132747804708) (lf 8657838173) (lf 8657838173)) (lf 141304358969569))) (node (node (node (lf 1155205) (lf 3342667) (lf 1155205) (lf 1155205)) (node (lf 8560118009301034123428) (lf 9297933718055750565916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1459221259480481796) (lf 11006509092) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1049465172316979368)) (node (node (lf 12147990681) (lf 138551552508028) (lf 12147990681) (lf 12147990681)) (node (lf 4362477609) (lf 1117002670428586030) (lf 4362477609) (lf 4362477609)) (node (lf 102157552558725185994768402) (lf 693631313797922828) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 9224480056518695862450)) (node (node (lf 12684861595) (lf 138551888470140) (lf 12684861595) (lf 12684861595)) (node (lf 12953526425) (lf 16577790056) (lf 12953526425) (lf 12953526425)) (node (lf 123709890978005) (lf 9445723835731228196878) (lf 123709890978005) (lf 123709890978005)) (lf 141304224719037)) (node (node (lf 123708011454621) (lf 1008901983707070510) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298010295745849426076) (lf 130853897093200) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140752589668512) (lf 8560172052492199690288) (lf 140752589668512) (lf 140752589668512)) (lf 3383707))) (node (node (node (lf 891803995751956615) (lf 3277151) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 26941055082509) (lf 8412471989217083588638) (lf 26941055082509) (lf 26941055082509)) (node (lf 7896134315035445444742) (lf 108864268189756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1024101)) (node (node (lf 10268893319) (lf 1116999920441557020) (lf 10268893319) (lf 10268893319)) (node (lf 1466419) (lf 1117010368754810966) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 7231916387398939181068) (lf 1761367) (lf 1761367)) (lf 16980549813)) (node (node (lf 18144022454287) (lf 1117019164512288870) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150620029082) (lf 990890333708189708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976408625308) (lf 8560172040397571784730) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304358985951)) (node (node (lf 1351717) (lf 1144019868133081152) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 107761535320076) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425541) (lf 9445615774628938547260) (lf 128108474425541) (lf 128108474425541)) (lf 3326235))) (node (node (node (lf 918828892453707908) (lf 3539315) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915728511117) (lf 1117002670025932840) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679555) (lf 122059079008326) (lf 1679555) (lf 1679555)) (lf 1144045712428351662)) (node (node (lf 85232590831888008332066826) (lf 109964250415148) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16443154597) (lf 9396215820) (lf 16443154597) (lf 16443154597)) (node (lf 8120967253) (lf 8117459182130410602508) (lf 8120967253) (lf 8120967253)) (lf 141303956283577)) (node (node (lf 122606218076311) (lf 774706006990356510) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311917) (lf 1071955127940530202) (lf 68723839311917) (lf 68723839311917)) (node (lf 8265145767599913156766) (lf 7231970441589584003104) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 8658083937)) (node (node (lf 125906229436549) (lf 1035953268285292644) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228420168508112928) (lf 120955809267726) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 131407277777095) (lf 9445723866517553774662) (lf 131407277777095) (lf 131407277777095)) (lf 3391797)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 9297870667660967264284) (lf 1384489) (lf 1384489)) (node (lf 9445602264933327044768) (lf 107762877497376) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 66527500738601)) (node (node (lf 96766755192972) (lf 107212853870620) (lf 96766755192972) (lf 96766755192972)) (node (lf 16040583343) (lf 9150539918246993887276) (lf 16040583343) (lf 16040583343)) (node (lf 5302181903) (lf 6493893502061884063756) (lf 5302181903) (lf 5302181903)) (lf 2056437)) (node (node (lf 51131384569883) (lf 963877535526600768) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543157) (lf 13288529990) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 7231916388498450808846) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 88521357631633) (lf 837764098355052588) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115557138589) (lf 1112516663926652988) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010313249) (lf 8117450188125295378468) (lf 70925010313249) (lf 70925010313249)) (lf 141304224751809))) (node (node (node (lf 1613957) (lf 3260753) (lf 1613957) (lf 1613957)) (node (lf 1044936280432255140) (lf 7084387479601361141788) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7822338331541218279556) (lf 130852890460196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 909419)) (node (node (lf 14295670941) (lf 109964250251288) (lf 14295670941) (lf 14295670941)) (node (lf 97318524493969) (lf 1008916279774150708) (lf 97318524493969) (lf 97318524493969)) (node (lf 8043744303020015894674) (lf 8781343810401557757964) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121131061)) (node (node (lf 10805813389) (lf 1135023667417153620) (lf 10805813389) (lf 10805813389)) (node (lf 16711622809) (lf 16577839214) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 8117288053041151606810) (lf 139103053766813) (lf 139103053766813)) (lf 1153060609606975676)) (node (node (lf 123708011454609) (lf 1008905282241953844) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592303) (lf 1112516666074136668) (lf 4362592303) (lf 4362592303)) (node (lf 15772459235) (lf 8117459201921619902512) (lf 15772459235) (lf 15772459235)) (lf 3260685))) (node (node (node (lf 1155085) (lf 3359079) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 9371720695450234617886) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490503876) (lf 127555966140476) (lf 13490503876) (lf 13490503876)) (lf 1957999)) (node (node (lf 10671546503) (lf 109964250300446) (lf 10671546503) (lf 10671546503)) (node (lf 1482931) (lf 1035953272043389028) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 8191147079233580695564) (lf 122609976533143) (lf 122609976533143)) (lf 991351)) (node (node (lf 52229017165839) (lf 1144052856904466556) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026781) (lf 1071955127001006092) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690001951) (lf 999883785980477466) (lf 53332690001951) (lf 53332690001951)) (lf 140204578824415)) (node (node (lf 55528894308389) (lf 136352864796792) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 122055186694156) (lf 17114325151) (lf 17114325151)) (node (lf 134705812644005) (lf 9445624786226239815748) (lf 134705812644005) (lf 134705812644005)) (lf 3211553))) (node (node (node (lf 9961593105863866925062) (lf 3424633) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941189316623) (lf 8265105207707556298792) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794255) (lf 14764703824) (lf 1794255) (lf 1794255)) (lf 909393)) (node (node (lf 102815008792731) (lf 1116999921649516590) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515699) (lf 12013748250) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 8191345237617185357836) (lf 1794139) (lf 1794139)) (lf 1153058410315284664)) (node (node (lf 122608365592719) (lf 963857191340261406) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570745373) (lf 891811143248035872) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371950412022486253726) (lf 8117450185926272122912) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889590881)) (node (node (lf 8412526037914533249156) (lf 1144050654458658936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691323553) (lf 140747018862606) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526567) (lf 1044956066809086032) (lf 131407143526567) (lf 131407143526567)) (lf 3424567)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 9150341751067296202780) (lf 97318121824421) (lf 97318121824421)) (node (lf 680003) (lf 122056528871456) (lf 680003) (lf 680003)) (lf 136904835915977)) (node (node (lf 1204243) (lf 107214867136570) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 9298167914032467279916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972615) (lf 8117206980551277395980) (lf 14966972615) (lf 14966972615)) (lf 2056439)) (node (node (lf 51131384569869) (lf 1135014321366990912) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120705081) (lf 974928) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 8560081961807954444302) (lf 53332555767837) (lf 53332555767837)) (lf 70926889361469)) (node (node (lf 123705863954585) (lf 963864887921655852) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472861) (lf 1071964475467087940) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010214945) (lf 1044925280483409956) (lf 70925010214945) (lf 70925010214945)) (lf 1157564759124410560))) (node (node (node (lf 2617368583) (lf 3195229) (lf 2617368583) (lf 2617368583)) (node (lf 15772115117) (lf 1135017067730141212) (lf 15772115117) (lf 15772115117)) (node (lf 1630279) (lf 108863462883376) (lf 1630279) (lf 1630279)) (lf 16846282987)) (node (node (lf 954862087519273106) (lf 774704902311346204) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 106114751766673) (lf 8486457139288823463994) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330785989) (lf 8117288045344570212364) (lf 121510330785989) (lf 121510330785989)) (lf 7852564533)) (node (node (lf 121506840682637) (lf 1026943873429831776) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819341499) (lf 806229005090111500) (lf 12819341499) (lf 12819341499)) (node (lf 139103322218653) (lf 7305703371390492999706) (lf 139103322218653) (lf 139103322218653)) (lf 1153060609204125884)) (node (node (lf 8265006124671624773776) (lf 1008908580776837178) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8523341883) (lf 1071984266676387944) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 1071953475720052784) (lf 1876069) (lf 1876069)) (lf 3211535))) (node (node (node (lf 9887652997285959254020) (lf 3195245) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879686309) (lf 1117002669354844190) (lf 11879686309) (lf 11879686309)) (node (lf 15570903236) (lf 13153992772) (lf 15570903236) (lf 15570903236)) (lf 7449927727)) (node (node (lf 1253401) (lf 109964250382376) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 9150548947436481200212) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 7305757406889440149516) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2040055)) (node (node (lf 105014166282395) (lf 109961632940060) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860085) (lf 1071955127135223822) (lf 68723570860085) (lf 68723570860085)) (node (lf 105784551419033653416149022) (lf 8191345245313766752282) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9408965512754617893054)) (node (node (lf 99517145063587) (lf 1135023663994601556) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738221944865) (lf 84671925010446) (lf 35738221944865) (lf 35738221944865)) (node (lf 1099005867797004452) (lf 1071964470836330564) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3309861))) (node (node (node (lf 96217938927759) (lf 3187075) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702695) (lf 9150611973642008690728) (lf 11879702695) (lf 11879702695)) (node (lf 1925339) (lf 17180917840) (lf 1925339) (lf 1925339)) (lf 1056873)) (node (node (lf 120409073901723) (lf 1008913530995081268) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023609) (lf 10738393120) (lf 2023609) (lf 2023609)) (node (lf 6241869851) (lf 8781695091172493295628) (lf 6241869851) (lf 6241869851)) (lf 8523849851)) (node (node (lf 8191210140627843104910) (lf 1134993977180651550) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95509714830349899516968988) (lf 882803944261713956) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329693) (lf 1071944679627030560) (lf 70925010329693) (lf 70925010329693)) (lf 70926889394241)) (node (node (lf 6912548903) (lf 9150359763266782461976) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171361) (lf 103364428267546) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076843046387410583718) (lf 1071978764487606352) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p25727 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6021a7c2d9079e0d3a653cca70232043c08e8cb0994f32fc08f8117194d32fe65f81131a6d3dae352863f0bfe19c27b4c5970a513d9e16c834e9ecb19041224f6385fa103a697c71d0e4634ba26ec6e509b93d863578f2d084e12027afc26714e93d761338f5b838e092242dc87910b53d6632082469eaf12c4357486b90d61a4a7aac7511df93d4e017812d014a030a7a8c01d03e93ca614c86411e513d3e0a68ef09e9b3cdc3574f4b805617143d54f498b22149a7a3c59d03253b760b98edc9e8b10842418ef69e77120c79d4f438612103a79dc4211e7615127a0c4c5097e3cb279fc4c71e7b108479e4409819a102279ec03708793cee26284bf1e5d3a1e3728e869e73071c0fb4f37884e190c2404f338c8a3cca79ac1cd004d3cce32186ae9e630a6477e4ea58a0a3a923edc8030fb53cbe79684809d0b1b947424f2d8c7e18f43574f2b87be064a794c24b003a0222793c2eb06253c960a28f049e4714147768e750ae53c862c785249e3f073412548638b4a218a78ec7590ae53c6e3a8866c9e331b0c39e4f178b46396e2418e5a9e0b00c47824f15884e1aba789c6411e1d3c462828ef69e1f099c4ff4f0d838e090a783c1271e0e01a2785c32f081d3c262bf85289e0f11c40814ef5802a041a3ffc1c71de91f2643287fe8f77200c3dd446588ca118408687c89e0b099c0374f038e9a19b23ecc8650fb13c06320824b1d8e091a77fc881107d3bf6320866c9df7022c14c80869df3022c76d801301053bde32084809deb099c0f84ef38a0a15ca778c09d010d3bb628287511dd93bbe2828eed8b4215ca775c2991dd319044ff4ee78d9a1cda772c11d0a513b8e21084850066176421c4ee1814a1cfa76fc64104953b76052851102053b6e243808b1db304fc0344ed78dca1b842bb4ed58dca1b842b64ed382ee0f540444ed188e611b4767c5ef0cd53b360478ecb851e021275dc1691d753b261a281048f9b21943e64ec7838e09ca746c1c70495218e3a885728e531ca439786ae90bb11cc23685ef0ccd1f2642e886310fe21443e487b91d193b1613582c2908b3ac44224ec387f6102c1894ec185ba0b6c0134ebf9d6a38826c1c58d0b36360a75ec5ef08aa114275dc29901113ae614c80849c1305a42b745998b323ae42c1858d1c113ae62cc8dfb0af638022ccc5850b32163c6fa4eb7806e120c26384369d6b058c0b383129d6707fc2d94eb190a2218a757c48500dd3ab601c843a8aeb0ccc07445718aea11dc2b84eab81aa136a3fac6e107a21fd23aec6e10eb93aa637f86d90eca19843a24ea785fa0be40c14ea58b46152a417c82f08d53a8e40988329d4300ac74fc05b09563a763dd880310713a6e19580ba9d330f2c2084a738dbe29ca37dc6df0df5217e440885e9c671b7c7194807900e0b8a74bc3371c650cf6169833c9d2b2014445c88d11153a4e281815901dd3a4618484169d1f3a0402d4e8d80b2000c0774e8b8f7e204e44088129d131f743d84e8380563a0c02c4a738c5229ca743c0d91d0b12c426e4e83885a3a063dd8803103539fe41088710f811fc643c87f08ff322343fc4e7d822a2fe273dc2090bfd39e60bf82e29cef1b7c31286f490d30f5433542e385a20b8a3f2c8690fc921de404887910ed39d6382873690f71f94434887a82ff1fbc43a417b82f60c240bf4e7383221ecc738c8810fad203636787388f5b1eb44064e6f8796105a736c6df0d920cac37a4807900e1fbe44387ee8feb1c443ae47af8f5e1fd417a47e390f21f8a42bc88d10ad219e43488669cd71aa41894e698e0a1aba733c2890625399616c86e10e221aba178c2d705e10cee169833a9cc7215c44687e09cc31c143ad49ff838e09124fdc9ff09de27ea72fc1c504291cfe28581028e771cfc34b873a9cbb1b2c39e8e2f8d4a177a538c6cd0e7917961db83ed05ea38bc40245e18dbe29c220cc5e10d32179220ac41905f2105272dc13b098e151a72cc1611caf02940814e55827e394e01980689ca31b442ee4e4f866608d2726c1371c9700bc0344e4981d205ac1894409865e067407443f988120fe4189486190c2205643888149c3f121c017814500d129ee19886fa94f300cc70f44518846114253bc6df14e529d6019848500d529ce19a86fa94231a5c35384cc941f09b403547498db20f043a4827d11261fae43487ea94170344074423784121802118c23105f608da504ca091416283c2718a1094e30cdc37c4a0d941a29e453d84e314e928365068a7709ca29ca506c4e909de29c2504ca07141a13945044a0789d213bc5034e47842216d42fe4e458d8a1bca721c2850cd51eae02d87b50f5620542174e41864a104a71fc7b71c7b21944214e3b88361734016842e8fbf21443ef4e398a1a1aba71bc34102be040271ac5110901076e01481db00b7014402d4e338d861bda03bc05300ed38c61418084903b21fc40e4e2f911a1fd2716c025003a17bc2284e2b808201da714c7b10f7b21fc3de47dd90fe1f220edc1db0f6a21c43ee4e27894a19ba712c6e304120c4a711c3d10e220d3a710c4a90111387e24284389c3b0ee40c383ec9c370cbc0d880e89c331b843328e178422180a540c6070c2a2a0270ac2bd00c609ca0ecc31705a207641b382e09c27034426d4e118456088c1894e0f8096114a706c31706a60f9a2d9c5b30bd1) (q (ReplayFast.packedGroup 6 0x107443c47af8f5e1f8410e502f8ea216c2816d027205706443ec87c29d7b04c475e5029809a0c4a813c49b02ae01d2812c041092e053c0868e2980ea38a402c4f95838e3e52811c0a51cae00dc26380bd01860334810c32901d1407e01585c5201f403c02c501d8c8238d2706c4a11c1915fe2bf8524a037091400b806ea033093c02d5017839a16f27ffc6c91ffd21e625e8878a02b126c0ac8078a02702ec36a80bc9d7312a475c4ecd89523b32808c05b201f3a04217500d817602f4805c6d505e1402617082750bce19aa803c7170a4940164108840a0071f1c42550018a2a0d340834ff389363fca7ffc32b0ded3ff605384b6818b0b8473f8e2a817f031400a80be9ff7144c3574ff9811e3c8c147829b02ce058c75a8e11080e0b2a7fbc15d1f813fd60ae8fb91f813fce0ac80749fe30f44388875e9fdf16d42fe4fed810601141894feb8962136a079c4ff01e53f3e27c8fce9fd31eec02c4fe7885a3f9640e8810879b0f347b34fe38abe213c4114fe18ea221727efc03104da019a7eec7510ad93f6e389834e9fb3034c06b80269faf1ef403a47cd8f9a1f0c03a4fd58122098c7e9801700cd3f4e1318f729fa317bc2264efb89523bea71ac4a51c693f3e2bd85269f9b02f436981eb06520bc27e4c0311f913f2e0488fc49f93099c0334fc784c6019a729c4851ca53f161318a749e6307247984fc3905a21627e0c1251cad3efe35384dc9f7b00dc21d4fbb8ce215c42f384cf08893ee623b8283010d3ede0e280269f6b130c3574895881a0b2a3fdc7fb11293ece23485289f63049475e4faf802e09127d6c5d30bb61aba431c51110c53eae362861b0b6a177a7d4c7510f453e9e2f384449f2f00d47cb4fa38fba13fc7d180ee9f4b0bd44484fa3801e1ea279fc4831e7d3e86015842c9f3f11547bc4f9d8c823b3e2508ece9ed70a3c0434f6381ca039c1894f4b8942113a798c5d10bd616f2791c08f051e12a40434f1d88f20912781c4a300923ae2776c4a30092022275ec0a501793ace28385090ba61aba749c0411d07134c2214e4984f238aa3a5c1590e9638c600480749c1b17bc2284d378092203a503c0410885223625180490105221e2548f28910b12947914881819a392243fc69f1ed521e60288e8290e3106c7a5486f84be38c23d5c41b0f5521b62548d3690d718fc7814863894a218a42ac4a51e391d2e02a8e928db71b6c75946eb89ea281a2d9c6db0b6517a636d85e8885b106c2164431883610c2215c41b085510be20d842e8daf1b5c37547478db21d1a3a2c6d90e95111e36c8744888b107422340f580aa03d2079c05501e503c602a80f08883107422042e1883a1112077c05501dd01e6029807885a30b4417042e585a20b92039c05300e501ee029807a80eb014c03a4443883a110a428c3b51c190166028805880bb014402e405f80a2017a424c1251ec520ee2548f30901f128475e4803894a3bb2050c80f01411fee40787fa8fa7203c3e942f590f20bd23e7c8030f9d1f1640187c4895f220425747c791021f1a3e8c8550fa120b6443886a9057221c44247e7911a1f9a400c8511001208643888208f5321fc3d4401190fe0042414c87f10911a4e4378692904f21b434944af907612ba235c82d08d51fde415846a8f8f20a423547a9904e11aa17ac7f705e902863e380a080231ea40084e2b892e014c7154e978dbe3a5a754c3c11d5139ee3718e7a9d5712d47554e618dc2398273bc3351ced3ab62108eac9c8b1b7c7224a7b8dbe29ea723c6e31c8d08de371823688a7108c229444d88461132707c4231c1d1d7e370875e8eb71b843ad44b7884a12da37cc6df0df11bd636f86f48de71b7c3794437884210da37bc6df0ded17fe37185fe9c2f1b8c70b46038dc6180a2fdc6e30bf5076635f81d88bfb1b8c2fe46018dc61802227c423089d16f621385bc886b108421a443d884210f221dc421087510e621084389c5b12847164e138dca384a26cc6e509b1138637284e089b71b9426d44df8dca137a7c8c4211f210a6e254829a94f3108453c4e31811e0a0c0ae808708f227fa432c08f0092128c718484f90ca213a7cdc021047a041a7ccc25f13fd3e5e18980e705d602ea7cac25f03e93e4e11381f49f2300e424184c50bb610f27c7c4a109013c7e2848f1e9f1b134c23584431052220440f4f8b88da11dc2a34f898b9e17543574f8784be0a0c0e3824313fe11e4322834f010d3ade2108eb69c13129c28285a31c113b2e2548eca9f0b071c7c1c03503e91eae015825b0b9a1eaa7c0c70b04913ade22e8eb69eff0fdc14682ca9efb0244243813f04c601b276cc091090e3b627bdc4a50a0a168c2b74e639cc6086a7bcc4211d6d39562418e549eef04ac39f4f758d961cda7b9c641050a09120fdc7230a5107ce0fd801703e50a6e023829b01093dc6365873c9edf0cbc05d4f6d82da0c4a78fc5070d5d3c6601587aa908b211432a4e718f463c643d247cb91021f2a6e7c2671dd535c63218f1e9a670c4c0238291011120fe738883e99c31bb43d34cb99a6632e4655811119c134ce699810d02363522699cd71022a34ca3d9c8810f6537266e4871b1b9d388e16c8e229087210c43288169abf357c67b81171965357e089811f1abd3d8e0ae8ee08e1f1c3c3ae4295852a0c4a69bc753053a19b265fc3c91ec6) (ReplayFast.packedGroup 6 0xcc0e08fdb0f1a1e4476f8add1c1e2816316845909d907b60dd85050a16005c500818306220c1423f847703da281478f85b50cd60a1411d8acf005e09ca567c4050e620eac05cc0b90a91281639686d10a91280e0dd85050a16005c500818301b20c4418683051d4e11fc23b866d050a280c2998731140a018483d8272940b07043cb86ea940711fc23b86670a0a142c75385490f3a1b1c5708f1e94030f4c1e78ede89db28042768a0309d22812276c4ed09d62b4a500cacb140213d4567510b86160f4c56f4a09805e025a0ddca090a9213240dd510984aa3b02831c6b720c5220e3fc888295b718643078ada9d8300ac747842c974711fc23b8b6b8dc61b843334ae588fe11c4037801704912af6089805c9477012c22841bb837a28ec55e8a090a16142420290c307f6102c0dd847f08ee1e7433586e105262b94885824916d62e8c2de8f1f05ba0b5c745c03501752e8e0de8abd08160fec3ce86e116d607b40f58ba306262eb605180ba97470b7405d4b6b8f3a1b840de8405081a0fec20581bb08ee09cc0308b6b08a6006c8064b6b96d62e3623d8305009e3b025b5c313014640325b2ce8b1c552b9655e879d0dc2142c284840521861034283850508fe11ec5b284e1060a036c06a8f1f039a09242de802703da2b925b2cabd0f3a1b842a4850b0a121014861840d0a0e141423f847b08ee2d9475584db060a036c78f8451039a09242de8027086607b420c4b658a0e141423f847b1d56136c18280db1e3e07347988249004e2b960308272957b11fc23b87910ccd28ee50481bd0a16142420290c30816141c28286e315be2b7451d84d90bde1be251dc1bd081628242858509080a430c3718adf15ba442413a85e7081a14145728f1f0df217bc5b28a3b17462d6c5d68e2b092e010426987c11042111251dca3b0b061a245c64a3b947629740768abc96cb2dac5b38b65221b134c2c18acaa213187c37c4ae58dc62b7c56e8ae18bd61be256fcedf1ae20b6c78f4add8cca1e72504c1bd08fe11dc299872d0f2e1e3433391090dd728243758add09d6139c5704add95be13c457246eb89e61bac2768adca21711ec010801d002e0374105507b806a02fc05e82d720f52b3656686150c322b62566ca6f0c2629aa534c60508b608d45678acd0c2e29a2884c6e30a0e141426d83051e3e17d426c50b38a12142c238847b08ee0a6485991091fb63c0476f80171db544260de90c31e51441e31b848f0f514416419908aa20705342b7506ba0d61eda880ce3101dd43fe71f8526a1fb13fc29450fb89f212343e350f989fe04447a450f78d0a369a2a7c04105c115262a484710a9d43862c684aa80b31ecc3de90e100b143d60159098a1e720f429447438e86158a878c14904de01b2877c829102143b628881610add43ae391852aa1d3210c29550e78c9e191c23547cf8f9e211a14ac49309a60a52872c42d1086149a871c2e9017543860008074a1bf11cc2388345020e008412450dd897a149286dc58d097a12ac751842ca1b300ac02c50d7814a43561a28106a1a71a5c37b420b804e3b0410583128e131c1c3848480a1a30f0422350cf802600740fc50cd853a059c04350cb8842120c24050c9890e04fc2a34f1988363c62863c6411f314316382878b0e69430e1e28f66a18301242518084a17f1bfc22343e986d60b8a1dcc3b907d1182685f8a6f14da182453550bfa17e185c3088ad6a17f2b6c3058ad8a17b1c143ae4f0989f23c2285dc09100d942e628284a509013e4e01c81c70bb23e4a85bc029216b096c02d50b3850619042548ecd1e46120400e815d1f0d389e3a88e269f0f3f6c76f486f90de3e1a858c26d00dd1d7e1eb875e941f00c450750af8fca1fca82fd05f1cad421e2829086a15b04ac2858546a15711fc2a350a9808a0fe2853c5a11fb94296017814500dd428e2658fb4a143144484fc12d1cad427601985d9044e10f413681f3016e01ba84dce9d2115426608d8058a12f142c0834fdd894a3f72235c46b1c7a149272cc1251cb1425636f862ca0bb3f3c27c905ca12700e42ec843c9faf3f5c41850918f8a20e2847c0911c9942360a78074a11716542555089904220d2843c4a70add421627f87c6a10705a479150818b42152a83fc7bd20d941f628881809f9b00cc7e650658da6419283dc0a3062541e63858f66a0ef037c0605073811a098c839507582ea020a839c28300d60214239801d048941662879058a0e300b42e68430a0df071c806506d8082125c03a506b9c7a3d22834c83d10821f7440a80ef000610b2833c7c5204d3f360528f531f9a3aba832c1eb05e141460969050a0c70c6c36b50618a96151c36687070d5d0f4638883d10eb5417e1e78106a0af415c0374f6b811a3daa82ece3d08d5416e3e28846a0b31914240505784c6026a82ac4e30885414e2ec81f6a0a31214827c26300dd3d2625e8f48a09b134c2af504b829a395a824c6cb0bbd411e24c87a8852b043428181510abe212c42687cb104203bc004844285230a4414a504589ce0642821c17502ee0c4a25ac4b509b94106098903f814a041a811c50b0262408a81ec0a709aa12da81dc2df03b940e60f18026a06f054428180eea06b0114819c047062540c601c84710a2a144c7d6843c9edb05c47b64e6383fe398c36d47cd89fe053c3e680ee90f3))) (q (q (ReplayFast.packedGroup 6 0x19a807c2ed03e140260248e0c9fd304bc76e4fd1827210141d84faf822a03ba7c7ce3f00b93ce60e28f969e5312a402485f508a13c761a28246940f125c5034ea780821ef440e900900ed3386046828319c201ac00980171e3a0212670c28308da11cc7d79072904b3a4c020906710492c1627f811101dd2b7e08e858115b713e40fd4a07903a1ef40208a0700ea133c8814acf838e0d141244ac784aa016a557c5291fd2211a555c16911192aa64208a95902a10aa545d0ff00b9012e02590289513121421b4a8782261d2a542c03308792a0e24a844294df008400b80c094db2a742798a9494d3071c0fc4a679e7209ca52fc48d095529762118f8e94b7043486c4a278092128c2274a2589423f42511c32f0825283606884dc93af0c2417c80e892c725a44b084e512c527464b484ef12c926d6241843c9017122c3d0c59b09551b7601a80c10bef00840fb45e586aa26d229bc497140d14ce24884aa89db00c4133806a86e3095c02f436d828e02fa1b0c487029201ba1aecfad007210f211ec36d06e20d8455840b98172033c5118353144d033e05c835706ba2a12064cadb14de183453640b9944a2a0c1b48a8881670b6416b8ea6815b1cb4670407d80fa2a3c5438353151501f603e8a8906be2a1203ec35906d62a0a030c47f01661e8439680b900c23cc488840618f421cb42998acf016602b4030847f08ee01f40d8840b0f1a2e8c333866d1e3e17d47c3845901a227444eb84e513a501f603087a10e621cb403e85e5047a14dc2998acf016602b428385090a16141423b81850ec206fc04b82991e52079c56f80891ece3c7c2fb85b50bea033c17c8e4f09c2032203ec50b0a0a3f6c885807d0532297205cc7a10e621cb42f2823d0a12142c23f827309da2e8c05c45e58a1611fc23b8285221e01f2276d10d048908f623887a10a6e3c147ea872d0e6214cc56780b3015a01842838505030a03940738e1f1c2606c40cd823d17463e1a11ec5050ec2079c56f8f1f0bee13b42da85f5045a032622f823d14d2299c52f86dd141a296c0fe831d054e032458285e48fd71fac4054a67958e2b1430b8a6694bf2aa455784e51555297606681828f43018423887a114ba06c47264a5d815a1e9a3d0c0ad0f42281620287a68f4301840568a050a1614243d087a707f602cc780829317463d8a52dca5d14be13a452d4acf898e403c79a80b300c211c429b872d22262b3c7828033087a177c35085b521662b7e285847f08ee2b7c7118670819711ec06780cb004d42ce14b82931ec52b3e059872d22263cd428385090a1611fc2388477159e10f48598ba31f59444e23f85eb22232e8c78f4acf8e5a1424285847f08ee005c01c8acf0dc6443456f910f9c4619b2886c285052e09cc7b38248a167177c0e685b5159f199c3358e23159d403e05680610a9206a43d34ae18276131c01b80c2941300ac02d498d892201da2f8c619131902ce16c869d00fa0a1485940ad80c2142c282847f08f611dc36f833715c202e409d80e50df228242a480b3015a009c2f8900f009e17bc33582851f0e42ce58e8689160d403e23f829910da2b7c16c83128be311fc23b85f1052619aa504c6df08fe11dc3cb8789107619b43338293050a0a5c7c385ef03062e3450481be9f0f0a4c14b83129e6b0504763c7310a913a9e0a084050e620eaa2f5c5cf0bd6405a570c72d0d8e2b7609d854895a709cc4cd4acf84920a141394061827601823a5c7dd0f7a126c3a547a19c46430c3d04a05881a1e9a501ce8100bd2806015900e83db035401340b985b6073478f407d83ce2b7a030c0612166018405c84050e6207040de854900fa058c264873104c209a414c81e7049a141c282847715be0b6478f84db047213b422e81ed17ae2f448868bd283db13b40f6423d88ba31ec644910d18e107b623b85070a0a152426d8239097207b411e44ed88fe11dc1d6c5eb0cd508f622e8f791d8236bc3448ddc847317d422941ed8c0a152425c845d1d823de434186811b59079e23f847703771b8c370867081730a64283850b08fe11dc1228247003a0b6c0e680851c4206847ed87310762152436a8f1f1cca1b7c3d040618a1606ec03081e71fb6101439883b1017207b20f3c0610a0a142c0dd8ea708fe09240108017038e07b4806406180c2141428581bb047a079c11c872d09da15220f3c5050a1606ec030823d1d4e005c0f38edf05260a14116423d9d4e3f6c1e7826504c2060c186822c80c306ec285850508f601841d68a01079e08f47ec818294030eb403081bb04721cb450085488473142c282847b2216060c18880d701a62b7c11c8026940306ec03083ad0a6613b627686c70f4d13b6285850508e211ec0d0840507f61034034818301ae034c7638026875b01840dd850b0a0a11fc23b81ed1fb6092412382db039a0a5c0c1831101b23c7c3968549098a1b1c56e8e0f08ae13b20f6c50b0a0a11ec202873107620eb42a482d70daa0f3c0c1831101ae034c79a8f1e80c3142c0dd847f002e01841248fdb080a1cc405c83b080c3005c0dd850b00c209841428f8680c301842028a090381018603081ed140606ec282850b002e28040c180d906220c1423f84771fb63b7c33282731c1e405c01c8f1f0e5a15243638a0480c307b450181bb0a0a142c00b8a010306036423b806104d2) (ReplayFast.packedGroup 6 0x12e42df836d01860ccc2fb51f784d23f0a894d129159d442e25486e10dc60a6488551f58d0619e470151f38e8219c28f8c0550a06400c77a51ef80061f745824adb89f22b6a8f6c36b02fd47ae1388fc2a3d30b7416b80c0a3cf16546e051e580062c127e1c14300cd1af63e58b04897711042218001008610bc21685b30d7a12ec7e14e8b81463a2a8f1ce3b102a20d440551e1825e041a8efc4d31de947660e391d8a3bb397c18951db810a11d423c84a7004e092c04080fb81a603ea8ecc265201d475e0a891c8a3ab099477551d38d0235b28e8c6810cee371a8e7c67719b5473625c842aa3971a0466c4a6984ca29a21b6c2ed06d947260878f2aa36705dc14e8eeca2af128c8d9473f89fe1cfa80dc75110750526243814904d2406a899cf53025a121c28590a52266455a792c4871e491cfe088852681530334054873ea38f09c480740658a2205cc25382990112021c00d801f0206019477b51c58a161532777cc771dde31fa86fceb10ca93bd60a885030abd2b9613483450266437c5728ef500dd470e052812d01794706052812f1d15469e02a91a6a28f14448a345d78bae1aba8dfd061090146f61a2817c81f70f3c07d817ca37704742c08adf107e3caa8c6c487231946e608c8192a083142c82051b78b2e40e61f1819285170a2c04383c9059107be0f7903893e30b5c16d81f893df27bc30689f0a0eb011483a51b589fe045429451b38dc61b9402484529d03017c740842ca36313fc27c8c08a35f123c2458c72a35b10042068c5aa357122c2468c6ea3533a8c8a451a78a061ea28d2c50302a203c28a9d1530a51468e16e82d9020d46860a687410ac51f2602f87c906f1467e0a3854ca33b142c86b504b825e412a8cdc0a5025e00d417680c2a33314547fd43cd84920f341225197891a436a534c03505da29a20afc15f1f6e3e5a8cac4a702d2021a8c9c6d305e13fb675a8feca2831b9406c8312a12b1b8c84a41b982723d8c0dc512b864a1be27d1c2c705920cb411947cd82221f32744c0551f45209608a8e88847b125c41240cf847a033a893c48b21153f367e68a8482ff0c6c0bf50b3822242ca84ec5a5224d3a4e3ba9140971b125c7494abd84ba2af2437c303171901862d38060895f023c437441f890a427216ac41f095d028616a80a08cdf0f2433750f1811644aa839c09120e5153e24b854e959f09945674239894208e22f5c6430bd53cd62d38f34a19b121c8784f9384be3e4a7b5c4a92199218e2548f6a8db70584431460b8c161b6a769c4a71da5429624390a4a223121c8884a8980662a22542c4851509405e3219016a32303447424f318c7a3cc2755c6e51d5539de3628e76a31f27dc4e7877913f146362858a5c9d473a8c217518b9ffe18b28c4c0cd0301461e0af8ec8a30b0f1c14f51838b3614ca8c0c4f90abd41ae83590f482b7029471b8401024a435c1a2826108fe431c12483a9048e056c00e801705d2082a8bfc2851e3945f624890da90d321a433350e39ec6438a8bdc50522f3168c2a3500f806a403a8bbc5d91d593abe0198eae9dc304c477051758e460df28b9c7951d2d45c628581350a9938de0948e36a2df098419f8281048545b6014825b00bd45ae19b86f6a2d3124487051678056436a8b2c6470f51458e081847701053f3e25e8fcea2c302ac013515f891a15f42555149891a45228aecfff0c65456e27c8528a2b309544384f15884a3c528abc487214a051401780a50a163d4c05e854d0d9e0ca413382f0a2ab0234765515388c212aa88ac68918a11bce36386f29e5f4454715452f884212fc2978f2e9c8719047215151883a13e424987a8a29f15a43ae4e598a2239628a6c8350f41452e27c852a9557023c5554fdb81fe3f6a8a4c5890955451e0528108a27b1244845510789723e82823c4b109b140b627c9046849f093c02f487f82ae40b23fdc87f1ecd19be0ce8a22877f0efc381833b0ff6111a334c66f08f219a20bfd13d02fe418a56dc57d220e20f456d50c7814a04027dbc423009a3eda741c4931d0532e614290c68e4b1c043924ca7994e32e230bc6b30c2e451619086d6a28703640c151418d62186436b513f83fa086a89ec6b705a144ee36782f0a2731e5c1988e3294ef29dc0fb4e959116111a1dcce9507713ebe2d181bc9d1313fc7d78e8900b944de398854a86571b2419546f98792104a195c32b0df144d619586c905e13a9e24b8ea6a2670e8c2a647c98f921eda898c7e3043544be2118425141922ae4558026a25b1e247194e9986621e4474c512b82ba049c7838069003611b4041512988fe435a2f0c6c70bc1449e3aa816b0ae544963e28852a2470e6c20a5121940e20c2826c4f92099447e08d805ca223052488850198052406286ac50b21a91cce39986ae9d93142c09a8ec8a23b0bb40f9511b9c4615c286bc12f21ad4466024802685cf0b9c11481f0a22f04b4725511584ea3c4a888c0312221444e3578f2d084e42e2888c27100dd443e199822ca21b1c9c357510b8c8219c2881c4cf08a543fe147808d2181338623e802682a7098c670403d807a054c03a4f5184de338279bc0131ea11a962fd86010d4a35c479b83070a223d9a859c4ff029e03c2839c13d04de019a039c14f03261f5c3ea87cb0f7a01e40398461001203ba833c0a902b6040a814c269027a)) (q (ReplayFast.packedGroup 6 0x19dc3428b611cce34c2375c6eb044e217401591df035e0fdc2038e8f085e16fc83d46eb80561bac2df90108dd7089c42e802b1d1e10b479584b91ffe18b422486eaa0f74254015842d1e5612e47ff907b249f17cc31652458dbe1b843d2511d84d6447242ed24510ba0cca924d2490381217642e924518f632e43398c7ca49b18dc925ccb918f9399e7bf8e66a49303340df5245a48a217434092478f5630d2922c85d248732e4920c681246f19dc647520b97de047c5f3485da46e2174199451b80a22064408881b1d621ea43dd86550a36017a706c4a10bde383451d920b1c2148ee40e8b8c90bb48dc91d87ab10ba48fe33b8c3690bb1eac206923d1862169c056885d049a097461482851ee6190412387311e6a07343d184c11cc921763d5923d1862124401580510836016c78c87b10c8e1ea427b802b00b61ec440e8ec10972124475085a71df6138c619853702761d4442e8c2ca47b00ac8be523ba46e1eac5f15237844e48dc12e8cb923b2314491cc67718b148de1138f19246b16fc919c1c704be3e0a918d21d18ed3a060158e80a45f047c5014e81897a047c740522d8cee2fd2915c26b059948a63af81bca44f0984164516580a212448b25221897a37e290ec4bd1d81383625085ef1c1a18c451d804d0de20c4c905c28d0ea619a242ec85d0a8d480e25085ef1c85477e11391c0a38b083c10551c184be0b328d3c049089d458e08d8f68a1e312f46434f698e363da22fbc55302a217da7d0c02b0a8a152c25c810b1d013d3e28581350a9512ee17691c0853b04c48e24015802a0a7425d87ab184d3cae015842f1f4216fc90144bb89760a74795824d1dd6444a795c29d0976005477d86771892311480d88498d0a312a2e0c25d229912ee620829d8d12005414e83338f5630ba14ecf2b22b60ccc344801518f22c6c5908b1d163e00d4254865704aa00ac2148ac71e323b0443887b10f6a170425c84bd102a31dc424813b180a12ec635804924163aac14e44bb903a106c24984d31b6a18ec25d4f2b802a095476084bd002a1a248ad82551e3216fc1998e5902d212a463b85a30a0a15cc53488879c46221a199c01504aa3c64344915b0b9a30bc00a868904aa3b0425e84b9095200ac56387b70fb21ed440a90f100ae31dc1998c51053204647a78f2aa2b71a240a450f18d12306a874c58723bd411627190449e570f7c0c784f11e5541a60868190a06f16048ad4333806a0bb419981470146030a814d21d09b53bee24685831d413b1e0a38ec682fb028c0be4dbf8b923c626dac493234d36867b68eec8cb7109c0e480268b9317342e28d9e8aa7043481b45018cb61572256c6cb0bc5010e34086770056014420d8f1900b63b0475085c90b82191c3d887a9103a12b42808553105a110c2208859008617a26cec645048904160ae810495a30c94189488d902638ea032c5bf1e3100564468ad100ca36fc602801521e122366df802f00ca36fc045805515a23b6c6ce888d22c63bec91084ff1b6a40a462881170e4619e46d084bd1beb43a471d4d9d80ca36fc76d808b15a205346ce922109fe40a462881170e4612f4834852a9b3b458c03281691b7e3b6c0458ad11b3a13fc25e902918a2045c39190e91c7630ba6cecdf51b3a38ec408881d05323ae4860803b1d0637a28b1c0651b7e022c8b152258932469a911c0a7099921562d1850510a936fe5688bd29b6b106c6c68dbf1b6a38ec1b68810a44337e433c8db8868b129c0b48088820b2b3c1a2812908fe041290fcec3037d48467b19210a43b12c405e5163826e3f2200ac013002a022c0ae812722c5486e76181c095a3019483b8ad124271a248894ad181161a24909808b1ed60a6c2548b09160e3fb417e842921e23b6c6218eb9003a012461f8457053240a48ca8edf1876311426f8f670e46134c3858ad0a433422474152178dca1b842b852159066457a909c0131d713afe0b48802853b02f47db80e71ec60a7475f52119d5602f2907c723022e14a275dc4a71d7548363c68e609eef05747bb4f11878e1042032cf1100ca48328ebcae51a81218621788610ca946360a68ee0a1f31b44266436d8c6e12543d44065988201940a4c67918f901962548c1b0852019463c8dcf185e38ec40b87d91c7a0a640a48c7709f22b7c7a48c5102222b9460241498c8231e42c38487029231441b6850b231a3bdc6358457084a134c26c892486db31e48eb8c0480cb12a42148dcf185e38ec40b8e3d05320194602836d21f231da1b6c641090e14140a4814514ba12046288457021e2312199c03506660db2906cf1117a50cce19980e8a29b47646284f11a0ee1a2478891138cee3122396c7270e5a444a788c689182645346e78c27005a173478891a918893c466138e3b102e38f401684a91e22310c9068f4908c2436a906c10b02223b745fe514d8d12304c61f848b1b9e309c71d881522993c4621184871e21482e22784530bde117a904c5f908a505f6052817ca34312a414c883b23420222505ceab018602f41948a0a9e1f11cc7874007800e40b2903c473048948160e485bca40712e436e51eb806247aa900c57d183d42062829080a3ff17bc229464b8856192c29251fd890e05142a651fb8042030a8fcc0c3004207e281fc12d207d41de3448bca8bef064404f90768667051c176842d085e) (ReplayFast.packedGroup 6 0xb3c126825d235a100c1429238859f0a1491f42c982c61eac0158be117c62bd4579822704fa19dc78c805b17ea16fc3d9828d051217bc419862d0de212848a4831310ba2fc213ec24d04ba46b42018be680e709d40b1802b04fa0ccc1138bed18fe306c2ce85c11e323b0402d85bf0dd61edc88e87d918a20f8c08c91b900e60534159cee1180909f636e89d882cf057408441638566059c766801d1e460574047828f02c610341648237851e3b7c41d82610e220d3a0b1c16719720acc6df81671c0a058c047828f218210a422c8ecd0026006c14d8f23030a0a8401584191b4e10bc556881b0f76017c11b82cb158a08cc1938335076e0c5455c8ad907da1adc1b48806846f042c87841638566059c766801d011e0a3c860829b1e4610a411b8895044e08ac87b8162846f0acc0b384a91c0a023c147919521823dac6df8ed10c7e1d7433486e31ff20b3c5d38bb3177a2ba4245804282cf36fc0b382b3011e380c649840d046e097c16442378d4210a4159808f1c06430422c81671b7e01c40c282a1083236948ef8aad081a2b141db87eb14d608dc56b820104fa1f9c40283ed07d60c5c18f8351157244d456c47eb876e07f418e827d0fd60fb2350c2b3011e380c35082b3011e380c21490c11b7e059c8ef8eb5081a0b2c111822b02c6021c23b82c922ba09847fb802b186e31646068e3b0226280a0b1c45702c53ad63d58b8282cf059c430c6730cee31ea0b3c2b3011e380c0b386a1844e3b120ccd2251061059e701915d0566023c915840d059608ac11182c904c20664430867723ba31420b1c16702c63ad471286950d421b7c7d0c5e30c55218623b846d1f4106668ca8085010e006c00981990c6e00ac9228eb50d521d7c3d1871710c217348fd5221823e044c6aa4fa18c6e00ac2d38fa10e2e21842e692208333067c0cc900ca45736fc33b8c7ea44319dc61751fb8cee2e028d6c22705994576159808f1c0636fc126825d235a0b228a6c12522b9380e14182b29b7f453434291fb1c0632e46df4e03a29a1a1433a867f1c0547ee342825d18a2100412682b3011e459614182c8a023023c80884ae9d8b12bc2008ec49da3023c14791951ed62dac768866ca29b0acc74b8ecd003a0a3c8858ff921ef0b6476f50f18802101c0ce900c9da33fe4354875c9d2f19d43428c7c9d17023c72fc283232938161268ecd003a3dca6d3c5cd0b8a369a6d2c5cd0b8a36925b8c5ef144a28ec333886909b61a9c3ae4b6f96de2dc41894dd3850a09841624c3984c23dca5d8d20317d52cae5978b2b0625217602584d708a5172610f827f05850ace2e482b310ba2ec44388cb91871367e4f581af139930e66488675191d2ec62e482b310ba09745d88c5b18721a046284c3984ba32e433a8dd29763172442e8d9f1972093417681390ce610041d486dd05b20bb409c8bb1187247626cfc5c91972217415985c90dba381433a8e029873089410f833f1ec63a2c18945c990ba0acc61c85c91e31356e27c85248b93356c2e44c399ab6096c61c867f1b3d056e86b847b02b5356e3d5868121ed0ace159885d1ab63a5c1994e0b8042005c0614d5b9ab61b7633b86850db9356e12e8b61844e4532159c2b310ba2fb43428bf6856721741598e5e8dbb32e464942b38056016c3d988330f623b0478c885d08360acc36e8cb918fe124433b84ab22ca146470546eba1e21a1425e8c768dbb1a1433a924a8567089c3758f190b7e217421482b303e63ffc319862d08ae17bc36e8c7f0cee324a159c6eb10ba0acc015805b0f6620cc3d88ec109723c6420d86dd18fe3bec24886770956459409d8c8d192615e427b84a5140e151c7688c748dbb089c76084b91e3216fc214868502761b740d980e70a9238cc3168b610c651b762148d5b0dba2d865b08456a3bf1eac6d451dd805630bc63b922f1c75470612f82c6a31713e462a515d814a3e5a83dc25f04913dfe02d849100821ec47508ec1103a4152795cc510d0a316a740c5bf1f291bae42e86eb04b63a046178e9784b6266a740c2270dd609748a6822704ba0934166868523591bae42e86eb1cbf27641994da3894a390a61cc7ab1b4527663d5899b8d0a30e2375c6eb10ba266c72f924d18fe039c01a822700564044628871d1d02218463b85bf027627643194e5f8dd6397a5b0c5ef231527667ff86f703ee1b1c8fd499b8dd6089c42e8b6109223a8478c8ec11336193c2bc85bf097209ac4ec86330e763a5c09d907a96c31bac72f8b611cbe039c01a822710ba00ac747842f0b7e425431786331ffe1bdc0fb869d0d3207147b18f7f0c05397e113885d1ab700ac747842f1e5616fc8ae46eb90ba10a422b86eb1ab631fc5908b1d1cbe462e33a8c7ca0f7070489c854882bf142c833815e9ab700d42148457044e40446288c7f20f6187c2f784490cea3b0425c92211f6204ec6ad811312c541ee11386dd9e323b042df84b923161b720afc13b006a142c7e080a502bd397e07280e7044e3dfc2f78e671ec6012c72f46eb8852115c113885d0056014420d86eb16c2016c24887b10cee3c647608ea10c8e1a143d485bf097215e427b9095167243c464980e701ca399c09d8ed10a8d2d860158e8f01ce03945b05011880248aa5b0c22710ba00ac21785bf212a47041fb82270cee1a148088d3116c217bc02591dca023)))) (q (q (ReplayFast.packedGroup 6 0x465e98f37018e31dc08d8f93185e00a40288b1b163e125420e863704b6017c3dc87b11d62200440e836d22a213dc27d84fd09fe31e460284a7014a3b740b9812f0212314419c8723050619541be80890b96170c0e8803b0d2600440508442818f2c745908bd31e6e131c79f84830b7e17642e785d5185e3c7c14180c71e3a3142063c25b0c6e125408c83710f723ac433a865518fe1c5c2a2829d0af21684602884d18f1028606380a09eff16fc8e64f478d022f6279bc6771da22f4a167c283059d3c9e1418f1d84c20b1278cc03504d6089c1768f18858b00dc0a38f79098e3cfc24185cf0baa189c78f82c50a9a0e6439580a701853c660618021201d3bf611385d922393bbe7bc8f3f0bb2117256cc02f15b10b3670883f905993b460218c5e9d8b117421b4eb58072120c21c46dd84d61b7274ec33902113a2605291e09cfb13fc0888f689cd70c8410d4e318e4614b2702c10d00b90f761ee8fa49c0704b47294659901620cc3d990b486e300a41b844418cb211026dfce8910791e863d0805a91d723ac0eb88f09b4f1a9c39b4da581a2137a56cc26f1f85213626981511dea140c087884b109a1f2c4108ad901dd2d062539074967f2d0459f8312998316542be8cc09987338c0878cc28e67159c26d472b8e561cca682c26104892ef634f8e6a885b0bb4216499b9336046c0868c06885b00d42164bb387c63d1a0afc13b02bd2d8683e810695ff0e840604afb8bce390a57ac225043e0c4a579c14f1c622c12216c42f085a16fc25c91f895d3122c2554ad980123a0a18ac31517192b5e08a874a95a33e041e64ac58a0a04ec8bc4ab9a2be2fc2556c1511a09280e0158f7e9403072c12549d9871a030a3d0c7b310661e824d6c51121ad1a8e35184cc933739f460e467d8cfa321a3a1c49d0a0605643a14895a0021d7413e485d82ae41b240dc31305120b2c146c3cb0cd90a26144828c8fd704bc72b47e78dc61b7c31847498b363a82375c2d705b607c236ec40323590a3614683128d4344f474e90f487db10bc21685bf09720fb22e0c13521a91466715865f0a9d0fb601a826b05da051c8fc43d98232046c629437f9c220b1a167c261059d0d3e71986f70d8e1532199c2d715a10bae1428ede8087058c02182eb183631ec01585c5085e206c3dd901f21ea0464086837e85d7010c175834f10e20cca1a7c04305d621c492342eba4860baa199ccb9246d0bae12e825b049a058c6088c35185248fc80f8641021a45fc5fd42c98ea209f61428efc82db00d4176911d201e00840e48e51018503ee7b9801d1c4101961c280ba808709f4021833301f63bb4635816318360d3c1ec8c2f249a089c1648c790056014420d806518a2046402f87b11b6a45446028ee118ed03ee199827d02c6306c1a783d9185e089c1648b1d1642010c01a825f1f32071c1218f9523b207c423e8645079e3d9c07d81ef05d605b481943d9805638ec40d87bb00be0464086811b06ff3144602919d18ed0b261a7827d163a2c840b18c1b008600ac25387ab185e089c19983ed010e0224023804506fe3c6402d82df0b7e1ee479b880104d60afc628811905923c9c63f875507b23bbc19c917487db09f4021816318360d3c3d58c2f044e00ac0b98c05021a017c3da8815246a10ba1bfc01d002600ac0f881f704d616fc628842f0232280a1a7c27d04b609745b08c2e86670a0c0214315903a1ec2167d0d708fe3c72159c2831dd909f602182b3059e0c543d5827d0056016c3d988331972202c616431584fa19dc0b191af06663a82167c315059d08de11b8f72862b32e418a406580ca447218ac1630f56304213ec24d062a0d3c775825d04b60934614864122fe09f45fd434f84b648fc113825d23b248e218ac25b02c6304465c82c28567010c18a92030f560d3c33b8f19056630da1a7c7ab247e089c12e824d00563e142df8a012352043414191d91dda31540b98bfe862b480c167c163058719dc61142b38b7e089c919427d821a1944500407388060b12021c04302c6015c04a80730f5630bc11391c0808701cc02b8163012a1eac13e849105663a84161822705960b3c2cd84911d423b04028841b1e3200ac323805b0f7620bc28c87b10f7a1a1433b8c23184a2bec57f8c19183a41b4021814d1006307a167cf190b7e058c3d5867709223a8416182270d0a166c611831518490b0e2cd8c1085671eac0b1802b049a0b3c12e824d182230a433b8c370c82480c8bf8c2d204a2fea13ec1630f5601cc02b8095054200ac2148be117c6089c13e86771e32016c5fa85bf0f6620cc165868522922fdc5f88315069d09f60b187ab17c6089c126827d05660b0a1a7c75108ae26244d689db03fa1d2218ac5ef0cd21e4431642b3838e090c1e282b2859f089c16342b3838e00d48ec81f105d6104a039c02b04ea01cc1598bed18d6125c02080770f561efc61787b3044e170402d42c98e3a0f8c1bf42b380e609d402b8163012a00ac3d582b305920c54167867700b61ec43de8e2b197231ca164c6dd13350ace33b828517e901ce02b8163012a00ac03982c917da306c3d58c2f069e3b0402d87b10f7a0fb425e82b318ed0fb613a8079093a0a1463e42b3829a053c159434f849a09748d6840318a10b26039805702c602541648491062a19dc75082850667166c61143158f56) (q (ReplayFast.packedGroup 6 0x3e2254cc12d1f91220e00e87f51dbd0cf6441833c8ccb0c9c89d43ef8cca391a1f5c61b1fdd0bce1f782f307d50dce1b983631561295e35b8e7920c529465288a9914a6156c5504a51953629442aa8a569537155c2ac8a9a95670d541b78367156547ee17d830d01d147e602091f0a3eb20c48a451f1a292424481351ef8b9a30d207dc29901f5172612f85c89b6b10746da50c98d1247d283dc68923a13f360968fcca0bf168c8644ef1827a3bc281ec0a520bd3d6e286903c90ab071c83d416b82d62152749c6411eb512d61908e9281ab035425a4b7980b22de27ddc4a51f7514be29c852ea0c311fc83051ed8e1a12028f4c59115153d260a78591097a13fc7a490e523de20f28f0c08d1c3d3e060ac85030b063e027d8c50b006e131c7708e5b033e3ec2864c5052191477e0159024a3bb024409b802f1f8d46a604891a8a39b155c62a40c580821d44252866d0cce09d42f380c4a0ff124483f50898b064222005c49b00a61ef43d4800b204d0db620e836ca03f20cc80f8830a383053c50a51af890e04fc78251ad811a0052706c4551c1946a609b8fde86ff3b2c022828f05160dfa8d3c04300293f6e2548fdaa1533b2c14d90a8a34709cc549518b849a3b02722c3e518b5042625e811b21ea164408446f39c8a1bcc79e4fdb9d72190414c801d003e12040438fdb1dbd45fe0e38ad0a2f328ec7f551758916436a7adc26122fd37961328f5a9b67261c0604daf9bca36bc33f8db29bcb1a1c3418de4a2e33ffc05d4371823e0dc28aec02900b539fe73f8536a28f13fc2bd912582b23e0288cc39b21ef0e1412450f187a60a7a356c3050d5a136a788c2b5065a3c4286ac4c7226542d628581310a8d42c61348eae869314541a45089a43212aa72ac08b1ca927664ec9170a0ff160c2559089171941f62df8a84a0eb01dc892855ca0a714443f544cb89962a12819c015012d3c5e2828f16a03f1f2c3de8af2a0031efc40f85189fef050c7254fe3802610da164c4a505913ea62d28fa89e833d045df4fdd8b6210544e44fc39442018c4c945bb841a16ec2ff4fb3829e41b27d2c05d0f721edc7588e3d1f0b3ecc32a49d9828e02944ec90409f03126c2698fe30a6d2d8e19886c5146f1e6c37b4a358ef247b2351c6950d4528ce356869d0999033e08a8b62817302e40678a3714660d5451a4a3786ce0d6c51b4f5f806a0bb40fc49cd8ec62732743c5051fba3a1c4014bbf8842120c85c433b8e060cea5dcc0312161261e36386f69307261c1558982973f01645cc4ae187960f1438a452780b2058c29382eb15c12e0e16d82d904be090a570c6770d022e0c5cf8bbf0eab00e411387548a4f19dc293825b0052016c3d988330a6601640b182eb173e016416b82dd0b1a2b845dc4f27805e387c09b8f269e6f0b6416e815d024a0402793c69d0d5a0b5c16e84cd01853c6e2528f1a9e3b0b6c16e84232231170e09585c29de30b6416b826f1de104a616c82dd0251263e3068619131d3bd60458e4d890a3932778c401075104a609481009dbb0934141824296eb12a477840f981f2052a5afc46121c9172e17b830505ae0b742e54afd84ce2bf2591c06b08e63d72585c1331c612bf6181830105b60b6412182490c820a7a35ec09b1ebd01663448b070d7a2bf402c852695db09b40188b748a4f0bac33b8b5e80b312442938aed029e04348c1883300b220c2576caf70a4e0b647188aed0f6620cc89e904116452bb6085805d025e097458545278a4e2bb476e812d0a4e2bda76ece3115ed2d3e0968e308a4f124476e8527169e3ad675a88312279212e77f849100a6165408884ff0f8e19242944527829e12440178b230b2a044427f8eb50faa20f40c8852701be212a76eced116870bdc18282d705ba00bc5a14ed185d619dc5ab42eb85b60b641754eb58f7a1f745794e3186020c1416c82dd020241f48d14b7da0fe1ec25bbc14d228d2dd611386ea968705142e54b3384c64292425c4b923d11d5616d82d720a51af658387550d7a054c5a146bd8d7a010c5ba46bd85b60b6442580490d79212e21082db05ba2c5235ecb77018e1af45be4755960e0b6c16e87550842212c0248b15806e009a425cb1510951d565998b07000a2c3c16d82d900861d52599c153160d2c5616d82d90d79212e599801116291d565ab86bd851e3b7a349c31706a6201c42845cb81d202ea2e1c50b23450df605e83290185001633b80048143462c6294005800a031c6354005a2ae128c5e98b1d000a170c7f48c05021a010c62f85b718ee16440508fe9180a455c2518b1d0b6e31dc27f80370092115477e91a708a230bc26b85f30052096c02f87b71c7a19d48da852718fe1c5c25c840306fa10ec2b2861b0f3d170e002863718f2126476880a1163a128c8ab84551e4e469c63b84cf0b860b3c602400598a20014050804318be115427d8f79180a31dc3918591236a211c3dd8abc800b31e4768800518ee3de422a80a0800b097408c80510c6e2b7c41e8847205a1eec002805e8b6f131c79f8483028e141481e90cb0a9a16dc39545c38b0205448f88ef5001e1af44254349814a0d248f044fd823a38c227dc173056512563988c5086fb1e9c3d186f10eaa0c4a0e8c45503a10a7636986ae83a3176475a41099c7e14b2063c0110cee306a008c1530cee0044050c67318f5) (ReplayFast.packedGroup 6 0xaec0ef8242842b16fc3098214896708cc01a8e8104670ca41788695096608cc19945fd8ec6316a119c3290c0a08cc1e5832905e21a6489a91930c0a18242ff85fd094209f2259c329015602c489a919301e612cc86d820d0c1114765b08100841b083428e44b3804a11f425982b5049512ce304821108fa116e012824a842b239c30a894881e70ca41e280f323260bc489a80b1015e1a5434b83332186072c3fe87c90c0a116c13f886708ea007c237847b08fa395c122866f033a0afc15d84b3042a060478d86a490cf072c05580b121e2436c109860990ce2a044498ae688b7181419482f10d2a1ff40579135232602d4207819d1cae08c423d847121e23cf4109845b0c111f261e280f306520bc434a83330d2e072c3fe90c3015e02ac05887c9081e06c40ce8f071cae11ec23f90f1041e09cc12247fd86520b5c211804b21e11f261e2832901e60bc434a8697218644d48c987c91cb203a23e4c333039609fc05780ab016240840d8819d1cae497c23d90f121b6084c3168c8918f631c483f8bf28a3b084c87844b38396011c8ed43798a4614844ee42918dbe1b944b1421f976e2d542598b9681e702bc204829106520f14079840f038e097c13f8d9d043e430a148c329078a03cc2078a23038e037c1998bbd218602bc7708e5704be02c423d847108fe14444ff90f117720a0c15a803b1f2a16fc11f82910af21e641bc851d168a2d445a48b3d02ae1c8c50b451d8a3a2dec43f8b5c8a3b147443f84b316e514765ac84b384ba1c8c5174379847e31545a98bb506ef09743918fa485231b8436f86950e7a1e7211fc23f168a2d4408e8b48847f08fc5ca811916f508fe08d811f16e503ce1e281c7036a06c40ce81a9016202ac17780f306ee12cc11f829114260de41998fc916a50de662a80b5036a06744d781a90362087c861870b1f9233dc1bc851d0a3d0de63918a4486ef0f1490b83791f6e0cca148c0f3016a06d40ce89af05de02ac05881a903620ca41e2829106662ef48618f0716a22d244c59262852312cc07980b5036a06744d780ab016206a40d88329038e0b5c1878fb7043e430c3858fc90f923674148820f21e20ddc67788a719ed1f267e4823b24be0ddc64f8cef19ee32c40ac84d312ed0dde3e4811706ee31523e4d26319550dde08b8c99228e337a10fc30f05de0b5c72b847b0e26144c50c90f10d5e07ac109901681e702d40da819d135e02ac05881a90362071c02b821f06ee27e47db837901e6047c0898d5f1cae11ec50c8a1521e10de672c83791f7e430a079c0b5036a06744d7837701e632021bcce59223503ce05a81b5036206740d489af043e0ddc4fc830f06720f6c16f82d714820de43e487fd000600ac3ee8c6301e630248188e56948302d40da81b1033a06a44d7821f06ee27e40e3824d1432395c8618d9d041e225c8784a1988f611fc878820f13fd27e61e283330dca1b7c90b8bb5023e258a1bbc21f016a06d40ce89af05de06a40d883c5038e1544259823f1426047c1bb8b2506650dde5098113023e0bbc05580b11f6e28644c58a1514a20ddc4f5897f0ab227e250ac2ef05ae07ac50a4a19a1e211ec72b8d53114f134c4534a15861e084c50a87131cae301a50ad0c31cae405c7fd423f878a0b5c3708e230e223d941998f15047608fc7f890f0896706a40ce83c50dca12cc1994a1394262854520855b148d28562ac85571485284e50a8a130aaa286210fc21f18a1262e385873c843f02ac05883c5043e3edc4c5421f878a071c10f898b961a0cca10fc0b5036a06744d781b1131630ec206821f1ffe316c629859315ba49a410989d5134211740f5862ca4d302ac05888aa850f011c143808095bb087c1269267041e0b1a4c5c0b5036a06744d781b1131526be7708add0e16430a4c5d267041e081c629858d13160aa44d75267815602c405a90f11156229489784e3114d499628f89650a3b14744b052638e46147e4b589df0a3e27aa930d2611b6219dc6d652618d1219e46ef4ff18036084c08184770a2219ac7f8525f808e0202259c0b101563edc27086a70966395c8614f65878a0c9416b86e11fe20ccc0e58f871ec949760f79192a2c30ca416b8313040e080c878c0b122c1436e10390da80ff081403f90f09f9f3f3c8028e82a4b713ac29b525984e6267a92bc0291d3d49568be800123e12d7e2ca811b16bd494e8a892518c9240da926c58f0e3646d2784c71b1e11492e2828421090e051479f84c70a8e47f42d087091ee9212e00a8098802f005c7e9400f8922053c3e68075001e212c3df52478922204440a87bd103a20d483685370aae12aa7acc2851eb1490e0f28664a1b7080c01346b38d66184c36b4b2384ce2c8a5afc4bd16be436a91cc205053d42ae01c81c71f32097c6ce84730c863eb41ae86af0daa07e27f2c47321553e16198834e879b1c4c1e64e2f8b9a171c6f14aa9971a3f9471d484d8926213253fc4230842116a53ec6971c5d217e77f885f1f0914b625e8aa90a59224e3078a7e90cf1864306861314f918863108e7a8d1b1974223868d10ce224a91ac1d7186948ce18382f904593ad62488eb4a45f050c858442d828e10b2915d06d21222ba2912c0292433096c74f52158c822efa7f7c7230a4939e63d99214956304343a587b114b52a865038a9b88fe3a9a28ac5150a26))) (q (q (ReplayFast.packedGroup 6 0xbbc25b823303c225ac3278966846718bc83282328bfb0714187821305dd08ce50d8233146228a41518c3a8be3233401344b3918a009a225c66121a10a7e3cc841485230a444b041e18c460caa067c1e103be02d40678415036a06c40d489611ffe2742148c4ef12d1033e16b80cf06163b0c81041ef8b0215f46b341e18652112c08580cf079207bc07980b506520a7c86381e1194e15247f28290848f160c6c141e1821617c407981df053e10540f781e1096602c4123806e8967099c2fe42ef85de02ac05882d721e2196c23d847d225e12ca2fed1350f3917c6194913b1e4a0ca489d86cf01e61cf43838f5c86f3042c1bc851e8aef044c66a4559980e2f540898c5287f730ec08f811719510a7e07981e103de033c1e481b107f60a7c7ff810b218e02d42ac8571225e16642f885770bfa18b440686a70e12127c26e462d93be182627789f48bfb17f41b289bd09de27022fec52118b635243bb80ed138117c62b88fff137e27a44f685f10ae6143c40689eb06ca17f22f8c32908f2127c506869b1d1a0bc22ccc46d08e215ca2acc10b218e156462a873b0b3226fc1b289ea8ab308fc709869b0d4e1ce42ac89bf13ba25e44f580ed0a460d946a445598aee15644fb84ef13c115de4ba855b89de25f211fc55b047e26042aa89768a3b357c62a429f821602d47f283290a920a46746913a847f155c2ac89e4819f07bc0ef80f3016a0ca42078333036a06c40ce81a90d2a0bc405890c7038e2c8c12582911fca033a0f7c1df01e602d419483c7081e06d40d8819d035202c40f7801d078e0ccc34a90c705e21b7c3528b230522033c2a48fe51f162b4483281e50c5a2dac3048f3f1036005414f41ef8652077c1e3840f06661a54079819d0352431c05882f1036a06c405a8b2303de1994067823e896f0f1c1078332856b0134250920883c734940218ca483bf077c05782b51ffe147425b81e28a3b386c05781df016a258225bc4ef043e077c0578e1b12c90ad61948698847f231c89788c909ca138c4678a37119507be0e390f083c740840d8896883bf0ad40ef81e3021607bc07980b506520b5c05590c72082041c0ce84b708ee11ec23885110a2608fc7b68e13041a011c92e84531e7a116215ac1df0aee042c07985f10362023405584b7218d077e0f185770216077c33785f103620ad428e466f83c615dc0f781df10ce0fdc0d880b1015629fc3378b9716da044c5aa466f86520ccc8b091c5058d091e23982468c0304640898d348be302c403340cf90fe17c40678b948be3047c0898b6883c7180408581ef01e60ca42f886d32326188c2ec81e306161a7c370821f10aa1cf43ce866f1446431c0d88fdf10fe058c5c9811f173521fe187830b16a22cfc08b8b4890ab0ca430085f10da6078c10f869f021602d42a487370d331034074466588de11ec2a341e38c020ca42f8919303c6176433280f30aee1a623fec1111a0519962bb81ef058e0f1c3fe84568c0315dc08580f3016a0ca416b82c1044e1994178844b01621a542a480670c0238422f8c57705ae42542f8862d226a3e0c7ff81c507f117c62bb86a51c360b1a2bbc10b03de02d419482bf057640840da83f720ca21542bb85491e7e117c89c90950be121561fb81ef06523f7c72982f1226a1a5422f85f188ae493c19945778652419407981df03de40841fb819d081a15dc15d8fff0be2224c42a811716a221fc67c4855865232d442a8b3e912707bc0ef8b4919c621fe19988558c5a08342f9842108ad17c681080f3033a15dc2f8811f022a2ffa2f8d02101e606742bb8c530226301a2bbc10b218d07d623a847b225e0f2c2bb41ef816a0ca40f786cf015e07d42258548856b387c15f90a483eb07bc36981f5015e02ac36481df01e60ad40d882c1057e0ae43198c350be21474083847f048d17c650d8a3d03aa28a215ac1ef0da602d40fa80b1087602bc364869503be03cc16b902107ee067419990c7050e0d8c15a895e86c7384431942b5986a17c401682b51906302c08b917d1a410ad66288df7022e356210fc1b5204107d617781ef86520bc481081b1081a3ffc44980f3015e06748638fdf07ee02ac05881df10aa1cec43f82b1056a07bc1998bb716da2d5408a821e83df071410781f50cb60d8c0f7487f86520bc4079887e90ab0ca4178902101e602bc0da80b510a9224e11386330c6207ac35282c68ab727b44f1855b12f121fe12f8f0c90ab3f9442a45778aee16ba433c867198632d2433c8671a96046469c4867822604346b9481b9a9e372c0898ce68f931c746e4451d8a3a35cc6a581111ba1147628e8d39022e361234cc2b91e1917c66a78de3022e372a28ec11d021e35820efc6050656077a1b1c4210bb908ce51f8a3906c628a20efc0f30466077c15c82bf1e1912de1e4851c896712dc38a86ae83c31b841e5833283bf1a6411984b3058e077c0f585f103c11a660f084b30d4a263a0f0c4b303c21a9434c86088d4b0f1c371821106651a660f084b30c0a0ca416b86991322183c4f946998dc60a24723451d8a3a05e2300c3c907ee431c65341e181e608cc0f08f0c889706d407441e18966077c119860506520b5c0f081eb12922b3430486e3041a43c422585ff0c02013c31e84a9103512ce810823303d20b040ef832905ae0fdc71289ee83bf08cc07984b3056a) (ReplayFast.packedGroup 6 0x44f22b8c49122fa43840008fd68a9312944088a9b0a91156e098850b1dc240f40c043f184a230ea10fc26d043d0d0e3c8875a81470bb401b8e0b01863d7c80780a701463eb457a83f106860ea22a4c811102a281c41a857915d114d600a809a868f19141a38de48a5f029c01a814705da1304061452382863c12026c04d0bf2114228fc4a90a3d14862c68e9e8a3f14f429a85431e750dfe254837e8a3b131429745018cd219b42dc85fe89df13fc08a858d00a2107425588330f663bfc3e3805d0c9a46d225bc02b022a13fc87242c78cb61aba145c085008a0b1c1458af4870f0f143cc83870825110619886f488630cc43cd898687f71b1c8b541ed872e44aa06dc0db03d90fd61c9907886f302345074365897241f219ec0bd01820bb40a5433388d215ec86e42ef89a611a4231858305de213c28042ef89a6118c411844085d701b40b38b0e85bb14f426642db8a761332121c637093a20ba109c6bb0d2501b6177833305de084c62882eb16f2059c58386ab0d3a0c0416d830505b20b5c1bc826f0bc62e042e6806d16ce0b740a9824316b605e40a7897b14b20adc0e98a4e85bb2c1c1378b791686050c5d58111145901b616c82dd161604cc8d6810708e201b2175cb071de20baa109c167160e0cf4109833d06f22c1c0a9836486f3059c58386ab0d3a00c41368aed0bba27c21b2c2ef170209642e681670d561a742f18b79067a2c1c180830516b62d3c0bc8b67029e098c52a433d85de0cce583804316950bbe583805902c619dc199805902ce084c58342eb82ce2c1c5cc81631695059e19e830306020bdc1828b2b160e0de416d82d91dba2c1c177875506ca0de458e8059011e0b6c16c816707ea016c3d882eb0506092c43291950c6a0fec6da867717750fee33b8ba487eb0c0c18082f7060a0bac33b8b6e877b13e42be8aae86f32c1c177852716390d960148b00867b1a0458e4167811e05747dc82d905ba059a177c33d169600cc354869d05b60b6416b8fcb04c63f1412182b9056e1ffc5c08b43245e1cf41778c50867b3b447e5805886670bac5ab432b85062e0a177c25900f90a460d28082847f024453a4233894e168c0b48ef2843f023453a421381223c9a107c31b14ad08362428ff6841704f47294203901e004c22a8a2508e618fc21b843909623e220f7c5930b2e35d20f0cd6b03de35a20efc02b1d1e10c20e5c7151e2907162888e8881e70f1c15c841681d30f2c3ae40cf8842109c2f140c987961e4420b40ab816a02aa058c111238102ae064839507020ca406786df0d921bdc1fa80b1066602ac0e540cf819e080c70d80f301920e540ef81c4819f07841018e1b0416033c07980c9072a0e5c19480e901620bb420080671b1e096c66a420b81e6077e0da85b0819f386c06483970732033a0e5c1df0396083c12141e19c3603cc0648395072e0e6410581b501620bb403381c5019e0782105c2031c3603cc0648395072e0e6405882ed00ce082c10681e184aa0782106c5b1019d082e2d881c484070324194840501d107861288cca83bf072c6708248838b26844d184ef1339048e3198e250c5503ce10f80c9072e0e6405a8548819f0de493240c983be0ca40678307081e06d40d880c90406081c93340c98652077c0678307081e06a40ce81b1036a104407980b505ae078409186cf22761e340e280b10156431c0648c3b0416083411f8291225e0134013420d9a8a045c0898dc11c3e335a105cc3b218e16647258ac507f615dc11940c9860e103c0ce81a9038a10443cb878d036206d4187820b041a009c0258213052203242b8859909ba2b14353873c8193431c1778e4d08ae18c406486891bf90bbe28e8fe504950a462a88da5047d083644e82a91131082e183830f041e22ac10588a509de22b2091c1e10652077c0678307081e06a40ce81b1036a03cc05a8549024644d474c90c7041a0a44177837906550bbe0e2830f041e0bba195c32b06ca35240768971055225b2195c985055226a2148c32903be033c183840f038a06a40da80b50a9206c418780f318760d9417784b7042619a41bc89c5135219846e2420d8652077c0678307081e03cc0ce81a9036a02d42a481e10362270c106851f0521083619481df019e0c1c2078123226a07140d8820d13250a4611980ed12fd083605580b10652077c0678307081e06c418788af004e0aa425b89b082470834091832903be033c183840f036203cc4e0832903be033c183840f036206d407984ef137d048e106832903be033c183840f036a07842088761033a06c419585230d720d9414888890fa6061409180ed0ab625e2195c32903be033c183840f036206d44f5820d03be0ca40678307081e06c43044233a18e350a106c32903be033c183840f036202d44ef832903be033c183840f035206d405a8549036227740f0832903be033c183840f0352067407980b50a4208345308ac101da0d948638d48841b0784290832903be033c18384110ec2103c0ce80f3016a1ac4119832b0c2208341b28c52841b02d4485820d157d0cae0d887610a421ac48a28875105626f4148c3650e4908ce5268a65077a03b41b28701067a1c920f0c1e103be033c1948307081e06c40d481b5016a0a444b241e18652077c06783070822103c0d481b1061e03cc05a91351d321e5c0e2832b0bfa)) (q (ReplayFast.packedGroup 6 0xb8c47488f70bc61fcc4a587e503ae17f2455c0650cde021441780190046030c1fd898f11562612337c46f003201a415f806e80cb0064011841500ca448c1ca83830cde3dbc20b466f88fa0094337406588fa00940328417078e0912032c415064a0cbc23e80250032008c0328248937b11bc00c89bc93a315a43fa4523810a108433f86851bb9085610a8522938b03cc12249c388fa009488c49c1864a02ea148c01f08ea06dc1484381870209224dfc4210846115a4dec06f035601aa4d8c645010923ae0768d4683a723ac0e981d5120126be48986230c8926a6311892e8183006401180c093470cd471942db8d9a0b6a4cec99d1b560f946b7499d87c20f8c6b248b1812e22b43b488b08acb159426c4947929e184c4a3499b8dc21c1478a48f9804a00647368e7703e123de47b877511f1264e496861911bd167e15f889a83df07bc6ec859f1aed264623e847b06622b842094985930a25043ba8942931f23443ba88ce930b1dec3c0895292ff249c3bd892e92fb23fc3b989048c8b25ec322891e92f71e0c3be895292ef1e0c4a048e3810a226e4568775115d02162108c6912ee010c04241e382ae38a2042c08503c62f72331c11b24a5078e62582550cc602140f1809d113521e649684e912491ed645b84f51259198e0428bdd11c6198c3da84b908f600640118e89025e0e2406147b5a31625ea331cc0f049a25ec50487b5102a441c471847b08de109c21286631676321c59c897e8cc725ec4be8663021a21e24bec42317522e9c126897b11c611ec2378427084a3b0425c897d1bde25fe395919e92fb25ec126921c8cc709340f1897d0cc636024bed1a712f710840428ceb1bc225ec4be45198f7a207428c48e78c1a183c47346038412180a331c08503c610842118cc51af635e4501866291c7238c0f18c2491c725dc0f1808518b6238c4bdc421008631a24bbc08517b9238e625841507be02744504085810a31fa44fc3930491148e4718619129102162918c5b0d12312c237889f177202144bd842312ee321c4bf812d130344f4248901f181d25fe2ca810b1a4e34bc893812d1066342477f90fc92ef1a24625846f113e05145dc452388de148c44fc68918961084012889f1fa625da44fc4230d12312c44f808508fa00941228fd304ea25fc33b8e3b1be62d94698497f8cee36a244fc68904c6312a042c46f0032007c23a808d010a01ac03482b1047609bc450889f18b60d6445781450e7525ee0f18689189600947e986771b11078e63f897d03c625d40488bdc83c7078c021897a83c7015c0f18071012e25d20f1c97b00ae25d40f18d29011e40ca0f1c05712ea10844be808f03c525f63448c4a92f725ec62584210d1237824bdc4230842375c6f0897508fa11d4048808f19d634944bd8d990cee096c8ae8de71d4e1ec24bdc4211bc232e44bbc6771bcd25d6210842308ae228a4b8c92709c613c44b6c925225e22da4b4c2fd1d21259e33b8cfa92c712947aa49618a0a108426284bf0bfd242e34d8da68f8f0a143e3484d8b0e213205bc545016e152a3f8c0bf244602ea3a3c4a50ccd1a3e3b8831707ce202440287f111160b8c3478746919b030434a9134915716c42018ca681030a0c04048a7852e19041258245067e09ca452c455144922760218bc890ef1c1436187890e6d1ace18f86b310ee0eda44cc3c70572224e0d88f0a91130f6c15789828fef27ec27884f5152d0b4654a87f685471aec0e982d1215e0a8a43fc7ef05c91cce3be82af07cd0fd606c873281ef03dc1e783f490cf0e8c9214855865a0aec20743b7876e0f9a427c325072a103a151c2a3227d20d681a8088905f008c00c80ba90570c941ca84109047039405542118cce084433645ffa0b23d322ddc5bb0bfe109c01347af876e07f418e87ae871f0e3c125481b898213247b0480d8bb229a23ffce2f1b2d1a7e2e291ee8d331a7c34c47fb997200523e9c2851a091f1e3208edf1a0a388c3fd40a3814630123bbcf3f1cb63e44759476380562b1a39ccf3f0a5e3eb2392c5090e121532051c10b01462fe44cd811917fe1ce43928c008e731a240218bfc8e4b2be457b8f3f098e3de4241872517f614bc7d685d30e5614242a6472580521a0460584550cb2300a0dec1690379028e3928c07023e2ffc57c8af70216028c39c868917fa058c6008efd17f600a433b8c0d1ff22f7c2c684911d3d028e57c8af7049a095412d8bfd17f6058c534834718023eb426180a28eab0bb41328fd08e4b1c9439cc68118151c963448bfd02c6300479f8f9f1e2e1c942ec91ab18122fec2c192568e4b096c7c98bfa8e2b169c89b470793d627a43bc89c88e0309d437ac2651dd116f625f8f1f237d11de37286e3089910d624185070a123e2421a84c508ee11fc78f85ed0b7a007422846b98bea4812355c9b50d4f3c7c25f8f2d21951a9617e82f903011a7e34f8a8f0ec62a3234fc76d0ece2a8a34ccaa715221de4552469595fe02f2349c0370906131c4ec466f878e092a331cd0f0d12342c0128663192a3f4c33b8d108ccb0e2c12446638842010c686464d8d9a1332322c775123915fe27c871b0afd18b6099826f1d5d18463848ee68c130c1c17c82348bfb07f41548e6a8b73080433185b28b2f0f240c04081811e3ddc0ae801b0101126627c849908d515de24880752122) (ReplayFast.packedGroup 6 0x374034808503a614fc0f8c7871281074e0f8819d83a6020c06e8069010a067429f88770f0e1dc44a2419d833a020c0fc808483a7020c04281d3033a07e63be8290833b0374034819d03f2051c89a41f9833a020c06e8069010a07e40f8853f0d9e39d40ea41f988fa009420341f1866e02120cec065010a0674322819d0106037403480850a7e1e1c4bb41d583aa25143b6894083ab1e143b98954833b07540ce806901ba14fc041808513461e1c47041d38dbe037421384250e560bdc719419d83aa1b0c03480dd0a7e06742df8083010a10840f886a916fe1cdc1d381d283e31b0c36f8427084210943958f1510ee1c2c4be81d71b2a0d4c4868773122107560ce81d5120624bc0f88a7311d107c60418317010a075c0f88c350c3e254415786751cc507c633f808483ab06a4041419d810603740348085033a109c210853f03aa12b449f8785129107560d28787127d06760418085033a1df44a5419d810a020c0d2897a8107019404284270842067404185e308321b2c4d7408380ca246c06e806900ca0214041864f123d020e23e8427004a109429f89190ede1e04490891d0d8621dc7328082833b01a40128019033a07540f883a5074e07e20eac1d503e301940ce80850c8a07c47ff836283e3009400c8e6d14ed075606e806900ca021429f89190ede1e0449088771239067606e806900ca02140ce81d50a7e1b2c39b89190e0a1dbc49041d580ca021421384210c8a1b144d785dc833b01a40ce83a704d601940428421135e36ba0cec06900ca11f40ce81d5071637920eac085004a00640f88e770c89067623e83931bc9037603480dd08fa01940ea819d123d0756032808508420e540ea841912361c6c3ff41d5884202141ca82e50f9201941a781a51236148c46e81d703aa10c2291c629122510c647683a111f50e56042871700ca191404284210f921c5c23e8025072a101e1d08664872b0194210802500320d8c6d7826b11f207e21b1c085004a00644d789130c5207da06ec1a901b90d3e0428717066f019432242e58e36365a15dc425084615920d4c77d0109037623e80dd00d2067639d83a7004a227a06ec0dd12f6021206ec06901ba067414881a9074244d20d4c29112060c5c0d48903034a252c35f808511d2075c15d83370df624bc172861f0fda2544197c8570cea182a15dc421084a0aec192c6c709990aee00c802311990696213842103490a46213842105221b144d485dc8523009400c8fff03ee06a6539892e833b0374479819d035207d6328894a8353009400c8e771ffe07c20cec427084206740d2c6c50bc5067606e894b0ca223ca06ec06908fa009439d86c30e6a1c2c041c3a7049101a60328085118601a404188cf01ba1dfc3b988d111a61b0c382873481bb037446080831ffe233a06ec8cb0032008c16f80bb0106233c03288c3010a45cc3be88d0810701a403288c3010a1de43c2876d11a2232c46990c50d9a231c27988b30b62232c0d9889680d30194461808500d21e0c467406980ca230c04280690f0e232a034c065118601a48b988b30a76231c23d846f084a108c1a782fd09ba139c4644069810a11ec2378019004623442a68779119e0fec8b84065810601940ce81af004601a41e58019036a03744e0841081bb01940ce81af004611ec0d28103010601a4711847d004a092c032819d035e008c23d81a50206020c0348e2308fa0094158824880d301940ce81af08de00640db8069052206d40d28083010a11ec2108425003e008c21181a90e76168c7c284d901ba07d4042847d08ea2dac3368f1111620a8420382eb1ccd06a6032819d035e008c00c81b50106021421081a90f92255c3b480bd0862254a0d4c1af08de06dc23d854d0862226a0cec19d03520aec041808508421cec3e489430ede255a0cec065027606720d4c065033a06ac0d48083010a261439d8543064a250445e84f312690c963c088ac857701940418877066211bc0ce81ab010a11ec21089870a8a1f24457419d8106019404284210032008c0fa828d033a0c94411900d197210420cec085084207d403280830032008c05d80c303de0cbc36687370e0a020c146841108ea09f2041c065057611f401290f706c601944de83f30802021423d8019003e11d401184230176030c0f781b1036a06741fd9191010615bc85e88b086c711f4012838085770e541cd839d03df021400c80230176030c0da83fb13090196032808508fa108401281f5051a07bc19882ba83df021421081f508fa019401287d3010a10840fa828d08ea11f45b58b9f03de0194291842308260bf435b82b10cda1c1439b86cb08ae0d8a1ccc3991c810aee3e9841283df07bc7ff81ef064a019423e80250576238a0f7c08503de01942cf86b6851b11f423a83c705191ade042842103ea01942fec0251ee50aee15f89c483df07bc1988019004636ca0fac6850cea377a0f7c3fb06620aec23d846f03de15140a384130df207d20f7c2bb0662270c0f743af8c9e23c20f7c0850842104c1e581ef0b62250c3b2894485770aec417847b0046102408142bb905e01942918605010a109c2108019084a008c06183fb1156132415d87750eca25541e58e6514460ebc13585e30c9e252215dc085084e1084212890312a60c6c3b486b712ae0f2c7328a23075e0d4415d82b104d6))))) (q (q (q (ReplayFast.packedGroup 6 0xac63b0878b0c2e24c41c58873070224aa0f7c1ef12ea021403487830ed224bc48989310d9606dc1e5899b05ee01b4150841683df237c0f789130f321e4c4978931096a21cc4458ea911ea25d415c8975036e14d20f7c76111be0c8430c8427084a0abc03681ef125e1b2c3c5893107760a7443e87ad07ce0b6c357872706a21b2c15888fd019e262c477835512110b6e23e84750dc62dac3f38bc10cba24aa158c3510d960d4c4c58908853b1b5c35a82db124507be1ed83210dce109c2128717096a0b943cf887510fa1fbc3d682b112121c44732829d0da223f4491836b03dd0b7621084250da20b721b1c4e509e625b21a1c605084e108c34e86cb06860d8a1cac6c313360bdc89642f1863207e417842f398a20e54179439786a621446288395900a19dc74a42db8842109416d43938d9a266a1b1c427084a0d8c10a86e307161b2c734438b884e108c1af85fa870b41ec8648dbc8703215c32e860a86e7108421286d50999033e0f580ce86c7239c4728619129d075e1b181d70c9e240a1b1c64f11d10d7e23e8019003e11d40118423042216ec333434f80d21d8421384230c9e2524480817f0c0a0d0e73d832e866f009400c801f0046193c2f8429d884e109416b829c85cb1b7c370879e83cb073c0fa81e50c9e0b92197c9470c0e18344a440cf8da6033a171c62505c50c9621384230c050c3617e830d04690bc619288bb05e222e2192c32505e213ac49a4325927613c4499431988f6109423a842309b2137406c857285e3139c27188bc85cb252c48d8949146a2402171c42708421b142ee41f583ea0ebc47941f58ca607d216fc0690ec224b448488fd06be083a10ec32104390aee37686ae843b087443d84b485630c741da83590e650a8e30d82918c9e24a2144c3b506b20f9a0f8c1410e2907be36082e283db0dbc1b941d5892643a20e9c02b085d072e01791c280ff0adc03f404d894201320dac3cb241901a638b8068836704342fb40c5892e03120d7c49f0b6d067e2508b70833b11cc830415f82223d22074c5a11d0d00160c2800481bb170c0af40c9823a46da060c42708461882034c0850eea030403488ad01920374041c47d004a020a064c06901ba030415c88ac818301a4042819f00ca14d444d4083857e0912034c0dd06621b7c0cf819d00d22644209830107963c54362808280d30374198819f033a11f4012806914fe188c37b869701060f2c06487d30685020e327894c80d3067449880dd0662067c0648069028619ba034c19f01ba0d4419880c901d2228c0cf80dd06620324060808308f611bc00f847501e6025415f80890ad201a42d686970a9a11040f6860511de23d446f88fd06320a8a074c2c111450306042897f00ca067c06e8331010a06740e580c9054201b41e586df08fa11ec21284750846030453d8a0d0dee187c34b80e90eb615bc33580cd0511030606e8331130e067c042819d03960f2c2098019004603040d78397017906be3bd88fe81830b7c06040dd936203744898a7f0c46193c48d41a982b22fe20cfc0dd035202140cf877b1231067e0d480dd033e020c0ce89210576245c0d9891509ce22d20d4c19f035206bc0418023003206d405e41a9833e067423d842508ea108c0e9830906020f2c1e483c503520fcc4a2891111b615cc36484e1120a24f41af91cc83a7074c0cf8331082211f401281d504920e1423e8025070207ba0eac1d3033e0cc4208839b105607ba0e9c085033a072c1fb819f0662074c869834283a711f42fe82b108b602140ce81cb033e108423a842307a2390c4bf861f08b1072e3bd8944833f067c3ba8084833f021406e891d039626120cec085033a067a0e5c1b7115906a623e847b06160f140e5419f8ed21d944a9419d810a06740cf808303a63ffc0ea89030d8229ec5b181a9125d07563b28084835329cc30f81a883a71d9449b41a9810a1d944a5890311d2254418c81d70cba182c43f8858833f1d943b78942833b03740428765123d03761ed80850c8a06a406e892f0c4629fa06ec1a9010a252c4978a7f14e6181430f88e91ffe254418e82af03fe240c0eb821b065e1f82041c01900460fec4c38e9b0842109429e832480d30f5c8a7406581060194034810b0032008c06183fb0175020e7ff806580ca0214322808305ca0a440348065010a067406e873a833b0b5c367899b0046042c23d810708fa009400c81d31242241c3b589190a7602f40ce83291232042c23782f11e0a10840cf81b30c0232ec0878cac836706cc450419f8842351c66e80ed021a23540cf8d6e83a70b5c367899b0046042c23d810708de108400c876d03aa244429d8357017a0ca406e8d4703e20bc40e988da85cb01a40858065010a00640118423018602ec8c882e50a761e0c48b84e912310b96034810b0032008c06181f98d9a108421284cc83e30d5c475408380d2042c03280850032008c48e81f1010614ec061808500d2019448e81f10a760a440858019004607e405e42918d9e1c2c1c6873683f30ca436781f1021611ec23784210046041c487835701ba0bc46a380ed11b2074e0cf899d1ade2ee40868cdc81bb11f4012819c81071084212864d0e7601a423e802501061c2c06e819d8746092206ec10b0032008c061408380d2042c00c80230e6a1b3c0614069810602143c1819d0106) (q (ReplayFast.packedGroup 6 0x92041c1f5060e0884060802581560794497401f825225d40fa82bd046a18ac00f8084804704a40fa8019039e24bc1a7833706ea23f200fc1f5003e0a34060401f92ea07d40318129057a01a40328427003e11d421187a70f3e06b470c809301123db40a5835101da24ba00cc975057a11f40348065084e009400c8023084608c43158209045a443c196901301061e7a094c025003207dc5668633186a075c49441238afa48aa076c22d039e0d3a060c9750356006415f839b00c6215453340af85fa3d0a055c42708460cbc73d821480d326fc03440858c660c9431540839c320e3c70a407f8842109487c406980d2244c055892712ea11f423a8787010a020c3d189310f4a0eec05782af05560ab446f88f511de0304102823b10ce199c48488fd00fe1c0c190831711ae111c0c383b8815f02ac493806912261e1c04280830f461e9436189310776491421380250032109400f802300da1ca435786fd0e161c9c484839711fa03b41798357096602bc17840ed804a006400f80230316063425980af116d020e07680690156249c4898787010a020c3d3892f084e1084212812305c61b142ee81a511be3994302861b039e0c74484892b051207fc89888088247020c07bc291125d03b604180ed00d202ac49389130f0e02143d39245084e109415082af0556237c47a83d5002a48e43a686af0d8e25c449140ed80d202ac49389130f0e02143d3892f00da0abc0f788de810703b403682a1010503b603489130156249c3c380850f1224b418f9245084e009400c8425003e008c4cd87290d961b3c1a1892911fa418c43a887d0fde1eb40ec88ef01da242411d88f505561acc70e836911ae03dc25940eda0c621f43d68353222a2142041c0ab124e01a44898787010a1e2449684270842108c16b82d905ee0c0c34e806d11fa242415782ab06a6237c47a82db1c3205fc0e78fa1045d01a6055892712ea009400c801f004601a404181b107961e34042812305b20bdc0368909082e104434581a1035604a45b388d701da12ca0d8c931010601a4055892712ea1dbc0428797125a07f40d88301112613d445b41b180d224c405589270ede02143cb892d08fa11d40d881e911ea19b433082a9054a237c47782db064a219c49588fd0402418c4398857111617a4348844a83d301a404180ab124e1dbc04281fd0f2e07a20fec97508de00641cf839d080a01bc42541b180d224c40558927010606c40fe8205884e108c32b865d1c2e24aa0fec76f010a1e5c23e8427084a11d40f4872916d62e420f4c97511321ed20d8c93108ea020c23e88f50cda19846244083810625d2091c78d133602143618781125901a64ba806901070ae40414069824624bc03481e9084a108c0d8875109b106c6497806903d206c447a8791125a108c2138e19125618340fe82050c620e120fec015230906c6497806903d21e4405589270f6a24bc03481e90f2224b40d888df13260aa40fe821c8107020c4ba4123925e01a40f487910156048a0d8c975058206c429a41e9815611ec23a83190ada24940f4892b1262249c2aa897508fa11d4333865d1bfe13ac2cd88b70362361a0f4c319125e048c151838a824721e449340f3863221e2055c0f3043624b41258123063e0c8c18d8913116e23f405a80ab124603442728924824724b44988769010a0b6c4ba812312260b040db8799065a24bc35886d710e6222c75488f5078e103c32988ef109e0e0c16f4123925a24c43b4808505b625d423e83db0f3e0a74439887d10ae1fe43d682b106a20c8448482d90e1607a447e83272276048c15b8f9883d30c84484870b06a224c423e80250032007c23a802306d20d9c25988ef0a7e08ec7b8866d11ea24a419285b91255048e49682db084e1094367832710ce44ec35788ef03d20c4418582ad02462e3a190c35306aa23f443388ee85630eec3b483e705560ab447a88ef04760cec484424b81e6086c49682db04961d843c58793125e244c358831f0dae21f43d682b112ea0a8415e82b711de23d41b783b685b7109c21186050c1a39ec49542b181e6086c496824b0f26244c23e842708ea108c15882db1cf6393c49582050c1a19ac47a82ab0cbe371a16dc0f3043624b4125878b125e1e4c48986b1063e1d8430286d710ea1fbc148865311de033c1f488fc8563086c49680f304961e2c49782b112460b6c148821b125a03cc125878b125e1ac43c98913063e1d8430286d710fa1eb421384250da239944848289055a23bc06782de85b724bc21384210c9e394449442b1916e13cc496424b92ea02143c18913058206dc1968e6e843703cc19a821b125e1e54719421b81e607be171829081e715e421188df03de24b4079892f00d21d843cd878f122624c418e82af0dfe0eec125838b06be24ac32e860f03fe1a3485f8df115d2224441987e3102638ec10d424b83de24b4079892f00d21e6c489878f12620eec37f88df063a1d841258733100a222c223865d054624aa125c8df01e624bc0f7892d00d21e6c489878f12620eec12588fd06a20dbc89a88ef03d60a42125c31d0d760dac403873281e707bc496897508fa00943ca8085072a24c43b88913036e0cc40798387049507be46f8975004a0064373861903de18cc4948291125e0ac404287830ed2244c49881b707960e6447e81f72469) (ReplayFast.packedGroup 6 0x1a245e5828f211620cc418881d10520cd45e282e117ae13e4741803b23410b8614784a902e6022401d8afb05c10cd677f841d022213fc16f81d51ed218d45eb8f1b17b90cc683b80c717b50c6633b8bda860f19dc66642f3805a2f5210dc4bd09f9061e32084a5053a0c1a016c1f5030e30d410d82f3008200b40078c651816121491b804105560c62179cbf302a608be3448c46805b1a7c016421b9906061e0fa822f030e0bcc19a833b069e19dc0388355090a07d42ca835f04b21c8c3448331055616ac1b082631eb22a7c1a6898b14e2086a1b0c23d18890cc60198485066231221afc48518b20aac8fc8c5486af1c8c0198485151210e425c85bf108a13f21aac62d0266026c729434f8082003c1a7867718190d3e020800f0c821a243428bfd181e0a1478d823d18110cee33b81f50d1230f4020800f1802319c320828515ca313419d8f1b18c6217482d8ade86771a146344335985648fc020800f17f61214155823d18650bce0c3822f066a19dc0fa848b0d12441401984850b2a3bfc19d834f17ca413c3208485245e04b45f3872305e50d3e24285950952054c15684f7068648bc61d43438e463b9219dcc4902a62fd219ac33517d10cde3448c3c866b1a240a98c3c866304b4827432fa45e2b7c61d432d897213f20c3c22f03ea061c63091830cee3214242804110621ef48138fb319020aac6034327894a2e8c76a4323855a0a741914187863a2c945f780c7190a061c192c685190d0c8e28683219f120c7e54284cb1f6908be0fa8323224e20cc409822f008247c475a8577029a38ec190422f83ea0c8c18f822f02a62f8a191c1f523c630c218fc31d045e0c7c02091f11d6a15dc0a68321986642845fd431f802a2f8a18ec68918850c6e00a86891a390c668f88c88805b449c0168ea285c734b4020922b23e20b8c703431787be3912122c29904890c1e2528b6b05fb38e414642f385e614a427b84ff051a129481b8d0685e704743fe42f1823a04445ff42e3829a053c8508d6285bf015484241f583ea306216ec4a505390b06245852084fb160c74f41f9894a122c02d8e9f0f6215e455041f583f20b0c65c81f5182200a4161827d0916190412d82c11d3e2efc2c18c1e85b7163491242d9894a0ab216bc14d04ea3eea160c48b18220b0460e42b98ba60ae2160c58d24ad0ae678f82ac8033006439242b7803217fa158c0190c210abe00c8fd881b7006406d42ad80323bda155c01920390a9600c87088547006485c429d80324162148c0191c690a3600c8480804f0064013428b8ea216aa13ec27d03e90a2612e8c3a84fb305c02181f883eb07d45e3424b8a22412a124c81303a508be016917484531d6433841fb9c4609f20fac1f503f630641148fc503f108a660b8689182608a45f04221898a086e2ea8a8483eb086c599821b183207ec5f081f50cee308c65c8c11044248bc60b422da23a3dfc78c41f58436307460c81fb17c230543918229182e19dc61184850066413c08582631eb245a40948833183e3bfc0fa42298cee308c1108cb91821088671d8215248e307a10ec5032249086e0fd809a842b152471d4213a2d220c43de8f2e84131d2c41842059896190406241ff82b2048a0fec3cd049107ee0a981f98d12304a0fac4f90afa14a20f7c0191f22120c2548439086e174c28f851d0b7907ae765801d18723f6a0f4c26f002e0d820f2c26f02863aba094c019025240747114187851e12a4435805900d609bc8aa8045011a0a6c0c3886280d7455400984a9011a0dfc035847316d5078e2a38fe51f160eb478f41d9828a413a0ebd0431069073e136828f011a12a414541b18a0a429a0d6c5351c3d06966e786bc83431d443a3418d823e07ea0c3d0a9059608ac70890430ea616ac738417f803212142f58ef70a12141c78f8f89098a2a12094c4a504f9049600c80a5162903de09290c681e703d40048ff281db1b447ab40cf828a429428580c1803202940178103207a06047cd8fd8816f425c1c68f4e81571d9c3b689f48127010424b87cd00064092042c7891cc1020e00c870f23da1d7203fc41d09f23e32034c689199d019612c83f0803326fc00c40258232097402e40238286027200fc11b03c5006600c8923003e0064491897100d2019423e84750f1e1e54498892f0046009449586670cba0212012c61b0715008e03480650f2a03da00fc3631259006600c86d10d8e009200cc0190106008c00c8427084a024c732890900d20194041801f1e2a1c9c497876108f611bc03f879105c61e3c48988df016e0abc10988fc8127024c1c580ab0c3601fa055c0190106008a049c0191262020c23e84751256199c011865d00d2019400c8083003e3c54393892f00fe021603489750842194c93081a511de0afc13581eb122637341b588fc810701a423e842108ea1b8c3708b6b125624c432e8ba080ff006400f807f0a760e4c079892680ff24b421084271ca21814368801900d201943b0892f00fe194c16e88ef118a033c47e8375041d007e0348421003d01fe034806508f611bc2138425125e1e7405b8e6505bd009600c8069084200940558b9d0045009600c862b0dc6008e0348065084224a4327892f0d9a1c9c78a801f97321a241754019884210940fc807f099a28cc1b986a30d8e04a40fa80190046020c00f832d0452))) (q (q (ReplayFast.packedGroup 6 0xbac1cb8be8815b096c056843f072607d2056c0ad087e3adc63240ad84fa0bbc12d837f05420bac014848b00b63a7c3d885790a321ef440e8e2b20da14dc13a8557073607e45938685191a10340568483098e04ec0f142ef84fa00a4245825b216e19dc74f87b118ce1ef440e81f920da14dc2ab8c6284fb0dfc13e82a105d60e641ce90831d9a3fe401d834d164d0666245841d0b060bbc0cc84aa873b00a4245825b0cee3a7c2c1839b9e2e322a1ccc2a105d60e5e58886771ff2319a13ec37f0052096c33b868504fa2fd45fb82c917e10dfe1bf8689072e009c6638027002a38ec64b8331248e152466b4397872e0dfc0158689002a344c50186770d0a19446c98c4b085e190406292471b210e5e3d5837e872b221c41d438b8052122c1c5437f8d120dfc889439380520e3e24587a0871b17a4222400785de122c2c684ab10621074003834c86ff0dd4344837f184e0e34014848b087e096c13e8e9f0d0a31142cd8c4b1d7e07d21c6cc270052122c1c58c4286ff1a241bf8be48703122c8708bee84fb122c13e4245803a09cc122437f86ea1a241c0837f071a362a1bfc02904b641fc1bf438da0fe19045df8d908717163490c42d780821ef440e807705ae41b21c3c8910e890e162458e9f03f214dc2ab8c808703122c1ba86891886309c12d80291d3e15f41bfc1f918890dd60139076802f005c8274373895207bc1b0845c86df152c25f910c86d71d3c7c44369824e024472943658cf632121b0cf911e621764353843c86bf01840f842fb9e82417a0fec4a5055a19040fe422f82a62f9a10fc59503e9082609e90b0816f19dc63340698412457a027cb25190a3fe45f7402780d20514243802f209e01a410f90d50d1230f4034821f028a387c243843f235a08bc7709133014a142c85281451c3e121c01790670336068c05d80b704ce3e6c805802705f6013a1a6c48b2111087e034821f028a121c117c0571e0a10fc117431d828a387c243802f20ad08be340802c843f1a24034802f1db23b6c5f28bfd043e30f478b8f811889087e3448069028a121c10f822d9e0a309a10fc6771c76312492382151889084e2d1834c834b133c7bd41238a92491c62240698d02015c21f8069026e00bc0d28122819f17140674123824608ba102c1371fa907fe234822c8247084c02b843f0c0a01a409b8fd506be0c7402b843f0c0a01a409b821f04261a2461e8205188a07fc091924717fa053471d8e57184e11c4782435f843e0d3e3448be50647005461e431ba0ce4532116c58d097a192a10fc213043e1a245838b09045a41fc622422d8bd6121411642e389723f32102c685040908b62528322843f015c21f860500d23bd43448be48427484c0178057087e18140348137034908067878f04834b02447e34155882a05544e34069805a01a465c802d00d241dc10082131972069410081f50916422c4198eff1b9e087a100c1f5040232e402091f10d121a141028dc08437050c11642018402086c20f81a48437373c695420199720c6c6e78d2280d307d403482e3043619dc100802c84370d3c4b386770082003c2ca8ce9196e449c91591f11066053467e8eff0a221fac10d8ce4869f19dc651431186ca13f2171c1f50cee48b41718041001e1654020922b23e2053460690a119150b8e33b859b05c508b6113822c843f165404d821f0d1213f425e8d16843f47ac5f340cf897a10aa034c02d03ea033c03486770403080467f40cf8cee033c10f86891891033e33b8153002a033a13dc677190908067c9868919b501a65ed827b000a01a2067c6891b6100b60fa802d019e08041a7835f06c207d42cd848b095620c428284a51e8a0da2185c311061605e476b4369894a326c17984731d4d0d7e0fa802d019e08041a78369179e120c254859b091612ac418882917ae07541af8bc486d312a42828f45179d0d8e25482ac86c32f5c11e8bc2866b12a42418334869f202c41988131c762f2219dcee11789080618c80cf805a07d41008307067601c411e918310621ef47d980cf18110cee0fa859b091612ac418882906760c1c1b08eb7069e2fc40ea80cf17bd0d3e254859b091612ac418882900b20d8c0ea90d515f20d3a1b1c4a9164e05fa1b0c59b091612ac4188829090e318c5f481d5095230041afc50b05590d3e1108033090e05142638f3f141600642e78f891e3e3ff219dc1f506760c1c8f1804123e201c42cd922b029e033c69e433b83ea0c1c8f181f50676478400a434d894a141476a8487054618fc0a2881b1fc90cee68a91491062033c41481d51a010cd628282ac860f121c179c64105450806016867703ea0bcc1008c67230620c43de8fb321aa3032100c1f505e62fd4633848b0b3612ac418882921aa30340ea820119150bce33b91e3186d0b8604d8e1e84f7031c00a4201894e48bc9254155862e312c1f18c3a805b07d401682e105e60554100823d17ad0806020800f20ee080425285110c820a1478d85b1224245a2100c23d22d232cc41884a50f7a20747538e2b0a9e11fc13a85e7140e40bc334415585c207d4179802d060e0cc415086770082003c2ca8cb7047a45a42bb8cfd106620c40aa85110f7a2074715854f040209ec3f4885b0b660cd486b8ce4866b0964391811d10bd0cc634491ce85c300b45e181f505e61654016848b0662) (ReplayFast.packedGroup 6 0xaa21cbceab20510e4e22a85ef094245e445240af890a128c22a8a8914f2012422885ed144e03b415284b10be634dc1f585ab09b61e9c91780ae86df31143448c78863704dc3208f131e0a3d743338869052611c418d8e2282ff04fc2d38221090617ac0bf806106de3e2a1c7c1e320aa14aa1c5c4a1070b018415643818e7a29c42ed843c86ff001c61f437b8056465a1b2c7f706c908d64c1888904690dd68ab8da083fb0aac0fe402d90ca00b2076c6e501d90cf601a833c861f120c4b042ff87761a3a153c2a70f5d0aa622a84348487014c1214235855226aa0dbc2ff061e08d20d5c1ab036e152a1b3d1030ab90d9653689fc86b704945568d0e83c307842c491e6817302e4628428b8f4e0a2c3cf434f86b60d3a1b0c04d06c102ae8c780ab139a272a041c3d7010500860108f3886b70d941ad85e486cb26cc1b389b883db45048a1856b0421059e628922102ce33c2080c1010c321854524407d86ca01f40f68ab506b62aea1b2c3db156601f21b0d14100963d2a0d4c1a922bd08566218bfd17ca08546224247813616ac12389d486bb1654900434f932a265c1a98998869b04e487140f580923b32064c71f01920f8c0a68e9d06f501ee07a800900f50d2e8518f3c866f15ac22943038e8243bc2b142f798de1b6c63a40b19d26313a031c14f0162018c52942b98fae1f543e587bd220109ae0048e2884bf1314353422780562d7a112ce7921b1088e2cd9256843336dc75a8d3e842b045c03441e7905a223c86840e5806a0bb409c80e5175906a64198eff0445063e2c5903882cf045c657412582ae06a206dc0db09bd048e92d818e8217046c8f44105a462317a063c0c718f5040650e8613143d031e6208219185d013e17b8303046a1baa023c29b1f45009e25480c6803300641ae40078246001c21f8eef0202011c038804f004e149c0918007020a20c43de881d1c5614dc13a84cf038e097c7c98f991b3a11fc321810b0cf62cbc85590a31ff9042e3408c8e820b0404023867722d23212080c2b9004f04149098047004e1a248b48c42804f011c0388007024600e40278027087e20cc41887b30f7a2074715906d0a9e09d40a685e70e0208941ec810103ea3f0407b886f08e21c4c0f3851306ba428c7d69016808f011c082c2150245031e24182a102ce00e411385d9212a0d82023c48b018e12ac33b8381008e16346424047818e1a0424584ab0246011c1508167087e16345928c831ff2202c0fa40c7821648b4085827b021620cc3d98047000e0414257804f087e07d4063802518b1041608280470802023c003826b22c90416027848b008e048c00380c7166e04142778c0c82170ae40234105814a0a840b3803904d60bb416c865b0ba6433a023c007024600e424580470f6620cc25586810cee1a246238c4916122f940b385d91e6212a42c68c431f221aaa023c0070246013c013843f020a089419b81f51dde0404023920a8203028c08a8558808f042c33b815d014a040479b81c70696049402380451f2e442c59b43379dde0f62144c25d04aa30ea112c68905120172082c123009e001c21f8337069e016c000822503ea3bbc0828bef022a028c72c834d17e1041621f8007024607d4777804f04ca3bac0828a690146176408a836519050dce08a80a2844b048c027811b021a028c3498bef1fd208921a7c04f000e093412a8be51dd6484a19bc123009e001c344805d17ca09345348eeb0bb24742112c34d1901048e09180b70572048c19b41d38802071c141916f20221724682822508f23fb2091c04f0086484c027834f0086280c34486510246074a1a7c04f00860d3a0b6c26b02d90bbe7288e0a85b30d24851919a858b120c01c83728583131c00c8738857332e4003404f86ea001c65c804e845726d425482b8844715f46ad4215800e10fc77741e389fe483a0ccc5a700c2396a056c803036205342678e7f20d9001e3408006805b023c7918ecd1ed60a6c254815d003a1f1a008c5a7090604ac28590ad0a9612fc39385eb0d5d001e0138011000e2f22008c007004e2f64008843f000e00b41bf8199004e2bc415082eb0cee2f6c10a80ac8333009c5eb802715e20a841758e3b0cee491c5ed80ad9ff22f0a008c37f054210fc003802d05d6009c0088af117b23fe418c4011800e0dfc0138bcf178641fc5eb801117aa120c28282d9009f009c18c4011804e41fc5eb9169106220742a785e70cee368c5ed4007800e010c1bf4007800e166c24584ab10621ef441987b306fe013c61a8c2b004a004483f906d1f6605346148c3320a62fea008c59b091612ac41987b3004a061402c8be31852004461b828f015a30c42778e9317f502b658182c50d2609347028bfa810345443d8911e800f013c0568007087e07d483f80811866122c61884ef1cb22fea040c43f03ea41fc0cc4007815a0dfc21f81f5009e30d40038be3011e397c6194007887e07d415082eb01022c0c6188be31ff2001c61b40818102066678b8c3281030d3401d8be31d9a30dc0cc808117f502b6615804f84b602b402780290582320a027c0ad009e0e2c12d802900b61ec43de906d103a1ecc80083851909013e056837f03c60e2c1508167005210fc12d8677071e013c0fa41d7894e088c11581d684fb0abc0c041f9a2163fe20f1c02906fe196421f81f50542)) (q (ReplayFast.packedGroup 6 0x49248c3834920821bc4260875f1fd6012c11c8e6484fb07440a4836f01a6004413e81da85271a046238d37222509f6175803702722c243408c4708aa19dc62484a1040617bc026839710d23d8a0edcc4306f630f20e8c14900220dfa0c1c653236904d612d81db1049034e0088c4b06de034c09a8c410306027461e8bcb05120dfc11a81d108aa2b4a0c1c1350b4e310461d82eb187a060c5a3827d04b21ddc663427d800e33442d385830d0233640e884552345060e2d3828906fe060c0e8845504e6160c549418386fe120c0c142358d02311a0c1c38b20f504d60c18235026a3354667800719a209f469b833084fb001c668848d192e438441887bd10520c0c1984135830630ec09a8c42846b060c8e58c3b026a1a046e1418399a60a2461d8db909f215ec15440d380220dbc06981498022310209ac289025713e42be82a881a72f2c1448efa80231a2400840b98282169c3988405037e49243d183d703050046008831481032a1c3d88abc80c32f840a88bde80231a24008405b8a1604d40958ee0802302e4008853501020dbc02d8061090e13b2030c36f002201841b780810022016c0698ee0825740f48c484ba81a700540e3850b006a04c481e827c80b714d470f805b00c3306c6028ab117a5016e1ce80150a6a306c0ab80611d92016c06985c080b706042cb923300b50186628827307be266465f896e80b70f4c11a401198fe00545f6808106de0044243813f1e0a121c6178aa918d60e2c0a4401186de0204008903317a600ac12a805b0f6220743de849b0b4e2c8458e8679171a31f463580611f3a09d4149901500f230140a6812b20ce487a008c08100220d9c1cf845f04621064063869f14d50e7e8d78bd286cf456463d431b897a3f9c5c6430389f215f424686411d9e17bc25082750cce26343a0803b06cd02063448080840312848ff41058c820a6476740818022317c63b8081017300545f64081810214d41b781050172306c12291eb18a102e629a8015185e306c128824502ae31441348ae502f625ba040c01517da0c0c05c808106de00540828afd18fe15ec25e84f90636314409e8ae50402301413a90150f7e3bfc803875486372c841a8867918fa12842f7831a86070dbc24d8053073e31aa040c01517da041405c83a318a20dbc0408ae5185e0dbc33c849b09f231f460286410bde128425e857b02b2199c181907081032b940408d9b228e34ea040c60500a638ec408808118d50e8e1b783a1185d0e5e2268a3b072d0e8625e9071108605fa1cfc04100fe19241c6c04100a6124c5c6807f200a0cca1a5c4b90d290c560088c5e820b1a240088bd304aa0412008c6890021067e101819e8383169c0a08405051a3cd42f081c085c70b8c0bf42a9823e0aa216cd23b10790aa67c7818c852b00a418a8ac6851b169c3988a0480333e4454285d31e3e00cc242814514163ff400c424582ae46ea0fbc79f07de3bb2008c01101731a0c63d401d875202e2008c011003a11540fb8a88840f455c2518f1d05520a32057c0331e3a02ba0bfc4f90af63fba00ec01106de00743028c7f164231ac58e84d3040e31dc72a8bed008205fc63e8e490f82208454142078af613e41048c510e463bd45f68053010220f40f1852505c6301200ec01106de31fc5908c6b163a306c00e82211e7e131c86a85cf180a3c7c426849523f9007660d858718d6134c249841d0b5631dc27c801d040e16fc54284b9208e0e8a103cc1b0b0e31ac2698207245e31447e6884d1809081e823843315c50076544904715950046008801d08aa176475681f78726052200ec01106de00740fb8f9f19e107de5a68b4b08aa13e42bd867919e628942509009101e17bc10184cf193a00ec7678667093609d43a09074803b0074008845506de081c63b84830cf207dc63e4207985e40643db8e3d163a2c8422a84f90af6063401b8c51027219e463e8a25009a38b41c988a724210076008836f17a63e7c00e41f7901e0e4c7f1401d873a16ac04e8c2f18ee306c80c858709f2046c08587b10f6e26844b284b90fba1f6413983a1025e00dc0d98c048023004400e836f0bb218145e98c6b03ee3cfc63b41f784aa014458e8b21007213e42bd80810f6220f402e818d022a314460282ed014a0b6425d8e370392196c7b1820703ed004600e836f0c0a31fc5e98c6b185e014480c87b1010231dc0088f3e810320a440e87bd09a6124c27c857b22a20db42ae855f0c7618e463e87410786111c41d889117da216c0208e2b04ee0e32008c48320321ec458e8b210b9e175433c8f1f18fa07c400882ad18a230142548a8717d900761b7809d183600742ec8eef0b56161c45489e70ca2191c63b8bd3010231aa00ec36f183602741ce82950b02145c2d589a104e6091400e85eb006e0d6c09790d70692172c2388ba30a2a0d2a1adc17b06b625e214ac36f183631dc2638037073a31dc1cf8da5013a31ac14a84d30d2649621cfcebd052b161c5e98c6b052a301200ec01d1d7220ec14c8882848b19e41cf8cf2803b190400e82451d7100763208eb9053221b400e804516ea46f476f428d9e660a321d1cae31272439a1cfc2550cf237e41cf911f1afd076e00681da873f1edc71e87b100a235fc6f586631bf10e76128825519910e6e79686b88733053c8e440b3890602cc0f88405248a) (ReplayFast.packedGroup 6 0x300c0eb8c4f04163ad40fa41d789fe098c7ac823f067207d410f90b30f9e0d0a0c1cbeb162e2c4c242836906aa07d46278175055631ba0bac685007d058605f8161000e2f445f581750b2615f40eb8c7482eb300c0ba8c6f0d0a0b2463a41758922060a0b0c007017e05842c9821f0afa0bda0b0c0bf17d601cc3428c7502c207d40ba81d7859231ba0bacb17162600fc05841618d0a31d436d8c6f09f208a4058412b800e31ca05fc007014319dc6394073800e2f42007c219001e054c10c80730142003c024828f1c4234dc07a865722ae145c17580bf046a05d42c682490d021a146058c9109fe389c78d82290bf217d4796824720860fe439486ef051504963d987cb23ca426205fc00f1a6e0bac12480b90d02322205cce79216e1a0411640a1801e0bac024828f1c4205cc69b80f50cae09247498517017204ac05040b986ba08a41234073843202fc175800f024a19dc5ed80b922ae0a0c159826102ee1a043428c8f1926075c03940b999161a046478efd017230da094c005178d04962c6867717b6303462c84ff045102fe10c800f017e0b3c00740bf8cee13ec0928c58801f0bac33b800f017e04a40cf826a825307947e580bf033e12143408685048e2ca45968c21007e3224065c26302523d6205fcbf50d021a1464784551dc629e461b85d50b9e3f2c6118595017e079462c40bf96622cdc59a8485007e09646458357093e0a7431a82fc801f0bac33b8239017e093c0b0819f0d0230845f98595023612447498c0b09fe003c0a780010196194c5574161849e025411c8b3717ea308c08d86810d0a323c64984550dba30dc85b87b10f6e1ef471e81611916100c1309227050207c20b0d251001502fe17586770472093c05f819f04d6067c3408685192205841648c8882c31a04248857d1d26060c60540bf849e08e459b8bf509221a043428c8f192609f477e80bf0b4a30dc606858d04b613fc08a80cb1516053425c816084fb1244645857d04fa30340c1c15915ae032c41e818284fb2cdc0ad40f384c23a4c7ac8bc50672056407942398472091c12786810d0a09f40cf812b0592324213ec11f04ba01743db8e3d0e46308c647859508aa3e9427e85bf09723ef2135c68117e508e61238239049e09ac0cf811f04ba1a04342805d19221edc36d858d1c7a078c605426b966e1a04342858d191e324c11480bf09fe3032127cbdb0493067c7a3424798b21a040cf8c56847304940cf8f4702570974340812b191104965ed8c8b04ba04aa030c12500c102f605e837d23f6220211ac4c31eb5058601b8455087610dc7ad836b0b3102fe0b080be84170244105422d997230d2016c1f9005902fe2d2849f08aa1444876909d0ae6135c26a8e110e9e3e2431980bf0c5d067e11684a108aa11dc0cf422d894a115445285ef08ee135c26a82030cce21a43ab8e111f1218ba0cfc4551c1a067a114c25d055103b622a8a790b9e2a2424288a507260b7407642218066414210cc67718ce001c62e868124063192005c4f9001508560488ad8840f049c7ea41f78bde0cdc33441f1893e09d413f898d0076113c26b82cc83c31c8c0edc5cd20e237d440c846921bd07463b080188383056406541bf8a3641c203dc50302b201ea0d6cf87045105f6248848d194105267c386f481a73e3c92640cb822a2094001826a81871eec12140bf8bda0aea059c723083a13fc16f87a9103e20f41c740af892e0b5a031c029049d016e5be805c8033016c0598033090a004403180af18820dfc0a480630022016c06980b3015e312c620837f05d6128c8ab80490066387c0a284c71e7e282c00c84531f5616d42ef90490da647f405f8e0b0186275c065817d1c3607da0a4c22108aa2a2425f8206815f018c02d80b301a60044625836f029202bc621848d211620cc77f832e815f07d405791d280c7016c06982e10022310c00880d300c602cc02d836f035a06fc123868108aa347a0dfc0d30b560dbc008805b0166018c0d681bf03c2055c04d89791c0605ea0dfc1e10b56026c4ea868108aa35b20d6c0071a3207d45c28b87007e30ec572821880c7034c02d801106de2e2c5c48d671b72346c2c084f9007e31442d58ae51a8205ec1ad811100c61d2c32990f28167004461e801100b6034c05981ad188502ce008832306de004402d80d3037e02cc61e925517c902ce6b28d0b083602ca0dfcd671b5a346c5c48b8b007e31440af91d6807f126c2c084f915be00fc41e8637001500fe0ab84f915be047441e88470f7a20a400587db204e00f403c85630c76064c01f90d107820f72069c05b0022312c62080d3037e0dfc6219113090a0e2a0dfc36f0022016c62080d31dea457c4198eff0412145c61d82e30429034e1b7801100b630f462080d3188606a62c1813f090e12342558833102638ec11640d3987a005420d8be50167014c25e915f035220cc32490fa80b700445e580b306de0524069801106fe016c14981bf0d023e7c62341bf846a1154123405b8b0612340ed81bf14be0c8c41987b3216e30f461390d914b6016c05141bf9aca12ac75088330ca2092205cc48d05b502ce0088bcb03a2034c00882eb189609f405c8015187a1cc420285a70f460a3479a8141090602cc0f885e10a120d7c91440b9851a3cd43638731080a169c3d182e50282025c05c81c1037e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a690180431e8d01860218bd080ab01540128061017203ec0038c6d04f643fc03480fc81f702e40308055004a03ec0a980fc81f7009402a8061017203ec164873b01fe3cac09682c90b2a047439185b1148903fe340813e81f702e40308055004a054c07d80fd805e0294096904f08e2427c81e86a50302033483782ae81f7009402a806101720b0c0a980fd18b22fd4248811d2142053407d40fd801e009402a806101720b0c850814d01fe047407e40ff8ae208ba07ed0a1029a123c07dc595211620cc41c8eff0fb6064406f832d039502e6012800f017203e60218bd48173018402a8025001e0bac05c80f9182a2f343508be681f302e421480f90c82122414880fb00862bbc5758bd702ea2f0a07dc043178d03e61618677023a16545ed90f50e461edc3d98e3d1066454a05cc007085203ec2ca810f0ff61904254848905220ab47ed80f9179a313c62a9203017103e627b811d01f208a45e840f989ee12a4885864105060acc901817101fe03e407e84191eb235c450082bd23320dd444a86ef020208a45ec410f81f601c409490f5021e0acc73c8173000a322a087c005025503ee5e38c1503ea047c1598173021d018602a8025001e03ec0308153022905965d88bf2827f308490181f4822b028408a835d236204fc39185291c7a20dc2998ab8827f30545ff8eb5045d045660e8c07190204548fa40618142052c09f809502f6256c0308c1f1812053c5f8413f80e2010c5ea8bd70252330424680f2821f2f1c1128c1e81f7015401280fb02a6098c087813f094a07ec7ac413f82ca1a1409f410f859205aa050c0a118a630740878c06814302841788c1482d7054c13d867717ea303475a8c2282cb19f4642413f984a26045fb40fb804a003c02180fa8227044c051405580aa00947be8073801e01cc01240fb8cee0592039c16300e6058c33b8bdb24063d1a034c2c90649015601291dd004a003c09f806900aa396407d804317ae05f42be867717b603ce2558833102638ec07940fb804a05747918183063101a60b18bcc80ab003c012813f01f6015403440f39972227202ac00f004a04fc07d816b0852122420d8183178a2f5c02a80f315b607ac5ed4183801e058c012416b827e023c034c043178a2f0c5eb80f300d104fe0b18bd481f704fc72f80fa82cb2f6c164868517b904fe04780fb80862f145e18055092203ea08acc810e962fba079c559022a045c5e64025804a03cc70f813f0a6a003a09fc0f3004a003c09f81a9188904fe0798007187e00942438b0905d6141482f849f0982132415b40fb897a163427f841b0e46045c23586470a590096621800f002a00945f2849101e6003c20d90e10ae220cc0a68eff102642840ff82df17f903ce0798bcb001e1eac613801517ca124407d8c43182600ac8c18749106609341448813085903ee0798c13001e089c5e540f3801e2f2c00a9033027e310c012884905d619dc62480fb01e504fe0078015247a2f9207dc1b10a0a169c2528ed5100605ac07d8541070903ee25886db0ea212947d4879d08161b1c79681ec81e7200c0b285a7064e1d440b584a5158a04ec23982111ec6486a060c02f025a445c0338471018103be2b3856b09aa067433640bf811e4652058c487027e3a9482f85a30a0a129476a82b1016203a205bc4a9051e01240fb8eec801f02dc00780fa816f003c88940b1890e0a8c31e84a1027e417c2d18ea5033a0ac426a81b080670d1c534852f0bad00b624182c0804f120c40788a508aa004c37284371e820e4a00bc14122f5003e0078017000e317200bc00f002e1a046324017801e480c05b400f801e00cc0778027002e02fa013c00f006603bc17580f3000e060c0d78027005a07d40398007185a0a3c12d80071ef23cfc058861d23561a147138c74835f00b40fa800717a22fac0c18491000e3cfc05885d904b630b2058c0071e7e17641118c2c805b00b405841838d0231c2058c00717a22fac2488eef1e2e30b46378029016103ce01980be81e3023c0e984ae81df001c636403381de00cc175800f030609ec65c827b21fe2fbc0cf84a1164a12140f2908f18a630741109183180e20c4087874b04c63f4c1568f591902073428781d681df003c17581d903e203bc65c82eb04920bac1478eed029a03d48ab819f0d023cfc2df9023184230d40798c0b0b3642dc12d846108c61234232810d0f621edc32a8c890fba1f640d780f103260d6462b40ef833e076410580ef04d632e40cf84910d0203ce6108c350b364892077cbc309222f1c250848320462f148c1814f106620c43e587bd211a19041568009177e13dc0778bd7021e03cc5e6420b83b2067c241838b0d021a1464841f185d6003c0f881d882532f0c0948bda83e33e7c92041d984f6067c0a2c6811905005e2428145002d075e0f290a3063e3d9c2ef89d70da629ba0c1c48503b1058676a830e8163160c90c400f801e02c407dcc3d16120bac0038c3f0942009434286811896311c3a885ef0406199a058c00f2225028608e811717f101de3de882900ee157413a91f2804b1a1400c400f8432003c0b08153000e05841758bd1014200b40fa821f004a02c46018c4f02361a1463a8403051e32e41308dd312c630b407d821718de00a40a681350c9e0ef2012c229004a118484d416182c202fc0038beb0306) (ReplayFast.packedGroup 6 0x53c0c1400b822a00f40058079808607aa036c59d0b2207ca005c13900f221840808133007a01b401490990f621ef424e87dd15e605d43db8e3d0b22046c31b825b0186002c0f581ed0a2200dc86b82190e4613f47d284b90b7e10ec22a851902c901e601e804303d619cc03c8f9f02d501e601e806d00f2043408c82190d26028a03cc03d00da0404014816504b6409402d918d02e901b6036803d0122089a036c03d00ae02ca01ec1a9019a03e411a823f0b2212f40188091093a18dc0df8175025a2ee42388473213e40f401e8acf043100f60a68591097a06fc0ba80a50436043c1108517054201b4214841b00a60d4408e84fd0e46417441e8841108e07b43de88150fb602f40b78079007a033c0c98a1114e22bd41538a20847f0244094423581f206a413690a5026506a6066809101f206a425e81290b22040424e863720e206fc40b81751c7a13f4111cae5043106fe088814f1b7e1cfa066c1a90122127407c81eb025200bc0f284850b22086408e904f025a05d40a78637019906a60388223026502460df8235047e061402b81a9012207b42bd84f9097a106c0298637048612643e287230432045413c901515ca05d211fd1dd037d08e60b180f8812319e411a81bf022a024411c8ad9043108e60c281bf00ae06a425e8e59235205d4080811703c108d633c81bf03d63f2c08a41bf8cf203e40e481be806700cc2e88a68837f06140df81ea80ef126c03b422f80720e020f0c25903c101ee24d807a845b124c82640f1865603c2008c2a1002108467d8902281930474064407f892601fa0f7c41b05a1073e01c81ee8393010c08a41618a0a05820dfc0b30039056e27c857b045102ce05981399f262182066cdbf03c5030e25e841b005218dc12d85cd037d02ce094801d01f2058c07c80cd020202cc33980c30436072412d813904c2056c1b988be818700a410c825706e21ee43db8eb11c7a047c01b816b08aa18dc39186550b7e10ec25c914b0a5607b42338e59018502ce0598165083a0726014821b04b6056c061c17506e613fc061805e8167059410c83710f62047c020841d093a014c31b80b3205a05d472c81ec819b04cc066822d0392073c0218210845b007406681630421033679f88611f3e173c2ea821f0906131c094821b02ca04ec5628fb11e3e10742a381ed02ea03342d3812a82c7058c0f542278086073a112c25d00bd088e0d480f9030a0c720c1c157030507f611880c708be026c4c441a98422088c0d491dd0cf207f2111c1fb0423088c1088b33039319e40e4422381f2121c847801d8cf20452000c0010039059e0008166818f0004063422180022c6a10fc0011639086e0008b2084330004628421780022d2a10ac001175d08460008cbc841700046574201800233d20ffc0011b5907f60008db883f7000467841f780022eaa0fac0011bed07ce0008dfa83e3000470041ed800231e20f5c00118bd07a60008dd483b300046ec41d78002376a0e9c0011bc1073e0008d74839b000463e41cb800236ea0e4c0011acd06be0008d58835300046be419d800235320c8c0011a75060e0008d56830300046aa417d800235720bac001180905c60008d5082db00046de416b800231ea0b2c00118d505160008cec828700046f4413f800237b2099c00118ed04ae0008c7e8253000460d411580023102087c001163d040e0008d8c8203000461740ff8002334a07ec001169903ee0008bec81f300045e940cd893a161406640f38e5a206c2a240cd8a0603ea05bc5c50a5900b60a3802c80e7071c13381fc80d7053c834406984c20cfc7ac406183a216ba02ccf1d056d015613891c702860bb40e482ef03e5011e45286ad004d00961298a9e801f04f4134920700dd00060008689001d001e2f7820303420062000c6890002009402a804700c2001c02c4061808e0154012800103d201a202cc04303d22f42023c055004a000433b800718e602dc03440018d1201640a28055004a01640238061183a00048c18833102638ec10d8c3080b31a2402c8055004a01840238e9301fe32e489e8eb5106622345fd405980aa0004012826f00c20164023867708522cdc611913d1d6a20cc6068813026600bc0528e3b00de30dc238821b02da12ec81e8103019a2bd2030c68900e5000634480470922000408040478d1219dc012805500c2001c079826f05d603e45f58b19011a0a3c0e7806b008d03e633b802500aa018400380f321fe1a040b240f39ea22fd2030c00700c20092077c01b1d5602e67a5820108bd02de13790a480eb142c09880a5006a40f47db837d1d7a02a41894001800201cc012800f01fa2f1c5ea8bd706ba123403a9255178501d603880f3025100060398055004a003c17580f9016e010c5e38bc30922460c419883110261ef471d889d07da000403a908d029a0cea05bc0b9093e10a48ab8049051e388405b845f144e3ca40a380ee81f301cc007802500aa03e42c680b9021e010c5e38bc302be15c41258bc4821f154402a8351004a003c21482eb22ae01248d9828f1c4202dc22f8a2706c213542b583f507fa0ba45618ad505fe2ada039c055004a08540394101800e31b48b38bd081f7014c31b90030e85015601280551666001c012800f00c30184034c0fb004a01a400740fd801e010c01240fb801e009405cc0430631)) (q (ReplayFast.packedGroup 6 0x1c74525406988020984034870f0d3101ae00f81990011019e12d80cc80c71f14836405b86e238fc0c6403d8e363c8201ac03501ca00f2001c4bd0012061402984f906360e347e7807f228e2e3426980030e461c8438c81210c72207c16a87d1104d00f60e3826505ce0522019c68703a500ae3438200803f03e401e81eb022a00ac56382550f621ef440e8033003e1eac08040338012059424b804120da48745c68443029a04cc0d281ec803f002407c803d03d6045412a88710c8200ac56387b71c7a00cc244813314ba12f427b81df0b7e29a400f8218806705ac2f786410436087c06e803302ea086404081ed009f0684056403f83a21fd201ec0f902c6002200fc11f21d500463438018801304a400581cd003e0a840388011007a026c0048219007e380c53a80a1049a013c2c8805b0fae3bfc391831110bd016e2c8839902e9013e0fb806301da019a01fc0090432007c0088133023a16441ef82a100e2026c391803f029625944ae896b0f3216c201fc009003e0a84038809b04320f7c1298011007a04cc2c8872300da1904122811d009e03e4343812b02ca07b402d803f16ed013e150868702561a0c10f821b000e05aa004c01f054201c404d803d041a007c008803d026616441508071013601d40488037009e0264035800902e902661508175029e03e4343812b043e086c080800702d6031c059404f803e004401e82a1101a013a03ac01f002204cc2c882a100e201d408d80f880eb04bc04d80a712c9018e1ef81810286053c7d987c10f8620843ec81232391002624b8063029e13fc7d982b90f7e1f04410800880d716441a8800b028a05c412a8687223e01ac0a784ff027e1ec406f882502161d443ee809f097242cc34a83bf134d01b64cc89a1053e2692033c68303e900f6008801f054201c404d803d00ce01b405081330432094c391864100ea07ac25e81e1020101d6133917f134901b6017801f054201c404d91f680cf04cc2c880f903d612f425b8174807b007c15080710136004401e821907be01d4017812d0182445c033851108e640fc01f806d1fb901d609980f903d61c8c084403d814a00f4302801f054201c404d801106a204bc03a802f0182428488b8067038a11cc1c88389070600fc7a980bb00da16c41fd89b70156083c4f4407580e204bc00f82a10136004424481330b2203e408d80a912c900f600f82a100e2026c00881fd016e00f48f5821901420264099403d807a01d40af81ea816f007c150807103fa117c04d80111532122401e859113aa02a615585aa81331644391809903c620fc1cc4099833a02dc0d74075841606748ac81ae807f08ec78d403d83f607648ac81f4802300f4241821105e6007c1508071013600442c381ec807b007c15080710136387c054803f007a115c074812b07ca16744e3896908ae0a84038809b1c3e026403a8972807b007c054803f007a02b6343812a80eb053c0ba403d80e21414252830b0542026c00587610b4206c4401875109ae13540bc830107a60f241e780f3007a19c201fc0a9003e0a84038809b007e115c03a919d02a901d60568164807f04c40388e31208202a4252801f0542026c70f803f02560f942ce919d0c820aac10c841504a626644e4823b04e614e40dd8074807f3b840988505094a168476a803f1fc2117c4af89d50312062c4ac8409138d02a600f82a100e2026c05480110b0e0dba054c01f054201c404d8e1f02623b842ad80a901ae036405c8457018625644e984e7221203e204cc10d07ca154415080710132002c0a6817901960ecc1e983c9079e1d6407080e3135626e44e7827705a61c0c36c82f5070d03a60d8880301b203a2086c17d027e074c8ef82008197032c1f281950fae1f543d987bd20da07a43b18144819705f409f8201021a032a074c2a10b4203a44018ec702f20f4c1e78f00815702ac4e88706807b11244dd89db007a271a079c505094a11cc31f80f2807b0f7c1df401180e205ec01e801f12f216bc3b080108187075c11e81e8803f007c08a403f894a030a00fc03f1666007c07c403f822a00fc099800b097a073409a8219023a0784066413582be3a4c0ba403f807e0452092c2a5045d044610c873b04b20f8c54f82bf1591032e815906c807f03240f5801f007e032c07c40cd99720402065c48503ca032a01fc01f03da04cc07c8221021e055c0f28219023a2b7c01f883f031d032600581cc81870b74285881b216902f604f834a8167171c09a40959ce6017200fc1c9003d024e749821880d7053c09287d700d5007e00f8115001632e40e6401f803e04540f5800b039a05ac08086410b8e096c85b87b1012604cc1088bbf02ea07b4086874a8127002c0e682850c8201c402b80950a2e164408d8fa506ee1c6c10c812b1d263c6c048401f85d604540f5800b003e3cfc2418f9f0b9e17540b281cd047a061c0f6401f8266002c2c880b302ca125c0208093039a05d40808e93014a00a412d90b70432007c3dc87b7045207b440087d909ee0b24064812a8167002c0cf81cc814f26b42d5404f806e44a413291d914d20d1c027830d036e174c7d685752146029c19e40a3a45e0862005c6790015018e088811b041500263e58eff0f661644031814f0e7e2c1409290450012110c0a240638322018c105409180e216ac0bd8979007b) (ReplayFast.packedGroup 6 0xc1c0e6401f830a000c00e801503d6120c08a8351013a3f6c8ad401d8006054c07c80050952190400e81750a16432c03c401d8006054c07c8119005208943db87d90f6220a43ee87b90fbe09641a880eb072a05345d9812b059207b411b8587234a07540e191b906a605940ee81050b8e05aa00cc68703fd000e00180fa801b1ec43ee8553001a1edc3ec87b90fbe00a40f58f3f006e16fc81d81b28017000c00e4009800604cc07d800903d600540a980f9091208e4094800502360d8c27b906a8013000c00480fb026600740118f03001603e40518003001603e4099800903da007407d8ef5004643fc0108eaf0b5604a42428049101e15ec2548351023a1c8c00c801e804304540948021025a46ec0a881748017000c00e800b000604cc004801d004607b42bd84f9004e053401581290b56046c04a805d1516139c3d887b710521f6471e8561032614a4784874107b61c5c3d1812a8057000c07d803702ba05d41b98f03029a068c0cb819b045220945458a2b017a0862013c00301f63bb4147802580220452011c1ed02ca000c2bd84f901f6009441e802301f23bd4917812906860862011c00301f600943d8883d0af613e40c6821923aa008a012c2990c82124c269857b095213e440e8829045a15740a68741011219c401d8fa68013000c00e80030012406c07d4009800603ec099812b0b1e002407c8ef50b62000c07d8ef5025204cc095871b02a648bc08a8415062e0092004c009000603ec14c81330256163c38d84a72106019c65c81290b62040408d802900be1edc71e8e7d22c605d427b817321ae044404340258e762b22011d0b7020100860118218803b03ec099801302a6004c00e8005800a073200ec129011e0a84175801d080200840ae80f706820a1c10d81b8804303e40e6837300a20a0c05f91b110ca086c0b2836d01e21ec48b68100803b023c7fa8e8b01f246c410c84af03da04042bd805a803304945224013803a0732007c08d2199002e12a8067022900260568114800f086403282530205000e0648003094a001c00480130542086c10f800f090a0bec16e81330016086400c8e59026e05d47578117055a143400f85eb0641007e080813304321c8c11880c702d63f0c2e38e5d14390066005848500e5003e0048013043e000c00381eb001e04041288019016208640998723097a076c08b8e5902e900660048013054207ac00781010b9a094410f8003000e04f40178213026612f483888110c8209a40378687025616943a880af02ca3f8420c8231018e298a007c0090026087c0018007003204cc007821904a61c8c72c813702ea045c320826722fe28ba007c009043e086c01a800900260a840038003043e00640998e5902ea13fc07282ed04e204f40f584bd0062086c02a816b0c12033c0108817001e3e1c71e83ff01ce00f41d887f10e5e04aa00cd1110161004e0048007040a0452005c2090011000e0038003001607b410f849b01da05942698013026615ec00c817502b2460403188528033002410482d905c60862009c21f01da01aa005c003000e00240b58fcb004d000e00380090026000c00581eb03da086c10f813302ea12f424d84f90af6056409b802b08da11cc00c81d102561c6c01e838d107a21040b28829102a03bc2f7855f0ac641c4267874102020ad47078671052e3e5a00cc02f20e646a400f400b8006004c005805303d607b40878221026605d40b584bd093613e42bd8159019e17140f78811102e18e431d87bd0fba20a471e855f0ac60ccc2bf81e309a20efc39081e700f5000e009800700ae00640f581ed021e088409981650082000a00cc009000e049c00984a103da04cc07780190af617bc015847108e6041c103811503a200fc09585a90ce21c6c572823b04321cec012402b83da07ac25e802b03a204ac2bf8841102a3c148388100805742ec5dc826f003f04041d08218803307ac0f6813302d612f406788171c7a05fc1114013800e00247be81d1025600247be86870229001e003801f008e006400992150012045409982550056059472c817506e601743d887b70f7a38f4715924d04ea258c095402b843e086c2f78203009d004e00c800701fe004c0a28641018a00aa009c01f000e011c004801900e2025c03481fb01fe085c07e820308aa229440785ef009a0684100871b0b1e3964009821902ce1cec1f08d9f12d5004e26b821701fa129400982f90359004e009801b069a012a034cf170011011e00c816b004f1a0c08a40198012007c00380f9242a3964164813300ce05d41b980d30255001e0f680f9003e009c00c811504aa001c038809702ca011c14a8100808f05942698039038e036c4cf82650432011c0ad8132808f087c035400781f2009c00f84a10032115445284770d5a011c0e58687000e07c2023c393114a1ab4250845508ee080c8bb880f0076133c2f78047022a04cc08084f90af6406403b87b08033009c00c8069004e0042034c67f02d9009e0f6802701f2019c24d8069038205d2034c57b09f208a40494027826603e415082eb003e01a4013806b8012059410d81ed1e7e3ec42ea85cf02ea3c7c10e85791cb501a600f8483001201ac0f6816b0256161437480671ef23cfc09d8fb10de611742508cb914fa0ab403485311eea098454e406980ce04ac03482190226))) (q (q (ReplayFast.packedGroup 4 0x47118f7700360d1412090cb03d500060058001069d008e2538169001e002c74580150a0a42742d28ef3242e102c0da8d33168206ac24192608003000403e81a7010a150c1b2402182d2003c005801f02821cc42028f351f5e02d48c883b1075608ec77640198042007c00c81690b4a485c2538039003a3bcc7c8874f00463c740b04023896203547428305008a0b1a00cc01f02d2169400780210072485c253800b0a0a3e44241801909aa0162010c1690b4a485c0f580f10029007e2d28169210e0076007800a8033424c762400f801e0022008c0150032074a007d083002a07ac70485a30a0a3aec022804902d2120c26e8e850d36005c4428544801b1d6c0bb83d5010d001600882190012087c001821b0026003c07c800500ce12a402181eb003a07b42c384c7042200b40ba8101001a42da00ec011043200240018013001e03e40028043066a07aa009c115015a0614004800300220864398801503d6120c0a384c71d8e42040304011800600240088101003a0454009848706f1004e00e8115002607ac008810100061fec002401d802607ac00182a10029004e10f821b0006004408080130012120c7c880390456073c2548f91097e097c219839b0589004e00881010012120c001801306f20012008c009003a045400f80110cf2) (ReplayFast.packedGroup 3 0x12a40fc80f51e460a3c14d80830a01002e74b812a800300040064007800e04540a98002800f000c00582a10116001a006c0050251002e70f8008800f004c09440018006001c000800f094e002c00e85050b46382486584830e1a1d6c1848ed3009213747428545002e242a005c00100162aac008400b801e005400580071c120c8c000800f094e023c5a08fbf001900561508001002a00ca003c00f0466002a000c001001e0bac33c8214800305a42d29217001e129c00f800b0a0a42740118001000e04ec0de400781a20ca46994001804600642538169001e002c77c8e8b0042001c13980150432141484e85a51de6)) (q (ReplayFast.packedGroup 1 0x940048003000a04a4005840d05060014094808f000e03e40b190c105963de479f862708b9002e00380f9000a04a40b184830006023c10f80010016) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25727 : (runProg 6 (evenMask 217) (s25727,get4 s25727 0) p25727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h36 h38 h44 h54 h56 h68 h74 h85 h104 h108 h118
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25727 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3603,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z954 27),(R Z5013 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1646,(R (R Z6769 u4 4) u68 68),Z1646,Z1646⟩,⟨Z2645,(R Z7811 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R Z347 u69 69),Z3868,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1176 85),Z5409,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6869 u4 4) u68 68),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u56 (R u54 Z2871 54) 56)⟩,⟨⟨(R Z665 u69 69),Z4448,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1383 91),(R (R Z5974 u4 4) u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2290 37),Z7054,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z775,(R Z4783 u8 8),Z775,Z775⟩,⟨Z1527,(R Z6370 u104 104),Z1527,Z1527⟩,⟨Z2439,(R Z7467 u104 104),Z2439,Z2439⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z5086,Z1019,Z1019⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6789 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2682⟩,⟨⟨(R Z429 u10 10),(R Z4008 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1201,Z5493,Z1201,Z1201⟩,⟨(R u101 Z1996 101),Z6896,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z692 u10 10),Z4552,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u27 Z1403 27),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,Z7124,Z2345,Z2345⟩,(R u54 Z3175 54)⟩,⟨⟨Z811,(R Z4806 u8 8),Z811,Z811⟩,⟨Z1543,Z6564,Z1543,Z1543⟩,⟨Z2464,(R Z7544 u104 104),Z2464,Z2464⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3745,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1083 85),Z5165,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1786 u36 36),(R (R (R Z6821 u4 4) u68 68) u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u74 Z509 74),Z4140,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1244,Z5677,Z1244,Z1244⟩,⟨(R u74 Z2150 74),Z6941,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 Z2956 57)⟩,⟨⟨Z713,Z4664,Z713,Z713⟩,⟨Z1476,Z6040,Z1476,Z1476⟩,⟨Z2372,(R Z7335 u104 104),Z2372,Z2372⟩,Z3211⟩,⟨⟨Z829,(R Z4846 u8 8),Z829,Z829⟩,⟨(R u27 Z1571 27),Z6696,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u54 Z2547 54),Z7673,(R u54 Z2547 54),(R u54 Z2547 54)⟩,Z3385⟩⟩,⟨⟨⟨Z285,Z3813,Z285,Z285⟩,⟨(R u85 Z1123 85),Z5282,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1879 37),(R (R Z6842 u4 4) u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 Z2815 56)⟩,⟨⟨(R u44 Z572 44),Z4288,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1329,Z5799,Z1329,Z1329⟩,⟨Z2222,Z6986,Z2222,Z2222⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z754,(R Z4759 u8 8),Z754,Z754⟩,⟨Z1508,Z6166,Z1508,Z1508⟩,⟨Z2405,Z7384,Z2405,Z2405⟩,Z3264⟩,⟨⟨Z914,(R Z4875 u8 8),Z914,Z914⟩,⟨Z1621,(R (R Z6733 u4 4) u68 68),Z1621,Z1621⟩,⟨(R Z2590 u118 118),(R Z7747 u104 104),(R Z2590 u118 118),(R Z2590 u118 118)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z971 91),Z5022,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1650,(R (R Z6774 u4 4) u68 68),Z1650,Z1650⟩,⟨Z2649,Z7836,Z2649,Z2649⟩⟩,⟨⟨(R Z352 u69 69),Z3879,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1181,Z5443,Z1181,Z1181⟩,⟨(R (R Z1957 u104 104) u118 118),(R (R Z6874 u4 4) u68 68),(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,(R u56 (R u54 Z2875 54) 56)⟩,⟨⟨(R Z670 u69 69),(R Z4476 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1388 91),(R (R Z5984 u4 4) u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),Z7067,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z790,(R (R Z4789 u8 8) u36 36),Z790,Z790⟩,⟨Z1531,(R Z6461 u104 104),Z1531,Z1531⟩,⟨Z2444,Z7488,Z2444,Z2444⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,(R Z5092 u36 36),Z1030,Z1030⟩,⟨Z1712,(R (R Z6795 u4 4) u68 68),Z1712,Z1712⟩,Z2693⟩,⟨⟨(R u65 Z443 65),(R Z4021 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 Z1208 56),(R Z5542 u36 36),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z2000 101),Z6920,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z700,(R Z4568 u36 36),Z700,Z700⟩,⟨(R u91 Z1423 91),(R (R Z6013 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2353 u38 38),(R Z7151 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3188⟩,⟨⟨Z815,(R Z4814 u8 8),Z815,Z815⟩,⟨Z1547,Z6600,Z1547,Z1547⟩,⟨(R (R Z2482 u104 104) u108 108),Z7566,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3750,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5180,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1799,(R (R Z6827 u4 4) u68 68),Z1799,Z1799⟩,(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨(R u27 Z531 27),Z4160,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1251 u120 120),Z5736,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u74 Z2162 74),(R Z6951 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2976 121)⟩,⟨⟨Z717,Z4684,Z717,Z717⟩,⟨Z1483,Z6060,Z1483,Z1483⟩,⟨Z2378,Z7347,Z2378,Z2378⟩,Z3236⟩,⟨⟨(R u65 Z866 65),(R Z4852 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),(R (R Z6717 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u54 Z2558 54),Z7691,(R u54 Z2558 54),(R u54 Z2558 54)⟩,Z3441⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3830,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1129 85),(R Z5374 u36 36),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1885 37),(R (R Z6847 u4 4) u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2854 u120 120)⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4308,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u74 Z1345 74),Z5951,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2229 44),Z6999,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u44 Z3069 44)⟩,⟨⟨Z759,(R Z4765 u8 8),Z759,Z759⟩,⟨Z1512,Z6272,Z1512,Z1512⟩,⟨Z2418,Z7428,Z2418,Z2418⟩,(R u56 Z3269 56)⟩,⟨⟨Z924,(R Z4886 u8 8),Z924,Z924⟩,⟨Z1629,(R (R Z6738 u4 4) u68 68),Z1629,Z1629⟩,⟨Z2616,(R Z7770 u104 104),Z2616,Z2616⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z980 91),Z5039,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1654,(R (R Z6779 u4 4) u68 68),Z1654,Z1654⟩,Z2656⟩,⟨⟨Z393,Z3883,Z393,Z393⟩,⟨(R u85 Z1186 85),Z5463,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1962 37),(R (R Z6880 u4 4) u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2923 57)⟩,⟨⟨Z675,Z4512,Z675,Z675⟩,⟨(R u91 Z1392 91),(R (R Z5992 u4 4) u68 68),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2317 101),Z7080,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z799 u8 8),(R Z4796 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1535,Z6488,Z1535,Z1535⟩,⟨(R u44 Z2448 44),Z7507,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1038 u68 68),(R Z5105 u36 36),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1737 u38 38),(R (R Z6800 u4 4) u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2698 u120 120)⟩,⟨⟨(R u74 Z499 74),(R Z4048 u8 8),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1229,Z5587,Z1229,Z1229⟩,⟨(R u121 Z2093 121),Z6926,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u74 Z704 74),(R Z4588 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1427 91),(R (R Z6021 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2358,Z7172,Z2358,Z2358⟩,Z3200⟩,⟨⟨Z820,(R Z4824 u8 8),Z820,Z820⟩,⟨Z1552,(R Z6624 u104 104),Z1552,Z1552⟩,⟨(R (R Z2487 u104 104) u108 108),Z7650,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3372⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3756,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u54 Z1108 54),Z5214,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1814,(R (R (R Z6831 u4 4) u68 68) u104 104),Z1814,Z1814⟩,(R u56 (R u54 Z2766 54) 56)⟩,⟨⟨(R u91 Z548 91),Z4184,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5766 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2171 44),Z6973,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z728,Z4704,Z728,Z728⟩,⟨Z1500,Z6080,Z1500,Z1500⟩,⟨Z2382,(R Z7362 u104 104),Z2382,Z2382⟩,Z3245⟩,⟨⟨Z892,(R (R Z4859 u8 8) u36 36),Z892,Z892⟩,⟨(R u91 Z1592 91),(R (R Z6722 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2571,Z7719,Z2571,Z2571⟩,Z3456⟩⟩,⟨⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1138,Z5382,Z1138,Z1138⟩,⟨(R u101 Z1891 101),(R (R Z6852 u4 4) u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2858⟩,⟨⟨Z642,Z4348,Z642,Z642⟩,⟨Z1355,(R (R Z5956 u4 4) u68 68),Z1355,Z1355⟩,⟨(R u44 Z2236 44),(R Z7010 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3096⟩,⟨⟨Z764,(R Z4770 u8 8),Z764,Z764⟩,⟨Z1517,Z6288,Z1517,Z1517⟩,⟨Z2431,Z7438,Z2431,Z2431⟩,(R u56 Z3273 56)⟩,⟨⟨Z930,(R Z4891 u8 8),Z930,Z930⟩,⟨Z1634,(R (R Z6743 u4 4) u68 68),Z1634,Z1634⟩,⟨Z2627,Z7792,Z2627,Z2627⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,Z5072,Z1002,Z1002⟩,⟨Z1658,(R (R Z6784 u4 4) u68 68),Z1658,Z1658⟩,(R u56 Z2665 56)⟩,⟨⟨(R Z403 u104 104),(R Z3988 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1190 85),Z5481,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1972 37),Z6890,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z685,Z4528,Z685,Z685⟩,⟨(R u27 Z1396 27),(R (R Z5996 u4 4) u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2330,Z7109,Z2330,Z2330⟩,(R u54 Z3166 54)⟩,⟨⟨Z807,(R Z4802 u8 8),Z807,Z807⟩,⟨Z1539,(R Z6538 u104 104),Z1539,Z1539⟩,⟨(R u44 Z2452 44),Z7530,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1069 85),(R Z5128 u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1761,(R (R Z6805 u4 4) u68 68),Z1761,Z1761⟩,(R u54 (R u37 Z2706 37) 54)⟩,⟨⟨(R u74 Z505 74),Z4088,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1235,(R Z5611 u36 36),Z1235,Z1235⟩,⟨Z2117,Z6935,Z2117,Z2117⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z709 74),Z4621,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1447,(R (R Z6026 u4 4) u68 68),Z1447,Z1447⟩,⟨Z2366,Z7303,Z2366,Z2366⟩,Z3207⟩,⟨⟨Z824,(R Z4838 u8 8),Z824,Z824⟩,⟨(R u27 Z1559 27),Z6666,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2525 121),(R Z7661 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3786,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u54 Z1113 54),Z5241,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6837 u4 4) u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R u56 Z2807 56)⟩,⟨⟨(R u91 Z557 91),Z4244,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5776 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2217 u108 108),Z6978,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z739,(R (R Z4741 u8 8) u36 36),Z739,Z739⟩,⟨Z1504,Z6128,Z1504,Z1504⟩,⟨Z2392,(R Z7373 u104 104),Z2392,Z2392⟩,Z3257⟩,⟨⟨Z901,(R (R Z4866 u8 8) u36 36),Z901,Z901⟩,⟨Z1603,(R (R Z6727 u4 4) u68 68),Z1603,Z1603⟩,⟨Z2583,(R Z7742 u104 104),Z2583,Z2583⟩,Z3472⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3861,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1158,Z5394,Z1158,Z1158⟩,⟨(R u101 Z1896 101),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u56 (R u54 Z2863 54) 56)⟩,⟨⟨Z648,Z4416,Z648,Z648⟩,⟨(R u91 Z1379 91),(R (R Z5968 u4 4) u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),Z7023,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3102 u108 108)⟩,⟨⟨Z771,(R Z4777 u8 8),Z771,Z771⟩,⟨Z1521,(R Z6318 u104 104),Z1521,Z1521⟩,⟨Z2435,Z7452,Z2435,Z2435⟩,Z3277⟩,⟨⟨Z934,(R Z4903 u8 8),Z934,Z934⟩,⟨Z1641,(R (R Z6764 u4 4) u68 68),Z1641,Z1641⟩,⟨Z2639,(R Z7806 u104 104),Z2639,Z2639⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z964 91),(R Z5014 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1647,(R (R Z6770 u4 4) u68 68),Z1647,Z1647⟩,⟨Z2646,(R Z7813 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R Z348 u69 69),Z3873,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1177 85),Z5431,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1936 101),(R (R Z6870 u4 4) u68 68),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u56 (R u54 Z2872 54) 56)⟩,⟨⟨(R Z666 u69 69),Z4464,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1384 91),(R (R Z5976 u4 4) u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),Z7057,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z776,(R Z4785 u8 8),Z776,Z776⟩,⟨Z1528,Z6394,Z1528,Z1528⟩,⟨(R u44 Z2440 44),Z7474,(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,Z5089,Z1022,Z1022⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6791 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2687⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4012 u8 8) u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1202,Z5506,Z1202,Z1202⟩,⟨(R u101 Z1997 101),Z6899,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z694 u10 10),(R Z4556 u36 36),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1404 27),(R (R Z6006 u4 4) u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,Z7131,Z2348,Z2348⟩,(R u54 Z3178 54)⟩,⟨⟨Z812,(R Z4810 u8 8),Z812,Z812⟩,⟨Z1544,(R Z6570 u104 104),Z1544,Z1544⟩,⟨Z2465,(R Z7545 u104 104),Z2465,Z2465⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5171,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1787 u36 36),(R (R Z6823 u4 4) u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u74 Z510 74),Z4148,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1248,(R Z5710 u36 36),Z1248,Z1248⟩,⟨(R u74 Z2152 74),Z6942,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u74 Z714 74),Z4668,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1477,Z6042,Z1477,Z1477⟩,⟨Z2374,Z7337,Z2374,Z2374⟩,Z3219⟩,⟨⟨Z830,(R Z4847 u8 8),Z830,Z830⟩,⟨(R u27 Z1572 27),(R (R Z6713 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u54 Z2548 54),Z7674,(R u54 Z2548 54),(R u54 Z2548 54)⟩,Z3386⟩⟩,⟨⟨⟨Z287,Z3816,Z287,Z287⟩,⟨(R u85 Z1124 85),Z5321,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1880 37),(R (R Z6843 u4 4) u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2824⟩,⟨⟨(R u44 Z584 44),Z4292,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1330 u10 10),Z5817,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2224 44),Z6988,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z755,(R Z4760 u8 8),Z755,Z755⟩,⟨Z1509,Z6252,Z1509,Z1509⟩,⟨Z2406,Z7386,Z2406,Z2406⟩,Z3265⟩,⟨⟨Z918,(R Z4876 u8 8),Z918,Z918⟩,⟨Z1622,(R (R Z6734 u4 4) u68 68),Z1622,Z1622⟩,⟨(R Z2592 u118 118),Z7755,(R Z2592 u118 118),(R Z2592 u118 118)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3617,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z973 91),Z5026,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1651,(R (R Z6775 u4 4) u68 68),Z1651,Z1651⟩,⟨Z2651,Z7842,Z2651,Z2651⟩⟩,⟨⟨Z381,Z3880,Z381,Z381⟩,⟨Z1182,Z5452,Z1182,Z1182⟩,⟨(R u37 Z1959 37),(R (R Z6876 u4 4) u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u56 Z2879 56)⟩,⟨⟨Z671,Z4480,Z671,Z671⟩,⟨(R u91 Z1389 91),(R (R Z5986 u4 4) u68 68),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),Z7070,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z793,(R Z4792 u8 8),Z793,Z793⟩,⟨Z1532,(R Z6463 u104 104),Z1532,Z1532⟩,⟨Z2445,Z7502,Z2445,Z2445⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1033,Z5095,Z1033,Z1033⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6796 u4 4) u68 68),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R Z2694 u120 120)⟩,⟨⟨(R u74 Z488 74),(R Z4024 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u56 Z1210 56),(R Z5543 u36 36),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6921,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2943 121)⟩,⟨⟨Z701,(R Z4572 u36 36),Z701,Z701⟩,⟨(R u91 Z1424 91),(R (R Z6014 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2354 u38 38),Z7159,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3194⟩,⟨⟨Z817,(R Z4815 u8 8),Z817,Z817⟩,⟨Z1549,(R Z6606 u104 104),Z1549,Z1549⟩,⟨(R (R Z2483 u104 104) u108 108),Z7633,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3752,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5190,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1801,(R (R Z6828 u4 4) u68 68),Z1801,Z1801⟩,(R u54 Z2758 54)⟩,⟨⟨(R u91 Z541 91),Z4164,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1252 u120 120),(R Z5761 u36 36),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u74 Z2163 74),Z6953,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2977 121)⟩,⟨⟨Z721,Z4688,Z721,Z721⟩,⟨(R u85 Z1487 85),(R Z6070 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2379,Z7349,Z2379,Z2379⟩,Z3237⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4856 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1586 91),(R (R Z6719 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u54 Z2559 54),Z7693,(R u54 Z2559 54),(R u54 Z2559 54)⟩,Z3443⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3835,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1132,(R Z5376 u36 36),Z1132,Z1132⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z6848 u4 4) u68 68) u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z2855 u120 120)⟩,⟨⟨Z618,Z4320,Z618,Z618⟩,⟨(R u74 Z1347 74),(R (R Z5953 u4 4) u68 68),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2230 44),Z7000,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3074⟩,⟨⟨Z760,(R Z4766 u8 8),Z760,Z760⟩,⟨Z1513,Z6274,Z1513,Z1513⟩,⟨Z2427,Z7429,Z2427,Z2427⟩,Z3270⟩,⟨⟨Z927,(R Z4887 u8 8),Z927,Z927⟩,⟨Z1630,(R (R Z6739 u4 4) u68 68),Z1630,Z1630⟩,⟨Z2621,(R Z7774 u104 104),Z2621,Z2621⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z982 91),Z5065,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1655,(R (R Z6781 u4 4) u68 68),Z1655,Z1655⟩,(R u56 Z2658 56)⟩,⟨⟨(R Z400 u68 68),Z3884,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u85 Z1187 85),(R Z5466 u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1969 37),(R (R Z6883 u4 4) u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2929 57)⟩,⟨⟨Z679,(R Z4516 u36 36),Z679,Z679⟩,⟨(R u91 Z1393 91),(R (R Z5993 u4 4) u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2320 101),Z7083,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z801 u8 8),(R Z4797 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1536,Z6496,Z1536,Z1536⟩,⟨Z2449,Z7510,Z2449,Z2449⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1039 u68 68),Z5115,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1752,(R (R Z6801 u4 4) u68 68),Z1752,Z1752⟩,(R Z2699 u120 120)⟩,⟨⟨(R u74 Z500 74),Z4052,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1230,Z5596,Z1230,Z1230⟩,⟨(R u121 Z2102 121),Z6927,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2948 57)⟩,⟨⟨Z705,Z4592,Z705,Z705⟩,⟨(R u91 Z1428 91),(R (R Z6022 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2361,Z7296,Z2361,Z2361⟩,Z3203⟩,⟨⟨Z821,(R Z4826 u8 8),Z821,Z821⟩,⟨Z1553,(R Z6626 u104 104),Z1553,Z1553⟩,⟨(R u57 Z2490 57),Z7651,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3373⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3757,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u54 Z1110 54),Z5215,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1817,(R (R Z6833 u4 4) u68 68),Z1817,Z1817⟩,(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨(R u91 Z550 91),Z4188,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5771 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2175 44),(R Z6974 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z729,Z4724,Z729,Z729⟩,⟨Z1501,Z6084,Z1501,Z1501⟩,⟨Z2383,Z7364,Z2383,Z2383⟩,Z3246⟩,⟨⟨Z894,(R (R Z4860 u8 8) u36 36),Z894,Z894⟩,⟨(R u91 Z1596 91),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2577,Z7728,Z2577,Z2577⟩,Z3458⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3858,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1147 u118 118),Z5383,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1892 101),(R (R Z6854 u4 4) u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u56 (R u54 Z2860 54) 56)⟩,⟨⟨Z643,Z4364,Z643,Z643⟩,⟨(R u27 Z1363 27),(R (R Z5958 u4 4) u68 68),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2239 44),(R Z7014 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R Z3099 u108 108)⟩,⟨⟨Z765,(R (R Z4774 u8 8) u36 36),Z765,Z765⟩,⟨Z1518,Z6308,Z1518,Z1518⟩,⟨Z2432,Z7440,Z2432,Z2432⟩,Z3274⟩,⟨⟨Z931,(R Z4895 u8 8),Z931,Z931⟩,⟨Z1635,(R (R Z6744 u4 4) u68 68),Z1635,Z1635⟩,⟨Z2630,Z7796,Z2630,Z2630⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1011,(R Z5078 u36 36),Z1011,Z1011⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2675⟩,⟨⟨(R (R Z404 u68 68) u104 104),(R Z3992 u8 8),(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1193,Z5487,Z1193,Z1193⟩,⟨(R u37 Z1973 37),Z6891,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z686,Z4532,Z686,Z686⟩,⟨(R u27 Z1398 27),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2339,(R Z7110 u104 104),Z2339,Z2339⟩,(R u54 Z3172 54)⟩,⟨⟨Z808,(R (R Z4803 u8 8) u36 36),Z808,Z808⟩,⟨Z1540,Z6548,Z1540,Z1540⟩,⟨(R u44 Z2453 44),(R Z7531 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3309⟩⟩,⟨⟨⟨Z88,Z3699,Z88,Z88⟩,⟨(R u85 Z1070 85),(R Z5150 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1762,(R (R Z6818 u4 4) u68 68),Z1762,Z1762⟩,(R u54 (R u37 Z2708 37) 54)⟩,⟨⟨(R u74 Z506 74),Z4092,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1238,Z5661,Z1238,Z1238⟩,⟨(R u44 Z2119 44),Z6936,(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z710 74),Z4624,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1469 u21 21),(R (R Z6028 u4 4) u68 68),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2367,(R Z7312 u104 104),Z2367,Z2367⟩,(R Z3208 u118 118)⟩,⟨⟨Z825,(R (R Z4839 u8 8) u36 36),Z825,Z825⟩,⟨(R u27 Z1560 27),Z6682,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2529 121),(R Z7662 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3787,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u54 Z1114 54),(R Z5269 u36 36),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z6838 u4 4) u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u56 Z2808 56)⟩,⟨⟨(R u91 Z558 91),Z4252,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5780 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2219 u108 108),Z6980,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z751,(R Z4751 u8 8),Z751,Z751⟩,⟨Z1505,(R Z6138 u104 104),Z1505,Z1505⟩,⟨Z2401,(R Z7375 u104 104),Z2401,Z2401⟩,Z3259⟩,⟨⟨Z906,(R (R Z4867 u8 8) u36 36),Z906,Z906⟩,⟨Z1606,(R (R Z6729 u4 4) u68 68),Z1606,Z1606⟩,⟨Z2587,(R Z7743 u104 104),Z2587,Z2587⟩,Z3475⟩⟩,⟨⟨⟨Z326,Z3862,Z326,Z326⟩,⟨(R Z1170 u21 21),Z5400,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1898 101),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u56 Z2865 56)⟩,⟨⟨Z656,Z4428,Z656,Z656⟩,⟨(R u91 Z1380 91),(R (R Z5969 u4 4) u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2281 37),Z7025,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R Z3103 u108 108)⟩,⟨⟨Z772,(R Z4778 u8 8),Z772,Z772⟩,⟨Z1524,Z6328,Z1524,Z1524⟩,⟨(R u44 Z2436 44),Z7460,(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u56 Z3278 56)⟩,⟨⟨Z935,Z4957,Z935,Z935⟩,⟨Z1642,(R (R Z6765 u4 4) u68 68),Z1642,Z1642⟩,⟨Z2641,(R Z7807 u104 104),Z2641,Z2641⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z967 91),(R Z5018 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1648,(R (R (R Z6771 u4 4) u68 68) u104 104),Z1648,Z1648⟩,⟨Z2647,(R Z7814 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R Z349 u69 69),Z3874,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1178 85),Z5432,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1938 101),(R (R Z6872 u4 4) u68 68),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u56 (R u54 Z2873 54) 56)⟩,⟨⟨(R Z668 u69 69),Z4468,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1385 91),(R (R Z5981 u4 4) u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),(R Z7060 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z777,(R Z4787 u8 8),Z777,Z777⟩,⟨Z1529,Z6457,Z1529,Z1529⟩,⟨(R u44 Z2441 44),Z7475,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1026,Z5090,Z1026,Z1026⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6792 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2688⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4016 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u56 Z1205 56),Z5507,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1998 101),Z6900,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u74 Z698 74),(R Z4560 u36 36),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1421 91),(R (R Z6008 u4 4) u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2350 u38 38),Z7136,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3181⟩,⟨⟨Z813,(R Z4811 u8 8),Z813,Z813⟩,⟨Z1545,Z6594,Z1545,Z1545⟩,⟨Z2471,Z7562,Z2471,Z2471⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3747,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5176,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1788 u36 36),(R (R Z6824 u4 4) u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u74 Z511 74),(R Z4152 u36 36),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1249 u120 120),(R Z5711 u36 36),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2160,Z6945,Z2160,Z2160⟩,(R u121 Z2974 121)⟩,⟨⟨(R u74 Z715 74),Z4672,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u85 Z1481 85),Z6044,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2376,Z7338,Z2376,Z2376⟩,Z3233⟩,⟨⟨(R u65 Z859 65),(R Z4848 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),(R (R Z6715 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u54 Z2553 54),Z7676,(R u54 Z2553 54),(R u54 Z2553 54)⟩,Z3390⟩⟩,⟨⟨⟨Z288,Z3823,Z288,Z288⟩,⟨(R u85 Z1126 85),Z5354,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1881 37),(R (R Z6844 u4 4) u68 68),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2850⟩,⟨⟨(R u74 Z592 74),Z4296,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1331 u10 10),Z5820,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2226 44),Z6990,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z757,(R Z4761 u8 8),Z757,Z757⟩,⟨Z1510,Z6258,Z1510,Z1510⟩,⟨Z2414,Z7424,Z2414,Z2414⟩,(R u56 Z3266 56)⟩,⟨⟨Z920,(R Z4882 u8 8),Z920,Z920⟩,⟨Z1626,(R (R Z6736 u4 4) u68 68),Z1626,Z1626⟩,⟨(R Z2593 u118 118),Z7765,(R Z2593 u118 118),(R Z2593 u118 118)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),Z5029,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1652,(R (R Z6777 u4 4) u68 68),Z1652,Z1652⟩,(R u56 Z2652 56)⟩,⟨⟨Z382,Z3881,Z382,Z382⟩,⟨Z1183,Z5461,Z1183,Z1183⟩,⟨(R u37 Z1960 37),(R (R Z6877 u4 4) u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u56 Z2884 56)⟩,⟨⟨Z673,Z4488,Z673,Z673⟩,⟨(R u91 Z1390 91),(R (R Z5988 u4 4) u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),Z7072,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z796,(R Z4793 u8 8),Z796,Z796⟩,⟨Z1533,Z6474,Z1533,Z1533⟩,⟨(R u44 Z2446 44),(R Z7504 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1036 u68 68),Z5096,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6797 u4 4) u68 68),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R Z2695 u120 120)⟩,⟨⟨(R u74 Z489 74),(R Z4040 u8 8),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u56 Z1216 56),(R Z5545 u36 36),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u57 Z2070 57),Z6922,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u74 Z702 74),(R Z4580 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1425 91),(R (R Z6015 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2355 u38 38),Z7161,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3196⟩,⟨⟨Z818,(R (R Z4816 u8 8) u36 36),Z818,Z818⟩,⟨Z1550,(R Z6610 u104 104),Z1550,Z1550⟩,⟨(R Z2485 u104 104),(R Z7644 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3753,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z5199,Z1095,Z1095⟩,⟨Z1812,(R (R Z6829 u4 4) u68 68),Z1812,Z1812⟩,(R u54 Z2762 54)⟩,⟨⟨(R u91 Z544 91),Z4168,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1253 u120 120),(R Z5762 u36 36),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2164 u108 108),Z6957,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨(R u85 Z1493 85),(R Z6072 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2380,(R Z7354 u104 104),Z2380,Z2380⟩,Z3239⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4857 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1590 91),(R (R Z6720 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u54 Z2560 54),Z7695,(R u54 Z2560 54),(R u54 Z2560 54)⟩,Z3446⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3840,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1133,(R Z5377 u36 36),Z1133,Z1133⟩,⟨(R u101 Z1889 101),(R (R Z6850 u4 4) u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2856 u120 120)⟩,⟨⟨Z621,Z4328,Z621,Z621⟩,⟨(R u74 Z1350 74),(R (R Z5954 u4 4) u68 68),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 Z2233 44),(R Z7001 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3089⟩,⟨⟨Z761,(R Z4768 u8 8),Z761,Z761⟩,⟨Z1514,Z6280,Z1514,Z1514⟩,⟨Z2429,Z7430,Z2429,Z2429⟩,Z3271⟩,⟨⟨Z928,(R Z4888 u8 8),Z928,Z928⟩,⟨Z1631,(R (R (R Z6740 u4 4) u68 68) u104 104),Z1631,Z1631⟩,⟨Z2623,(R Z7775 u104 104),Z2623,Z2623⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,Z5066,Z985,Z985⟩,⟨Z1656,(R (R Z6782 u4 4) u68 68),Z1656,Z1656⟩,(R u56 Z2660 56)⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3886,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u85 Z1188 85),Z5474,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1970 37),Z6886,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2930 121)⟩,⟨⟨Z680,Z4520,Z680,Z680⟩,⟨Z1394,(R (R Z5994 u4 4) u68 68),Z1394,Z1394⟩,⟨(R u101 Z2322 101),Z7090,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3155⟩,⟨⟨(R Z802 u8 8),(R Z4800 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1537,Z6512,Z1537,Z1537⟩,⟨Z2450,Z7512,Z2450,Z2450⟩,Z3302⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3691,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1040 u68 68),Z5116,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1759,(R (R Z6802 u4 4) u68 68),Z1759,Z1759⟩,Z2700⟩,⟨⟨(R u74 Z501 74),Z4080,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1232,Z5606,Z1232,Z1232⟩,⟨(R u121 Z2106 121),Z6928,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2949 57)⟩,⟨⟨Z707,Z4596,Z707,Z707⟩,⟨(R u91 Z1429 91),(R (R Z6023 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2362,Z7297,Z2362,Z2362⟩,(R Z3205 u118 118)⟩,⟨⟨Z822,(R Z4827 u8 8),Z822,Z822⟩,⟨(R u27 Z1554 27),Z6656,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2516 121),(R Z7652 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3375⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3763,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u54 Z1111 54),Z5216,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1847,(R (R Z6834 u4 4) u68 68),Z1847,Z1847⟩,(R u54 (R Z2778 u38 38) 54)⟩,⟨⟨(R u91 Z554 91),Z4212,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5773 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2207,Z6976,Z2207,Z2207⟩,(R u121 Z2982 121)⟩,⟨⟨Z732,Z4728,Z732,Z732⟩,⟨Z1502,Z6088,Z1502,Z1502⟩,⟨Z2388,(R Z7371 u104 104),Z2388,Z2388⟩,Z3247⟩,⟨⟨Z896,(R (R Z4861 u8 8) u36 36),Z896,Z896⟩,⟨(R u91 Z1597 91),(R (R Z6725 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2581,(R Z7733 u104 104),Z2581,Z2581⟩,Z3469⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3859,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1148,Z5387,Z1148,Z1148⟩,⟨(R u101 Z1894 101),(R (R Z6855 u4 4) u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u56 (R u54 Z2861 54) 56)⟩,⟨⟨Z644,(R Z4384 u36 36),Z644,Z644⟩,⟨(R u27 Z1377 27),(R (R Z5960 u4 4) u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2242 44),(R Z7015 u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3100⟩,⟨⟨Z768,(R Z4775 u8 8),Z768,Z768⟩,⟨Z1519,Z6310,Z1519,Z1519⟩,⟨Z2433,(R Z7445 u104 104),Z2433,Z2433⟩,(R u56 Z3275 56)⟩,⟨⟨Z932,(R Z4901 u8 8),Z932,Z932⟩,⟨Z1636,(R (R Z6746 u4 4) u68 68),Z1636,Z1636⟩,⟨Z2632,(R Z7803 u104 104),Z2632,Z2632⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1014 u4 4),Z5082,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6787 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2676⟩,⟨⟨(R (R Z405 u68 68) u104 104),(R Z3996 u8 8),(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨Z1194,Z5491,Z1194,Z1194⟩,⟨(R u37 Z1974 37),(R Z6893 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2934 121)⟩,⟨⟨Z687,Z4544,Z687,Z687⟩,⟨(R u27 Z1399 27),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,Z7112,Z2341,Z2341⟩,(R u54 Z3173 54)⟩,⟨⟨Z809,(R Z4804 u8 8),Z809,Z809⟩,⟨Z1541,Z6556,Z1541,Z1541⟩,⟨(R u44 Z2454 44),(R Z7540 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3742,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1073 85),(R Z5151 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1763,(R (R Z6819 u4 4) u68 68),Z1763,Z1763⟩,(R u101 Z2738 101)⟩,⟨⟨(R u74 Z507 74),Z4096,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1239,(R Z5665 u36 36),Z1239,Z1239⟩,⟨(R u44 Z2128 44),(R Z6938 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2954 57)⟩,⟨⟨Z711,Z4648,Z711,Z711⟩,⟨Z1470,Z6032,Z1470,Z1470⟩,⟨Z2368,Z7315,Z2368,Z2368⟩,(R Z3209 u118 118)⟩,⟨⟨Z826,(R Z4840 u8 8),Z826,Z826⟩,⟨(R u27 Z1565 27),Z6686,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2537,(R Z7663 u104 104),Z2537,Z2537⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3810,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u54 Z1115 54),(R Z5270 u36 36),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z6839 u4 4) u68 68),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,(R u56 Z2811 56)⟩,⟨⟨Z560,Z4272,Z560,Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5789,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2220 u108 108),Z6982,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z752,(R Z4757 u8 8),Z752,Z752⟩,⟨Z1506,Z6148,Z1506,Z1506⟩,⟨Z2403,(R Z7376 u104 104),Z2403,Z2403⟩,Z3260⟩,⟨⟨Z908,(R Z4869 u8 8),Z908,Z908⟩,⟨Z1618,(R (R Z6730 u4 4) u68 68),Z1618,Z1618⟩,⟨(R Z2588 u118 118),(R Z7744 u104 104),(R Z2588 u118 118),(R Z2588 u118 118)⟩,Z3491⟩⟩,⟨⟨⟨Z331,Z3864,Z331,Z331⟩,⟨Z1173,Z5403,Z1173,Z1173⟩,⟨(R u101 Z1899 101),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u56 Z2867 56)⟩,⟨⟨Z657,(R Z4432 u36 36),Z657,Z657⟩,⟨(R u91 Z1381 91),(R (R Z5970 u4 4) u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2284 37),Z7029,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3105⟩,⟨⟨Z773,(R Z4781 u8 8),Z773,Z773⟩,⟨Z1525,Z6342,Z1525,Z1525⟩,⟨Z2437,(R Z7462 u104 104),Z2437,Z2437⟩,(R u56 Z3279 56)⟩,⟨⟨(R u27 Z941 27),Z4959,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1643,(R (R Z6767 u4 4) u68 68),Z1643,Z1643⟩,⟨Z2642,(R Z7808 u104 104),Z2642,Z2642⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z970 91),Z5021,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1649,(R (R Z6773 u4 4) u68 68),Z1649,Z1649⟩,⟨(R u56 Z2648 56),Z7835,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R Z350 u69 69),Z3875,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1180,Z5441,Z1180,Z1180⟩,⟨(R u101 Z1940 101),(R (R Z6873 u4 4) u68 68),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u56 (R u54 Z2874 54) 56)⟩,⟨⟨(R Z669 u69 69),Z4472,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1387 91),(R (R Z5982 u4 4) u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),Z7063,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z787,(R Z4788 u8 8),Z787,Z787⟩,⟨Z1530,Z6459,Z1530,Z1530⟩,⟨(R u44 Z2442 44),Z7481,(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3661,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1028,Z5091,Z1028,Z1028⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6794 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2689⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4020 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1206,Z5508,Z1206,Z1206⟩,⟨(R u101 Z1999 101),Z6917,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z699,(R Z4564 u36 36),Z699,Z699⟩,⟨(R u91 Z1422 91),(R (R Z6012 u4 4) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2351 u38 38),Z7144,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3187⟩,⟨⟨Z814,(R Z4812 u8 8),Z814,Z814⟩,⟨Z1546,Z6598,Z1546,Z1546⟩,⟨Z2477,Z7563,Z2477,Z2477⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3749,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5177,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1791,(R (R Z6825 u4 4) u68 68),Z1791,Z1791⟩,(R u56 (R u54 Z2754 54) 56)⟩,⟨⟨(R u27 Z528 27),Z4156,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1250 u120 120),(R Z5714 u36 36),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u74 Z2161 74),Z6947,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u74 Z716 74),Z4676,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u85 Z1482 85),Z6056,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2377,Z7343,Z2377,Z2377⟩,Z3234⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4849 u8 8) u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1584 91),(R (R Z6716 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u54 Z2554 54),Z7683,(R u54 Z2554 54),(R u54 Z2554 54)⟩,Z3410⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3829,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1127 85),(R Z5363 u36 36),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1882 37),(R (R Z6846 u4 4) u68 68),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2853 u120 120)⟩,⟨⟨(R u74 Z603 74),Z4304,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1344,Z5854,Z1344,Z1344⟩,⟨(R u44 Z2227 44),Z6997,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3052⟩,⟨⟨Z758,(R Z4762 u8 8),Z758,Z758⟩,⟨Z1511,(R Z6262 u104 104),Z1511,Z1511⟩,⟨Z2415,(R Z7426 u104 104),Z2415,Z2415⟩,Z3268⟩,⟨⟨Z921,(R Z4883 u8 8),Z921,Z921⟩,⟨Z1628,(R (R Z6737 u4 4) u68 68),Z1628,Z1628⟩,⟨Z2594,Z7768,Z2594,Z2594⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z979 91),Z5033,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1653,(R (R Z6778 u4 4) u68 68),Z1653,Z1653⟩,(R u56 Z2654 56)⟩,⟨⟨Z387,Z3882,Z387,Z387⟩,⟨Z1184,Z5462,Z1184,Z1184⟩,⟨(R u37 Z1961 37),(R (R Z6879 u4 4) u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2915 57)⟩,⟨⟨Z674,Z4504,Z674,Z674⟩,⟨(R u91 Z1391 91),(R (R Z5990 u4 4) u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2316 101),(R Z7074 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z798 u8 8),(R Z4794 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1534,Z6480,Z1534,Z1534⟩,⟨(R u44 Z2447 44),Z7506,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3296⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3670,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1037,Z5100,Z1037,Z1037⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6798 u4 4) u68 68) u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2696 u120 120)⟩,⟨⟨(R u74 Z497 74),(R Z4044 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u56 Z1219 56),(R Z5548 u36 36),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2086,(R Z6924 u104 104),Z2086,Z2086⟩,(R u121 Z2945 121)⟩,⟨⟨(R u74 Z703 74),(R Z4584 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1426 91),(R (R Z6016 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2356,Z7162,Z2356,Z2356⟩,Z3197⟩,⟨⟨Z819,(R Z4819 u8 8),Z819,Z819⟩,⟨Z1551,(R Z6622 u104 104),Z1551,Z1551⟩,⟨(R (R Z2486 u104 104) u108 108),Z7648,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3341⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3754,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1107,Z5202,Z1107,Z1107⟩,⟨Z1813,(R (R Z6830 u4 4) u68 68),Z1813,Z1813⟩,(R u56 (R u54 Z2764 54) 56)⟩,⟨⟨(R u91 Z546 91),Z4180,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1254,(R Z5765 u36 36),Z1254,Z1254⟩,⟨Z2170,Z6972,Z2170,Z2170⟩,(R u121 Z2979 121)⟩,⟨⟨Z726,Z4700,Z726,Z726⟩,⟨Z1496,Z6078,Z1496,Z1496⟩,⟨Z2381,Z7358,Z2381,Z2381⟩,Z3240⟩,⟨⟨Z883,(R Z4858 u8 8),Z883,Z883⟩,⟨(R u91 Z1591 91),(R (R Z6721 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2570,Z7696,Z2570,Z2570⟩,Z3449⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3841,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1135,(R Z5379 u36 36),Z1135,Z1135⟩,⟨(R u101 Z1890 101),(R (R Z6851 u4 4) u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2857 u120 120)⟩,⟨⟨Z640,(R Z4332 u36 36),Z640,Z640⟩,⟨(R u74 Z1353 74),(R (R Z5955 u4 4) u68 68),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2235 44),Z7003,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3091⟩,⟨⟨Z763,(R Z4769 u8 8),Z763,Z763⟩,⟨Z1515,Z6286,Z1515,Z1515⟩,⟨Z2430,Z7434,Z2430,Z2430⟩,(R u56 Z3272 56)⟩,⟨⟨Z929,(R Z4889 u8 8),Z929,Z929⟩,⟨Z1632,(R (R Z6742 u4 4) u68 68),Z1632,Z1632⟩,⟨Z2626,Z7786,Z2626,Z2626⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z5071,Z989,Z989⟩,⟨Z1657,(R (R Z6783 u4 4) u68 68),Z1657,Z1657⟩,Z2662⟩,⟨⟨(R (R Z402 u68 68) u104 104),(R Z3980 u8 8),(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨(R u85 Z1189 85),Z5478,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1971 37),Z6889,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2931 121)⟩,⟨⟨Z681,Z4524,Z681,Z681⟩,⟨(R u27 Z1395 27),(R (R Z5995 u4 4) u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,Z7108,Z2329,Z2329⟩,Z3158⟩,⟨⟨Z805,(R Z4801 u8 8),Z805,Z805⟩,⟨Z1538,Z6520,Z1538,Z1538⟩,⟨Z2451,Z7525,Z2451,Z2451⟩,Z3303⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3692,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1041 u68 68),Z5127,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1760,(R (R Z6804 u4 4) u68 68),Z1760,Z1760⟩,(R u54 (R u37 Z2703 37) 54)⟩,⟨⟨(R u74 Z504 74),(R Z4084 u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1233,(R Z5610 u36 36),Z1233,Z1233⟩,⟨Z2112,Z6930,Z2112,Z2112⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z708 74),Z4616,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1430 91),(R (R Z6024 u4 4) u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2365,Z7301,Z2365,Z2365⟩,(R Z3206 u118 118)⟩,⟨⟨Z823,(R Z4831 u8 8),Z823,Z823⟩,⟨(R u27 Z1558 27),Z6660,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2519 121),Z7654,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3376⟩⟩,⟨⟨⟨Z247,Z3784,Z247,Z247⟩,⟨Z1112,Z5221,Z1112,Z1112⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R Z6835 u4 4) u68 68),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,Z2806⟩,⟨⟨(R u91 Z555 91),(R Z4216 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5774 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2214,Z6977,Z2214,Z2214⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z733,Z4732,Z733,Z733⟩,⟨Z1503,Z6094,Z1503,Z1503⟩,⟨Z2389,(R Z7372 u104 104),Z2389,Z2389⟩,Z3251⟩,⟨⟨Z898,(R (R Z4865 u8 8) u36 36),Z898,Z898⟩,⟨(R u91 Z1598 91),(R (R Z6726 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2582,Z7740,Z2582,Z2582⟩,Z3470⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3860,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1154,Z5390,Z1154,Z1154⟩,⟨(R u101 Z1895 101),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨Z647,Z4412,Z647,Z647⟩,⟨(R u91 Z1378 91),(R (R Z5966 u4 4) u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2276,Z7022,Z2276,Z2276⟩,(R Z3101 u108 108)⟩,⟨⟨Z770,(R Z4776 u8 8),Z770,Z770⟩,⟨Z1520,Z6314,Z1520,Z1520⟩,⟨Z2434,Z7447,Z2434,Z2434⟩,Z3276⟩,⟨⟨Z933,(R Z4902 u8 8),Z933,Z933⟩,⟨Z1640,(R (R Z6747 u4 4) u68 68),Z1640,Z1640⟩,⟨Z2633,(R Z7804 u104 104),Z2633,Z2633⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1016,Z5085,Z1016,Z1016⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6788 u4 4) u68 68),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2681⟩,⟨⟨Z406,(R Z4004 u8 8),Z406,Z406⟩,⟨Z1199,Z5492,Z1199,Z1199⟩,⟨(R u101 Z1995 101),Z6895,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z691,Z4548,Z691,Z691⟩,⟨(R u27 Z1401 27),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2342,Z7114,Z2342,Z2342⟩,Z3174⟩,⟨⟨Z810,(R Z4805 u8 8),Z810,Z810⟩,⟨Z1542,Z6562,Z1542,Z1542⟩,⟨Z2455,(R Z7542 u104 104),Z2455,Z2455⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3743,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1077 85),(R Z5155 u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1765,(R (R Z6820 u4 4) u68 68),Z1765,Z1765⟩,(R u101 Z2740 101)⟩,⟨⟨(R u74 Z508 74),Z4131,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1241,Z5675,Z1241,Z1241⟩,⟨Z2148,Z6940,Z2148,Z2148⟩,(R u57 Z2955 57)⟩,⟨⟨Z712,Z4652,Z712,Z712⟩,⟨(R u85 Z1475 85),Z6038,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2371,Z7334,Z2371,Z2371⟩,(R Z3210 u118 118)⟩,⟨⟨Z827,(R Z4842 u8 8),Z827,Z827⟩,⟨(R u27 Z1566 27),Z6694,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,(R Z7665 u104 104),Z2541,Z2541⟩,Z3384⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3811,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1122 85),(R Z5274 u36 36),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z6840 u4 4) u68 68) u104 104),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,(R u56 Z2813 56)⟩,⟨⟨Z565,(R Z4276 u36 36),Z565,Z565⟩,⟨Z1307,Z5793,Z1307,Z1307⟩,⟨(R Z2221 u108 108),Z6983,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z753,(R (R Z4758 u8 8) u36 36),Z753,Z753⟩,⟨Z1507,Z6162,Z1507,Z1507⟩,⟨Z2404,Z7383,Z2404,Z2404⟩,Z3263⟩,⟨⟨Z911,(R Z4874 u8 8),Z911,Z911⟩,⟨Z1620,(R (R Z6732 u4 4) u68 68),Z1620,Z1620⟩,⟨(R Z2589 u118 118),(R Z7746 u104 104),(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3495⟩⟩,⟨⟨⟨Z334,Z3866,Z334,Z334⟩,⟨(R u85 Z1175 85),Z5405,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1901 101),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u56 (R u54 Z2870 54) 56)⟩,⟨⟨Z660,Z4444,Z660,Z660⟩,⟨(R u91 Z1382 91),(R (R Z5971 u4 4) u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2285 37),Z7032,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z774,(R Z4782 u8 8),Z774,Z774⟩,⟨Z1526,Z6362,Z1526,Z1526⟩,⟨Z2438,(R Z7466 u104 104),Z2438,Z2438⟩,Z3280⟩,⟨⟨(R u27 Z945 27),Z4963,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1644,(R (R Z6768 u4 4) u68 68),Z1644,Z1644⟩,⟨Z2644,(R Z7810 u104 104),Z2644,Z2644⟩,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25727 ok25727)
