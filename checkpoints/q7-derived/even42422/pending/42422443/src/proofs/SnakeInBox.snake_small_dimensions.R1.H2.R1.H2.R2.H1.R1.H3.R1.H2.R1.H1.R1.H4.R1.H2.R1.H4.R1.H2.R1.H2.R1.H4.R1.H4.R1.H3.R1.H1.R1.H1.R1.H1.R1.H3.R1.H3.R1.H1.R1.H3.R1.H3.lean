import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s33272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 130854501072956) (lf 57349)) (node (lf 15503532199) (lf 126455112319016) (lf 15503532199) (lf 15503532199)) (node (lf 127556839309448) (lf 87966299349024) (lf 127556839309448) (lf 127556839309448)) (node (lf 15638257865) (lf 9445471634152094990350) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454317793297612932) (lf 3391845) (lf 8707908134668730171440) (lf 7379454317793297612932)) (node (lf 1071961176731410574) (lf 9150593950447406153752) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832804051) (lf 1112492473865175088) (lf 14832804051) (lf 14832804051)) (node (lf 140753462198504) (lf 8781370839695903424538) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12416393353) (lf 15436636262) (lf 9445732885811436437596) (lf 12416393353)) (node (lf 12416622745) (lf 9150593959243499175976) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928797) (lf 1112518865097424988) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833435) (lf 6936714450018637217824) (lf 8523833435) (lf 8523833435))) (node (node (lf 7010483411371519295630) (lf 117661167542358) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 135805658841139) (lf 12819325087) (lf 12819325087)) (node (lf 140752589668512) (lf 8707655911099364409352) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249067261) (lf 127554355527716) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1204363) (lf 3391803) (lf 17180917830) (lf 1204363)) (node (lf 57727649128457) (lf 136351925076026) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794243) (lf 135800692457508) (lf 1794243) (lf 1794243)) (node (lf 7449960547) (lf 8117360104038119899150) (lf 7449960547) (lf 7449960547))) (node (node (lf 7600842271574514024582) (lf 3539315) (lf 8781695117560772362300) (lf 7600842271574514024582)) (node (lf 417827) (lf 8264979100320919928860) (lf 417827) (lf 417827)) (node (lf 8120885333) (lf 135802303070268) (lf 8120885333) (lf 8120885333)) (node (lf 2056403) (lf 122056126218266) (lf 2056403) (lf 2056403))) (node (node (lf 2214830107) (lf 963877533110681628) (lf 2214830107) (lf 2214830107)) (node (lf 1126003273486450842) (lf 1135017069743407162) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364418591) (lf 7231763262812585050120) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658419772) (lf 127554087092256) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 53330676293657) (lf 1135030260728823904) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268288176160) (lf 1071955126732570632) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 128108474425509) (lf 990866690986868744) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162371) (lf 8781496945983028166692) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 140753058660456) (lf 13221568645)) (node (lf 128104447385737) (lf 17047289982) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731143) (lf 12617932860) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639781) (lf 9445615749340171108366) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 810733705035399300) (lf 3473791) (lf 9445723865418042146884) (lf 810733705035399300)) (node (lf 9002857885867424759972) (lf 9150548916650155622428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869851) (lf 1112519962998456388) (lf 6241869851) (lf 6241869851)) (node (lf 7852433461) (lf 8191201130125690634266) (lf 7852433461) (lf 7852433461))) (node (node (lf 121508719730843) (lf 109964250382376) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311901) (lf 1117010368754810966) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161129118) (lf 720650712538939400) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872513899808129212) (lf 8117450185926272122912) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1008911880453079196) (lf 123155503644696) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7121298999747529801888) (lf 1112518859862933518) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9003056068993060733092) (lf 9445795890026731372552) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326221) (lf 1062939679261327396) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3342673) (lf 999895880608301104) (lf 11208351879)) (node (lf 26941189316623) (lf 136354743648356) (lf 26941189316623) (lf 26941189316623)) (node (lf 5704933395) (lf 14899634270) (lf 5704933395) (lf 5704933395)) (node (lf 17114718439) (lf 8781650056275731136526) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671546515) (lf 13087703092) (lf 1153049056546455622) (lf 10671546515)) (node (lf 2023575) (lf 7822257249148155150376) (lf 2023575) (lf 2023575)) (node (lf 68725987057749) (lf 135804450734160) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089207) (lf 990876586591518746) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572614550798358) (lf 109964250529850) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1135012671898681500) (lf 9298194957620464107604) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 6510321697) (lf 96766150443016) (lf 6510321697) (lf 6510321697)) (node (lf 9408965512754617893054) (lf 8781641058972081029152) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229436579) (lf 139648446742556) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840344261) (lf 135800021450778) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108013067185963174) (lf 8117288046444081840142) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3440927) (lf 107763951239216) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548871) (lf 3375413) (lf 120959433146436) (lf 548871)) (node (lf 15503581351) (lf 13423198254) (lf 15503581351) (lf 15503581351)) (node (lf 876623) (lf 999887084515123232) (lf 876623) (lf 876623)) (node (lf 16712016101) (lf 9530032142) (lf 16712016101) (lf 16712016101))) (node (node (lf 1269899) (lf 3539303) (lf 8117450201319434911804) (lf 1269899)) (node (lf 4362477615) (lf 6862945485923151052828) (lf 4362477615) (lf 4362477615)) (node (lf 16443482325) (lf 96762392371248) (lf 16443482325) (lf 16443482325)) (node (lf 140753327947952) (lf 738675005982015514) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 17044376608787) (lf 16913031292) (lf 8781713150650979549278) (lf 17044376608787)) (node (lf 16711688377) (lf 9298275998224501112872) (lf 16711688377) (lf 16711688377)) (node (lf 139103053652125) (lf 1062977062656868403) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980599019) (lf 8117306070738196004896) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843072142) (lf 136352864755832) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 12013600776) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 8117414143935113560072) (lf 15504023779) (lf 15504023779)) (node (lf 141304358772929) (lf 6936768495413189017636) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1597587) (lf 3522875) (lf 15838576720) (lf 1597587)) (node (lf 89464347826474012186542088) (lf 117660629778496) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1925259) (lf 1112516662316040228) (lf 1925259) (lf 1925259)) (node (lf 15906726115) (lf 8781442890692871716878) (lf 15906726115) (lf 15906726115))) (node (node (lf 1269907) (lf 3449251) (lf 1044942872669372484) (lf 1269907)) (node (lf 1466531) (lf 954873082634993692) (lf 1466531) (lf 1466531)) (node (lf 8120885273) (lf 1062952878165819452) (lf 8120885273) (lf 8120885273)) (node (lf 1728691) (lf 6936768489915630878746) (lf 1728691) (lf 1728691))) (node (node (lf 6241361947) (lf 1116978478823964700) (lf 6241361947) (lf 6241361947)) (node (lf 4362575931) (lf 8486529196882861523002) (lf 4362575931) (lf 4362575931)) (node (lf 140202833862875) (lf 6051225685288554807304) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105067049149) (lf 6936768493214165762080) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10625756967207516209176) (lf 1135032463510175844) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691421857) (lf 738668407637180430) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307766132933) (lf 1071931485487497224) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326211) (lf 8707745998485074772004) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3227975) (lf 8117414165925346115632) (lf 1105927)) (node (lf 8560118009301034123428) (lf 138552693194836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449731087) (lf 13154803780) (lf 7449731087) (lf 7449731087)) (node (lf 1135037413930598604) (lf 1071934784022298638) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 954862087519223940) (lf 3309953) (lf 122052099571782) (lf 954862087519223940)) (node (lf 1564857) (lf 9298167905236374257692) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 12013142086) (lf 16846135515) (lf 16846135515)) (node (lf 16712114357) (lf 882790194058133530) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832607389) (lf 1116985075893731368) (lf 14832607389) (lf 14832607389)) (node (lf 95509714830349899919687708) (lf 1144037464077221984) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 6510338141) (lf 90169080578056) (lf 6510338141) (lf 6510338141)) (node (lf 70927023726655) (lf 87966299504672) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 11208532131) (lf 92369446043676) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933327044768) (lf 738675009270349850) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273482311) (lf 6936669404126758780942) (lf 57731273482311) (lf 57731273482311)) (node (lf 3260687) (lf 8560280132286187012132) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1188972292462395396) (lf 3178845) (lf 990888681219424304) (lf 1188972292462395396)) (node (lf 61027123585039) (lf 138555109113976) (lf 61027123585039) (lf 61027123585039)) (node (lf 14698602707) (lf 16577790056) (lf 14698602707) (lf 14698602707)) (node (lf 140203773485231) (lf 9445777878926756741134) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429642887) (lf 13087801408) (lf 1044956066809086032) (lf 14429642887)) (node (lf 3825639465) (lf 7896071247040891846696) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441861204) (lf 127550328799283) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658034793) (lf 1071941381092147226) (lf 8658034793) (lf 8658034793))) (node (node (lf 122606352326811) (lf 1116994971498381370) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592287) (lf 9150612004428334268512) (lf 4362592287) (lf 4362592287)) (node (lf 8657838161) (lf 9127460872) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841345) (lf 9445732852826087604256) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 810740302977712260) (lf 116558836432926) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 125907571875973) (lf 1112511164086730778) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 8781370833098833657870) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277089) (lf 122057602613296) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 130855037943876) (lf 1138821)) (node (lf 22542605918217) (lf 126455514972206) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679555) (lf 1062947929088426016) (lf 1679555) (lf 1679555)) (node (lf 136904835899561) (lf 127552879132686) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1216014782356905990) (lf 3195245) (lf 999902477678067772) (lf 1216014782356905990)) (node (lf 106114751783081) (lf 8412471988117571960860) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839151175) (lf 1112510066051481648) (lf 5839151175) (lf 5839151175)) (node (lf 2056437) (lf 8781388854094412939290) (lf 2056437) (lf 2056437))) (node (node (lf 10404368998033204142098) (lf 1134990678310223896) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11585104751533025091634) (lf 7084387492795500675124) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298167940976811278492) (lf 1071984262649856104) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816731) (lf 9445471644047699640352) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342749213) (lf 1117009265149542484) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862567473) (lf 74771488727048) (lf 70922862567473) (lf 70922862567473)) (node (lf 8634112179769926238370) (lf 882780298453483528) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249050849) (lf 8117360116132747804708) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 73733) (lf 3408193) (lf 127558113624156) (lf 73733)) (node (lf 128104447402149) (lf 138551351017536) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906611405) (lf 1112518861339328548) (lf 15906611405) (lf 15906611405)) (node (lf 1126030764565946594) (lf 8560136005003482988558) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 12147957907) (lf 3375485) (lf 1044942872669454404) (lf 12147957907)) (node (lf 11363716797751741530148) (lf 1035937875927810076) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120967193) (lf 1112519962461585468) (lf 8120967193) (lf 8120967193)) (node (lf 8121131109) (lf 8117360110635189665818) (lf 8121131109) (lf 8121131109))) (node (node (lf 51131384602653) (lf 864777999202385950) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860085) (lf 1008916280579457088) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862863) (lf 7231817306008113594376) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224522429) (lf 8191147090228696973344) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 123705863954585) (lf 1135043458626453624) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744801) (lf 1112485874513608718) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108474179749) (lf 8707854069482969071624) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211529) (lf 990882084149575716) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3162443) (lf 882802289357127728) (lf 2617368583)) (node (lf 401445) (lf 136353804124246) (lf 401445) (lf 401445)) (node (lf 130856783569038) (lf 2023494) (lf 130856783569038) (lf 130856783569038)) (node (lf 69826438324271) (lf 1062927584633421838) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5838675991) (lf 13087506460) (lf 140746078945350) (lf 5838675991)) (node (lf 1564851) (lf 9298185919634883772444) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 135804450734150) (lf 14967070875) (lf 14967070875)) (node (lf 16443547861) (lf 8560172040397571784730) (lf 16443547861) (lf 16443547861))) (node (node (lf 52229017165851) (lf 109964250431534) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557138589) (lf 1144039663100477540) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510338129) (lf 738665110377365512) (lf 6510338129) (lf 6510338129)) (node (lf 141304358887647) (lf 999887084515360800) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351717) (lf 13423050780) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 792718200235491354) (lf 1614019) (lf 1614019)) (node (lf 61029808136231) (lf 8707556835206096961550) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391763) (lf 8560289139485441769508) (lf 3391763) (lf 3391763)))) (node (node (node (lf 110511187370119) (lf 3342685) (lf 1071953475720052784) (lf 110511187370119)) (node (lf 105015240155279) (lf 963880281621315608) (lf 105015240155279) (lf 105015240155279)) (node (lf 5704933445) (lf 16577822828) (lf 5704933445) (lf 5704933445)) (node (lf 16040960177) (lf 6051252716781923729434) (lf 16040960177) (lf 16040960177))) (node (node (lf 31338296188937) (lf 14228676692) (lf 1062971565098647632) (lf 31338296188937)) (node (lf 4362543129) (lf 1026930677478359080) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441811996) (lf 135805524607056) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445854497302812360888) (lf 9445723842328297963546) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606352326799) (lf 109964250579008) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228243487) (lf 9298194966416557129828) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490653) (lf 129751499767816) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590881) (lf 9445804910420125663264) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1026919682161262724) (lf 138549069316126) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172895966150788) (lf 12013797408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621361843598311524) (lf 6936714440123032567822) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3424553) (lf 140749300564016) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 14898937926) (lf 1138823)) (node (lf 31338833158153) (lf 13423296570) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695939) (lf 12013830180) (lf 1695939) (lf 1695939)) (node (lf 136904835670185) (lf 6936768483318561112078) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 783713206178758790) (lf 3285391) (lf 8560280145480326545468) (lf 783713206178758790)) (node (lf 105564995961000) (lf 900815593455075356) (lf 105564995961000) (lf 105564995961000)) (node (lf 1108007568553951382) (lf 1112518862144634928) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 107762474844186) (lf 2056439) (lf 2056439))) (node (node (lf 8043618172539944263818) (lf 109961632899100) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001394393243) (lf 1135017069340753972) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701911) (lf 5903597689503081414664) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 10737991712) (lf 2072701) (lf 2072701))) (node (node (lf 53330676293663) (lf 1144031966183538774) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862469153) (lf 135798813491208) (lf 70922862469153) (lf 70922862469153)) (node (lf 57731139018789) (lf 990866690986786824) (lf 57731139018789) (lf 57731139018789)) (node (lf 17249018049) (lf 846766894597242916) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 565253) (lf 3178821) (lf 129757271130206) (lf 565253)) (node (lf 101716705222821) (lf 15302459492) (lf 101716705222821) (lf 101716705222821)) (node (lf 6376005711) (lf 11811577904) (lf 6376005711) (lf 6376005711)) (node (lf 8389501029) (lf 8191237152325639897102) (lf 8389501029) (lf 8389501029))) (node (node (lf 12147957893) (lf 3359103) (lf 8191345268403510935620) (lf 12147957893)) (node (lf 12685058213) (lf 8486457122796149047324) (lf 12685058213) (lf 12685058213)) (node (lf 1549304248956256280) (lf 1112510067393658948) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8389566549) (lf 8781442897289941483546) (lf 8389566549) (lf 8389566549))) (node (node (lf 103914654638235) (lf 1144001176099864606) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362575925) (lf 1117009269243183188) (lf 4362575925) (lf 4362575925)) (node (lf 140202699579551) (lf 6051252706886319079432) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104127525053) (lf 8117414157129253093408) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123708011454617) (lf 1144052856904466556) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 135799216062478) (lf 106115288670369) (lf 106115288670369)) (node (lf 134705543946405) (lf 8707908112678497615880) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195149) (lf 1153011673150832676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 8707746005082144538672) (lf 9597689991)) (node (lf 892965) (lf 136354475212896) (lf 892965) (lf 892965)) (node (lf 184724396580942) (lf 14764703795) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538449985582) (lf 8781641049076476379150) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10268893331) (lf 13087604776) (lf 1062971565098647622) (lf 10268893331)) (node (lf 1564823) (lf 7822176178857304195102) (lf 1564823) (lf 1564823)) (node (lf 1810525) (lf 135805256138822) (lf 1810525) (lf 1810525)) (node (lf 1040503) (lf 84667764621338) (lf 1040503) (lf 1040503))) (node (node (lf 52228882915343) (lf 1008913530995081268) (lf 52228882915343) (lf 52228882915343)) (node (lf 1135012671898730676) (lf 8265105231896812109908) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 53332689952801) (lf 8560027915313891016712) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099734106334) (lf 1153009474127659040) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6778331173) (lf 125354795368476) (lf 6778331173) (lf 6778331173)) (node (lf 1459221260487139394) (lf 1112492472388780058) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407277777063) (lf 87970459942926) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277083) (lf 8781713118765142343716) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110512261243017) (lf 3277151) (lf 8781641067768174051376) (lf 110512261243017)) (node (lf 131404458745999) (lf 8265096191712208519192) (lf 131404458745999) (lf 131404458745999)) (node (lf 7852433477) (lf 16577839214) (lf 7852433477) (lf 7852433477)) (node (lf 17248919785) (lf 720660608143589402) (lf 17248919785) (lf 17248919785))) (node (node (lf 10268893321) (lf 15033983072) (lf 1071986461069115472) (lf 10268893321)) (node (lf 8120639513) (lf 1144024267790204968) (lf 8120639513) (lf 8120639513)) (node (lf 121510733455517) (lf 140754065293392) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523849851) (lf 8781713113267584204826) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014032031887) (lf 1116998270033264704) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 9298276032309361573990) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 792708306576998408) (lf 140752589668572) (lf 140752589668572)) (node (lf 14167680482238421467232) (lf 11006427172) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 6912598055) (lf 13423149096) (lf 6912598055) (lf 6912598055)) (node (lf 128106595131529) (lf 1112485875721568288) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257893) (lf 8117306060842591354894) (lf 15638257893) (lf 15638257893)) (node (lf 3440941) (lf 120958896275516) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155653) (lf 3506479) (lf 140750105870396) (lf 155653)) (node (lf 11745419427) (lf 136350717116456) (lf 11745419427) (lf 11745419427)) (node (lf 15570903176) (lf 98417028759584) (lf 15570903176) (lf 15570903176)) (node (lf 15638257833) (lf 96766553096206) (lf 15638257833) (lf 15638257833))) (node (node (lf 900812294652502150) (lf 3457381) (lf 8781695110963702595632) (lf 900812294652502150)) (node (lf 1071961176664227982) (lf 7895918118056491204636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916741) (lf 96761721282608) (lf 14295916741) (lf 14295916741)) (node (lf 130857723297968) (lf 90170288537626) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 101715631349897) (lf 16644137080) (lf 8707908158857985982556) (lf 101715631349897)) (node (lf 16711622837) (lf 9298167911833444024360) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218701) (lf 1153057309057876060) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523833403) (lf 7231862355198526914592) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191075032088930599054) (lf 123158725681248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 806229004821676040) (lf 17114325179) (lf 17114325179)) (node (lf 140752589652128) (lf 8781442887394336833544) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304359002305) (lf 129753378816036) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1335435) (lf 3440955) (lf 14764703824) (lf 1335435)) (node (lf 57728185999369) (lf 138550948364346) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925315) (lf 135800692539428) (lf 1925315) (lf 1925315)) (node (lf 8255299691) (lf 8191147080333092323342) (lf 8255299691) (lf 8255299691))) (node (node (lf 1204243) (lf 3252619) (lf 8781713131959281877052) (lf 1204243)) (node (lf 417811) (lf 8412553052910864777244) (lf 417811) (lf 417811)) (node (lf 5839167513) (lf 990895284127760444) (lf 5839167513) (lf 5839167513)) (node (lf 2056371) (lf 127553684439066) (lf 2056371) (lf 2056371))) (node (node (lf 33537319477275) (lf 1008892087766876188) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126004372998078618) (lf 8486457139288823463994) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664186958) (lf 8117206978352254140424) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658288700) (lf 129753110380576) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10625756950164884652056) (lf 1135030264486920288) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228421268019740704) (lf 1153057303420731400) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 130307497681093) (lf 999873890375827464) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195139) (lf 882795692287361060) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1351813) (lf 3342661) (lf 130857722298476) (lf 1351813)) (node (lf 101716705222793) (lf 123159530176596) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302181903) (lf 12617441340) (lf 5302181903) (lf 5302181903)) (node (lf 16980484325) (lf 999877188910628878) (lf 16980484325) (lf 16980484325))) (node (node (lf 954848893111255172) (lf 3506559) (lf 9445732872617296904260) (lf 954848893111255172)) (node (lf 516153) (lf 9371909845535072895004) (lf 516153) (lf 516153)) (node (lf 6376087579) (lf 1153029268759904324) (lf 6376087579) (lf 6376087579)) (node (lf 16980582645) (lf 8560136011600552755226) (lf 16980582645) (lf 16980582645))) (node (node (lf 12684894365) (lf 954855489308098600) (lf 12684894365) (lf 12684894365)) (node (lf 8389107765) (lf 1135024767264325718) (lf 8389107765) (lf 8389107765)) (node (lf 9371954918370892693662) (lf 8560009900915381501960) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872510601273245884) (lf 8191237162221244547104) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1008911880453079192) (lf 126454038577176) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595545776) (lf 720660606197432346) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074083391570215076) (lf 9445804897225986129928) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162383) (lf 1071946878650286116) (lf 3162383) (lf 3162383)))) (node (node (node (lf 747680011046158471) (lf 3424597) (lf 1044931877553094704) (lf 747680011046158471)) (node (lf 34637904994319) (lf 139653278580836) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839151123) (lf 16577708126) (lf 5839151123) (lf 5839151123)) (node (lf 16040911023) (lf 9445732842930482954254) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642899) (lf 12483387450) (lf 1071986461069115462) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 9150422822457658785832) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555767837) (lf 122052099571763) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023655) (lf 999883785980477466) (lf 2023655) (lf 2023655))) (node (node (lf 88521357615255) (lf 954865384912748602) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564735) (lf 9298276022413756923988) (lf 1564735) (lf 1564735)) (node (lf 70925010313297) (lf 103363220307976) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105473) (lf 9445723845626832846880) (lf 2105473) (lf 2105473))) (node (node (lf 125906229469349) (lf 92369580261406) (lf 125906229469349) (lf 125906229469349)) (node (lf 112713432342661) (lf 990876586591281178) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365787996326) (lf 8191075022739054264334) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3490079) (lf 11811733552) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 122058944790596) (lf 548883)) (node (lf 15503515783) (lf 117659421818926) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 1044923081459916832) (lf 876635) (lf 876635)) (node (lf 15638241481) (lf 9530114062) (lf 15638241481) (lf 15638241481))) (node (node (lf 17985404932) (lf 3309929) (lf 8560172059089269456956) (lf 17985404932)) (node (lf 35737416622121) (lf 900812294920142876) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416773) (lf 96765009854512) (lf 16443416773) (lf 16443416773)) (node (lf 1007715) (lf 738675006653104154) (lf 1007715) (lf 1007715))) (node (node (lf 32437673631771) (lf 17046790270) (lf 9445795942803289505896) (lf 32437673631771)) (node (lf 12416524441) (lf 9372062974519473537064) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 1062977063395098728) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599003) (lf 8191093047033168429088) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140077751713934) (lf 136352865214584) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 16577003528) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 8560136001704948105224) (lf 15772459235) (lf 15772459235)) (node (lf 17249050873) (lf 7231916400593078714404) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597603) (lf 3309885) (lf 15972810832) (lf 1597603)) (node (lf 89464347826477860678582280) (lf 123158187999296) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8634058124478226382986) (lf 1062939679261089828) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16846266603) (lf 7231970431693979353102) (lf 16846266603) (lf 16846266603))) (node (node (lf 1728659) (lf 3473785) (lf 1153029265336877124) (lf 1728659)) (node (lf 1466515) (lf 963880281889751068) (lf 1466515) (lf 1466515)) (node (lf 8120967253) (lf 1112518862949941308) (lf 8120967253) (lf 8120967253)) (node (lf 9224480056518695862450) (lf 7231916395095520575514) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569883) (lf 1116999920441557020) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311931) (lf 9298185936127558189114) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162959) (lf 84671522357256) (lf 123710025162959) (lf 123710025162959)) (node (lf 141304224719069) (lf 792721500045443104) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521357631641) (lf 1117019164512288870) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744829) (lf 9529876494) (lf 141300197744829) (lf 141300197744829)) (node (lf 130307766132901) (lf 1152996279988125704) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 8781532974780047196196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 8191201142220318539824) (lf 1006706695)) (node (lf 8560081976655523119240) (lf 139652204838996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16040845519) (lf 16577495108) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 1152999578522927118) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519273092) (lf 10201686040) (lf 127550328799302) (lf 954862087519273092)) (node (lf 1515687) (lf 9371954881531346681884) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 16576544838) (lf 14832853147) (lf 14832853147)) (node (lf 16980549861) (lf 882790194729222170) (lf 16980549861) (lf 16980549861))) (node (node (lf 990895282853224602) (lf 1116999921246863400) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115557187765) (lf 1035953272043389028) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051153) (lf 6493992579054663139336) (lf 53332690051153) (lf 53332690051153)) (node (lf 115457138711704186634747966) (lf 1062937480237989920) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15235063971) (lf 95667980976156) (lf 15235063971) (lf 15235063971)) (node (lf 9445602263833815416992) (lf 10335182874) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029942616135) (lf 7231817309306648477710) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293455) (lf 8707854084876131860516) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1188972293469052934) (lf 3195229) (lf 999895880608383024) (lf 1188972293469052934)) (node (lf 11142328850567662002214) (lf 139654620758136) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430134419) (lf 15838576691) (lf 14430134419) (lf 14430134419)) (node (lf 9372022478413690945710) (lf 8781713106670514438158) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7895918115861830975622) (lf 1638539) (lf 1062970465587003472) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 9150449844055423057960) (lf 3825639449) (lf 3825639449)) (node (lf 12839366271999406669852) (lf 127555362160720) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8121032761) (lf 8191345245313766752282) (lf 8121032761) (lf 8121032761))) (node (node (lf 88521357582479) (lf 1135009370007896122) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523358271) (lf 9298194964217533874272) (lf 8523358271) (lf 8523358271)) (node (lf 6510223393) (lf 120955406614536) (lf 6510223393) (lf 6510223393)) (node (lf 70927023808609) (lf 8707908125872637149216) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1026919682362613922) (lf 117658348077086) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7822338331541218279556) (lf 1112518860668239898) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498665) (lf 9445453619753585475598) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326241) (lf 127555160834096) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 140750642741316) (lf 1204357)) (node (lf 57727112241161) (lf 136351119769646) (lf 57727112241161) (lf 57727112241161)) (node (lf 1794253) (lf 1062937480976498720) (lf 1794253) (lf 1794253)) (node (lf 16712016073) (lf 129751902421006) (lf 16712016073) (lf 16712016073))) (node (node (lf 1216014783430647814) (lf 3244397) (lf 1044938474622861372) (lf 1216014783430647814)) (node (lf 11879702697) (lf 8486258964412544385052) (lf 11879702697) (lf 11879702697)) (node (lf 6376054855) (lf 999895880608145456) (lf 6376054855) (lf 6376054855)) (node (lf 2007267) (lf 9445471640749164757018) (lf 2007267) (lf 2007267))) (node (node (lf 10404369013426366930962) (lf 1135014318682636312) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 94905178124558541550665754) (lf 900822192135553076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298154428528259072156) (lf 1112519965414375528) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816699) (lf 96767761055776) (lf 17114816699) (lf 17114816699))) (node (node (lf 53328528793629) (lf 1135023667417153620) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862567457) (lf 98415418064904) (lf 70922862567457) (lf 70922862567457)) (node (lf 1876069) (lf 8117450172732132589576) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 8191147092427720228900) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 129757136912476) (lf 2483101701)) (node (lf 97318121824393) (lf 139650862661696) (lf 97318121824393) (lf 97318121824393)) (node (lf 129757137707204) (lf 1071955128611618852) (lf 129757137707204) (lf 129757137707204)) (node (lf 1941613) (lf 8781496933888400261134) (lf 1941613) (lf 1941613))) (node (node (lf 14295670931) (lf 3391869) (lf 1062957271447371844) (lf 14295670931)) (node (lf 103916265447589) (lf 1117002669220626460) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549304248956272724) (lf 135802839941188) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121131093) (lf 8191147086930162090010) (lf 8121131093) (lf 8121131093))) (node (node (lf 6241624093) (lf 109964250300446) (lf 6241624093) (lf 6241624093)) (node (lf 4094124061) (lf 1026930679088971840) (lf 4094124061) (lf 4094124061)) (node (lf 123710025097375) (lf 693629114103578632) (lf 123710025097375) (lf 123710025097375)) (node (lf 139104664527069) (lf 8707655924293503942688) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123708011454623) (lf 1144050654123114616) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 846754799298174990) (lf 106115557105825) (lf 106115557105825)) (node (lf 134706081079493) (lf 8781641045777941495816) (lf 134706081079493) (lf 134706081079493)) (node (lf 3227913) (lf 999889283538534436) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764852231) (lf 3195211) (lf 8117450194722365145136) (lf 4764852231)) (node (lf 499761) (lf 139652339056726) (lf 499761) (lf 499761)) (node (lf 184724396580942) (lf 655411) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438291503) (lf 1152999578523009038) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2080563219) (lf 10604339230) (lf 1044956066809086022) (lf 2080563219)) (node (lf 1466535) (lf 9150620974244193681436) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 122052099489843) (lf 14698569883) (lf 14698569883)) (node (lf 16443547829) (lf 8707745992987516633114) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022421519) (lf 1116999921649516590) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472885) (lf 1117019164847833190) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838175) (lf 738665111048454152) (lf 8657838175) (lf 8657838175)) (node (lf 141304358756543) (lf 1044923081460154400) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2751766563) (lf 116558702215196) (lf 2751766563) (lf 2751766563)) (node (lf 1728707) (lf 792718204798894106) (lf 1728707) (lf 1728707)) (node (lf 108203214782563847118798918) (lf 8781343811501069385742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424531) (lf 8707863092075386617892) (lf 3424531) (lf 3424531)))) (node (node (node (lf 110512261111943) (lf 3162463) (lf 8191345257408394657840) (lf 110512261111943)) (node (lf 131404458762415) (lf 1008916277895102488) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995625029) (lf 15972810803) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248936169) (lf 87971265249306) (lf 17248936169) (lf 17248936169))) (node (node (lf 2214797321) (lf 14362435670) (lf 1071978764487606352) (lf 2214797321)) (node (lf 8120705081) (lf 1035937876733116456) (lf 8120705081) (lf 8120705081)) (node (lf 123709890978005) (lf 130849266335795) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410315284664) (lf 8560289133987883630618) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122608365609119) (lf 1008911878976176192) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341871) (lf 9371981942711529554020) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212065) (lf 130851011411976) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889590849) (lf 96768029491236) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1026919682362613892) (lf 139648580960286) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12027736550504854511682) (lf 16577200160) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621353597059760168) (lf 7231862345302922264590) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3457321) (lf 107764756545596) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 15570108486) (lf 1204359)) (node (lf 57728185999397) (lf 116560715481146) (lf 57728185999397) (lf 57728185999397)) (node (lf 1794255) (lf 16577232932) (lf 1794255) (lf 1794255)) (node (lf 9150634525732254580904) (lf 7231916388498450808846) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927828394254614662) (lf 3309935) (lf 8707854098070271393852) (lf 927828394254614662)) (node (lf 1466419) (lf 900818891990007836) (lf 1466419) (lf 1466419)) (node (lf 135254360342678) (lf 1112519961656279088) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023651) (lf 10335338522) (lf 2023651) (lf 2023651))) (node (node (lf 8043618171440365453450) (lf 109964250284060) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855787295844221082) (lf 9298023806540972556346) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690001951) (lf 6051171642093026263048) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492573) (lf 10738073632) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 35736342732825) (lf 1026943873429831776) (lf 35736342732825) (lf 35736342732825)) (node (lf 96716463925156082222497824) (lf 990890333439754248) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 59930162274341) (lf 999873890375745544) (lf 59930162274341) (lf 59930162274341)) (node (lf 141303956119745) (lf 8117414159328276348964) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 130856782774366) (lf 4630814725)) (node (lf 97318121808009) (lf 15436677222) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449747535) (lf 12013928496) (lf 7449747535) (lf 7449747535)) (node (lf 1639378441399517284) (lf 8560172033800502018062) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14295670937) (lf 3383707) (lf 8560280149878373056580) (lf 14295670937)) (node (lf 134702859460773) (lf 9150539909450900865052) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794139) (lf 999906881429028932) (lf 1794139) (lf 1794139)) (node (lf 8389566517) (lf 7231970438291049119770) (lf 8389566517) (lf 8389566517))) (node (node (lf 121506840682651) (lf 1144021518340046878) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311925) (lf 1135023667752697940) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194702) (lf 87970057289736) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513900345131228) (lf 8560136014899087638560) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 864779649745649816) (lf 85772107743256) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197695665) (lf 78070694699022) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074085041039229124) (lf 8781695088973470040072) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244301) (lf 990882084149657636) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 8781532981377116962864) (lf 10134560903)) (node (lf 892989) (lf 138553498501216) (lf 892989) (lf 892989)) (node (lf 184724396580942) (lf 14765416540) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538181550126) (lf 9445723835731228196878) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10671562903) (lf 11678081070) (lf 1071978764487606342) (lf 10671562903)) (node (lf 2023615) (lf 9150539910550412492830) (lf 2023615) (lf 2023615)) (node (lf 68725987057755) (lf 129754385449030) (lf 68725987057755) (lf 68725987057755)) (node (lf 974951) (lf 999883785980395546) (lf 974951) (lf 974951))) (node (node (lf 52228882882575) (lf 1135014320561684532) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298023808194401697948) (lf 9150548947436481200212) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010329633) (lf 8707601867903835865096) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881521099734106302) (lf 8191345248612301635616) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894308389) (lf 126454307012636) (lf 55528894308389) (lf 55528894308389)) (node (lf 1459212463387459588) (lf 882803943590625306) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407143526567) (lf 6493974567954688507918) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375389) (lf 9445795905419894161444) (lf 3375389) (lf 3375389)))) (node (node (node (lf 756688309476966532) (lf 3318163) (lf 8560289146082511536176) (lf 756688309476966532)) (node (lf 855780697969049742) (lf 9150539907251877609496) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327672045637) (lf 17180917811) (lf 64327672045637) (lf 64327672045637)) (node (lf 15906709681) (lf 8117288053041151606810) (lf 15906709681) (lf 15906709681))) (node (node (lf 88520954929289) (lf 15301959780) (lf 1153051255569743952) (lf 88520954929289)) (node (lf 94300641436780481642561560) (lf 7896161319033439420456) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 139103053766813) (lf 999920075568562268) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615723) (lf 9445795899922336022554) (lf 8389615723) (lf 8389615723))) (node (node (lf 122606218076303) (lf 1135012668542779456) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 135799215906830) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095008) (lf 8117360100739585015816) (lf 123709958095008) (lf 123709958095008)) (node (lf 14167680482238421270592) (lf 11006509092) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 11342766243) (lf 116559507521576) (lf 11342766243) (lf 11342766243)) (node (lf 15570903236) (lf 846764694902824992) (lf 15570903236) (lf 15570903236)) (node (lf 128108608659657) (lf 8560027918612425900046) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359023) (lf 122058407919676) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 548869) (lf 3522863) (lf 13153910852) (lf 548869)) (node (lf 15503515811) (lf 138549740404776) (lf 15503515811) (lf 15503515811)) (node (lf 127556839309448) (lf 135800424103968) (lf 127556839309448) (lf 127556839309448)) (node (lf 136904835915977) (lf 103363622961166) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 900812294652502148) (lf 3408231) (lf 8781713125362212110384) (lf 900812294652502148)) (node (lf 1450033) (lf 8264852999531353325596) (lf 1450033) (lf 1450033)) (node (lf 134705007206597) (lf 96765009772592) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753462198448) (lf 6493992588950267789338) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 828750302635278472) (lf 16644595832) (lf 8781695135152958406748) (lf 828750302635278472)) (node (lf 12953526441) (lf 9298194933431208296488) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 1112518865231642718) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255266875) (lf 738678304516898848) (lf 8255266875) (lf 8255266875))) (node (node (lf 8191210140627843104918) (lf 125357748936804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 738665113665699848) (lf 12819226783) (lf 12819226783)) (node (lf 6913040483) (lf 7231970428395444469768) (lf 6913040483) (lf 6913040483)) (node (lf 17249067233) (lf 130852890460196) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597579) (lf 3473723) (lf 14898937936) (lf 1597579)) (node (lf 89462576903014139050622984) (lf 13423345728) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1925339) (lf 990882084149420068) (lf 1925339) (lf 1925339)) (node (lf 13355992209000642732130) (lf 8560081961807954444302) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 10109185075051814371347) (lf 3408249) (lf 107757508804676) (lf 10109185075051814371347)) (node (lf 1482931) (lf 9150422815860589019164) (lf 1482931) (lf 1482931)) (node (lf 8120967255) (lf 1112510066856788028) (lf 8120967255) (lf 8120967255)) (node (lf 1859795) (lf 129752707727386) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521691) (lf 1008913529384468508) (lf 51129505521691) (lf 51129505521691)) (node (lf 1548349) (lf 9150539925943575281722) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 8559928836122088685576) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067180253) (lf 130852622024736) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10625756967207516225564) (lf 1144037459983581280) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96718788228420168508112928) (lf 693632411363393550) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 130307497681061) (lf 1044909887320621064) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227907) (lf 8117450188125295378468) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1613957) (lf 3162439) (lf 140753461313646) (lf 1613957)) (node (lf 128105521225897) (lf 125358553464916) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449862223) (lf 16577429564) (lf 7449862223) (lf 7449862223)) (node (lf 15906676941) (lf 1044913185855422478) (lf 15906676941) (lf 15906676941))) (node (node (lf 954862087519273106) (lf 3539327) (lf 9445777908613570691140) (lf 954862087519273106)) (node (lf 93696104730989123072213014) (lf 8486511165991677591580) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967087323) (lf 1153057307447263300) (lf 14967087323) (lf 14967087323)) (node (lf 16712114405) (lf 8707709964190497603610) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832378013) (lf 1008898684836642856) (lf 14832378013) (lf 14832378013)) (node (lf 68723570810909) (lf 1117015866312949856) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371950412022486253726) (lf 8707583853505326350344) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2089087) (lf 8707745996286051516448) (lf 2089087) (lf 2089087))) (node (node (lf 1008911880453062808) (lf 136349643374616) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933595545760) (lf 738675004706947098) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9003074085041038983332) (lf 84671925010446) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211535) (lf 1153011673150914596) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3227993) (lf 1062946276331012144) (lf 1122313)) (node (lf 61026184060943) (lf 136354877866086) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150867) (lf 15570722920) (lf 14430150867) (lf 14430150867)) (node (lf 17114718415) (lf 8707908115977032499214) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671546503) (lf 13087752250) (lf 1153052355081388102) (lf 10671546503)) (node (lf 1515577) (lf 9297996775047603634216) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 122057803939920) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023639) (lf 1044919782925271066) (lf 2023639) (lf 2023639))) (node (node (lf 88521357615247) (lf 954870335869190202) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592315) (lf 8486511197877514797142) (lf 4362592315) (lf 4362592315)) (node (lf 53332555735073) (lf 107761266884616) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841401) (lf 8560289137286418513952) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125905424130181) (lf 102265185058846) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377215173) (lf 990890334647713818) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 8560009904213916385294) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211553) (lf 11811815472) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 9518817198302440767492) (lf 3424565) (lf 127556503011396) (lf 9518817198302440767492)) (node (lf 8486285992611741450374) (lf 123156980039726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1486246157188972610) (lf 1044923082466983968) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 15638241449) (lf 120955809267726) (lf 15638241449) (lf 15638241449))) (node (node (lf 1171471) (lf 3391851) (lf 8781532987974186729532) (lf 1171471)) (node (lf 4362477609) (lf 7822176177757792567324) (lf 4362477609) (lf 4362477609)) (node (lf 1098999269653364932) (lf 135801497845808) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 111830139851395718072385586) (lf 8117306067439661121562) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50029859676187) (lf 17047249022) (lf 9445804950002544263272) (lf 50029859676187)) (node (lf 16711622825) (lf 9372080988917983051816) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 1112518865902731368) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980598971) (lf 8707601881097975398432) (lf 16980598971) (lf 16980598971))) (node (node (lf 1318945) (lf 138551888011388) (lf 1318945) (lf 1318945)) (node (lf 70922862583841) (lf 1112485874110955528) (lf 70922862583841) (lf 70922862583841)) (node (lf 15369789603) (lf 8707709954294892953608) (lf 15369789603) (lf 15369789603)) (node (lf 141304224751841) (lf 792723699068698660) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 17180917840) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 125357211287616) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832738501) (lf 1062947929356861476) (lf 14832738501) (lf 14832738501)) (node (lf 16040943843) (lf 846754799969337358) (lf 16040943843) (lf 16040943843))) (node (node (lf 10403111059) (lf 3187075) (lf 990899676335702084) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 1008916278163537948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510256153) (lf 1071960072789655603) (lf 6510256153) (lf 6510256153)) (node (lf 2007157) (lf 792718201510559770) (lf 2007157) (lf 2007157))) (node (node (lf 4093911069) (lf 1134992877333479452) (lf 4093911069) (lf 4093911069)) (node (lf 4094124085) (lf 9298194943326812946490) (lf 4094124085) (lf 4094124085)) (node (lf 140202833862871) (lf 6493947543058389352456) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224653533) (lf 792721500716531744) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 106113677910173) (lf 1135033563021803622) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 12013649934) (lf 106115691323553) (lf 106115691323553)) (node (lf 134705812644037) (lf 8191345235418162102280) (lf 134705812644037) (lf 134705812644037)) (node (lf 3383707) (lf 9445615761434799013924) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 8707709976285125509168) (lf 4764803079)) (node (lf 8560118009301034123400) (lf 123159664394326) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14966972559) (lf 573491) (lf 14966972559) (lf 14966972559)) (node (lf 69826438324327) (lf 999877188910710798) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1237015) (lf 13087473688) (lf 129749620490310) (lf 1237015)) (node (lf 1515671) (lf 8486529180390187106332) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 120952453644339) (lf 14967070931) (lf 14967070931)) (node (lf 16980549845) (lf 8117450182627737239578) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302559) (lf 1135014319756378152) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 1117018065336205412) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329693) (lf 6936714436824497684488) (lf 70925010329693) (lf 70925010329693)) (node (lf 115457138711704186634616894) (lf 1153009474127577120) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15235080355) (lf 98966515908636) (lf 15235080355) (lf 15235080355)) (node (lf 565315) (lf 12013748250) (lf 565315) (lf 565315)) (node (lf 57731273252903) (lf 693632412638461966) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326223) (lf 8781641061171104284708) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1188972293469052932) (lf 3244381) (lf 1044931877553176624) (lf 1188972293469052932)) (node (lf 11142328850567594819598) (lf 139654889193596) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8043744303020015894674) (lf 15839158380) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040960233) (lf 9445795893325266255886) (lf 16040960233) (lf 16040960233))) (node (node (lf 1253401) (lf 1638595) (lf 1153042459476590672) (lf 1253401)) (node (lf 8120639541) (lf 954873083440300072) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861148) (lf 135805256138832) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 113643749955258445950943288) (lf 8560280126788628873242) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122606352326807) (lf 1135014320964337722) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341807) (lf 9298276029010826690656) (lf 4228341807) (lf 4228341807)) (node (lf 8657838113) (lf 122054918258696) (lf 8657838113) (lf 8657838113)) (node (lf 70927023808577) (lf 9445777888822361391136) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1026913085091496068) (lf 123155906297886) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412634141899923931268) (lf 1071941381091909658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500754985) (lf 90169483231246) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375401) (lf 129754184122416) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 655430) (lf 1335429)) (node (lf 26940786647049) (lf 13423247412) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925325) (lf 1071944679626792992) (lf 1925325) (lf 1925325)) (node (lf 16712016041) (lf 130851414065166) (lf 16712016041) (lf 16712016041))) (node (node (lf 1216014783430770703) (lf 3309933) (lf 1062952873400778812) (lf 1216014783430770703)) (node (lf 12953460911) (lf 9150341751067296202780) (lf 12953460911) (lf 12953460911)) (node (lf 122609976631447) (lf 1112516663121346608) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007251) (lf 96767358402586) (lf 2007251) (lf 2007251))) (node (node (lf 6862900449933387776138) (lf 756690508633669660) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105016045559963) (lf 9297996781644673400884) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976408625308) (lf 1112519965682810988) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16846250171) (lf 103364830920736) (lf 16846250171) (lf 16846250171))) (node (node (lf 35736342749209) (lf 1117010364661170262) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862534705) (lf 135798813409288) (lf 70922862534705) (lf 70922862534705)) (node (lf 59930430971973) (lf 8560172030501967134728) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304224555201) (lf 8707655926492527198244) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 130856648556636) (lf 4630585349)) (node (lf 128104984289447) (lf 14362935382) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 1071946879254511652) (lf 1695823) (lf 1695823)) (node (lf 7315742821) (lf 882783597659455502) (lf 7315742821) (lf 7315742821))) (node (node (lf 12147990681) (lf 3416479) (lf 1071964470836330564) (lf 12147990681)) (node (lf 12685090997) (lf 1135017067730141212) (lf 12685090997) (lf 12685090997)) (node (lf 1549291054145634328) (lf 107764152664132) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8121131061) (lf 8560081968405024210970) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478164998020239958042) (lf 1116979578335592478) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8389107771) (lf 1035937878343729216) (lf 8389107771) (lf 8389107771)) (node (lf 140202833862815) (lf 693629114774667272) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527037) (lf 7231970441589584003104) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 106113677893785) (lf 1144050657881211000) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197728433) (lf 1112496869630050318) (lf 141300197728433) (lf 141300197728433)) (node (lf 134706081079461) (lf 8707863076682223829000) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326217) (lf 1062939679261245476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3244363) (lf 8191237171017337569328) (lf 4764917767)) (node (lf 892977) (lf 125359358771296) (lf 892977) (lf 892977)) (node (lf 184724396580942) (lf 1466448) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538450182222) (lf 8560280120191559106574) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5838659603) (lf 13087522846) (lf 1062970465587003462) (lf 5838659603)) (node (lf 1466519) (lf 9298275991627431346204) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 122057803939910) (lf 16846119067) (lf 16846119067)) (node (lf 16443416757) (lf 8781532969282489057306) (lf 16443416757) (lf 16443416757))) (node (node (lf 34636831121423) (lf 1135014320159031342) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472861) (lf 1135043458961997944) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510338081) (lf 8117306057544056471560) (lf 6510338081) (lf 6510338081)) (node (lf 140204578824415) (lf 1062937480238071840) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 3557072931) (lf 117658213859356) (lf 3557072931) (lf 3557072931)) (node (lf 1859779) (lf 1112485875318915098) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118798886) (lf 9445426598155821203470) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162395) (lf 8781650068370359042084) (lf 3162395) (lf 3162395)))) (node (node (node (lf 92919001325701) (lf 3211615) (lf 8560280138883256778800) (lf 92919001325701)) (node (lf 131403519221903) (lf 1117002668952191000) (lf 131403519221903) (lf 131403519221903)) (node (lf 6241820741) (lf 15973376110) (lf 6241820741) (lf 6241820741)) (node (lf 16040927409) (lf 6936696432321592819738) (lf 16040927409) (lf 16040927409))) (node (node (lf 3825410057) (lf 14362894422) (lf 1153043558988234832) (lf 3825410057)) (node (lf 3825541145) (lf 1117002670025932840) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218715) (lf 135805658841168) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531563521933496) (lf 8707863086577828479002) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 87421577519247) (lf 1008913531800387648) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 9298276031209849946212) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490593) (lf 140746616209416) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889394241) (lf 103365099356196) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 3154452519) (lf 102265856147496) (lf 3154452519) (lf 3154452519)) (node (lf 12027664488512300269574) (lf 792721498770374688) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361843598311464) (lf 738668408912248846) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3522857) (lf 12617039932) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1335431) (lf 3326265) (lf 15838576710) (lf 1335431)) (node (lf 57727112224777) (lf 123157785346106) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925327) (lf 90164651515940) (lf 1925327) (lf 1925327)) (node (lf 1925227) (lf 792711604440793102) (lf 1925227) (lf 1925227))) (node (node (lf 927837190347636870) (lf 3482023) (lf 8781641074365243818044) (lf 927837190347636870)) (node (lf 434227) (lf 900822190524940316) (lf 434227) (lf 434227)) (node (lf 135254830145686) (lf 1112496872717058108) (lf 135254830145686) (lf 135254830145686)) (node (lf 2023635) (lf 10335420442) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539877081226) (lf 954848892238331932) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004373065261234) (lf 963880283903017018) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701855) (lf 78074452492296) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889361469) (lf 120957017227296) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 53328528777241) (lf 1117015862219309152) (lf 53328528777241) (lf 53328528777241)) (node (lf 96718788228421268288241712) (lf 999897532694511624) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 107598678076773038304280612) (lf 1044909887320539144) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17248821441) (lf 8560136017098110894116) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1122437) (lf 3227973) (lf 129757942218856) (lf 1122437)) (node (lf 128104984289445) (lf 16644636792) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465167) (lf 16577331248) (lf 5436465167) (lf 5436465167)) (node (lf 15906726117) (lf 8707745986390446866446) (lf 15906726117) (lf 15906726117))) (node (node (lf 14295670941) (lf 3408255) (lf 8707854102468317904964) (lf 14295670941)) (node (lf 16443220149) (lf 9298113862040845713436) (lf 16443220149) (lf 16443220149)) (node (lf 6376104027) (lf 1062957276212330564) (lf 6376104027) (lf 6376104027)) (node (lf 7852564565) (lf 846761397039104026) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684861595) (lf 878307491728326696) (lf 12684861595) (lf 12684861595)) (node (lf 4362575901) (lf 1008923977697722454) (lf 4362575901) (lf 4362575901)) (node (lf 8265145767599913156766) (lf 6936696422425988169736) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872513900345131196) (lf 8707709967489032486944) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1008894837821505688) (lf 95667712540696) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197695649) (lf 999877188910473230) (lf 141300197695649) (lf 141300197695649)) (node (lf 9003074085041039229092) (lf 9445777875628221857800) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260685) (lf 999889283538616356) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208302727) (lf 3260753) (lf 96762392526896) (lf 11208302727)) (node (lf 1351139265865973796) (lf 139653010145376) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 22549364817) (lf 16577691740) (lf 22549364817) (lf 22549364817)) (node (lf 16040943847) (lf 8560289127390813863950) (lf 16040943847) (lf 16040943847))) (node (node (lf 10268893319) (lf 13087653934) (lf 1153043558988234822) (lf 10268893319)) (node (lf 1368215) (lf 900815594260381736) (lf 1368215) (lf 1368215)) (node (lf 51133398294557) (lf 135805524607046) (lf 51133398294557) (lf 51133398294557)) (node (lf 974935) (lf 1044919782925189146) (lf 974935) (lf 974935))) (node (node (lf 52231030431759) (lf 1144021519816441908) (lf 52231030431759) (lf 52231030431759)) (node (lf 1135012671898730652) (lf 8486511196778003169364) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6510321745) (lf 8781388844198808289288) (lf 6510321745) (lf 6510321745)) (node (lf 9445881521099733975230) (lf 8560280130087163756576) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6778429477) (lf 136349911810076) (lf 6778429477) (lf 6778429477)) (node (lf 1459221259480481796) (lf 98416626024474) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1108016365787996386) (lf 6936696425724523053070) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3522845) (lf 9445804912619148918820) (lf 3522845) (lf 3522845)))) (node (node (node (lf 900803497552822404) (lf 3342687) (lf 8707863098672456384560) (lf 900803497552822404)) (node (lf 1071961176731410598) (lf 8265105198911463276568) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544308438262509879364) (lf 17181335680) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17248919729) (lf 8560009910810986151962) (lf 17248919729) (lf 17248919729))) (node (node (lf 10805780617) (lf 15302418532) (lf 1153052355081388112) (lf 10805780617)) (node (lf 12953526453) (lf 8265096200508301541416) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928845) (lf 1112511168515915868) (lf 123709890928845) (lf 123709890928845)) (node (lf 8389615675) (lf 90170691190816) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218043535) (lf 1144019867797536832) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 135800021213210) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564941984) (lf 8191147077034557440008) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 14167680482238152835136) (lf 120957285662756) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 11745435815) (lf 123156577386536) (lf 11745435815) (lf 11745435815)) (node (lf 13490487432) (lf 1112492472791433248) (lf 13490487432) (lf 13490487432)) (node (lf 128108608659625) (lf 8707601871202370748430) (lf 128108608659625) (lf 128108608659625)) (node (lf 3408175) (lf 127555966140476) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155655) (lf 3309873) (lf 13153992772) (lf 155655)) (node (lf 11745419399) (lf 105564793733166) (lf 11745419399) (lf 11745419399)) (node (lf 745551) (lf 1112510064977739808) (lf 745551) (lf 745551)) (node (lf 128108608430249) (lf 107761669537806) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171595) (lf 3457383) (lf 882808885755805756) (lf 1171595)) (node (lf 3288719401) (lf 9371657643955939688476) (lf 3288719401) (lf 3288719401)) (node (lf 14832804037) (lf 135801497763888) (lf 14832804037) (lf 14832804037)) (node (lf 140753462165680) (lf 7231862351899992031258) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 1269787) (lf 16912572540) (lf 8781695136252470034526) (lf 1269787)) (node (lf 12953526425) (lf 9371981909726180720680) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 1153057309192093790) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114833147) (lf 738678305187987488) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843104910) (lf 126457260564582) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 9127223304) (lf 17114325167) (lf 17114325167)) (node (lf 7181492323) (lf 846751501434454024) (lf 7181492323) (lf 7181492323)) (node (lf 17249067201) (lf 140748495257636) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1335443) (lf 3506491) (lf 15570108496) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 116561118134336) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794187) (lf 999897534573559844) (lf 1794187) (lf 1794187)) (node (lf 16040960235) (lf 8707655914397899292686) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237139) (lf 3424633) (lf 990899676335620164) (lf 1237139)) (node (lf 1532083) (lf 8265006121918684200988) (lf 1532083) (lf 1532083)) (node (lf 6510272537) (lf 1112516663926652988) (lf 6510272537) (lf 6510272537)) (node (lf 1859763) (lf 130852219371546) (lf 1859763) (lf 1859763))) (node (node (lf 4093878299) (lf 1035913685531148316) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026805) (lf 8486511182484352008250) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 8707502788712033533960) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139105067180221) (lf 140748226822176) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10625756967207516225560) (lf 1144037463741677664) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115691421873) (lf 720654009127665678) (lf 106115691421873) (lf 106115691421873)) (node (lf 125909316706469) (lf 1062924286098538504) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 8191237164420267802660) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 846773491667009584) (lf 13221798021)) (node (lf 128104984289417) (lf 126458065109076) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989263) (lf 13153894451) (lf 6375989263) (lf 6375989263)) (node (lf 16980484301) (lf 1062927584633339918) (lf 16980484301) (lf 16980484301))) (node (node (lf 954862087250788484) (lf 3277185) (lf 120952453726278) (lf 954862087250788484)) (node (lf 1515699) (lf 9150593952646429409308) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 5369282611) (lf 14832853203) (lf 14832853203)) (node (lf 16712114389) (lf 8781496940485470027802) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719763613) (lf 1008913530189774888) (lf 121508719763613) (lf 121508719763613)) (node (lf 8389107741) (lf 1135030264822464608) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 8781370829800298774536) (lf 1843297) (lf 1843297)) (node (lf 70927023726687) (lf 9445615759235775758368) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1335331) (lf 86871887822876) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595480224) (lf 806234503587856410) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1892455) (lf 6493947546356924235790) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 8191345250811324891172) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188963496369373188) (lf 3277145) (lf 1071953475719970864) (lf 1188963496369373188)) (node (lf 61026049777679) (lf 138553901154406) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698586323) (lf 15570231400) (lf 14698586323) (lf 14698586323)) (node (lf 17114718383) (lf 8781695092272004923406) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429708439) (lf 12886040640) (lf 999920069864292432) (lf 14429708439)) (node (lf 4362543157) (lf 7822284270745919422504) (lf 4362543157) (lf 4362543157)) (node (lf 68725718556701) (lf 135804584968272) (lf 68725718556701) (lf 68725718556701)) (node (lf 2039929) (lf 1062934181703188506) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282395) (lf 1008913531397734458) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592303) (lf 9150593984532266614870) (lf 4362592303) (lf 4362592303)) (node (lf 70925010313249) (lf 9127378952) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841377) (lf 8707863089876363362336) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125906229436549) (lf 13423067166) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111478853765) (lf 1112510064575086618) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 8707583856803861233678) (lf 1908841) (lf 1908841)) (node (lf 3244321) (lf 120958090969136) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1106053) (lf 3473717) (lf 129755526299716) (lf 1106053)) (node (lf 1384489) (lf 125356003328046) (lf 1384489) (lf 1384489)) (node (lf 1695949) (lf 1062937480237834272) (lf 1695949) (lf 1695949)) (node (lf 136904835899593) (lf 122055320911886) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1215997190170861574) (lf 3539307) (lf 990895278289109052) (lf 1215997190170861574)) (node (lf 1369129474381430824) (lf 8264898035527627112476) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1761367) (lf 990888681219186736) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 8707601877799440515098) (lf 2023669) (lf 2023669))) (node (node (lf 10404224882845128286226) (lf 109964250251288) (lf 9445804952201567518828) (lf 10404224882845128286226)) (node (lf 16711622809) (lf 1117002670428586030) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 1071984266676387944) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816747) (lf 8781388857392947822624) (lf 17114816747) (lf 17114816747))) (node (node (lf 18144022470681) (lf 138551888470140) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221944865) (lf 1112496869227397128) (lf 35738221944865) (lf 35738221944865)) (node (lf 15504007331) (lf 8781496930589865377800) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751809) (lf 792723699739787300) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1089541) (lf 3375425) (lf 122060555403356) (lf 1089541)) (node (lf 92919941079177) (lf 136352327729216) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906480325) (lf 1062939679999754276) (lf 15906480325) (lf 15906480325)) (node (lf 16846282987) (lf 8117414147233648443406) (lf 16846282987) (lf 16846282987))) (node (node (lf 14161207443) (lf 3219847) (lf 999906875724660804) (lf 14161207443)) (node (lf 11363716799950966136882) (lf 1026930676673052700) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120868889) (lf 1071960073394044988) (lf 8120868889) (lf 8120868889)) (node (lf 8389599349) (lf 792718202181648410) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241394717) (lf 810734803673841694) (lf 6241394717) (lf 6241394717)) (node (lf 33539064504349) (lf 963880284305670208) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025162911) (lf 6936669400828223897608) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224653501) (lf 8117360113933724549152) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 106113677910169) (lf 1135043454868357240) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744817) (lf 16577052686) (lf 141300197744817) (lf 141300197744817)) (node (lf 134705812644005) (lf 8560280116893024223240) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178761) (lf 90165322760228) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3342663) (lf 882802288686039088) (lf 1543626759)) (node (lf 8560118009301034107016) (lf 126458199326806) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16040714383) (lf 1466438) (lf 16040714383) (lf 16040714383)) (node (lf 61030076833839) (lf 1044913185855504398) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2080579607) (lf 10470121500) (lf 130849266335814) (lf 2080579607)) (node (lf 2023609) (lf 9150611967044938924060) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 120958292295750) (lf 16846151899) (lf 16846151899)) (node (lf 16980549813) (lf 8191237158922709663770) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022454287) (lf 878307492130979886) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021021) (lf 1135032463845720164) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690051105) (lf 7231862342004387381256) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358985951) (lf 990879885126402080) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1017911383462019235) (lf 102265050841116) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 581699) (lf 16577151002) (lf 581699) (lf 581699)) (node (lf 61029808365639) (lf 693632413309550606) (lf 61029808365639) (lf 61029808365639)) (node (lf 3358995) (lf 9445723847825856102436) (lf 3358995) (lf 3358995)))) (node (node (node (lf 92919001325703) (lf 3277149) (lf 1062946276331094064) (lf 92919001325703)) (node (lf 97318524477583) (lf 8264898033328603856920) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 15838666860) (lf 1744981) (lf 1744981)) (node (lf 17248936173) (lf 9445804900524521013262) (lf 17248936173) (lf 17248936173))) (node (node (lf 1677910025) (lf 14228217940) (lf 1044957166320730192) (lf 1677910025)) (node (lf 4362543145) (lf 1008916278968844328) (lf 4362543145) (lf 4362543145)) (node (lf 12839492372788973043740) (lf 129754385449040) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058410315284712) (lf 8707854079378573721626) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 105014166282383) (lf 1144021520219095098) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341791) (lf 9150621013826612281444) (lf 4228341791) (lf 4228341791)) (node (lf 70925010214945) (lf 127552476479496) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023611969) (lf 8781713116566119088160) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8412526037914533249156) (lf 136350046027806) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 10737836064) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738601) (lf 6493992582353198022670) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408169) (lf 130853695766576) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 14764703814) (lf 1597573)) (node (lf 57727649128485) (lf 123157382692916) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679499) (lf 11006271524) (lf 1679499) (lf 1679499)) (node (lf 15638012073) (lf 140747018862606) (lf 15638012073) (lf 15638012073))) (node (node (lf 113811198828687) (lf 3162479) (lf 1071960072789737532) (lf 113811198828687)) (node (lf 12953460905) (lf 9297915703657241051164) (lf 12953460905) (lf 12953460905)) (node (lf 135254830145746) (lf 1062947930162167856) (lf 135254830145746) (lf 135254830145746)) (node (lf 2007219) (lf 103364428267546) (lf 2007219) (lf 2007219))) (node (node (lf 8043492070650799079562) (lf 837755301926486044) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 138001528627387) (lf 9298023803242437673012) (lf 138001528627387) (lf 138001528627387)) (node (lf 1826911) (lf 1153057310131617900) (lf 1826911) (lf 1826911)) (node (lf 9372081034554964132026) (lf 107762877497376) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53328528793625) (lf 1135024766928781398) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862534689) (lf 98415418146824) (lf 70922862534689) (lf 70922862534689)) (node (lf 59930430971941) (lf 74772159971336) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249018081) (lf 8781442902787499622436) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 303109) (lf 3547567) (lf 127558247841886) (lf 303109)) (node (lf 128104447402121) (lf 15034024032) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465223) (lf 1112519960850972708) (lf 5436465223) (lf 5436465223)) (node (lf 8389501035) (lf 8117450176030667472910) (lf 8389501035) (lf 8389501035))) (node (node (lf 14295474329) (lf 3539325) (lf 1153029265336959044) (lf 14295474329)) (node (lf 12416622757) (lf 8412670146501176623132) (lf 12416622757) (lf 12416622757)) (node (lf 1549304248956272664) (lf 135802840023108) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389566565) (lf 8707655920994969059354) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805813403) (lf 1134993976845107230) (lf 10805813403) (lf 10805813403)) (node (lf 68723570860061) (lf 1008922878186094676) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612319) (lf 8707556831907562078216) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664395965) (lf 846764695573987360) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123708011454621) (lf 1144052853146370172) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728417) (lf 98415820718094) (lf 141300197728417) (lf 141300197728417)) (node (lf 130307497435301) (lf 9445732839631948070920) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178765) (lf 1071946878650204196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 8560172052492199690288) (lf 4765048839)) (node (lf 499749) (lf 126458870415456) (lf 499749) (lf 499749)) (node (lf 22549241934) (lf 2023504) (lf 22549241934) (lf 22549241934)) (node (lf 13503516619794991923246) (lf 8707854072781503954958) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5838725143) (lf 11275427880) (lf 1153042459476590662) (lf 5838725143)) (node (lf 1564839) (lf 9372080982320913285148) (lf 1564839) (lf 1564839)) (node (lf 9224371956933029675162) (lf 135804584968262) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 991351) (lf 9445615755937240875034) (lf 991351) (lf 991351))) (node (node (lf 52229017165839) (lf 109964250480692) (lf 52229017165839) (lf 52229017165839)) (node (lf 864795044787683484) (lf 1144050658216755320) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 70925010329681) (lf 8191093033839028895752) (lf 70925010329681) (lf 70925010329681)) (node (lf 140203773386943) (lf 1071944679627030560) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6778298403) (lf 123155772080156) (lf 6778298403) (lf 6778298403)) (node (lf 1613893) (lf 846761396367941658) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 6051252710184853962766) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195163) (lf 8781695104366632828964) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110511187370117) (lf 3244383) (lf 8707854091473201627184) (lf 110511187370117)) (node (lf 131403384938639) (lf 7896161310237346398232) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852499029) (lf 15972884590) (lf 7852499029) (lf 7852499029)) (node (lf 17248936113) (lf 7231844337501482516506) (lf 17248936113) (lf 17248936113))) (node (node (lf 10805780631) (lf 15033524320) (lf 1062977062656868432) (lf 10805780631)) (node (lf 8120639529) (lf 1135017068535447592) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766869) (lf 140746078945331) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315186360) (lf 8781695098869074690074) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606218076311) (lf 1035935129564659776) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575611) (lf 9372063007504822370404) (lf 12953575611) (lf 12953575611)) (node (lf 141302345474209) (lf 7231916385199915925512) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926620958785) (lf 107763145932836) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 6912548903) (lf 105564391079976) (lf 6912548903) (lf 6912548903)) (node (lf 12027736546106338197510) (lf 792721503333777440) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598295080) (lf 738668409583337486) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3391789) (lf 12617121852) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 15972810822) (lf 1597575)) (node (lf 57728186064937) (lf 125356808634426) (lf 57728186064937) (lf 57728186064937)) (node (lf 1695883) (lf 90167940005924) (lf 1695883) (lf 1695883)) (node (lf 7449976939) (lf 792711605111881742) (lf 7449976939) (lf 7449976939))) (node (node (lf 927837191354310794) (lf 3473779) (lf 8707908141265799938108) (lf 927837191354310794)) (node (lf 483379) (lf 7822257242551085383708) (lf 483379) (lf 483379)) (node (lf 6510272597) (lf 103358791122995) (lf 6510272597) (lf 6510272597)) (node (lf 2056419) (lf 120956614574106) (lf 2056419) (lf 2056419))) (node (node (lf 1286173) (lf 954870333855924252) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 1035937877941076026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451359) (lf 6493893499862860808200) (lf 69825364451359) (lf 69825364451359)) (node (lf 68726792364093) (lf 122056528871456) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 53330676293661) (lf 1117015865977405536) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228421268288241696) (lf 1062947927477813256) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108474425541) (lf 1152996279988043784) (lf 128108474425541) (lf 128108474425541)) (node (lf 9482770506747171569856) (lf 8707709969688055742500) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 130857453863016) (lf 11074084997)) (node (lf 101716168319113) (lf 16913072252) (lf 101716168319113) (lf 101716168319113)) (node (lf 6375989319) (lf 12616958003) (lf 6375989319) (lf 6375989319)) (node (lf 16980484331) (lf 8781532962685419290638) (lf 16980484331) (lf 16980484331))) (node (node (lf 14295670917) (lf 3441023) (lf 8781641078763290329156) (lf 14295670917)) (node (lf 16443154597) (lf 8265105201110486532124) (lf 16443154597) (lf 16443154597)) (node (lf 8255152219) (lf 1071964475467087940) (lf 8255152219) (lf 8255152219)) (node (lf 7852564533) (lf 8117414153830718210074) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832345243) (lf 109962438205480) (lf 14832345243) (lf 14832345243)) (node (lf 8389140541) (lf 1035945575461994582) (lf 8389140541) (lf 8389140541)) (node (lf 9371954918371161194654) (lf 720650711867850760) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513900345000124) (lf 882793493264105504) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8265006124671624773784) (lf 105563317338136) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197630113) (lf 1044913185855266830) (lf 141300197630113) (lf 141300197630113)) (node (lf 8707908163813707907236) (lf 8781713103371979554824) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293453) (lf 1044925280483409956) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134610055) (lf 3293521) (lf 990888681219342384) (lf 10134610055)) (node (lf 1433647) (lf 126459138850916) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 14898937907) (lf 5839167571) (lf 5839167571)) (node (lf 17114718443) (lf 8707863079980758712334) (lf 17114718443) (lf 17114718443))) (node (node (lf 14429659287) (lf 12080734260) (lf 1071984262045827142) (lf 14429659287)) (node (lf 2023591) (lf 900822191330246696) (lf 2023591) (lf 2023591)) (node (lf 68725718605853) (lf 140754065293382) (lf 68725718605853) (lf 68725718605853)) (node (lf 2040055) (lf 1062934181703106586) (lf 2040055) (lf 2040055))) (node (node (lf 86440483642843358226989070) (lf 864793392365174842) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1135011022429913244) (lf 9150593983432754987092) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 8657838173) (lf 9445471630853560107016) (lf 8657838173) (lf 8657838173)) (node (lf 9445881518900173848766) (lf 8707854082677108604960) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 99517145063587) (lf 138548935098396) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940565910645915652) (lf 84667764465690) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266394278) (lf 7231844330904412749838) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408159) (lf 103365904662576) (lf 3408159) (lf 3408159)))) (node (node (node (lf 900812293645844612) (lf 3514795) (lf 8781650074967428808752) (lf 900812293645844612)) (node (lf 1071953480082833550) (lf 9150548914451132366872) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121510330785989) (lf 17181892736) (lf 121510330785989) (lf 121510330785989)) (node (lf 17248886961) (lf 8707583863400931000346) (lf 17248886961) (lf 17248886961))) (node (node (lf 12416458905) (lf 15436177510) (lf 8707863122861712195676) (lf 12416458905)) (node (lf 12416622761) (lf 8265105207707556298792) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218709) (lf 1112516666074136668) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833451) (lf 6493992592248802672672) (lf 8523833451) (lf 8523833451))) (node (node (lf 122608365592719) (lf 116561655914580) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 2023475) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564941984) (lf 8560081958509419560968) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 14167680481138641207360) (lf 122056797306916) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 11342766215) (lf 125355600674856) (lf 11342766215) (lf 11342766215)) (node (lf 127556839309448) (lf 135800424022048) (lf 127556839309448) (lf 127556839309448)) (node (lf 16712016103) (lf 8781388847497343172622) (lf 16712016103) (lf 16712016103)) (node (lf 3440943) (lf 129754989428796) (lf 3440943) (lf 3440943)))))))
set_option maxRecDepth 524288 in
private def p33272 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24e449b876d126a1b7c8da819482970364213841f2366239c0ca8763032e063404488f311a620c4483857106d2052c1a7878d016e02d419288e3120623bc46f82f30d66444c8b182ae81b3065c0c68089010e03643c0878512f626840cc8911030e24da06cc18d01b245f40cb8907031a14142c140d99fe215b406c8972a36b0c3c89451b38a8223ca8c2c089010e0dec073818083370df43c383c8832f066c47b91852366065c46551b3a38202dc8d948f3831a022404381832369065e043818d0112065c469837b0302039c25388f2a383066c38c91bb884e105c4678511237d46ce0cd88f70e32109c20b850b11de13842b59068a30b066c0c688f711ce1dd406c91850342067c46591bb119d066e8d9819b11cd46ce21391c1031a46cc1e4837d05b63fc438c8417238a047c8df851309121bcc4818765121547168e0818d078e160c0a488cea36747047f88309060e46cc759890311961d94485852d238712a447951b3a366234a8bfc08706f245fa8e0c19b0f3a239a8dfc089237b04840978eb086270a7c0858312a36f0a7c18951b3833606340448087030614bc8d988f311ce0dec3cd81811206036c25488caa36706340cd839d11cd46ae0448087059a0b240c0439d8112021c8d5419b831a066c7f88769073a45f4485439da36e234a0cdc763236e46cc0c68089010e234c8be81830a2e242c36c86f9237a0dac3a688cb1172066c17888bb119e20bc0a58325073946f648586f90db202240c680870306145c06d818106c60e0447191bb0e9a0a7c19588cf117a22d44108121062546ee044808701b606041b181830a2e242c8d686d90df21d348dcc82f117622e28dbd1b307160634044814d06d246dc3b181951062052c19280b5016e237c47782e70d820abc8b1839ca36f46cc0c68582a36746cc8db85711fe206543b487731216240c3708afd0c2623aa8dbd1b3236b234c759c089010e46d4759814f1c4546d6044808702a2055c6e351b3831a0224043917d030615c47f88769121546c62618159022146be16c83c8a35b022404380db016a060446f838106f6238c88988e6907722bc41d51ab86f60f241668180a3531f543db51a7879a467e01c919f01152bfe30c8afea34b12c446551a381ce4686232849aa33f0f6c8cec7c1105a210a8cdc84911461f1a8ccc873115a215a29cc835106e22da06cc18d0112009401180110032107c0439185030614e41c4818101b223dc0d088caa30b234c0cc88f6832b234c0ca88ca903f22ec40f49119342068448845058a0a20c6467918511a5180e3018830a3131c1c8c49186a32f0bfc126519591ce240c3b6890a906308042f0439b90620e6a8c7c379231d464e2a2857ea32345cc157515f8dbe0c348af518f83fa0a4413d518d8dbe1844378518b8dbe0c3436186150de145d6365917495030c141be8297078526964d28a80a31319c439d5177844e448e16291230fd945260b082c522921f824d2d177134945ee14c8671050520461c1917a8f571eac40842af853a0aba8c3c6e10e0e1d628c2c19111cd457628281b7011245728c1c6430e814606483877311cd1fce44e87f2a2ff0f24165827aa2fb02240438535030545ee0449179854e1c4c19149a592fa1ddc4d248a79152229a8bbc76b0eda25ca18dc089054e0c6a8bac6430e7945ce40588a4830f036c1c481808307060c16c8186a2e31b2c32185bb0d3e1cea8b7c6cf0e7d45b63d58834a2d73bb40908f5ca2d316242dd431b86ee0c6a443c89d110d459e36f86c906061bc28b2c5890bc1458e418880b916a202a409c7130eb91eb63d6881305891fc641988a90fe1458610486630bc5457e36186f0a2bb0d540a546a38d460b8a160c2a5058126ce7b989af84b23fb24bcc9af13661da44bc515b84b63f7a8acc36d22af1bf4188c29f06212bee0ec822685031c1c3ad427f84fe0b5c1404aeb83920832574c4cb022d1d0e153831d0d320b8a3a0c7430d221d024a4c6df0d8a29ea4a2c2a70635250e4a289490956250a573c6df15f5171637182050b1e177a2dfcaeb15d2128457343cb8b7e1a4c2e243c787960b241e35155828a121c28651538da216ea8a8c78906fa1d728a7c30b0499453618381af02090eee1dd83af05c5222e42085f30f4f1e9c4454893912620f6451883ca2970c1412682d707852c0618486f694df2c0436f8a6f15fa2c028a4c8a9102d451e36f8aff861a1bda540c9b3133a1dbc4bc4a7f8d221a842464801913a2002127c2010bc5092e12582cb049d29ee18686f481b3036c06c853d084e00b253cca7914f629fc24f8a8095fb0c3c37b4afb861e1bd253eca7d15fe128457e4a7d894a12ac57d4a7994ee29f42508a7894ef12942558a76a28b021c04e5143841216242ef51418d8a1bba89fc3cd0b2a00d41ee513d913221ba89dc3cd0b3600ec1ee51398066087403451378c4e10aa89ac0fd018144ce26686aaa263014c897c265012544b6268842aa257013403451298d861bca893c24700fd449618383c8908b22b44224809858a2024891c8bb1025448611d807ea23f014c049511d8f6e446e45687c2a23303ec17147d5915a1f5288bc6e304020b8a18fc3830e260c7a88ac44f0141181e10086070bc10776173829d03ba0ce4156424581be126211ac245046a0b8a889c2e7064e0e72888c5850ba9) (ReplayFast.packedGroup 6 0x11048794e79825a049c73c481b858a20dc40d47d7915e1f5a8f2c027018d476e01f824103e53ce604384d102f6476a73ace75024204bc75f4e759e7204a473a51e38f621ee645787b89947328c65282e2a3c30e6480151df87a2011c1f6495f8062471a437c08912bd0c7e153831e907f21bc44c883ea3bb12b427751db822e006c04d4b0d824e04cc775497982ca25e2584c711055d2c0e5848b030ed62c328ecc05923af00f403d51d58f7222bc8e9c7b123a303cc0334e7b825a04cc0938e7aa39f1a7c31785e10cd547365198a2b0ed628ba8e5c56709d9472615b81e8a38f088489551c584a63fda8e1c01d03d921fe00e81e88fc721fc3f151c187a20fe440951bf82a2155407981a2a377101c23a845d236b13ac8d9c86b10b1224644888af10b1468e237851280db10b48d1406b80da000403551ad88ea469a8d5c2d90781468e1e891a30a1546961e891a4a29b036c8a651a5808a0fc28d1c48508fe46528d0c6e523450c76153831c8f6713143d947eb905a1faa8cad1810855461637291a0a30318bc31686aa813f021c04f517da2da433c22290c8a2db10ec21c90daa2c70514286515d805210aa8aac0ed0185245e2ba8916a25315cc889c42d22a9412e386831ca0930f543554f31860e0f02794c10105c53ace07e807c990320b43e04bf981da019a57fc05922891fa644c87e890d722bc435449b8dca126a4dbc56b08b926962628540934313143a885710a8125f62b7845c92f702244bcc0a915d125a6043896892e715a422e496980b2026a4afc0a909a2045a49cc6e50dc2151249bc413081e24d637286e10a75222e44583dc9263051c0e2492f806201a23ecc8990fb1245e3a8854092230104040490b84f619aa1dec3b1077a0b8a471c2ab055200b2469c55d0ad63d6a44ac6670f3d201e43d8806906b05c429e4833905e20cc2a8855d220120ce41790ed0a9243d2417c5530ad2157c8734813808a10b424383ea901b05ac0b782e28f1b21ec44a4543808e0fba29fc543083614fa3c1c7110dc21e1429487588cbf199432f842a8ebb038c24c46f38dc20e0c40942af8dc21d720ccc19501b2109c20b80110042047c0cc878d055e0ad41ad80c1102203fc18788c52356237c2888ff111c6234a157c7830de60abc41789350f2e06543c180d90f1a047c2138417101920be37987830f1a047c0ca80d9084e105c471880d8a22070446242af8de61e0c3c681950dce20bc15789310216238c406895e905f1bcc3c1878d032a24dc08588e312d62036408879e855f1bcc3b18199064a036417983a5106a20dc45b88331152203437387830f1a065435782af105e20443cf88e3125e24e415c86f90e4223ce31989b291c7036404388e31bb623140ac85711e61238e04385750aee04a4710815920e520be0cc811f032a0d72379c7830f1a06547f886f3105e042c46f881112be25ac3b9896891bf25e446f897b0eca25f2379c199023e004401086df0de60af436380c891bf1db43b989b69197019c3e1c7c3115a1eba3c1c7830f1a04a47f348c582523cba3c1c11f032a036421384170a22144c24488c50ae615c429a8bf90f063fc2462c417084e047c28984890a2206540448087030615dc7f888c503160b6c1c48782918b3fc40ca82e10de620c245cc2cd0592062a418d181120520be49889370ee624d23d9c5730a211e360448e948f071bcc8ca4703879a00e422a83db0def20ec42c41998112066474a450588aa0e763e0882d10c1066606c8199024e3ca20ccc417084e047c0cc85130a2206540088021010e15cc2bb8ff1024e3864640904b02b212248c088d3120606c43798369860603020ccc129024e41220cbc6df0de506560ca8907033206dc0dc81b3032e234c467808906d2238c0858e9486d3004401083688333241c0cc8ff1032a109c20b88f7035a1d9c184890b06fa0f0c1ce8511119e13947f3439d828e3f942b18fe686d30d2c06043558dbe2bfa18dc8a30f6506b6481877111ed068636f83090c261bda0cfc347066a245a0ccc195076e0c6c48388e3032e06840d688d30f32240c0cf8198834323dc4838427082e144446784e5066e41220cfc3b7032e23dc18d88e30216233c0da91a48333241c04483351d51065e18d88e3011206dc0d988cf11a60cdc0858ea8832b3c4c06cc197120e065406c818d06aa067c1e34195832a03640c681a10332067e0cf80d9031a1e0c0c388f2834346ec0cfc197120e065406c818d0f2a06661ce88d2832b03640cb818d002200847598195119e064c8df890711ee15c427f83c706a603220caceb301b2065c0ca818d030e241c1aa8783078d065606c819722ba241a0c3c427083e15048c2853a81b3065c06c8906829722bc44840d981b206340a591ab030e06540c68089010e109c0c1841f0a76039c0c0838106c6145c47b88e71216238c0cf81a10db21c0c46788cb0e9a23148b691ac832b1d8c0ca89a4830f065c4838187029602240c68087030614bc8d580d903323fc43c6834f9206470c46541998ec646540cac6df2251061e06c890b02960634044808701b606041c088e30e061b640cb890706c60b6c0c18517030e3fc43a68571117246fc45d88cf105e46b20c3c763236a46520a5c0d90296239c7f88197084e107c0c38eb30a8a242c3b686e5032a240c8da8906830f)) (q (ReplayFast.packedGroup 6 0x45a955c0fd24454aa602085b7047607b400e925a90db212443652a789260fd2952c4d524394a8e2d491f2a543164c1ee529f902e21d294ec3d1085e10aa94dc64925331cb4343525d8882497294bc6e90ef14a562238f38a5271ed410791eaa3bf10bc8ef5281888e4a02948c303032d4a3e055846ca51b092c4fc5271804e07b28efc5b723bd032e9388066818b032c00980c4a51700c410e9263243e24ba320c42f0b4616cc1f291e70a261904215528989a61aaa943c58503ee175435e8885910a21ec2ce528582ca48f2941c04303da009c061528182b2024293fc5b723e549f625384eaa4f7124c51a41ab80b206ac0b7816b24f322d403d5277808e16dc1f8476187061c4c3b045df8b12177a40ec59d1106207293ac09b00be0b8a920c449248149ce110806924e3487c1ed526f8cf60fea936c4c1022544660819118a48f12f492341d583aa1e82935cc81011549a61fa9267a4ca0f6a92ec59924b949964228838a4c716641ee5261807247ac92fc1d907b949761ee85cb107221141fb525b81fa01ea92cc52510f2212a2f8c5f503b217c292bc8470f72022a461c7e311861d3292ac6cd0e7d494e42287aea4a3090403d524f8ea214ea926c14d1072492e88d80908f931f643e48090a493006c03e52478a9213aa896c44b225949163d7884507e9490e900807aa483012c89745d78396175a91fc01b003a480415b81ef07ca031a91ec137243948ee350849aa47309c418e5237807248d623a83daa4670724016523189061aaa53bc13714ed48be2d385b90d55227e268889ea45b03ec45a400b8faa1304088800b102948ae2e583f6a453195c913c89b1099488e01f9222a44b012c0335223847601ea188c829062148760548116a4130eb490451fd8062022a8ebc0fd23ad47ce2168045090e0fc28e7c275228946ee01c83daa363124c4595189809602428bec275013d45b607b80ff05c5175e2d085d70b21444613a904b889e027a79cc04b012529de05480c28bb3176410649a18002024a4bcc71307060c7248bc265223d23260ac91b1118f001c04848bb804e030245ac23304860b8a459c05307e922be01891fc91170f3444548ad8d32473a454c55d2375228e21b91f2914310dc22b47818f02462244fc44b122d22762588a7691331b6c88845d38db6174a2eac6db0ba90f6e1e683da87bf0f341ef43d9879a0f621eec3cd07b91bb636b86ec8e9b1b643a6474b8db21d2a1f9c3cf07e50fde1e783f6855b0a7415642b1853a0ac21fac3cf07e9225e09b8978911f0a9c825486390c645f2446c44d1e71218e21b916c906f112c4d04829906e20a2402c83710091fd641b87f48fbb20dc3ee47d391521f4a3e8c8a90fa120b6454886285f720b417d47a9905a1ea23e6c82d0f99205e4578816801b22bc0064883913a220a40cc8b510311e8e45a87a2910322d4459487b916a2202410c8b510411fde45a87f6814b22ec05247fb91761fea439c87b119120ae43d882a90cf226446348659132219a3d2c8a30f49215645188649093228c4244815915a20523d0c8ad0f41214e456889690a322b4439468d91421a3240ec89f0d191896447862490332234312440d90aa103240bc85308192056428840c85f7207417d42c590320b123e9c81705891f3e40a82c4814b1f3c05247d18fa602923d1c7d1014900363d1800c8f531ea400647a58f4a00323d0c7a10019447e221911ea31b01041f641a18f320682301c6e30c051d76235875c85031b84140430d861a46322a1c3d10a8545863719160a2cb1b8c8b24a818f0e2a028a8c6e122a12ba60448ae895fb1b7c57e51418dbe4502580c6df160129ee36f8a7aa2871b8c8a1424f8dc6093a08cc0890231045604481148237022408d411d8112047204cc0870131445604391148143021c05047598dc21d62191c2a706450c8615383208ec31b843b0475b8dc21d6a08bc089022d11b61e9846c8deb1b7c37a46f18dbe1bc2377c6df0ddd0fae1e883ea8ebf1b843af45e18dc617822f2c6e30bc9177637185dc83bb1afc0ee45df8dc6177a2f1c6e30bc516461ea859087e30f441f843ef87a20fba1f6c3d107d9073e15481ce8c0f1b94303409b810e026a122c6e50489125e372849689331b9424c449d8dca12728c5c3d124390276227809c92931e2c8c546118c222522910c46f0a1921e644c8878a43f20ec3d8521d808e10b424285b907e1479e26491e6a41b03f48ec82430466203490681ba92f3021c4bc521b892610341fa8853115e211a90cc40f0836143290bc08702ca2ba40e0801b015a0eb41dc8099242b09bc171489b90f6226a909c42d24230f4420183eca41f1d1c32c481387a2204a41ac44d098a15cc41a520d901a021c1d6829105c6017c04c520b828a03f40e251f781fa47da904c3b92401481e02181eca40b1ec43e280670122480e076814d0379480602d92009027100c409520180ba0b8a8fbd1f7018547fe30f8658a3fb24bc03382f522ed47ee2e585f0a3f3112c26285730a7947de00d807aa3eb128c03347c180721f028f9c0310f8147c61e888128f6b20b43da51ef8dd22d123e0c08b0f8220b44308456a3db09647ba4085848e020e041800f010947ae026892e83e701348e841eb83e600540f5409d810e018413b809ca3d305d417151e7898e1aaa8bed17d087e) (ReplayFast.packedGroup 6 0x143a962c85708ad23263ea911b088e2322826c59507b93e2601c92c496a7014c9cd4b3d884a106c37186e10cd52c8612d82591f1129d653a904d04ae3e5253ac25304a23e7a047c04b011d29ce37c8b530e4622f644088bc94e329c45908a73094a29d2590c4a9094e2d12538cb3d14e212c45a04345887a0252197c345065e2c829f0d0af02b238d29efc55127bb10e422d53db887a115a9ecc6f708ad4c8635a932091631eac45b481f903e22c2939c43d1c392d9e025806896bf012c9cd4b5b808603025acc0a7018129e601a92728c0b181437a489d94f222745ac84a709462d7a5accb5b095a2d9a44ec4af113a12a45ac45fb8bf645929ebc61f08762052925c04b24961eda9aad35508b14f560a6853ca7a704a42608110a7a321649e553cf897a10e440b53cd873a4eb228ac05307ed143e28784130a294f2e2ae8454a76f1ee488d93b701154f2607280db00f94f1e01c937a8a4f1d1c29353c582762ba29e1c43f09264c2a41fc3db107e13aa9e0c74715954efe054816702c64ee49009278a77b03f401e83ad07660ee49579201014e49e29ddc175262522be018804b1e720244497806706e2033c14381f5115d4ee608082b501814ede0008090a76b01341fa53b38aba11d422a93b18dee0f6a9d7c129275b00e404553aba366116257fc44f15fd29ee0f481ed0c12459a3acc75f0eb20b2434881968c33186453d53a9a30a0b742f051518e0e14b48a847f18a5a454435082448e1700b4471820305c50e8e3f883a28e131c24385842aa74f191430583e10b754e96007801d03e14e8e13c816f013d4e861e8842d08554e7e35c84e70e452d4e37c874a969b1da41b5839e969719843af4af58cbe1d6a578cb4b15ea2bcc2f48af096972d342f785ed16952d365a985eb1699466621c84532332148a9cec85b08ad4e6e21e845726ae024a157c707055d4e66113825d0fee1fba9cbc4c5089610aa909c04724254e5621d8456a69b0f3c9a645f38b9617ca9c9c04d27234e3491545f38be64e3e3d3884ca71b4d14450538b825e4d0c9a753898ac6114a26dc4db0c754e1e3f9880ea63f4c7c90e487b844e21ec2ce52178276485a84bc4c5212d4e1609d84cb0a1921ee43d87ee9e6f3cdc6b153838ae2493a9c0d35708a94dbe31586292463122c9184f3787fa3fdc79b84031fea10dc9b78ff926ff4d3c42c87b926fb00c49bdc12f01154dbe9b791f2a6f310dc9bbc56b03e64dd63e78454a49f112c9275373a4961eba79bcf371ac54dc626084ea9e6f3cdc7fa52ad826e05a490e4f379fee3cdc20183fd0062013478a935b0116047c9b791f31ff2157409484551d2e215c054884507ea124c7fd84d125594dbe2d885a926db3dd412c8ffea6d71e943dd5369889a05c404d536782e207029b2c6a50c614d8e3f18160a6b71ee49ad885908a94d86285935f8c5618a4242935d88fe1aaa9adc04d0f6e1eec422831b00ce129c1fa5359a496215a9a9c43d26a611529abc7cd10c14d5640a8856a6a7215c88d9188a6a3053c048534f8aca11529a6d22b0c3e10329a5c033259a22843e7c7b510c11e8e3d187cea67b4cf41fb53498e5a142a9a3c5b703d5484e2db92129e6f10f479b53459092216a9a1c39d01154a3e8d984f0a12f113429e5091a51e4602823c4c1102d3cde21b843908763cdc84b90471c5a42449a0c17122214cfe8888275101a0ee411c8298a67b17ac895533b8ae2144299cd11b26594cde2688188a46b00d491a51d3806a474a99ac00723a14cce38c8648a663124c292532fa42a05f60be809aa65b014c2218090881b21242065155806a0f6c033846f22a94cae41d83dca6531f3496d52c387f24b0a993c26501294c9608d92d1022d44be224912ea6471c6c2b384f0a6430bb437647138a22143436687090d550e0e38983830eb54c7e1c0811aa63b1354269931b8b4616cc3555319893e0fd2989c059242a22d49895317807a121c8f980c301921b4c08082c0a62b0b8c989c10123b14c46073849ca61f111440a530d815200b40e482e302f209c404c530b8242130c0a8852510ea21dc3eb88490222001c1fa5215813648548a25309928217bc4c5427784ee09e4171530789024ac2982c05924454c0e25181a2a60305f40bf82e2a42b0e1490a52ff807e0164890446b88d6126a97ec13f0152046a97dc03125f34bd40f952f783e60134922c43f0926491238ac42b02361c5418e52f58f621ee48fe52f383c200b2978c0a3022120a6414868ca5df05442618110a5db113c04d52eb80be018417152e9808e104c26a84d3245e0fc2915c441245547a60bc91e8a5cf012c8ea52e58b06296a971c483245d1f26260814f0f92044295fc3cf257d4b860809200a5bf00740f7422b8f5a1fb411552dd829a024296dc44702ae024296cc0530886053c09092d78122447404552d588621ccc2448512a5a7189c896c08922594b461c0888ea59f4a3c35552cd843a44aa965c30102094b260799224a58f00e42ca92c5a566022a948c6c925214b0e21785a92319494601f9250a56b124c95a4b3f8926172c59f52c1860a092295fc475233d4af606086d501854aee0b8844d12d14ae6227809d101a25a295bc5770a21473e22791cea56b11042e583f2a56746741ee52b18c5618a4355529b88624a6a957c0c101861b5416052ad82d2))) (q (q (ReplayFast.packedGroup 6 0xe41e682a30542014c22187a526d61f1c08f8091029a25ec5e547bf81b60622087c10f024e30fa1a4c43d0ad21c0a087c2a3053e4eb43db87d5022612ec087814d11921efc41583cd26d6012c02991a92a160a7464f8ccd1722334c218857301fa05140df851107161c641a451a985460a7ca918bef029e4eb48d4810eaa4704840938bfaaa43164c324551faa163162a8ec4cb02761442a8dc8592a3315aca0255178e7253d2a8ac3dd2a271bdc9ca55118482020aa87c2a305421e943e3912ea4db04a4936550d82524ebc8d4926caa1700e4a7f8c52aa1300f407e8a76a4db0a8c14f926ca6d70a8c150803926d64eb2a53c03f294d541e24986e916815416900807caa0715cc28652798152046c90e8381007a03f40569278aa0300e4a7fc43d2765516e021945aa9fb45b45ad5221a37648849d647a9887a0f3415182a1009600d422b87a910c153ee09f897aa9f3132498d53e7809a4f9aa7bc437287953d626581410a254fa621d93e924c5059e09c831502ce0452916d4f500fa48b403f54f580ba016c88c88b50105466e09c81169d6700f4759513180a6110c8cd9130a24300fc890430f861e065aa79c5cb111553c602083f9224d53be01e91f6a9db10f49e554eb80724eca999d2b1266553a68fa83f4a40b012c90254e7816200b227ac4f50855503621c940ca9cb012c96d54e380924742a70c12f235941261e99048a9bf00d49d949c1938212a452646ef8d8e1bba8cac3d108fe13cc8ca54dd8b9628eaa6dc3cf097a10fc40a523989aa027c91c94c0a423011490852ad89a24ab2a6cc42f2349535e18d885b2795535602692a6a9a7211495354d189d610e49d553d1825247f43dc93d0a4ef10bc93b54cf843a00cca3154cd81520472a65c43d269d53262238090a69b014c9a654c788ca125a987c4bd261d531602c91cea98706bca145173a96245cc99054c181520452953c43f254d52fe2e0842f0b792d363af86f306fa0d7229cc6f90a722d32391c6fd0e4552f60448e759cf639d2a5dc33f297318e43904187884e107c0c381af0a8152de35885ef296b0bdc37654b3857207c230cc6c70c310e7e0fa822686570bcc357832b0dfa0e7c29cc5390e4152c635a82aca95f0bf4a56c6cf058152ae12c8f7aa953051ca4e54a7847607b2a52c6c30ddd004601180112522451c0f754a382da05cc93c524b887a492c8fe54a18cf2065a493c5ed124d527e0a48582a93b1cc428852f58062012c97a806886071b241814051809e01443e943c586f60f121d1c2ef0746089a181c3030de9526e18186c9058152663e987ff04d5525e350875aa92b0f4ca1348f791f223dc01640e981d24612a49c11f243952463748a58a91f1b1c57347538ea605cc2a0548d80a6466e8cd922aa9172bf48a3808290fb1f3443e430b86160b8aa44c35515fa01eaa43c8b310ad4cc625e9330a90b01f430b807aa90710f4025822128bd520642c93948e6f1cdc3555401888e5002a3fc4230cd52a9e2b78aa6a8c30134a3088a0a8fb1e4c0e2547b8bd2280aa3cc1cf005951de029922aa8eb03b40d451b3a36613b2a39c60b079551c62ac946f892629320a9c04f02a602429b9d37300cd51b6093825ca8d702a491e84d315d24af424680c2a3871d1c520400f801e470a966c033259951a6220943ca4531104914943ca8cf16242ee54658dd228f2a31c43d0096115ca30c7cf00d1517e22b87cf125d494e45087cf23d544ae026912b24a648aaa2ec3b71263050c0e24163876624c2056c0ad02c6045aa2dc2b903d1516609e888ca8af050c1db8360a8ab08bc0e481e8a8a7029c07c80c6a8a316d42d286aaa7bb152c9ee544f876e0ecc343544d80820fba99ec03510b2215c42d883b108a0c6c99e83dc88b310ec22c515d8112135418c915c9167110c459544b8ad603cca1054498c3e188c40e53d9a7b24132994d1b100a64ca44275447809a124c92c83f4a88b13040928110a88700d41ed53d587f24632459c8452236014c4598091091e4f52a20c04b115e0764497543f80964a2a31fc431084a18fc289543d809a0fda2b6c3990ad950ee2d185b323ce142a910c11f244150e60189143825e4be21dec09b0386017c03083bc8bf317e48a1526b89da21c69358870a86f46a40455349898a15c49a454358062508222dc56908b550ce22083f4a863009c00a80c6a3cb010c8f281f08adb15b40d4542f863a046a282c505011550b6025843d23121f0c9f3542b82424eb2a14c3070789509e06f849aa84b0b641648104a2bb457408d542393ba274c25089d4a843012c21e9375a6ea019aa0fc00f25bd50764ee84ab13ad506e21683f0a8330fdc9a28456a82f053488a5415886e504e2b58454a823010c063940f804e07baa06c55908a9502e30b824aa81310b402083f0a80f110c4595405887a1152a01c4cb247950060ac91889557128455553ff841e01aa9fec5e9147538f60a480c49bf713fc366873a8daf14d41c4875e8b2f165c6f98dfb0b2a37f22cbc5970b32166c73245979c7a165c71d42f98dae0be406787d2a7f701e430b8402a7f3011c1f853eb84b64faa9fbc04b26e601a29fad03d27e7096c7fe53f184b63a929f7c25322b63fb29f6c14706b94fae12b8f82a7d31bdc22a53e7806a019a049c43d0125232e02588cb01254f960a393e38e62) (ReplayFast.packedGroup 6 0x2d6aa99c845245554c607c80a701d5234e2ac88d2a39300fc11f91c8aa5f0ae471e412589820494275552d84f205fc88a552ba7ae215aa94c4cb0a25549e0a884c30a495496054813d16b5548e2658118a99b1344a6647138e2610aaa8fc50f21d204c42a7871f15914bf626592fc834b0e4c0d2550d810e016401f88e2a5e7079c9795271802649c2a6dc239056e07aa9ffc2571ef505f602f817ca67b130409484eca65f1b8437281710a894ace15c814324e949e61ff88eca4eb0ecc1b0526d80c24852907c4310c7e19228f2c43b08b5468e8d18f8482df09c40b78098a3530ecc1df9002a347095c800512781fa47627b4c54b0ac63da2880c059007a39c61fd807e99ef11049da4cf3886e013499e4ce98f4a5032671c4c31029334e15c91e503d603b49ff4cad8f760c6c3db8845087e47ac2f5943c992701349154c7b898212f47714c5f889a01649974c5980b200f48934c538aca15648174c0985560a9c08d40e181c2036c5ad4bd19e1204a47384bab808607ac0f8820f004e2d6c06480ed08de01ac90f944294db15642b7910082eb026c0ba9214853711340bd809a821f043c14d8baa915308fc03d4781815204f43c047b381521e0602182b901910a6e454829b18a50f7e26a928885370f7c14d859300721e042188739028e1ecc53688c8977701647594a6d8872317a3c0c29b0b260f7c01c83dd107a216c3c08bcb2a1a31623c0d2ad18f631621efc8a9195a0a6c62987390862164c3c0803917760f7c95980390116047c2c982510e7210c41ee883d10b611742a38511098e13142648a6d0242115c21c8c0887bf164c39c84310072050426594f50a2211bc2a384d307bd2eee5fa8c9317762f42649cbf500720504a7a846f07be223441e8c9310b65032656c29b0b2600e49598c59278e2fba61cc17b29f50a6e14d88a98f0230e214dc03911520a6c2188739028e1924212863f0a2211bc2a38c53191f0f6c269c6f708b90a6e4548c530f0200e40a1829b09a6323c02182b903e2009c064846f07b620e43ea8c5924da2f2a647cc8f2a1a09445e24c8f84a23092269cbd12a1a323a14dc143010e1e0401c8165250a4ab405494c10842104c21284d509a6192439a834d195a0a6c1288b7f182e1aac02181cb274a00b2656cc8f192610e49d948a9915210c439c86490c5218ac21281490c7e0a6c96a848116fe1aaa454c8a918a52f0e2098bb3884a1922454cc592a1a32b45e18bb311524f1a663d3c7025e22a63dc885911524d3a656c13d111a2fbc9e387b910b231ee9ee8c5e989b21649ee4c399872094c61f4b878dd212e23c0c7810ce231cc62982a3054200e41e6939510b200345c3804d189930562268171013d300622680a085670acc0f5441d881e10743244bfb8da60b025f6c80d24e92f8e42d93dc97bf16042884bd78dca039c1714bbf8b3254525ddc1211f112ece097812117c52ea63d087ae974f10c439c81470f65214e4298856974b11149074b7b81f247623c0ccd316f61e0401c8ba518a64e5442c87b9011630fc093812d1796225c5f74ba5a98a31ca5c0c0390f4a22825bdc6710f021ce45bd843100722e048d48648970310c421291a296f719c46394781821e00e43c08c590cf619c433e8b7b176631cc5dd813326864e525bdd50d010e01645d384350832106c2268b7b17022f7c6748cf7198e338c94280a9007a15342e5857f005a171452b4b81aa1a00e49ca88590f7220ec04593c707b604cc2378bd72a122fea5bdccf3195a04cc3e0482b87f64bfa3c0c10f18b219ec3c08bbf16f616642c98ba88f0349e462c867d0ce2543401c8ba7086a10742268b810f0219242c9882b174a0ecc09c81650af207025d2cba5180204bc7c44ba5807254523c0c44d083619f439a878117492ef6a6d8856974b2f2c6298c7b18be4a142b187470afe29725c0d50d05362e046798bed027a48343e0812f18292deea868ba500722dec5dd84d1177a4eee1ee86f727b946a62c991a8a4f3103c62c8ba719a7043c5d54ba999a62ea25d3d50d00b2026c8a2838505362f2c5bf93ba96f7543414d8b7b174a04f4054811b27723e2418a812f240249e45d3534d88824d3229cc7690a7151ae09b946a8f9304943e4530b887e4c2a5a6d187169952ee35b94ba86571dcc1955447887e511a994c4432651543e21b934ea71310ec9c4525d807649728b9c2ed22e500468a080108ea715d43a951b1888646c29f7c32527dd2c8612a8b20aa1709548ad53b9807a4ee28f6c25b23d9530e01d92628fa30a8c3e840a585460292a58c37b2985514e01e9452a8ab0bb4a5853e5807e515228ac4430a2918163638604a74715dc9f2489f889e4e8a0b4c169113d52be226817f070e02829b5c353295d2e4606f91848baf18b42eb475d8dca1d72186c6c50619043e087859300722df4629410f821e547c39c84310c924dac1e680390c4e2e429b5d51f26d6189c6398425021e1ce421891a398a64e5442c87b910764eb48dd811f23454dae0878739086200e432485930ce246a6639951518a5334e11d8c9f857207aa5c8cc731722327a666c5470a21327ea878c389723014c6264b7d887a2322536c29b178a2df4a2842bb8d560aec0f84a338e8e25ee5358a330ee629b2464c7a508ad043ea8f810f189920aea8a8bde8f4b1bdc1ee410f821e)) (q (ReplayFast.packedGroup 6 0x540644fd78f621f14457463590760f742c98c9e810b09647eb84db010a18d412d82590072091cad795c507660a6412f8f7b27b6570442c814d0f72022c08f95c2ab8b00e47fb94ff1f3556be123825b04b256bc1d981470532097c7bd95c1029a570e07e81baab5f400c7fb834908de344601e95ae810b021468855c1887a4f6c9ab8094810b08f47eb8085007e096c01c8ff727b621643dc883b01160f6c08f846f23ed56eeab7945a810b08f464f80fd0c160212ad7c14523ed563612d8e04a9fb03f40424fd79a22091c07e803d00f609646f6801d01fa021430594a69f93051406080c3255e0b2417e81c5037615cc27984fd0316114438a4d1184b234447e486359ef609646a480390c6a083ca314fc9ab62344612d823d1a223f247fb83b30532050c15c945b18aa315c1ab802703920dfca7e4fc9847a096c01c863527b6216441d83dd0b2632be64f8d628c6b10f412d82590bce00e45af825f053219d41d993db0f52216442f885710b620ec44d911b06360f7445786352b4a32ba688ce0b0072096c11e85970b260f7441e885b272a19d470a4597993e381226dc67f0cee344426d825904b63dec01c83cd087a4f6c9ec885910ae3e747eb87b910764f5c04583db08de13749d18fc889b7344433b867f0c6600e41eb83cd0b2e0f744208839107a1e3442d825904b637fc6fb8df10c3e136c22c863b1bf2151c38c8163028e143c05d92749a23344433f83d7277f03f411d924d87f6020a7dfd3d91f0136ee01e80fd18ae31549df8e9c9a2319fc6888dbb2b5e3efc33b958d00720f74420878d10720f3402582591f12096c7e1924d0c3e11247dd881509be18eaad7cdbb1a2219fc8138d69007216541ee88430f6a20e488d804b00ce4b1c12d80ed023e3fdc0258677077e56bc3c892b2ab5f06fc0a695af012136ee7058d118cfe00e4add843d27b236ec12c8d590cee34426ddd5bb0cfe074433b825b007210f49ec83cd1a2236ec6c5861f27b621643dc883b102e022c1ed84dd08de4e8c6d74d11807210f49ec93db0f52216442f885710b620ec44d911b06360f7445786352b4a3442adfc7b92b7b21649ed55bb8cfe00e4add867704b656f482683db1c6211bc9d155bb8cfe00e4add8841108620f43c68c8110b6022c7088e0d0b2a4f6422e840909ca18eaaded5131c29136e30f845909b64f5aaddc039209a349491a8e54ab7309647bc55b7886e53aaadac2591a9156ce23793b1a762115a3e3c7c7109246c2ad8c2591bd956be224902aab5b11d4811524d8aee0efc7fb8fc3028e1cc49d19275089211bc05d83db249a06fa429d3950876214a047c14d04be023aad5c14d037d56a63dc883b2441472e097871b2395569636c86db0ca9558626581410a21549615c9524a9d30134a745529827e54a24dbc9b72ac23fb2acfc39d23f95586acf95a5136e558422b95591fc556964db95a511e5569e44b8e84ab4b26dc1eb95a524a23582ad2d59f136e00e4ad2856b2ac21154381885908de1ee404581212a161e0474a55a5936e3c4aacfc9b71fc9563612c8d5288cb54c424b869508ca38f4a298143058126de4db930384aa40a28faccf7009a47d2943c1491c794426207841b089a4864acf8512a1c7127c98149b784aa561c4db825304aa4a1c01c83d721c6442442c885b10760c6c1ee91bb0b2611bc9288d7119a63ffa871d2bb1ae2438c22b955920394a1e12a864b250e0164081958ca50f35c4943901cab47016408192b8936f09544db55a18292143aacfc7310b014f8e09381211e793d2e0a493e2936f561c4db82530072022c7a5901d086e3c8c7528fff0ad61e0423787029e97048479149b78f7221644db88a11e9556762ca959b807253caa91c13b2a4556660a2850ea86f0484a1b92eeab2f0e640d4559587aa072c0164fbf8b3616547df52ef82424bbaac1c43b2b05564e01c93d8a50f2e04450925303b24a1aac8c1470a1d51261288fb48c431884a24558f85fa0b8aac6cc6d18e24ae2ac5c5952a2944269ca845708724422ac4cb810b2607b2ac3c2511f053396055848c901b05c46738ce51019561622681710141560e30f8656ab0300d4aae557f8136006c06082fd037555f69ef9345254d55ee1eb957980b20fec75955778dca1b8429f485390a647fa095c71f025613b2454c85b27bd040e01f8103115155d61bc83c2a4a300fc02c80fd24a155ce1c88f58aae3119412280c0aadf009c5ad556d8c3e110440a556b8c3e110440b55698f3a0f1aab3c493092e2602ab2c37d0ebd5046033806901da083ca085563a7663f9aab0c4371fc5557e23a9076a50f013421b803510b2215c42d8cf31076211418d944307ba50f49438068aabb11d42ae8c8eaab72284aacc8591076510c42d831b10ae211421b93b509464f9aaabc83b2469555601a84372765554e01a81f299c73dfc7c28e830872338aaa8c1cb0b21505e0249416a677131499d554f8ae2142aaa6cd6d111a34aa1ecc59307b1552e064802703e1552623a8db0910b161444285d4aa8f00d49bc55459076510aa9ac1012a69550e26093d6a4a301f492883faaa83172c78c553f867645ca57fcaff0d0554f615582a5018d438e21d843721c538f601e80f9014e030a15ac101056a38f2a9dc23f045e0b8aa9cc4890d5554de09e811a99c7187c6715535856e) (q (ReplayFast.packedGroup 6 0x96402f954d04b232bc99f81211bda3dec7bc8e83087a53ec0a6932d0ad64e02aa6cefd1bda3dec7be9523a996525e1ce93c6a67f096401c808b0f72216499f93db29554cfe6fb88a11be94b4612d8d62a58f0384082522987ba0f6c2c9846f23ab010c15c81492a95466e12c8efc9f6753ec97e92d12a5133a6152958e97f300e464f82b928b6164c01383dd16b6210c07687b524492d2611e8baf175a38146e28e0d0b2e4bf45fc87b28f1b475404546358f1a35a4674913f10861ed43c686350c660f5c963811f04b63fdc5a4812129564944107806b01da549474e4ce98f1a18d4813478d8c6a1e3402f80391ade1654826883d10b64f6c69d8ce9258e047c090954d1a391e3631a863300720f5c12d8fb3233646a43c692290b2a44fc9638ce9108620f408f81210f6a216c22e819d00d6083c9288ffb111a3a5a928c0430572327ca2d80270396454c0645229a336551c80d51c3911a3a8a8d4c0392895466e02f8f210b2a21065c08f188f1b00e47028e110b2a44fc9ec92c7108220f4204811f0f1a216c31d897d05721c6470b9045876a0d827d9c6351f6540fe08f811a9f673ecc657825900723e042ca92c719d2047c0908f7f111a3a0a7d9c25900723e046f6843d27b12fe624084890b420c6435546358c6a35a431a8bf9047a52aa5fcc6352956096c7fb8039202a0134021945b0572327c013859307ba3e24421811f0f6a2fe40604853908a1eda31ac63504b2352411e82591a92214c6b34d5f8b262e02671c2751e4918d612d8ce3047a357c31a95470cea407a31ac039272a525c42c86351fe9357e02f8d5f0cea3c926afc05f292e3c626a9cce92075338e65795472b7132be12c805f1df931f6a7d8e82985310f442c885710b61ee488d831b23fa46240c792249693017c78d48539702164c3afc25b195d02163a291cd0eda1dbc52c405f810a0f5c02f80590ebe214c11d803f1ce1214e042805f00b2214c04c816b0ebe05bca62863304b230645a48299077e1a025a4c20f116a30dc610959d1851214e042805f10a61d7c1eb882a90a7021402f94c50ebe09bc02c816f05264aec02c8039079a096444991ed1f02306c60c8f7b0c3e413488c843b107201ec40a8ce3002612ec0b2919a8ebf02145a4805e86d704e40dd405f86d619dc042836b00be027412c8f8718fa31fc99f43a38266049c770436b86d6017c6b990450cfe40ac81f913f107a216c450901e86d7017c12c825b06d6214c3af83a31ac6359c7d9880a8ebf096c7fe8d6f2036409c3af880a90a746a414c867f041e08f46af8fc524a63ee21b5c05f050a097c6a9803907ae0ffc1b5859507ba210444d83a31ace35a42e59582874700e42ca83dd107a216c41c8845272a324c80a436b8c3e096c12c818d1ffa35bc820902720360edc4299253245228942e8836b0745354e02f867f1aea40b4a4b902080bf354c042825900be027462b8f7b18aa4cfa02fc05f0ec618cc3404d53810a017c6a987630c6609648e194c50d01470e1eb8405238635cc04e8b8b1a922e2499f51c38ec61a0413a9111239e305402491c30aae10e451b945f0366083c14c51c3a06e4064679ccf311413ece2ca820f2b35354e02f87630c662e963258680912709647c2475f841e494a02fc0851692017c3af8675203e56dc815475f87ae017c5d283fd010a1c6c26c87631126164c3af85791aa5224e01c83dd112656c25d2c05f04b22e926a9c55f146d2e967bc95b71ef5202e1d982988ebf08f4007936880bf19d4042880b07ae4944042880b047a096c01c805f205640d48008c7518f215a41d98c8f053211bc137827122da54ba02fc80b00be35ac80b94972045017e30f823d04b61d8c042803900be218c3af83dd108220f444d885b1aa62e9412f829907663fdc6b6c55708a51d7e11e80850ec6017c1eb83fd0b26003c0b7875f2386354e80c8d6d292e409202fc57300bd202e33a808510162d261239126901709645a4880b1aaa3eeca4b8fb096933f0c6ae8fb72ab225ca405c3d7010a0ff412d82590ec62d242b9880b1a9a57346ab480b84b2354c3a3880b02ca548c3b08a409017354c1e6880b292e53547458847098655aa6a9cfbd292e3eca5a4c3d7010a0ff412d82590ec6017cae58d571aa635342ab8747028e2d345a455cd828e2d348e155cb84b609643b183cd028a225c40594971fee3ef45a687470aa62d22a4bd5592729202e7d98faf1d12130ca95405fa6d220d40b884c5089a305402f849b0a8209c4a4b439b90160e6aae4c44710293efe00e801500f937ee350873a89b708ec00792aa810b021401c825b2b92136c9f9859507ba20f442d93db1fed21fe904922289b757247df80390766050c15c84db0b2a0f7441c8843107a446c3da885b27b6023c6b4804301fa08ec43f922289b757247df808509b600e46fd83dd107a216c9ed902685070dfc1414dfb8766050c15c8357054e49d438680430c66164c0f581f1045a31a40138b5b019245b46fd83810381572612d8e05007202147df8e110b2a0f74420878d02860ae493a87190c761024ac98e0aab63187c31d408f8096489449780ed041e06ec0478298a6e7012c9b94fbf810a3efcad855c7897a13a27dfcfbf295557163bb8a609f7f00e421e82591f7d54aea959394ab87446c18d88aeab770ae4add55af804e) (ReplayFast.packedGroup 6 0x4b542898725259d379626281452a05319e09781331bb92ede0a183b303892ea65db8bb90d552d2621b935a96871094289487f8876398226dc0fd10fe4ef2230c297038906762cb8d70811f023c6f28de7033a118401c8f890116164c3dc84db10b2409c5a48f2088c304b411d83d718163c820cec19d1bca2ea4047825708c204b45a14461821e00e404587b70f76446c18d8d6f204e319c2304b439bca023c1928347024e04cc790811f07ae3a8c81892fd0996487495680ad070240dc24e8405111e406c2498b429bcf379404782571f01379633d8ba9811e0c945d493f498df1c742784ba9811e165c01c8ba918de04b4a99808b0f72546c8144c6f8b2e095c63785971f06379426d8f229bcb165c01c85930c160f74a7e883d2b163d52637cde71bfa31aea7e860b09b52ea65d495330b2e00e47c4808b0f6e1eec88d831b205235c46358c6f087a51025d4c08f0b2e049c0998e130b2e35c42cb804b205240cc9f8843d29f62ea49ed4dbd888e4dca6d2c1210f19350e0908eee9a4b02a409b80c09a1720ec9414d09825239ca5becf5f025239fa269cb67243e48d2047c19d011e134c7fe95bf204e00e46848b7d2a4640c25bec039199a164c5be4d09823e303a269c67b09a5303e9c0808a97f30d3406444d38b2e40a42cb803909a62fe404587b910b2532c8194bf98b2e04bc81944d38b2e00e426992d92039134ea8c859710ae446c75294fb029a4cb480e408f833a023c2698ffd17f2409a606c4c102520f349d7919f0f6e11bc3ea92f10185302e07e924c97f33c840a180fd076606ec0e2814d0a8e501442b911b265a406a269c4d31fee10f433d8ff7048e00f42cb80391e7a03f403d90950036006400e801f00b64ecc84d86752b123f22269c2470b2e134c33d803d1eaa33bc678814301fa0ecc14c807b0376006c02e805b070a4ee417144d38cf6134a37bc6f72809134e99f8247023e134c3d9c5971e45134e07e83b303760a640a6825f2b810a0e2d58c9e833b566c70840d389a60f72047c19d011e0a0c813933f01a635ba141ce11033b067404740d3887a00e461480d308a906762cb959b033a19ec814419d8cf6165c8d48d7081a7064c0ce9372811f023c7fe808f0cf6165c7ff408f8072023c0e882b901a60a0c6f28f531a863034605843d1fae1ee441d808b07ba047c2c98baa85070ae42cb803902864acc141872f0e721ecc692864317551ece6078da521d22fe4609820f0f624bd441d812907b63b9423787b2981f050c15c8039181e164c1ee8843107a1ed442d94051b7a304e01c8bf9041e2d9a607cbab29fe36ba141c1d1007236e46848d0b21ee39945d5843d0b264cac7eb40d3857207442cb8039047a07ac2c985ab07ba20e4421883d22361ed442d80d30506304c6a28f55181e118621e88ae85070ae4021823d03d207240a1880b07660d5c33a828281a7165c2308e50811f00e40698e112b960f747c4883d10b6023c9ed8f52811f210c3da88392236047c01c83b32b1e023c6d255aba44a10f4a02809101da151cad555cbab96409a6decdaf0ac636f2ae5cd6f00723e040ec9462999b1ce421895b125c210942378ccd191d56fe2cb903cab631ce4218864881a7034cacd867b00720f7441e885b0b2e56c49ed8f54ab6300e41ee88430f6a20e488d859702860ecc047958f1b4d567634e848cab1f20f4ac5c85b27b52f8e9568e0e88c319d49ca8e6a81a7566c069867b0b2e00e4230843d01161ee45f1958e81a7566c33d80d2975305349ac40d38b2e3c8cac581d903ae165c01c8ba9205235c426c843d01a5566e33d9532ab1f30bc6158fd71ab511867e08da703b24bd2069c3cd0096034c03487b11076003423083daab17165c7c155338b2e384a5f1c1d925ea35c25d4cf8303b240cc8148d710252012c7528069255a0c6c5f190388fb7446c79c40d3809601a43d8800d27ee2ea40698135014a1f6a99cc14d2671149e22484c302b2149a5d4c04b27ee01a40848ba8a5c31ce4907504d82ae4cb27ced53310712d26a8c8e10905700f403f92e10105165e2cb8b490c6a00e41eb825904b63fdc82694c510563e74ac58fa0a09b096c2cb8b490072563c37b904cab1f096c9ed8e04a09b41347fe53c7893e501a2cbcb4904b63fdc12d863516924f1c42c93950b2e53148004597ab364f1c42c87c504b6563c31a82471692165c7c48e051fea50140c9932ca78f566c31a958f007e091caa6825b169200e43dc883b278e022c1ee83db023e04842c9846f29b607b49388e3d0392311474b8ff905c6132c98f459784b6164c9ed8596a5070f741ed859308de4a0aacdc25b1692017c78a558f969247b2989c1492211317e62f844d059a0b2498953818f72546a657c13d24392d2631a8b4907ae32bc4158caf0c6a4e045a4554d854a0aa40f4538184764bfc3058c9e995f096431a8b49298a3e1402f8efd1832306c02c80391ef64e5442c87b910764f1c04583db1efa047c090846f1d060ad48848174969318d4657823b0c660f5c64f859327023e245a4811f24a12d2631a823b28b600e464f859307ba20f442d884319020aa401382b927ca00fc1928f89278e047c09080c127722d2407c95192046315c74e82e3062a4bf29c0c0390c6a32bc11d8c9f0b260f7441e885b00be37649ed8f1aa67f00e4adf808a995f))))) (q (q (q (ReplayFast.packedGroup 6 0x22d41fd8c58a13f016414d8293201a3c5c8059007048e15ac24991d916f6504c07681011f6a216c90a8a4d10aa15ec25a813f177e11bc884509b8926293a4e1c4a9138522a695a8849909222a27ebc2591eed3ed606f849c977f3fcc12b8f7690ef021c138870a8247124c0a895270986048c43a88770fae21247eb811082fb11340be403b80762efa7cfd51322753e7634d85c09edf00fcaa644538ade114a7b5c59929e53d9e04388e3015247a4016869b039d3d7e184889c9a8715549e14d09825e350a445c12f1a110f168c2850c85270f1489383d711160a4a7aad2cf1f010dae0b2836a9aa70efc2bb81c4878b354c1e2827104de0a4c2cb83d707f631c463682471e972dec98a4f3d824204bc74f4efb80721ee441d808b07ba0f6c08f924c9ddf234c22a4e7f8836025c08e43c585260f5c44583c4886b525ca8743c59aa601648a2844d0836103c21a80990526165c1eb82991e4639fc98283fb060e182c33f8c9f078939fe2cb8a8d1cfe0ed422b87c110b204bc2c087b9107648848194d5385260f5c937488b848e0fea149c0591d66222c1498efa98b303e403e488b98b24bfc2cb803907ae0164a629145013211347778f3d2202083c1218233049e222c5048a3b1e96354c01e93c9093a28d47aa8fd509263eda7aad5150ca6164c520867d230e10726a9c039177e16646a94f4ba0363c16634903718ca15ac24991e926163a8a445cf21007a222c9e48f051e163c3c24e8b3e9e7b531462c8059228a113404c83d7204e4404127803d2792127480a902b167e4092777c44d086a00e47778e7f0ad628dc22a87030af6216423787b90116047c0969109213e3e7c9f490a29df731641eb91009ddf3dac7aa8f0d1ede3d9c2a893e8911700e42cc8f252a82222a39bc7392ac11ca639487369d8b56e480e4e7fa95640a2536c56514d939462b390e68d471a643514a8da3da2a326f0c14305720d5a633cc671bc204b47174dbb890202ac0614c0d857230326d8cd3b025e35aa447c0a9011210c426594fb25fa0e0444787150a2219f4299c5330b01363621891629a6f00e412b8bbf1b1d342e88d92c4981b010c6064cd399a6049c0998eee99a73b14094909a99574f8c762812d1cfd2eae99b811a970f15a45c34ab9a8ee410a546d3eb1ffd27167ce83dc88b72a3455c85ed157508e62249372845b08e411682e28797116c1e58043011e179c2cb89c504762eac7c48593294e003c0f581cb039201ec2f080b5186327242f589da9757010c11d954d07ae047c97893e3195230c46558ec525fa53ec1c0831d0d221a7c2dd94db294e003c0e482e301f2488a4e2c45b2a6627145d548c7829e231ca224bab8b2e35c401c808b0f760c6c2cb804b23a23c8a4e2c08f0bce54cc1e5845b138a165c6098bab195332a409681331ebd32a679e812f2135304e6a2812d1b192eae2cb845b27c6047c1e595331756304a618c12d1e45304e7fb812d1ea92eae0258039087a46a473f94fb029a4fdc9b98091041e03b468587c4938b165c01c83cd138a2eac7c4808b233e164c3dd846f0636334caa44bab8572010c2cb8039023e2eac60987b1107630361ee83db0b2611bcaa54bab9a8a04bc6d849c58572165c01c83d7029248a49288843041e08e464087b516ce022c6a281211a6e53ec963952488b70f2c04785e707ae4efc047953308b60f2a37bd27122a9116e22d85972051116e01c845b29fe134e2cb903288b705142f383d7080a27442f383d7080a165c6b88145087a134c2cb803900961bdc2c983dd107220f4728911b10b60efc048845b029a400ca7d81271df51bde0a285e717560c0c51e8a390bde518a269c5e70b2e00e41eb814325e2494410786f7138a369c26990ea938b050c2cb80392452210c3da8c131b4d1bde1eb85e702864bc415c83b30b2e00e437b89c529fe36c24e2ce5125422eaa37bc3d70bce050c97892b30e6210f41d981430b2e00e437b859307ba20f4728885b08b6370237bc2b9175647546e0846f06910f2e1e58597181a27121e5c597011e54cc1e586f72052530c41e885b0b2e50142b58f228def165ca9983cb00720f3478686f70116467c3dc846f10b23f04a9194051f96151c2b78f4b1fb51bde2cb83cb1e1a54cc09781211f963a3c7e094fb029a3c342b5940510ae446c9968fb4879754cc04785970dee0f2c60685971f3e3ed409992be981b095c7ff43cb8b2e0f2c08f81451f1216647e543cb981a03f401e85e70b2e00e41eb8c3104ae32ac65483cb213530c607e803d0bce0f5c6188c2d1f960f2e60593bd07960712606c597138a50fc12b8d8c938b165c9f58f9e8def54cc047859700720f340a183b3265600f407e81bb029a1bdc4e28c0d1f12467c2cc846f2a123a3a4e2c0390b2e1bdc09494ff0766050c07e8dbb03751bde07e8bb70286151c07e803d0bce0f5c60583cb1f9643ac37b94c28797151c2f383d7079615cc2bb9147138a20f442d94051f8243ec2cc86e914c127161ed94c308de3f6c06186e90eba27142518a50a65754cc04785971ae2165ca1f8f82a5e308ec92852cf84ae3ff2941c3dd07b649362c9846f241d487e9ff8ff6a12b10dc22a4fd7800e4a9a103c70b040e0b8a7e4ce0504ae37b2732cd6304ae3522728c04b1072210c41e911b0f6a216cad54805911220141354de78862) (ReplayFast.packedGroup 6 0x48442db902705263dea779c5a923e650e48114e7f812e3bcc7828f651026409c73f90229ecb40a414194aa9e97025c4094f059fee04b497d4ef381e2401a320c42f07a2052439c91f1090e47cc3208eef8836144a433c0c9004e516a2e8c0310572010c02691eb00ce083c076840d9176516a141c23d0b62327a0bad1f123e616c420140f1aa8e219c1eb81751de60f5c04b86351fa20c9401a804d08820a1439c8efb0f62211c4978067192650f407885d1081a4e620bac04d1dde0a0c81381751ec93bbe02680971e0a3d9c7a54867aa8e3bba42ec77f10ce2172777c035009a11041e78097050a3fdc31a812d233e4eb47c487b70f761af4422831b192650f449780670ba2173c0788eef10f53f462068fc09de753847794f67a6fa46747b24283847a0a0a7b2c2b9006a0f741ed8c0d0b2611bc08f941123c64eb27a5c63521d53c1601a922910861ed4aa94ef3881a3eea777c3d708193bae9e78c4c9d831b6ca1e4e818806338a73fcc9310a64df2671c047085a0fb265fc7391df532d6018937698ff100c8ef473788621cda0ebc1d70f41317e26394f890932124a6a4c59898a553a5bdc441092653543a38b65909621e4291440d881a234c814867b0526409a469c0971ad121de0bd94cc852700cc14944b5812e3522232c0a92a6d10362cb9006852708748954233879e12f40d3c40d29a905e604b8d6482eb4994649416f8b1618c204bc16f012e11920b7c16f012e05d20b7c1a702f2021c02c81ab02de025ca628f250ad612d462f8ea7278640ea0bcc097046505be04b8059298a021c0b781ab1eae317c04b94c521e61554249930b096a3ba20b7c0970526531485a409782f2314404b9305047605bc0bc887718e2016404b817902de53c462b823b298a18cc9ca885f113631a42e5958304b6097c3408299076a31120b7c16f02f305e40d3c09700b24aaa0bcc09702f2021c02c81ab04764c1462f80f9096a2d9404c818506f60a620bcc097047600fcaa681790526317c805417982f20a4c78b8097260a03b411d80590ab2503443087eb16ca02640a681a707160a620bcd01502f2234c043805903563bca5b2c09704764402469c179052632d462f90ae90ef49dc2db80bb03d505e60bc8f1a896b025c982810101f2021c02c81ab07a200fc986417990ee025c0bc930501da4ad4249855510964c2c43284b508de49dc04b8e9d2052096c3c08ff690ef05e402c94f1204d090e2f383fa82f30a4c79f82930aaa124c04b930b1d9632d411d803f00b2021c1219145013210640bc8f4b015248ca121c293196a316204bc09704861196a628c788487025c62880971836090c04b85cb0dbe1b8c532825918e219f43748c7e8487016412194f118d2025a121c09702df0a4c625409785260164a628087012e05bc0d58cbe82df05bc04b8175a98a407a0b7cc5f012e531481d817508ca531462f886302de025c24982431d02338c261855100b202640a6852510f21f6642e93de8487124c2a894c526163a9a0bac46500b2090c62f816f1cfe47640808fb502ea427c2bd855128dd1196a62809720550a6e3dc88592829090e04b8233852653148084097852601640438097189206ae1e8804111c5025e0b7809718be40640b780970356090c78c8e9b0466000c97787d910ba4e52121c16f012e4052119c12101161ee442c940c835705bc62f803d00b2531404380a903560f44a78802d0b8a39fc8ec8b7b01da040490a88770836427c04c857b029a405478c844511a644247778a0d10c2194c3f58a5d03461d8481f41ab852640120b7cc5f007a01640b79127241a22d412181ab08c9025e04b823318be3c7a119cc5f08820a6c02c8f6729e2025c5b28f05272a216442b87b9108a48ac000808b024204bc0968eeb04663b02782c0971de7317c8124b659eca43bc7e88ef30ad600dc09085048467121c15a8b64812f3d9c782809711523c6a04bcf6705363c1402c94f107a2025c28b803d00b25314043857b227608cc127909b014e00b40e786a5092e428a84dd13b0a2e0164a6288b5093a09c484d8098a277145c02c94c523b22dec7da913b2137145c2bd818521460b5c2f140979ece0a6c78285cb0a2e0164a7894c5090e47cca33809704862d945fd9453093a426a04bc05923b22dec0809215012e44ee04c910184de09c47a54097830a0dec04b82989e0b0164a788f210a2e0164a7883d1007a021c81385591eaa44ec121823316ca4404053802d039e1a9424b8f052a61440628b849d22012d9602c848702922d9471e9214a277145c02c91d916f604047da921516ca15eca374b65890e4c4a14dcf6700b200f405483d1010e00b473f91d902022dec90a94f1298a171414d8b65213e40dc2e58f1f0af640944698a5696cb0164a7894c507a200f404380a9005a171414d8e7f23b22dec0808fb5242a427c2bd91010b96428c4548f4f092615245b250a38b96428a884c55914ad428e2aa90a2a2033c842bd9471204d427e207848726263eca73fc233048600f402c8087015247a40ba80990832106c73f8271005a48740e7813d0d3e0c727b3c03d0526016462c914501321064226909f0bce440412182331ece442284fc05918b245142268293213e442678b900b200e3a642ac93c2a13f110484f50a389262d9262cc03d00b209bc1388f4b048e)) (q (ReplayFast.packedGroup 6 0x12ca644bcd8d8e065a5d6c62720212e869c694f6854f06ac017825b054e3102163c7d7022106ae16381ab18912e7634b86a9054a0aac24680c8971310f479c46a7807a44d2163c2c71712310463682c7007200bc353808b0f7221649ca867118e92e2601782a782860a9a353c12702662f3447f8c5a869f1ce4ac842c7869e31b40d58b9d0d4e0b1c2d58c648d4f2e745d0820f171200d4a308c4e858f0b4c16385e7049a1a9c5ce8ba185520a9402181ee8d4f0b4c16385e7049a1a9c34b82a9054a170402181e8869f00f41a748ff827634ca1abc62708624e5a1a7c1ab005e1a5c35482a5055603f4060953d028a123216ac097136d0a9e15382a507660d5a0d5cc6d008a0b546328045175a06ac6138c3303a22e2402591390636216c9ca8ba085ab19ec61341ab808a06ac5ee88ff183106ae5ee8045184e00bc34b92c3058e30b437a8bad011a06ac16982d11d920ecc8bd41ab8d520b5424d807300f20d3c0d54c2da58610bc02286a70d2e0b4c16382a7054a463461385e114761bd451e85ed13f23b2414b864306b12eb665e8c2d175923fe96186a705a616dc93b91df18c201cc30c85e10356240c47f85e911f530b664b8c2c984f309c5ce4c9798122e72630c2a9054a16dc0f74c2d992e31841288c2c98c301145f282d3058e0aa41528c60997b01146368c33005e0a9c1528ec90766050c1ab4c33984e30625d0c671174230cca678d0e9823158c2784b9f854e0aac0b2813902292e7661d82511831047610a91ea805f2e74667811d005e0a144db8cbd17ca2e7c6088cb519b5333e12a802e910f221c4074c6183e207a42d8824c97cb021c6c34b9d805e2e741298c40907f101c41f4b9d805e0a145f2811f05520a941288c191812312401c93ad0f7620f45ce4c0f898a144a604c047184d2e0e2d591da823b2eb45f88c4f087a0a9c155805308ae215c88d92db012204745c14be585a20b1c15382a506ae0d7c39783c897bb31b49618c6497370884a304b838122053c5e6402f98762e0c5f8802f17362eb25edc859276e215a5cdccbb18da09645c48b9b183104760a6811d09a231823eac7d5118f215ca65402f97e22e0c61d802f175a231c0908b9b183200dc60748c78242053c9258b888fab446c3ea88c6805f2fc45c1802e978f0b4416a82a70556045499b8c08805f0a9c01792fd179900be5f28bad005e333ca8c932910ae4ce45ee402f887a532c097885910ae1ee488d808b000200bc01b92db012205345ed8bc7184f0aa415285b703e12f1e1538bc7299a309a65dc03128952f965d6952318b52f6e15382ab029a053c0ab8bdb1ab232ea5eec2a705562f946ac8cfa973b0f742c98d50973708ec7b74b9390761ed49304b8397e230ec6cc8d9b012e0a9c5ee8b9d172621dc21b8b830242011416382d50ad6041422a953d10b211bc243886b26e22e6a5eeccb507a2021c02288e300920a9c66a803110ee36945ee4cb5886e32d26cdcc3b1892366caa38c4e9d93095c6204db18e3e296a6cccc3b1b3236c23c6c031286e0484003878c9b630b4416a8517030a444462780f118e9366661d80971b322e226cdc097171136666cc8c5b08724dfa6ccc2a725f9361e02c81aa9ab3134408e4d51808607c2699c4cb1811333606183010191224631a8f051aa210ec04b8d591b3622446cc812f04b64d3c6c3885910ae51643dc8d331b62022a448c43b012e0a142628457112233326cdcd590876025c9bf909e9ab3025c851843b26fe165c8538c39207e3b226a8cf050c6a187c04b828521362e4c5ca8d9b281a21643dc814b04b2354487691011b3204bc6ac93cea20347cc8c585a723ce3332876c0972136428e2cb8d90a13710ec04b937f2136427e80b843b0c3e121c8f9842d0b26115c12c88590f72052c8fe863b02421c64a9481751d11426e2cb9004a07f115c090959e9ecb00249eb4f058c6a40526dcc6e90efd0c6605483192a6d36c600295429ab30014045454fa1da153c87a475f8b62338a31ac09701e234ec07886351ab21d7a6c5c31b0ba118d631a80f11b160a0c8cd888e9b17223c12d8f148c6b03c43af86351ab34e4c79046358c6a03c4447c67b1e4518d607880970c6a3c5a3afcf1b01e3223c0788441012e0a14782875f1b16204c6ac939510b2215c3dc8845245600046d8808a9ab336bc6dc812f269e10bc42c92110f7216dc04580371ab1362e1e7939510b2215c3dc814b2ad6211425d8ccd1ad604bc0458001245635ba666c61f23e2121c8f9842d0b2618ec12d8719199a3cda3afc0970ebe34de33d8d708ebf09646a485b1047a1d7a697c4bb089a4a72666c1490a25234e01b938a911f03c444788d3012e359404b84351ad5223e07880971e0a3d944478d650882192c2cb80391a5e2e043e08593023e04b46668d8b1a6e3532697cdb91ab6304e2cc8b80911f010c04b8f6507fe3c14078864b1de6223ca6e8d94911f192c0218ef301e2025c2cb8039182640fc4478149199a164ca8a488f8882362c2e589870f82047c090888f1a5d40fe220812d0f81304e01c844108ae1f0442c811f18263f4641d8c0c9ecb03c433d8f651ecf025c6b84f65812e165c6b24f0581e2234a779c24f28ce17140f640f1888232d40784ecd8cf6204a73fc1211d99219e021823d0572219a078c0f1012e39fc803842f1de6) (q (ReplayFast.packedGroup 6 0x2a1e7fd825b1a092a165428ca5025a301a542c12f02662ff24a2c1af036a0c2e1bb830b243a2512185c41b08420c2a541ca83150a2afc2908aca950b147428d8ac295072a145418519150d09be030826f01313e2605880b9017626ec47b88f1292a36f624f88f4995b1a4418e4c499852275c27089d29853277c52484e314b517662ec8e7093b7094c12d907c8e8707243a149d5a5e62fea4e6c301054a0b8c0ff81fb137702e4a7348c783fe4ada407c8a1268a501a3f9c12924951c5607e909a8da300c4614465d80624762303c62f085517e626091dd267914ae2af871b26790fa698d91f287cf0874928434382b248a2185c4130e2908963a3900283cb055c6de40e980a6489491540dd995a3e2205fc0912236231a03ec1570cc501de2278059013a01f403f8c4901ba0c2a039c9dd00ee276435894b70dda27242f385e913a2276c05f858f11a2233c9fd83fb080626ec1f38073095200b407189d4817f27744e99423095e181c4dd86a5284d01de4ee88d1119e01dc4e693210bce03a405f89d3284612ac25789d7137627449fd89c90bda276c2c494271f6a17741fd84690a5619741f0842a817f27440e885e7139a0f9411289db0bda27240f280bf1376030425480a7230a2752112c3e50bf216244e593a922a6275432184a913be26ec1a19455080a203c03280790fe627240fa8287044903a64ee8077139a4c842f380e9139217b44e889db0b120fa436883e50b810fa64ee8077139a4c8407489c90bda276c2c489d10bce233c4e99423095612bc4eb89bb284e3ed42ee869508d214ac32e83fb253a16f2074c9dd00ee273499092c70bce27441f283fa817f01e4202407793ba1b4c1f492bd00ee179c96780bb016602fc07489baa59f2774963c9d3095e26ec9fd89d0a56f07ec01640e991a2233c25489d113aa0f9407485c123ef163401643e993ba078c4e483e90dda1acc95b89d287d327742f385ed13b64adc46888cf28464594071820b25e501de36989c913ba234446792bd0bce17b44e889db0b1217041f483e513a612bc4dd9423060201dc8fb8402a57b1bb435786b313be274c32189d107ca51ca95bc8d1119e02ec05989bb25e612a407489d4a54305249704e199c3254946e3483f88ea20fc9d95249886213143968d0f0a2211bc92444b38926154c2595137810e113c89b528f8aee1cb4287526fa75613c2932c565251e4d3a8f5c5971fe536be6d78f9123d635526d7d26520ea08546d75265842e08746bd4123887e048a930c3d10801497e2c681ce8a5f14bc9884233887e08ca92cc6a50d26123292bc1db1f011c564a2831d0152135438a525182b24fda3eac43d0fa9492e01c8c272353469c3dc91a92495493699693572129492e42c9094a493047c8d3416d82da05cca9d523f843a4bd2919c03124ae1452626c7b9189948b60b28968a45315449a9522780624bda912d34527b5488ea468cfaa2ab01348aa51a9a3521eda8c8c2792229455e37e8721103f207c8db42eb8bde076c1754afb83ea0a1c57d4b1585fe52b21d2c2a505fe0b8a1d0c36f22ad0b0e1d282c307412c461a1833516211ad635a919126410ce628b883286530ca419f83391629488696d93572819483610a91eb84423e028f4d3ef23393dbe2168f6e9d9310c4764519584a2325a078c18d01e13da612a88f286cb15947b4432b86ca0caa06fc30901bd1b06054931e85631b04158405b80b654c2235c44d265d038e071846a980700bc6014cef835633ba27ec4fd23291c560448714a3c71c3c21551db81524c7c34b51d9a5ce4df2488c0410b6209041f781eb01762442889c4cb008a121ca7d9113036229da8d4c845278d468628d8ffa9e0b10f4782519f879e55b2005c1290892053c00587b726f6000400187c89d533aa404b8dc8a33b542c7ff4ebba55a3aea8c6c7e102c145ee132939a8f9f115c3e79224a2c700d418d883d24be2d9a8aac43726e9452692095570f89198e22493268bf3198c2fc513b86e2452289cc255289144d60099248a2570954ac340c7979a031a894c0fd028606ea884c2551fc54406a3b92270b96187c2208656a1db056465e4b2185d208a253acb2114e9005600e801500fd429e12882551f95428e624827ca13f0a441829574a13700f4a35431989aa0c6281fc7392505379e8f38de69edf0104054813f090e4c5c5fccbf929e93c162a88455268a46c2764c72d256d36962688cae9b37162c2de4d99898a44a26c3d11b225d35663dc8c269aa305ec2a04d33825247f2688c43b2795343e218934898030164600458f840a163c2f04cfb829e4cb25fcc14901522fe497e4cdb890e344266ac03d245a03f4955823b247d333e04b808e997b111c2499259280d037e3cc86090de101de06f810508d617840388077040a00b253fc79b032d0bae3b9953e84530ab49c3822885630bac1584697815254d404486a90d2e29fc01f9201197a02ec07c82e32a7607240f7802d0da2412265ec0a914fe4af4a92848d08ce50ba354c68f2b391a5e354869709192f660948bd8992f095c7ef4c75808652ca06ec0db01ba026a632c833149a29642508a4294631d945184c61810a2972627c4c5249e468441b4c49a28a0e1404d4c41807e4b7c0404c338a6214a42154c2d8b6e011c0f64c278252022a60cc43726fd159e2b3959697bb) (ReplayFast.packedGroup 6 0x481c0e4801506e62a5c67443738dbe1b8c30d8ca686731b4c2f280b9016a02ec1f7819f045a0ce41b9909912ce52c433e8a87a3d63ffa4b3d4c11d8604a44e8437386721a3c36786c90da6179405a82bf052e08b433f867b0c3652c4a6083731cea2a1a1b9cff7200606e41d68ce9061615a447c43398d1e1b3c36486d30bca02d405886910d2a0a5c1168301054a090c5008ce9023639d455181b9035e0efc33a861b0eb60c2ca13853f161a0ce419989668237530408d81af06e60822551c68f0d9e1b4c2f2819f045a02d405d80b907de090c5008ce91cea24b40d7826f011d179636980bb0d921b3c3498297033e08b405a82bf25fa483c28781b90f3a50a416b8a87128619d42f2861a953f10545a14a8f953e0cd455e4a899cf23fda531ca6302092a1e121936c94fb0dec1be83af2325298e45a882a94bf2974526852113d9291e667900c9287250c761812d1cf9250e09381211e7524b6768812721151e1e12d900e88b72aa455a84e11559067e2f38303033d0dce20d926c84872ad419a8a9c84130dec52f419f852e082411680bb1286090c36980b5148e0dcc3c394b12982067c34f892d24ee116a4b5c0fd0809116e2f386e908b6101480180fd1cf524b605d82430da602d452383730f0e1a7c4a1819f04120c041168295052e0a944b587410dd2116c8018a01125a33a42f686e514f91a7e28791750d3e13249d3850c931b14fc5418ffa92d7179c16f82d715d64804201492d925a12ac1a38b60925b2dac19b8b2688b7116c2558ac50bda2a3a0cfc6d3016a179c11680bb0dc616249d3898d075a03f467492610616109c28686e92006460c0cf896b066624b24c6c58928520b5c2f047878412090c0f08297180e02d452380bb0f26143c3c3867d077e0ebc1b98209060202c414a8297045a041404b8071022a2bac73a818119d21b94abb8a83150d0dce52380b5045a0a544a1829701762a243a2898d14c61d8c3c98372952f0eb4a12498d841202ec2f38a470486162454b912106021b4c05880b503ce250c116898c9513291c10482430da602d418080b103ce08b44a182970bce02ec5448589152e44844c6c105077e263497983d11de619c42dd498d8bce105c21383eb0a1a1ba48b89003033e263254bc20b0bc12a26520878714c7298c5448a95951617b45584a63963e17b456f4a4784861b4c05a8301045a0a544a182970176298c5238a6f80e22642523c79d037250a416b85e722ca291c24d86a10d4a11a48ba858323e2144c32285ba948f1e745378a95148e17b45764a9589422c74544c6e9151129be555845a88db11b438b86aa94c71e740dc942906fa0b5c18082090bce041489083fb060202c405d83d124ee275434085fb143f107c214866a848708b41048943052e090c2f380bb054a003c05c80b503da07245308a63143e06e43ce942914de0feca0d858294df4484a124a1f94aa287c3b58a6f09562ada537ca6f15130ccc8014a6f877e0eec3c9850f15092986370837d19d1178e03880632096178a4a1c22d1286288252fc115030128061bd83ad298239d24a1c301048629840588a01128601c451e4a01920624144ea4943947a02d44a189dc93ff19141f08432932306e4082494386660a1479b4243852e164c10485e70486011c4a1858f03d9250e05a89430176164c1048243008e506c11693f9082649c408d89908e870a541be83af1329090e1218742933b0f2c655825b1fe526563358680932339d461849438e86179c07e84028e8728f42f789f88bb32a2c2f78ab2841302ec9b58209082e02d4213851306022fec47d82c10d2a526c14b80b501761764a5e81b9128617bc4ce8991093e126c4ca45d9925217bc48a420986020b04349868f016a4daca4d8bfb0bce08b4152820919d20eec1be82970bc217643a18b29159a2dbc5b88b7306661d94801474393fe29822ecca01200617642f5947a8bb329942f78b050eca2c1a104c30105821a4c34780b10172526c5fd82a505ae0824463830b0bb248042f3840315e1176605c80b506022feca4d80b1054a02ec116936b05821a3c3498209118e0c2c16b86910bb20a54500936d0ce21d0c33e94288e8703b40dc81af277a56641df809920061d6c52f8743160617bc2f58b788e87400c2f387430dd229bc3b38b0a8e8717ac0ec87431f35297e52f8a7395a617ac54a4a5f8bde3f2497a8e649403280419a8347151217bc5524a0194020ccc54b85ef15a9280659685eb15c9176650081b9077e297c2ec834706662caa52fd00326da19c43ad8a7313fe297a539cb7716ea1d9c5b449ff8bda27fa500d4290f3a19f42878105012e0454500936c822b2eac08a4a019cf61766568833515450c2e102830a84130a5c015801f04120a54106420987a200ac00f85e7041217742ec83ff2612261218ec33526d908b61808377045a32b4160430b841626ea116c37706020a9405a830b063a1a6411692012299251627384e514851d0e27384e516b90dce4a28a3b0bda2acc5878b5716722d145aa84e506e6194c35c8742928b280c5008add15de2a2c57b8af915da0dcc32984e30d5e1d0e1a38a72845b2ff41808377063a1a8c4a283c1054a1a6411694290e860834603c67f0cee519c9034bfd86020ddc4a2829507812b2e25088f49587248448f84a112552afe686825b194d)))) (q (q (ReplayFast.packedGroup 6 0x13847ae856b21d10ec605a80bb030e08d4180810507621d0a19ac0b5030e298408d822d123e248c2f280bb151e143c19a892509c23f9a492c30109562b543648feb294247a2491c187016a046c5308253123f247c8ce89230cf23ff2491d00313be27843b289dc92430a1c4e4491f86021b243cc8196923b183c18148cf85ee2bea3a1c9d32522507239ec4ab13b90cd6550833515911a8e54a8ab28d3f27644ee85ef139114764eb89c70a3a27822ecc5d9155d061e08d81870bcb06e4ab4451b881e3bba0c3c11f046a0dec11681872982146c093812d1ce5146e74b81211e29146628c84e309ce2d1a28ccb3709ca2cea219c1cb0d55100615f80b101720a944dd95950842108ca4a846c87c7047c4a28c28858304cc7ef42459dda1ba47784187845a046c530819f046a0b6c1bd83b105824a4407e811f298202ec1228c15030e14fc1f183e1080210cc91d916e8867292420ac4ab14d110062008337143612ac510440189ca400c75f8771021628821f1c31d0a7e525405880bb0602018c4ea91a507fa28da18ec40f08261502122c11f29820c7419c82450d2a1a8439f83e3143a290c4f68a5b0216139c19b8ebe87c70f8428e8a6b0956292a1f0c9e9077712ac4f7433994be0ce44f9851913d50c765868ffa8583047c05d8301054a143c90c86cf295a269416081cb23ce363439e86a1048a0c7452f8a971ff50c7618e83afa0063fec2ab8ff6863b0ebc4f242c1823e02ec90c89a50a1e027c36780fd05820c746c6873d13ca1a8454b8245075f276c19cc51b0a3a294a18ec11f01762804213806313750b068018ffb0aa602ec287831d0d420b0218ec6cf01761cf46c684c70583091452f42358602046c1e08ce9045a06bc0da94c103720f0c53080bb046a2a8c287872d23d108d6abb86e507c5067e530811b045a02ec18083792aea0f0467481b9035e06d437295772982067c55183e2833f1e4c287411b867202d411a83af0776046c03880bb06020a5c20284150c16143c00794ac82370eec19c80b1075e08d42098411082e103c05a811b033e08b405d83011376100416081c914c20a548a2820907c2150428784310f261cf435086a3048a0eb44c6831d02090f861f08414880302d41d780bb0d9e143c11a83bb0672100420ac4330cf61012200c0b5046a0ebc05d86cf0a1e0eec0cf83e1948e19ec21943bb81620eec11a84170826103c20a929d06720f8421680b5075e104408d822d060201c48a68105075a0efc3a08401139a003c2f282c110661a54348d4270a79100621689371066275a1ddc235082e104c2078415253a0ce405a83af0236067c1dd86e50dc224dc55f83f9229a0f8e5418c62877708b405a8301046a103c19c82a5242a08241f18417082200b42098415253a10b41d7811b077614f420083ad077e33a43a081c910661792200c23508260ce41f18417082200b41dd83af081e08b405a8301054a4854104853d082a4a74216811b033e02ec08283f90b1e10043a18ce8880307249b58f210bca314c7fb90f72a3e43ba104c1af04110eee1d782350826103c18082a51f6a126c34a82c1039229841dd94b10a810ebe3ce82350822105c180833914de06e405889d51322067c2c191f30862333c80791eb063b333c3c34235863a0c0411a80bb17f646940cf8a47063a0c0411a80bb17f646942008338863b02d411a936b01760c0419c822d023619fc1d789910cea19ec1608691293604141d6875b0bca1a7c552831d15a91a7e34f87710ed62b5a34fd00309562a3a2f2caa1063a2b221d7c30105821a4c34a80bb26d6526c05880b900e203f4a14942705ae0ebc5619478875f107c21389290d3e144c53e4373999e431211ac11b016a0dcc94883af046a27721d7c0b5023602ec4e94235895608d408d80b513ad08d61b99291060202ec08d80b5057e08d405880b906720a940dc8a6f28520b6c467959513aa46941fd85830cf6479c289873d0d42126ca1143738f3a179418080bb023602d415f823506720efc0828071075e067c34f89bb039219fc1b9469f923a12ac49145e5867202e418083bf020a01e4038869f0176046c05a879d0bc91a7e15286df0606183c55583ba8bcb0c0415f8235054a2aec4948ac71376127c0e48ac10dca0eea11ac91f292a2484250849f125629fc492411b846a047c11694c125fa06bc08d4235833e08d44a181b9077e047c19c80bb12d61b4c34f85e492d7067c11a80b9067202ec4a1896b283617962f28ffc846b047c19c822d0c1619fca5894c1046a47cc542811f045a0ce4305867f2962530411a91f30cf60a5405d8aa92432027c4ce4aa98cfe047c11683390c1652c4a60823523e619ec0cf83011322333c65591eb025a049c73b4235845a19fca588aa90672182c33d82351cea0eb405c8ce9151a2aae0e481ec9553047ca608aa395462f646524aa38266049c5f34a01882210842864235823e08b405d8301054a08f458a824705822644347850f140208d2542c0fd07f9046e08f822d06020a940588a01150a046c674433991d608b405a833913a20ccc50c49e58666279254bc33314392a1e3cc916692cf18d469f45e5824e04cc776437398d233a219cc3730b260c0419c82c1033e02ec2f2867b0b622a1a2f2cff70bca422c5c090928bcb49dc9fa437386020ce41608297033e) (ReplayFast.packedGroup 6 0xeec03a86e5292a02e43f883390a362a7c03082a5076a0e9c674920106161c2c4ca4075804a0ce41a98351023202ec28d834b039a1b8415e841300ea025c0ff82090a8901d6180811905b601d215ec301004a0d4c08c80bb06a2073416d8513098a01d40ffc1b9076a16020e6c119037207341be833906021e241e482a5116a02eca0482a507f620aa0e6c025057a00941a98351023206e405d83bb0672146c54f834b06020a940ff80b9039a0dec1d58415085313142c04427a25626ca20ac5450b0107361ea82a519d248040e6802c8777105c2138512867304640dc92ca83ff479c23641fb845e2aaa08dd57703f50466012835106a602ec2874061804a0d4403080bb25c10186030802506a60d2c5e1846480c30eec1528301004a0d4c1a5835100c229840ff81191786107419283390236271c28e89df139e27644f089d70dfa0dbc35b8767297222f43a6411b804a0d4c0308a6107760a94180841d17860d2c1a881ff02320ce408d44018572073c4dd433986f62f5c29d818482370a94012835306960d440308a6103fe046419283bb08022a1c319811b07de0ce467483ab10650ce6372833919fa04a45f443ef87de27b41b78a1c880318cc180867b0cf20f241b1837b02364a4441983ef93da296c52c8a1d14ba042c357876522ad0eee152802506a60d2c1a8806114c207fc08c879d0b050c4e8b58313025e39f2189c12922d508c601f800f00fd04665e181b9035e0ea488c83b70232046c0fd41ff80c22984012835317860d441a592cb037206bc1d483b70232046c67481fb8dbe1b9419c8be91a0e0fbc1dd4061804a0ae405c806080c70b7c9364061817607ec012835125c20d4c030867b07660ed40318bc3069607fc7c0831308ca160c1f1916a83ff0184012835101764b841a583530cf62a1c33883b3076a018c5e18235045a0c2c232858303c20f8c0ef8f3d17a23d8401d8f4e83bf39fc7a0406180c600941a9822d083a0d441a583250602077c543823101764b8405c80b105721004104806103fd100616b80750c660f8c6d789c9140a27ec50189fd13ea278c359877106de042c8ab43e387c63122118c0bb06020b5c118866f01fa0f221f7c3ef0802042c4eb877113bd1006511877114390fbe4f6877113e10eee4ee8a21021627ba19ac0392ab90c762f68a04862727240ec89d8846300941a9830105ae0d44031807503be2a1ca2792e105be0a949008235045a10741a580b901620ae40ff8209061608c40f089d313ae13844ef423187c608c211ac417085219220ffc2d705be07fa118d4c104620484462825117a108c675882511d1908b620884230c9107fe043870b2289077e18082d70cf20f2407e80b90176077c0fdc42f07e1077e012835306a2107418082d70cf20f240d78063017202ec970866d00ea02c494883fd0c36081410588f71066046c3ad87110d421a420cfc0610135046e20e831d17661502031c0b9017600941a8820125c2018c08d823700f22a1c8188a3d27fa28e208dc025052e046c15c940a82370094031835125c20fbc10790090072408c80b94611ad5018e012835106020d4c16b829700ea018c624407583721e741e44063804a0d4c14b82d70602018c1e4879d07c5018e012835303720f8a012c11b0602018c16b83c1037201d405d81fb03fe02e4058819f004a00b447b8903095623ba012c0251f11067ea4d8231060501d6180811b00c601d416b8793078504d6255890480eb0c0408d806305ae0f0c3cc819f00ea08b451083010236018c16b83c1037208b42558a1c80eb067c180811b00c60b5c1e081b900ea0f0c3b181af046a139c35c833703be22dc3ee813484870dbc1894135831a04d408583bb13d908d6180811b00c60b5c1e081b914b610540cfc0bb14920c0408d806305ae0f040da81b90176143c52180750602046c03182d7078206d40d7822d017613940cf8adb164a042c19b94c11d7d067e03a84e50602046c03182d707861d8c1e081af045a02ec357819f046a17b412183371fbe088407e8d88848702ec4b2896306162c8a11ac76309ca1abca5a88a51102286c0efc3370e45067e56c8ae106de042c19b86fd103e1c8a03ac0750236018c18082d7078206d40dc80bb030f1cf44eb40758602046c03182d70f320f0a031c3350bce0c0c19a80b50162061c08d830100ea018c20b8411033e275434f419f846a061c05880b5066a046c03a85e706f6067c0ef81e10bc617620efc301017608b40c380b1016a0cd43a1811b00ea018c0cf81df14de143c4ff41df9516090c54c82871fbd01d62f383010492453c03a806f00f2077c0f3c919123600b2031c335016a061c031869e83c307845398ace83c3078454885e9152507862f685ef1599018e05a87430176046c19a85e7030e08d416d8a61045a0c045fd81e722ca018c2ef81e100e20ffc93b868283c30c045fd81e1017610022efc929124e2452031c30117f602c411a837b033e298403183b1143e4bca1d8c41928fd018e038904b00c5079e18086d317f6079c08d85e5066a179c05a818701760fac35191690bbe19bc1e380fd07611d0e08d8742923f2004135433586020cd4367891f0f1e065a04cc0590131247e08d83350e87247c3a180b5030e02ec4eb84ab13a5247e0dc8795078d1d0e0c380b513b91cf639e89d289c3)) (q (ReplayFast.packedGroup 6 0x13442268d5090830dec1bc809e85230de414883c8907f0514834439f850e0e7a06fc6c501bd1a7e8f18af48217042c34f4827a5d60282114c6bf03b608a2412c60b07f5207e21783ea8bc3163c2f083d5005908ae1b381f505de08aa3f8c2531ffd1f7613290108fb31cbc15c94568f9f11bc3e1c2b92b5e31d2219c7270e6a49dc2db8483086631d23d6c57729391e2652d8a590ee628aa3afc6e912f629a43b48a2e8e8719843cf473da2821bbca0d47238dd212ca38bc47f0e27479c389471198be2f0a385d1e708fe46049d046d3808a10b42438bf88d7300d446446b5845a1ace39387352091102e205863a842b085401985188d4f0b5c164824c8ca707e432988988d3f0dbc8db81610fc6209a145c1f50516089a1adc32306b51a6e26294a8817f10f405f469180024d6231ec03326f1186e26881168bf7152c25e94d08bc7132c05493248bbf49c49e245d9a50a059409b841b2471170e996935711410aee023922f05750b1e16387c489cb09542728f2289d302ac02181490572120406444e589ca164c1288efd0b6e3c5c4208f1a89cb094c12885c317e23c7477e8f1517e6176438c87270e6a1cbc8248f271e36178c79285df0ac610bc93b846f09ca2164435933d09d239cc25e92d31e3d178e2b18bf317e24e2442c886b18ea4cf40e58e730d561e0424185df883e3c5a2eccf1b046a2f0c20e8bf317e2107c78b927726de4a722e1cf15029256c45f98bf125c2163621292d5260d162677d88588afb15c49244525a9aa21b4923406d889e01b228ec43709261544292451980962d9c3e1912e8a0f0fe43af44f98eae09cc335406d8a0213e4283806c89fb09644574485890a13f2281c5930072271227ac6e9156513962b1845c895713042ae83cf08aa216443588170c6e4cf220fc41f08ea46ec41e885b27ba3c7a20fc4752376210c64080390aba20fca7f8c27023e107c6ec4465880628da20fc88d1ce5105633785828813140c27a440186121bc21f7c37d16110f8e35d833b05590f86903949a861f1b1c18743a7899e14ea1a8c493081610242a887d910f2148c32693df268a0fca19cc55316f50c7630f8232862713fc24643018bce023a176c16522210aae53289c3149d0a961fc94fc84fb06cc04d410584fa041412a8c6c84fb30ec1538c54848b06ac6644209889a15cc0b889a4832f17ac92b41878eda29020c0c27d1829046e0298d8682330a9415586a6822b0bb435a41058c6606ac62a40b9a236024a058c035009610f422b939b03fe518c42b81f505ea446c57d80910fda0dc406787ac80e7296452d876514b9009601283b3016201cc1a8835301760ae40c040b180e60462038c2551fc1018601282b9020a01cc0cb80610da600941a8834b06a60c0405d80b90162138408d83e308ca10542e084ab07a201c41d383c9012e19c4104811528ce061c3ad86a1284e508c287831306720c7412289fd0bda295a0c3d467041218cc2878325030e0fbc19cca59067210040c983e088033d8c2b48f4e8673139419c43ef8a1e0c4c18e824507dd0c7618e8a66848b13943b8824502423d8a1d3c2d706fa0e9c20085fb0d0e107c3354415804a018418084e106a202ec082807306a61a6c2c4858d082a0e9c2878180882b0a9420a44658da6138415285bd0d3616242c68689074e1056674920104190f8e31e8d9a82370a94180802506960d4403080b106a601cc05d860b0236182c1a883530a1e105423643ab8e2e41220c0c3e308d9046e1d3809714c6082408a86e1023504160308301020901ce030830103721e74039810583c60a5c30683c905ae0922039c79d037202ec030802506a20d4c28c810503721e74039802506960ae42be851d09a21192082c30103721e7405d80610da600941a8834b06a60a9415c92fd020a0eec28d8a9f037206042ec84c52742144c49c94730b8620ac352849b075517660dc85808a3b222c1da45198b0616043228c0e89cf1a1c2d5868486db096481e4073860206e43ce84e1004a0d444e5879d0176065c030802506a20d2c1a981b9064a27244ef89dd139e248417b81f506da45644118825114e2004039826b13a21d94325860b13c21e0c34085830c8a144a270c379052a0f22255c5c1297e0faa0cbc061123a065a236cfe704a23df222dc2551fcd10a6388913280c302ec03041fb807e07ea20ac51908b50eae209840f06f60df42a2433996da138c5b142bd9a122df211bd19b1e45065e36486df004a0c041528303032e0edc1d5810519d208dc41541ff887a1f3a037c9b720b101860ff8339057a01bc030802505720ed67be825920650ce603781b90b050af6012835106a60f8a0ffc061004a0ed415c8426839b119418c928880eb053c5ed406f82321e7408c81b9085200941a58465004a0d4c08c81b901760d44289841107760ce428d830103fe15c405c80b1030201d403788c714c2105420086a5093501d6180811903720ce40ff85710302009415c8061225601d20c0c37b039a060203ac025060204640ff82b90ae24a441a980bb06a2144c20880750bce0ce41dd94090a36018449c82bd0c3629bc04d89b3011e0c2e7eb900e857b009415c830b19d20e9c4d941ff823206e43ce858080eb02c403a41cd812e0f2203ac11900ea01840e68fb50ae21a220e6c301004a0d4c1a881190176) (q (ReplayFast.packedGroup 6 0xea44d3896f12761504364849912ba266419891a0818f031c08583090786050c08580c70c1208b40d7929106bd06be11481e9084d031e1d9810b061200ac00b80290c120a5c1f080c7021618241d9802b052e0f840d781b50216005c014898b037903ee07d88e8821703ec4748081120a1dc4066802b002e007c01488f701021dc4145811f031a108401481b30372045c46a890d119a042c0f388e48217033c1be829f0dfa0cdc1b782430216208c28b82f92aca2d2c333890103f22372145c945036e2342114c37705fa0d2c1e141e786fa45e2066c0cd12121c0c04041978846108416d8377075503360cb81a1131e18244c28197034202043b380cd13060c3c4bf40cd81021d9c0cb83090db20f4c4c18b010bce17fc30a8987128207dc9488957053a0ba40ed81e71302126ca4a852f019a243c49982b106ea20220f3c1db05d207dc040876713061adc37c845f03ce1eac3fa84a3055a089c4878325050a17920f3c5850db222243468653053a0a7c4a8895712c20a541a59574832f03ec4c6897081f7020407d87450ed225544c6898e81f70e2c040894b1372065c4d88369135203ec2f385e90bba079a07dc94b137202040cb8925071626c41798369135203ec296899707a208a4333848d0d6a22243fa84a909420fec48989930c2e02ec208895b03b60a2a114c94b137202040cb8925071626c41798369135203ec296899707a20e0c4b684a909420ff41fd89131326019430086170176079c208822912b5123632586670cc21ad40f381f911310da6040838b032e03ec1e88824832f252c0cb898f0c1e2482187c01700520c3c5e6848d06d1065e4a586c7129626e430689ad22ce263c1aa895b135200ac00b894d03de065a306c5ff0bb90c9e30986ee845317ac0fb83270451182618686090c1912361e883d30a0212324a5c991129526763f188029297252c0404921924249824aac9550ee61db44dc49958dc21c1c082904883d300ac00b81e903e126464c688ec930b26144c6c3d10c260fea296c3d30a591b1e309898e891b1b1c246498b861e03224bbc37904f517761ea85dc8f0f1e1c7f9496b86be0ddc1e4496580e2403a13ec01f083209f24b1c61311d9249649289b10eee268a189c6cd062525564da876913611f7670387dd1fc1253e30b88ec92971dcc482493d80f60ff2492c7730eea267a2eec6610bb914b6296849692471b84383904887c70b9c1f148ef88461064453c19b060a138433547038eca241235ac8a7129d1046208894c8c1b0f541e8802b002e29ec36285c083d30c340f441e783ce26b2208c93d0ee6252a0f3c9ab0ee625da07dc97113161dcc4c7408187a2404c0f384110102408407d860d079619d431a910e8c1b079c208808100563fc445582511fb631d4306945a8823020481080fb084600ac00b867b1fe222ac47684e504a240b430b860b086a5624ad88fce810310447f8904111561a2404081050072079c8108703045a1ad43598b9b19f11c0e01c859307ba210c3da91c71ae9104620881e7204203ec381910b011e19c431a910c8e0702040f3902107aa1c0c33885dd130e172c87e8cf31b851c0e87d8cf31b811046040926083cf0f44809859704aa3fc2040d021205a079c01c80fb005600bc21b93b301023fc4272825104aa22aca0a856b10b21c0c3dc883b08de4eb41ee811f0b26104463a8fce8823108420883d507a6144c97089248103079c07d83d1012e023c1e585e707f602044c588ef1bb2014c9c886711ee123be21b8039282a15ac42c88570e0620ec42284a107ba17a41f941e787a203ec21084191e8e42dc21b856b08aa215c88d81e7012e3904994932d19f6430c0a68ed711de53ec2c141e781f60f440158017003e00a47f882511f5a22aca2d892304820fec4c1949f03cd0a4618282908103005c00f8afd228e0202258c3d3120a12c425288cd284e23d24a2c02b002e007c01488f692470f4466280fb1e8e330c208812f024225148608ed72092248c24494f4928b0f4407d8f470846104420c811f0242457476b48cb8062232a494c0b511c1242e37182db05be1b844854373a3524eb207dc3d1202625544a280fb1fe20f4400b801f0072258c4948e71012e0dcc107823b12ca10f401c93db1192215c2cc88451f7251dc7ee49659cde392c7b58e0092c703ec7f8801f239e19c41e5495581f63fc400b801f126e091c92d49538c1623b24a2c3d1128a179c1fd88ec928b434407d8ff107a20f4c00f8ccf011e0ff49b4956721e924e607e948481f703ec49bc3d107fa23b207dc92b11da03ec309890481f723b4495893700f2236407d85e704a2094c146917311d200944704937802e007ca42492b91da0f441fd492987a249e2493c2210a31249668b872892470f541e883d31986331439446b597461ad46e04921802e007ca444135826a23da303c44d010e133c303491d859a46ba48dc573241524662b18c6e8247155409140c1818a3394060440d80860ae40a1840c922b00d49dd4903922e4d5c9ca48efa90e5012467c4391ad9231e260926a917b1e3c20048b7899a514245ac4cf28a122ae80182531fe1220e1ea91f683370c1414b819a8d171d9437c939e8c7317bc467459d83b218e435b85ef296e22ac45288831102167434594ba914f25543b9895291174724013953490db) (ReplayFast.packedGroup 6 0x216445045d58a823c5a2c3c2b91705106678b841908220f842c385bb9a8a0b541e545878ce2161a281c0490a06003a2c3c423199e06cc08f85e7007e3bcc11d85e7007e00e421b8b81276256242c9846f2b5e0c0c1fd8af0873710441cd8d471a3203a4047454189ca107c79744199e2e15041f084110b0e005c69c8f0d1e02025c66784311bae03a41b98f0f024e39cc96984188a83150478182571e6915061f084110a82161e2c38c13199d161e20882571a79150669c8f011e12025c09983731bad14d62c7866a8a5f130c876452d8aae4932188c3110c49140688d885729d913862ae91b529d9136e3378ff0890b193440b4423882234ea036c017231610b4227808707da0fac2d3806d090a1c5a208c41104b2108a258cf051e3d01a6019804d079e215c150885700d2211436d94f6891b211c5c9884e884710440e88423046e123433883e0891b104478c8f2505263c8222fcde30aae37aa210c033086e0f3c42c88572236211488f932d29ee4ed4a3082670c9e09a406b8219102e4c3c21040698066013421b83cf10b2215c42d911b108a0c6c88f932d29ee4ed403481f906e2035c10c87d310361f8444485d50b0e205c9e784c102c1108e44783e088431f4c260918c88233bf478c84210822108c214c0651025108e450885b06363c74451811f0266174478a42f98ce23c8a035cb5f0b860dc45d085cd009a4e44450885b0636217c3d386db051609ac11187ff00d60be42fb442187c219d42f38f19009a10dc1e784211e4a4e545d0885710b61b6c88d831b00620a844578dd888430f841d5c3ab1e4910667828f0a88233c5c1f087b300620f841428f190c660f8e21b88c9276222846798ba128c2161435e885b03ee0c6c43d82f527cd0f862728f1287ab13149c143d391924ec435e888487a331d4100945a8787072c0f843b190d630421d5c6351e310e6e04b89671a8d0a8e09b94c085430a8415187a0840308042fe916486f30564223812925ad0da682a834b936e388a1a0c7690eda29a2189c50109fe0d82187c14d029e31f2184c05308861f2400192d880fb4d5c03e43079dfa50ac741803926f63df418382f71f06165c2134307807211bc8dd884319024deca158f7d1d0611bc8dd8f7b107a216ca0695191efe30e46f642f78862545c7d942eba68625f2105c2ff03c62fea102c017040a082c01642e9886e506216cc3cf097a486a168d1bd118a39ca0aac44302a64cb488f815529310a7621b820f27be124c2a8885710b6211442a92a707e601242f6807b01da12da145c5c3101e2d4c06b828a852b097c5a9428b86e25262014c33b005109f6043827e83b74ca47d34135886e22cc9624115806a07fa063c8571141020622b8691276100ae16691aa80531aec1f188b10e41007e144839b03b9005e4c8801f002e23b200fc1150051005e1e883fb002e007c1fe9485292a00aa014c0290102031c3c5828a8057241456588f0805300a409a88e9005623e209ac0c70d8623e401488e9018e1dbc4ca890c80571ddc4824029818e1e4c063810500521b34491890d03b600ac47c4115818e0f441e983128057031c1e883d3062600a6478802b002e007c0148115026a23dc06387070dc20f541e981050d561b0c2584135818e04548a888f5132212844824115921a031c1ea83d1022a1b2c32189530b75045609a81db11f22644482811507a223f447685ef04fa237414a865305d2240214ac27d11ba2644482811511fa22243fa863884fb04d44c88905052a0de416c84af1199076e04080c70ed624144b181e8826b031c0158017003e00a43ca878f0269045646c8115018e0a5c3c988ed0c2e1a1a08ac8d9018e0f5408286030f2625244778081120a076c08a892283b724341d8876b231e09f447c4115818e1b3c365868f052e0414015801715021acc0f88426818f2424063829d002e007c49b807b00fe0194a4a82eb022a1e5c3cc82d10c260c0c57386ad060e36f44a3899b12b225d40fb85eb03b60bda183c29d002e007c49b807b00fe0454309948f11e10bde19d8b20822b045448242eb853a005c00f893700fe24041e882e98c020fea08ac115053a24dc0158029002e007c47b807b292a129447a4115853a005c00f893700f65254063807f07a21e7441283fb0bce0ba447480c712120bdc14e8017003e24dc03d88f511fa0454175892911a104561a087630d5e1bb445288810f0a243434584a911e2233408a80bb11c10ba614e88d885b306e489242d18d8a005c00f807f00f6183c57342b195ce01ea156cfe504ca382a14fc2cd05ba0932073c49b01ce150214ec94f12550a2e0158017003e00a425888f68233046426d4243828e1eb2030c5710d3500960128060845b1b842144229867e2c42106c03907b907a636188bc83cf03fcabf41b5898e2f7a0d9c4370f8106be1fc8910834315c46274197831a224207dc3cf2ad5033647f9216818f24240408197018e00ac00b801f005224143b888f6818f03ec06381a1060e138447693fb003e00ac1e883fb0c0208341fe858107a6509c08280cd121a1b841be853500b60b8a0d0c8ed01f6031c1e88017003e06840cd893c83430334486419781f60684476410b82b239ca063c0fb0216031c0db830f0052005c0dc80c2818f042c066842107a6106406382d905a20df41bd8377032e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1a092c12501aa09447c082190bba1ce4129866d1f41086612a8f8283a710dc45088572236211488f851504c20f4a092c43701aa00e412a890308ae06cc5c093b110b60944129831b024a086408782f903a655646aa41d38d7a10dc1e7955508e6138c26e8b8503a50be621b8039276211bc5c085930366047c97095591a9908664db8720824b035401c812501aa10dc0ecd3b308d9074e3109354824b240c21b803904aa0f5c128853d276211bc5c085930366047c12992e11ee9035617c81250fea03548418f97006e11dc83c81d31b0630640838b491092309c38141d39f2e4b0c12c908481ab049423b848501aa352c7c88031169220a206ac48508ee0be4092803703a6041c06a8d7f20ea2d241a88c2720f64ab475a41d3886e15ac22a88590f724dec65a8d7a81ab00dc21b83cf084e10bc2d4846d008a0fb426f804d0cf23fc42b1938928c2455442c88570a0a2e8410c821103a6076442282a102521b6c00688fb19ee035423186130f460d8c3a484a916d22ddc2bc85290a621a2a26fc43706a215746be8455255a21646ac8d2c890b04947b9847705f2049421b803704b2121408384df25864e2c83a44df886e4e2c83b4485824a11dc01b82f9086e109c961907506a2157422a907b10b21ee49568c271d6911de17c812508ee121426f8f931a9632d440944df88ee0be409285cf020e137c65a8d7e89bf096431180370b52095c33c8fdf1fe2137c08f82ea8c4732d46c045cf824a121417c84270b9e41ec5d38c968b9f16a412b8fdf028e137a242c477024a173c0838485196a352a242c5cf0a2e11dc17c812504b2095c2428fdf0c4621246bf46238e7210b461d85a90cf256c45e18581187a4d822e7c477024a173c4248d4a8b9f11dc17c812504b2095c7ef8147090a137c424870a89bf30ecad892e1187a4d7a242c8491b0111de17c812523823faa17ccfe1024b09447bb8f810fea3e1412a812505f2206c6a442f9996a212408392a31b323f4a092d39510ae446c48b88590f7221143eb886b086e0f3c2428d4925860fe46178c2b1bfa3f2c1a8855d1fa62eec083812f104629d4129800100065164a1983f71d1e12442e784c1024a5114823933d022611dc31182f8890b4e5442b885910b60c6c422885f10e610dc1e7804d0062228c9298ba1276a019c14684a9094e3df47c186791f0e1dfc3be84df09090d461a884370aba115442b83cf261d1fd641088811fd609643fa48819f0219b4213487b9ed23e52414ccb5109234cc0838f93255a3a12410c25110423e02412d4591d19208e12a937b1f952086336912a903747047c048139b32041a404c2591f0104d62b981348feb19b47f647c984a23e02280c25f0a011f061288d4887e333ec74c406d889e01b41f884028f5b55f47f4411da48a0472363c6c71cad1eae25e854b23664f72385cd810b5235fa316d4c3201d0fc68c585d70b621c2c1f845918c5a16423d0ce03136e3f823cccdef007638a2037c06f1c4d1e566ae91f91aad1e4e39786868bd731748188c5b1c1a4aecad1902f115240d2035c5eb00d51e3e2b281068f17003c738478587fe27e23b8c0971c0d1dbea928e988ed722a47f447679d3e193481747219c4e349c08e8dfc8e2f3c1480547139a3e26dc6bb4709977a4f72317c44b0c5d1c1e267842a8e0741fc9568eb88dfb0f1c1bd8a248ddb533465789788d9700d4a3146c992f219aa317c4cf0c5e10aa363c9b721791b0e04b8db28d6f021c1ab82d48d6b021c1ab463d8c7a353a359c9b71c251abe7c08fab25863572356c6ad23e10dee1bd8ff107263f7a356d2a308051a7e71f92c31ccd1a6e262844d08551406280911e8c0f181c2a246919c22025c7f5463d9be6025c7c545d5a01e0b54709453d9bfa0b547d444b18db61b741f944239a4e18d46df43e18c7a36521d0c415146d0dee1c791e085230a441e4837b20950e6e899842a85f320a41d042ef8c42205a145c00f035d041e78c85d507c20a141cd84230082025c34d823b1e421a443388dd90d3e0be4450885f10e6014c17485cd0b86203c06b86dd091e4e6c1b8814d0c9609ac5f784b105161ff44018f050896131441b86eb10421f8c29e85451e4e1cf40b085470e8a1d543ab810704b61de43be832307420bbc57142f987c21754211809705f21a4234fc0530c960a1479185c32736203c17480d70b9a3c741b8843704d6200c78284ab26c51a6e11b85d507c2108c33880970d23376479080e91e49181e3a88583116517561cd842307c21754303825b05063c52303d19b0ba909de2b18504805f09dc0174017802e181a346c0170e251a2e00b869e8813005c2044207802e081a32fc01713a9194e00b91368c9b005c9694639802e30ca1abc01706ad189600b92f28c2b005ca86460f802e238a306c0170e11182600b93968c07005c57a4601802e44b22ffc0170cbd10ae00b842a805b005c01645d5a5863c8a2ddc3f90b6209040d79511289a02eca0f4411886619221cdc39b08220f82017c02f2602412a208c5971e2d0056a2d83fb00290e6e20885d5073616ec7a2439b87363c5a2f6c7390bb90e6e2ea8671073510661b28f628737175420c839b199e025c2fe8c130bd917f611d8d5f193d17b678780e91bad0e6e338839a8bab3c8c20c85d50e72177478b45e5911625ac1b045dd9df6) (ReplayFast.packedGroup 6 0x370c4548db6836b398c4548e6e8333032c0bc80690332076c128810701b20d5c313842f04b206ac01b88a110b2095c3dc866f1fbe022c2c087392b621cdc08f8121036a16cc2d1851117aa106c34641db84b206ac12888a110be216c12b87a710aa3f7c31395b10b26051c5d387390cde3fc421786e90bee3fa4259829d08de2e340ed429d80820a720ccc179019610bc03482590356094401b85e71142216412b87b91fbe022c39c811f03321a1c99d876b19361902065c259206613840bc83d700d2094401b82590bce0f3c450885910be215c42d886104ae1ee43d3911b108a21547ff808b023e032c325842300a62d4c407932d0a2a0a8412f83710dba053406b85cd04d61ffc41687d304360bcc0838193031e064424886eb09720bec2fb86bf08f90bce1d98299037619dc8a393fb147a0bcc512442384b20b1e1638d70819700dc03488a110b21ee4045825910ae211442f87a71572095c7ff842d0846032c37485f10b9636fc04b8e6a8847041c2118121012e3dbc6e840cb8c16025c0658dbf115236d2305ce6b1cda22a40308e5e89c309444d7417989c201a430586711142216441d94c302f24042309c121020d05e645088591076530c07481788c1701a445088591076530c2e7c2511fc1138603482591142216441d862c896b3a1c9568fa686df3eac2cb8fd8862304bc9324113914221643eb87b9086e0f3c09484c1208e309c000800305d24f4c08985c90e0a0dbc18844a78b66168c6f3448da6a2041a1f0c6c31cb10b1e04b8e12848f41e421a905a84570e248c841db8e22144a06ac2c72659032e2628087268211340be8835041210ac24d870f26c901a603480d5050a165c06581db00720f8a065c069007210dc0ed804d091a55641fa9095094e127c06541db81aa01a46678039086e4ecc6b5806901aa333c2cb8d710bda3992034c3e1196a03540348f8107c2076c21b856b08aa215c88d822b048e3c149968cfb096a05346a492c31d1e13446578a8c848f3e042708d1b1ab603c433686ae84570f842b5843708aa215c422911b10be21cc42c886b01aa01a40ed825b090a3c140a9911f265a33eca03814d045635346ab8da51a5108ae36e825b0ad606347c08285048e0fe48e08531025e3dfc2e78bc50cfe160c7498aef0e364c8c11584a10efd173e2688caf23d914c67cd8fc71b4a3a32270c097258637f2242cd49012e37b20edc285086e15ac65a84550c7a215c0ed911b265a33ec0a68e8709a232bc5df4421a77248021f0c0691f02035421b83cf020e0f842108053090a00c427085310b9e4f2c42b885b22362114150831b287a1b6c45745cf8cf63f2a298cf05086e3dfc9568f7d279612ac42b885b17922f14ae144e19e0a36647bf44859e0a041c7c080d5090a14c42e782a51aaa356c2d492ad29b234a42378129098213822e7c0d51f02041c78284850a620a9421b8d5509564ab46944531854a355a25acd5725863f4a242c1071f023c146cc91c11aad10861f080d5020e01a47c08421090a12d40188b490a0347f408f8ded1efe3df44468d331d0512d625a82a51a35121608384212afa212402494f11aaa19d41a88d5c884310848e0848500622d248fe83c5823e10b46f68f7f098a15cc41a817d078912166cc8d56884310844248d48884353c4024957c87c301a47bb433b828a046448d406981aa00dc19d83e100d2096421084852061108621b938b1caa440c0788671220901a601b80d5020e095c21090311e0a140429880691add14c61d994ed22524ce442b45019ff653b442c92ad0f72309c7614421806e03548188501084235bc81b85310116309c08f91c31c2114c601b8b488a0310844248d6e88430a1434843e1867600dc1f084210a02121465d85308a03035408385cf0a0201a603494ec8a03096412b8d372586091c7ff83b30a020a622e7c5cf01a914c612c8d6b258640ca242d38126f5108606a867b03b101a60298037086e0f3c42b8069108a0a84760842087c30cec01b80d507c2121429885cf04b2095c60c810716921574613915501da19ec7ff83b306d63a922e7c2590cf640ca298c0371c1a306408388491692383c61392ad1b89121624282590cf63d9a242c037090a096429892c31a3914c621b8d270aba0fe422a885929fa1ee49bd8106890b348c96182591cad0f8606a867b06150db671b8849169238e461392ad1b9505e60bc8e06867700dc1b6810706760f8496c951910ae446c996814d29f63a8a1f0c33b06da03541f08f4b1c210f860838e3b012e0f821b6c03706760db424282570a623c142e7453181aa14c442485cfa06e2e9c7aa45318ce214c42e780971add173e7188ba71cb914c621b855108aa21643dc808b023e35bc33e8517012e010434f8e311cd21cf41d98739169a28ca296c7fb04d5121619d900c86db0db419dc33b0cf6035219dc1d923e2182c8f941d984b2403a092c33b1429035609280d5086e00e40ec84850a6237bc2e783730bba17b43968fdf1fe204b409381071d0a4ab4a7d8f93029a14b2298c485024a076406a8039086e14c42e7d3b31f2114f6a848e848a6317b47ef81b3025a049cad38106890b0764092887a83b3109c09280d5090a0762294d3b31c4112162ee8739192d11de02c803d12710d8e0a392e0824b035409281d9886e00e40ec42f9a766)) (q (ReplayFast.packedGroup 6 0x22b210fc6d90dba466210dc7c31fbd08168c58047283655449ae405780ca05d202ac55d086e115c42d885510ae214442f8807097a1474abe849300ae01548cc870906ea1bfc3a588bf11821f4c400821f0dd609b414782f1096d076e2a595c683af135494241b58572050c5ad80c5004e11bc1ec8c7482571304095418f80d200fc11d8e7124120a5414c40138026503a0afc62b0e0d05563149550826b08142f04109a7f60d544e08a58819715a4a48406b88961514212866a80d301a4084815500d6228c0948c190062013421b83cf109215749e5915510ae03d4077911b0542494c5d08b53265a084c36d913a80d7042401880691736179c0328403019601ac42481350ce23e447c988eb06ad04d6084806901964e4c0358cb5020e21247e68fd5174e468a035c155011a01a42f3810900ca100c0188b9b0196057c65a8849020e109c1e5818f026a3094929806b174104d62258155098a04d20c7cfc723e23e9a0afc0690bce0424032840300622e6c9c980cb1f9a3e5c8f8836e82ab042401880cb02aa2d2442484d90a010556084803100d22e6c4518105023e4e4c0658155196a041c0af81b5031e37bc35a8f90836b109c0af810900d2032c0188b9b114604149c9811f02aa32d4083818fa68237b20afc109086e01a406580311736228c0829393023e055465a810710923e4c7e386711fa6564c1e28fd682ab3f347cb8dff186e32d442481071faa15cc0b8844d26ce09bc1d683b917d9042608481550ce2075a0aac06902aa063ca768857108a14542e685c92236447c996837110b221ac2ae80e902120a1421b83cf04d61ff440187e302be12ac823933d0df620620afc155031e53b442b911b223e4cb41b88845280e035c42c886b0aba06d40af81db09b2032c21b83cf02c2063409782190976134440b84ed0c6e3a3a10cc845280e123c88d932d029a112c30341b582be06d20edc06902aa03a40c780cb086e3f6478284ab0b863f54748814d09a232bc12d8fa0831f04240aa81db0ce2032c0c7806883b7032c7be80cb1f06055406581d70b860c3c0348155101e123c2e1814d02be03a408480cb020e47e43ca825b1ff60ecc89441d7819601a40aa818f81d23e120afcf0502ab04240658484821304240658f7282130424319815509b2032c03484371142217c42b8873223621140af80e916a6203c996851503aa097c13082630dba035c2e38f051f0a189c2ae94eb1efe19bc225866b0e8a063c0c68415050e0a244fe819b1455063e0838161096a1f84217864d178a3a4c3e986e9072a1df20afc069021218cc0aa80cb086e057c0c7864b0c4e53ac0ea8e831efe3ddc217860083ab094c089418f82be01a40aa80cb086e37b46a48f851efe4aec9c8810700024e2a0afc0691142215c428884510b21ee4084863302aa10dc2a584bd0e12063c325957d09261474000805507e6148c9c58c270b921bfc1ba88190fbe057a0c7c0cb00d222a47c24155831e05540658f731e0a01a40748053019622845a982e910be097c2e3887303aa3f347e386270cde112c7e7866b0ad21ba43a282890ef9075603488a110ae446c996814d101e123c78280e900a6032c21b84311f0a06d432691f9091a3a0a0aac0cb1efa032c7b980690196063c0748f051142215c88d932d02aa203c24781b5029a47e41878106836b032c7bf418f819604240c78f7d0862032c450885710a206d4043865306ae12ec7bf844f2afa1474024814d013506d60658dec831f04240658069031e3f347c88d551bf24e549c888a910b200047e387b901164aec12981071f360484412418f81963dcc0658069114221643dc8ded1f0a021c4548f7f04a63dd40c792bb1a91063e60d863303560c1c3208f768213032c0848f7282ab09547ec41098432032e034934b086e01a4128803701964e2c0aa8109086e01a401b80cb09b209642f3855d08aa21643dc808b184e0b1c0da8671031d06d608f8097080634ac51b888d033319f42bc418f806e10dc2ae845510b21ee4613938b020e38546e2835117c505e67fd92ad1b91042621b8069006e032c9c582510212055607494ed1e0a216442b87b922362114613911f265a1454a0380d706e217340a9c26b133a0582084c437006e032c9c5810704a204242ae845510b21ee46138d611c06113c9168e94821310dc01b938b020e09442ae845510b21ee4613810902a6137c6c14153806e10dc9c5810704a24aec7f783511fd104267148dc706a24ab471140cb80d2032c08481530ce20554074903482ab0f849c880491152383404b8dad26d218d20a9c10904a23f9a084c179019601a40cc8671086e094401b83cf0212041c0da805301d231cc96c951910b2215c43087b922362114045911f265a054c28a940706e2063c0c886db0b9a124413581550ffe086c37582fb0fa207520dac109020e10bc01b85e7086e15ac22a885910be1ee43d3808b023e06d47a58e14836b172c45486350be21ba470b872d2676383a084c18d04a200dc1e788a110b2217c42b82570f721e9c88d88450116047c0da805301d231cc5a9880f265a145478283710dba035c2e6826b0ffe200c3e987e304361bac0b085f70212075a0dac67d1142217c3d385e7036a1ba42f885cb03b61ce45d383b3169a49d4181875e83b7363c04b8e32836b400c5d381b5012e) (ReplayFast.packedGroup 6 0x5e406381d307a9076e80081332069074e0348c7905f1031e034927f03a610bc0638fdf03b604cc0938eb11e0a193483941db83a6031c7ef8fe700d249dc23788a110b221ac48c84da818f074c034842f24ee16dc241848b0762031c034911b108a4cb428a814d0b8e05540ed8ff9024e3c143b341db823e04cc0948c451d2e4a9435541d38c4e01a421785b72b6219bc32480690b6e00fc21b83f10e32074a0bcc06924fe05e40ed8fee85f349dc2458483256210bc2db841083b701a493b846f085e16dc21b81db1fbe0be408383271c420f84099855d07b31c6493742f98c4e49dc237842f0b6e192438c831107b238820edc62700d210bc2db84370c920be41938bb1086505e60bc81db07a90fce097812d2139076e0bc8069258616dc01f8ef302aa076a1f8c14318ea0ae407e88ba87a70164851914487230c6491841db98f201a42198069085e49dc2db86490c5648c20bcc069085e4b0c21b83d307e20c9c1d880690b6e10bc1f0871924ee11bc33788a110b2217c435887302f239547178e5b07221ba42b4877e82f3076c0998178876301a42db842f07a60f8438c927708de19bc450885902ee0ec445541799c5e04a40bc4327ab461a6419343f18c4e49dc237842f0b6e041c1f886490e320c441298e2e87e310bc2db83d907c3189c32443d9a4ee122c2278087085e1834337873e87a701a42db843705f20e860a18c75057203f4ab743498af220cc0844327ab46113c32992bb0d3a48b426b42f98c4e10bc2db86490e3219bc0e9d27723be0c9c23781070b060c44961843319fe032c681405580aa403c02a82f8817f049c76a4055817e01541d083d303a642148f480690bae00e40d583d90692041a1eccc9925b20a7475b43d38baa0e8605f8055074219b47f743a18bda19b41ea4395826604bc0948fff020e0bec76940bf817e403c05f82f987424042123c13302523aec7fd40bf817e26dc12390771c4e0e54a918106848f01540e980bf007210dc17c40bf807201a402a85e703a210dc05f81d3048e446c422911f0a2a07e41e9424786e620e442b91bb212a138c7f341d38bce074a05fc06900aa09041d080bf20f238a41239127083d02fe05f83d584a640021d0c66d00a905de1298ff8817f161c0344055817e403c05f805503563f844508857223605dc407932d091e053480883a1020e47e438b43a1a65a0534a7d83f082ef01a40bb810707420f54abc8e3e87ab05140348253111638ac64e92b8874301a439c814701fa0ae41fd840d16b60d845dd80a707522ed4a9d417782ee06d61298ff282ef063480887390cde0ae40a485e4817f015405f81b506e601a41aa908502ee041c1a48fff024e3adc9568f0520f90d261b9811f00d203f415c952f16b611bc78280e3069241f41ea8ff082ef32641b9811f00a600e40d592d924423adc83e84cb29f61b040bb83fb2a7620aa0dac1ab036a074c7f541b58bda0dcc01c8437036a0e847ef41b58bba1ccc39687190bda10c4029806911422d4c5c082e910b2217c12988ab0512164c2e385e910e605543bf8c4523ce151cad440bf80aa1acc0d58069086217b42ee872d017e06d464a8e2521063f7c7f880872b46113c3298627020e0f1c20484fb06f604b455341b58bda06ac03483e107b2041c12981b487c3094c85043d9831a17b403480db128606ca06dc6270862180406d40bf8bda00e421b80bf1fbe0f160d983a1a76204b4093846f020e0756a848e94817f177439687190bda01a4450885f04a622ac43980bf020e40040dace05188a568a05fc37b0ade36e202ac1b5201e06d405f810700aa40347f0805300d222845d68b5305d2215c12f85c722364cb48089009029a075474c923d054603f420d95250d9106d60da8054872b0dcc03490770fe604cc183c3071d6d0d561b9811f007201a4450825310b23f447ff43239d6a0c1e7ef82fb81fa54920e9c03900d207440e941b5836a3f9c1b981331fbe09b608f803900d210dc5c093b10b261f3a0dac373023e00e403488a110b2094c41d9501181a3fe205fc30700aa0d54806900900a648843ea94cb017e215c430814d223621143f5911f280e145412f848f0b8e06d4755826d20a906d60978565051251d417d405580aa041c19181b520210dbe3c9841c836b3fbc03488a110b2094c41d81b520010c8e0d580690646381c62595a286470c8c01c843711424ec442c846f0f7238349d7836e836b03f40da436faa123712191c0692b46113c91688a110b21ee45e793af18b9015602a900d086a40c202ac0550d8e10d44b2405587f60154183c323202101560c6835500aa38dc2b283a080ab0d547f08069035600fc18380ed00aa32e403b4055886e228442b8845096221843f5812f03aa159c1298c471fe63a6402a813d111a402a1aac435007201a421b81b317024ec408f812d0b2611bc3e18ff8864710d481a430f9d5654947ef4307a0120bee03482531fe607543b742f38862545a178c489260d0b1e0a484e905721ca4822429d89d21e0418c9538852b516c0a482b92b5d062624391e721224e82036c087085a011c03640e5878e239a070c35f06c20ddc19140db8c4e10c404484cb027e53ec054842b0ca61b040c480e501b60384a928625264a1072137d4cd12f201aa136c06b09a21bb2131cc9f0f020c6497142618eaa))) (q (q (ReplayFast.packedGroup 6 0xae40a18b5a81071894064406b80b202a4aca81788043095400ac0690356008400a806b0476031c089827304c6041c07e92ab010601241fc9391035d044e063806b00d208ec1458112835f005481e40c7802a01ac04b831080d7005403480c7035e141c155811f00d6416403780392b7a20ec60691e880d701a406381af0a0e01aa155c069035e031c28380150366403a063c069018e16ec0d7428b8b620a2a0d7c0150042063e32586828227005401080552079031e00a900f00d200540d9806b022641da035c0150042240c2ea401580d6005406380690cf608ec93f8c0b020e025c1428021031e047c0968121035e333c84541af80d249fc9ca80e910b238ac75485e31df5063e035801500d219ec93f802100aa333c15540c780d249fc063401580d619ec034806b012e08ec0108015268e16dc93b842f05720afc23784832552041c0c78c67025a04bc0749098831f06ac21b8055206231a40c7401580d201ac04b8021035e005415582bd272203a402492ab18cd0af685d813321150aae01080552019074e053865e802b005403441af80d2025c11d8ccf01d2015428192ab035e319a035c1d300d20aac12085ab193e01ac7ef42ab83a60aac7ef806900d701ac93f8fe1086e00e41e242ab83a601a4035927f0862008432585ed0e72052482b88a90d0e4cec82a41d380d201ac01081d3055609042d58c9f00d249fc9ca88572236245c15e8e071fe6449c0968106857b10dc01c93b104a611bc70282f7224e184c74b42ab804201a4035927f055606d432592990bb90aae0e9811f004201a4035927f0862192c2f68739201a22a4343933b2015074e034806b24fe06cc0e982410b56327c0da41d3804201ac0d9805500d249fc806406b804206ac034806b057a0aac7f381d305810aae0108069272a215c88d8917258606ac0e982ab026604b42f5810685573fe4702812f06a2016408393691ff5074e96192770b6e477c325803f064a327c17c81d31de601e430c86e50b960aaa15ec06b00d249dc245848308de10bc96185b7004206ac21b8055057a41d464a92b10aba0f6432442bda586094c0e9cc6905f23ff2035c02100d601a40e982bd00d216ac1208c9f0bce043c1778fdf02663f9a177c03900d2074421b83cf08ae4ec45c0885904a605dc23d84dd08e6310c17741d380d216ac1208c9f036606d47f0406b83a601ac03482bda01204bc0948133020e3a6417d8ff280d701a415e806b20ea04bc09481330646041a035c02100d63f9a15ec039023e0084034843727622e0423785930f86094c7fe806b02ed074e010805503664032035c437272200049d94055a7224e540009342804306ac0348021012e01541e5806b03a6403c139c23b19b6121c0838295025a3ffa0e9c11f012e0f2c11d81ab04e6098c08380fd29de020c1f28c9f07c2074c7354263831a04bc65482bd1a02098a139c395217901ae0d5802100aa410c0d5802100aa025c034823b086e01ac1f8842d19b6121c0838e13052a3ffc7d9951917b6053c9f8406b8356008402a809700d210dc1f883f3020e09cc37286e30dc22f046808f0529da341442b8bdb2236053488f825f00d509ce11d92ab19aa4824139829887e700840d58055206606341f880210356015404b843727164d3c0008857223621141fb83f50b8e123c7099221223e4cb4184825f029a0fcc7ff93f104de40e21f9c1ab00420154034823b193e16e42d382191dea34140bc4219a2364cb40a6911f04be01ac116821887e3008404b81ab00aa0c461e5900e80ab01a402a927f062201a411d80550b6e003c338934705724aac1f98106862301a402a927f00d208ec02a934725860c0c01f86711de649dc36a846f0b6e003c2178437090602f495581e1020e4414689818fa6660c4202ac0690476015408f8671031e19ec6058107025a04841f880c721190fc62f685dd0bc63b1a0c7c67b00aa19c404b83f11c7e42fc660812f031e041a1f8c069047606bc1f983079816041a0d7c5fd00d1031e33d80158476005202ac67100aa0dcc8084055812e06cc71f40218356015406380212085044e097812902660c1c0834021822600840d58055018e06bc1f88fff024e04b408391131b323c1477a43f1890e01a4369952f01fa041c0908ea4835f044c01081ab00aa031c0d783e19ffe334c6548133255a3c1487f41afa06601a40978129020e03f4a928ea4822706ac02a80c71fda06ac02a80c702260f843f841138356015406387f100aa01a401f82b9022616c41fc8241283e01fa010c1ab00aa031c7f68021035601540639042804306ac02a80c7035e1fc4034918b035600fc1f0811f23e6121c27486d30572169ca978e3d0192126c07e8021020e04846e88beb089e06221f0c0690a0e0ec68c58487029213a4a978ae7284e508a0d7c1ab00aa031c0d787f083a73ffc654813303a506be02a8069076216c412082b9283e06ba1d8c1ab00aa031c0348113206606ac0978129020e03f4a928dd117d6568a0e9ce571a02568a089c1ab00aa031c03484371142216442b87b9108a022c00083f70b8e044c2d381cb0b21044e19281ab00d2044c6388179863248c43c04113a07a40cc0898ea4818f01a493f8179018e01a493b846f085e16dc0e983b120f23f7c64d94ed0aba04cc42c886b0906122c99984f08763) (ReplayFast.packedGroup 6 0x4b420cec0151ad601a404380d7003a005421b84ab1716044c69541798cf6484a06bc05d002a035c6b841138152041402382b902f256542d393a481af01a400e842f0b6e19ec00e8015242102fe0948d2a80bb017400a82551ac1017600a80bf00ba358205fc01d002a01a46b891df0b6e31fc30b8c9e8043216422b401d803a008421b845700d700c4026806903a210dc1e7885710b6446c42282a10636447c99684b1125e019c14381f5019e0dc445782f5058a4e4c48f401d804200c45a4806b004247f408980d70f0e01ac0108cb5020e381c0358021003a19c433d8897125a4e4c05f908c822700848fe806b003a035c0898e1b1fbe04b40938107112e3aaa089c06b0369035e21b80d706364e7206bc02123fa047c2e8806880d7556c010c219004201ac089808d0796014c00a80d7007201a40e8843711424ec45c088570d7a446c422911f265a14541b881f9110a226412a880482270084046806b0796005421b959306aa3602035c02106e6047c046801d002a17b42ee806b011e03a43388d8f024e178c69540d7a2f63582010c01501ae067401040f9802a35c2010c0f90041035e00e80150bda06cc6b1812d024e041c69588971a3901ae00e80151ac217b400a805d84a6358a00ec01d00ba556c804401d80d2007402e88a3023e01aa00ec01d00ba228caaa843726fe044c083405d80ba0054adb8d64803b06a48048263006206a421b937f020e0db400e82631146047c06b843726fe041c018804d035201a4123885b063624bc033820f01da56ec3c342478252047c22a93dd0a8e091c1d993670382059476740d7803a098c0d486711146047c099826d2726035c846426d803a06a4131867b1146047c06b82bc84c706a410cc0151ac906a600e828500d2074401c859707c606a20e6c5930ded06a6adb805d802a35aa00ec01d00ba06a48298253211106a602e801d035200540978133020e361442482468353228c02e801d002a35dc1298d8480bb556c02e410182663ffa02ec1b3003a017207cc2550e25017600a805d1af6094c6c4405d8266358a010c9b71a4d007600a8069003a008407c81a9025e047c094810700862e7402e803104aa0404076855d22a906a600e80211146005412a8d7681f309548294021803a18cc21b8039136e0954294401d803a0084804811f03560054034812f0252041c02e80d780d201ae21b94d70ba101760218d21171e34c40438165250a02a4a92841b02ce03dc07f8055840e209a010c26d003b00541fe81b31146364c010801c805f1cd406040218286274200ec015020e30646b24015803a015400e802100d200546358106802b017400a802f004101760c6801d0042041400a859700d208ec64f82b90b4216bc9f2805d023e04bc43395bb111603e403584e918961ca435582e3062e0d7a035c11f03be32e40e683150d2d017603480210476516c013801d193e168415c8105002a165c04b843700ba052427495bb01da01ac06b951917b605340a78ae91d31035e5da82c71c8101ae229856f10c21fac0d4838b18961ca41b0405d80d20074010823b193e164c00a8597086e0174229885910d6052c80491cb0e36102a02ec67f2025016e11d880a803b01ac131801d00b64fcc00a405b80a601a4010823b050a005421b85c301d2203c5a982e9029a035c1b8848f04be171c2e6825b00b609ac40187e30432041c66d92ab053201741dc83ad1e0a328c255816084330534910814f1ff640041378e96803b098c0358021020a01a411d8c9f28b606bc2d3801d0b1e4aac083821900d240c4634830902f23a8a10cc069004208eca2d801d2556041c64f85a70b7206bc02981051142170c074880f2442215c0a7848f04e6086463c81791d4d09ce63181791d41098e1318021012e563400a426380d601a4010823b035e327c2d38105012e005421b8baf1c1a05e42558dc4835f121c14a406b804201a411d830700d60054010802f002a00842cb8069047618cc64f945b0396170c8a9814f0f023a62035c0150042165c3b8402f84b647aa010c021005e01562dd8068804301a401782410042005403580fd00aa047c0384101826604a4187407184b656ec7ef4055804201541b98fe080d70154034802f0482008400a810700d604bc09681211fbe116c61d945b1d2a30f40e5829c80d74e04035405580d200bc120802100e2040428385b127aa105c02a80fd224e06bc7104055820e04bc09680551fbd04060108101002906be09981291c31040631987a080e301a401785bb00d200bc120802100e2449c0d98e1a80e30054083829b00d74eb4038402f80423fac010801522b601a401780fd02860ae40629525004200540d7848704e500be010810704c604047ef802f2a32215c88d828b265a413467d812f029a01ac08f82d110de41ca145c021020e04047ef802f2a3210dc5ed814d029e3a54a7d856b015204f430d857b13ad040612d8014805f041c131802101b201a4017812f02420154035c6d31d29015661d803f05a232440358e20805f01a413183b10042041c2b584370a0a000414580f9020200bc02a8fea805f01a415c93e5004230ec61e8fef1c0600bc3d6428b80d2008400a952504e710dc7f384ab1d29098e0108263035e415a131c021002a10dcac98fea835f005421b959300e1044e7828246818f)) (q (ReplayFast.packedGroup 6 0x7de9bf8106817310f4a76938b10ae000405c41db8ade156486e41d78b3223220b5c16b1ef107362378593254106a62cc87a5119d069601c843d2a4223220d0d1951be2094c6f7419da32a3e341298f98830730841288c8682d7095c7fa410b8ce200447bc8011020709447f140f7887210f472140e980860ae40a180f716b103963478f9c81bb03f48f98487028a336c10580c481a3366406840d98c1a45ba06bcb15018900463388010815b156c0d2405d82ae042a008c00d0022091c0da805d01ae036407480e5099604ec0568ec9093a19b40b580dd1c9a124c08183fb1682451c9488afd228231020b5c00d04a63fdc179902508de014c00692a71096219481387232059039606b800d01ca382a081d277298e19bc37780dd14a1039607480d900ba06d4123800d0c4e094c7fb81470e7256c42db80e500724a0c0ed883881cb00348578ecb01b7014c10c40d980ba06d4123800d174e471206bc05d0022091c218800d00b2113c329896925760274263816b0932035c30a81030cde568c4068cf90dbe19b42498ced0dd2294206bc011048e01742188653098e4aec227896902d6126404e866d2af6035c5f292bb01a2449c167824881af00341fd927b215d01760068f1b01ca091c06b80d901d2036c00686270306067493b85b7298e19bcad886ef0b0201741e38a2f14521294515419d801a4ca48574183801a38d4726927709261554a63866f0b022932072c24701ae03a400690070c4e10c430492770b6e0684ad8805d01c903a607481b481bb393c3748e5281b7035c008800d2586401a06cc2470862194c26484c701ae003406c8c0518060fa479f40d9848e0364218865309960034249855526163a7206cc4310c4e021c30481d681af06d4123843101b219b406e80d709ca189c21883d707f623ac304800d033a036c0c189e702a2055c6e7419d8072003472692d901b63b8a06ec66d07ae0fec06c8011048e10c400686530d6e131c2658497033a185406e866f151201741e38581234e2cbc24f8b30833b3c1c7de8d431d15035e01c800d1e0e37dc96c932901ae3a2a06ec4310ca6132426386272b62315ca2840d984a206d2068c04101fa05146dd848723e6125c2534011801a189c0d48d79009a004479680d903ee414406884310c1241ac336906d25163e3c06d8eaf2856048406e40d1835200340088f2d1af200c48a1819c802300340d48d79009a189c336906d01a2136421881f720a20ffc9458f8f107e19bc7f886e90022182483594d5109e4a4c0e64011802226220e6c043108e213c41d87b5039a08320fbc66d01a210c400681a91af2189c9098f8f049600740fb87af108a100ca6a893f0c1241aa137c1290bf106a6128800d1ad209bc0ce800d035209cc1eb866d05320ffc7c08f5301b63b9409089d1029219bc37e4273835200c4137819d0862189c336840323e2003479f88eb25ee09ca0d4c26f033a10c4006862703520f5c1fe866d05160a5214cc00d12be1ec41298efb0e723fda145c26f033a05141454295809a092c7c0801d127e257c30487af29a63ef2145c00d204e00c44af87b104a620ec6068ff6835309bc0ce86ad035109ce30490ae84df1364123426d8b56098e063802718e9091e33680d084331f1c94041f7801a41b49668d7883b72114a0384932049075e006902481a319c406841c78abe4cf2068c0d1036b00347f240f98b1e0f42068c0d101d1035e3268fbc81a300348e280d1001a302406b40d1801a408c07c81a901d200348e2800d01a256b48d38129025e3a7417d8f1a83530034803419d801a408a07cc00d204d03a600680a481af315c17c40d1801a35a4803804d2b5a29e2052c2511ef501ae3338537180101a6044931d085501767fb837b2ae63cb200ecd69241a41b410e8f8e802b194c00b88b6801b007400a806902ea0034035805d04b6091c7fc400d801a01ac00e801500d205d4819400d803a005403485b718fe179c0068069003a49fc2db806b00ba494c1078c9f02ed003602e8031009a01a400e804703a210dc1e792531146115c5d0820f10b2215c42d81f703da211418d81c7276a019c00682f501a2118c11387ed0fde02943fb946c80d7017421b806b033a017421b937f020e136400e8069079e035c451811f025204cc07481b50506076c7028e972a5612ec94240e9886e0174451813302520074082937f020e005403482630431035e07480f9003a01a42d880d7026604a408f81ab00ba10dc9bf8107003a01a493b848b090601745d081a90b8e38146228e9702aa075c355419d80ba10dc035843700ba067445181330252047c00e810526fe041c00a8069036a098c33a821884c70174123c8a3023e06a210cce05188a06cc74b41b584aa3f7c0d4c05d00d210dc22b8d8b10b501ae03593ca833b03e433680e881f3007400a806918fe03a602e8069086e228c22b811f0266216c6c58ffe81af228c02ec015033a035c07c805d003a01a46b980e9035103e600e8069036a03e20d4d2d1050635ba07cc8a101f201a402e819d054e007400a843710ae446c88f932d04be05346b592d1050606a42558d2a81f3017433880f8835332bc18c87810826119c59e81a8833b01a40ce801d036b00540ba41138112044a0d9d28503ae104c9748467035348bc908419d802a347406b819d002a) (q (ReplayFast.packedGroup 6 0x42ac86b95011c9500a6313809d0c920274012802900fd0276085840323be007c5808025002210c432280d30ce20284197809d05350286338817101420a62069c6450806007c580810b03a20044319864b0ce228f451c83250d62199c3308a0903f228ea014c08706ae042c00885930b6e00a203fc10b0b6e0ffc06f401f8cde189c03f8649003e10bc1fd401f8c4e01fc324810b23be004403f801f086203ac069832e815f02bc35540eb8ce20c8a069c583058101fe08585b707f60094085801100fe1914628801480ff042c2db80110c4e19c4322836500e601fc18681e311be2044153407f8c8a042c00f803f00e6006403f4073821616d42db85a5004a112c0088627085618bc2668073060d02be11f822f2a7605b49009119092a02bc075401f8806009400f808706ae042c00891df0ce2034c1978a2506da0e6409ac1071e91034e09a80d3003e00940b886710d4e112c3138bc308d6069419882ff0cce209a0d2c10b274a4da209ac0d3004a007c085844b002207ac0079167228a4584578901a81a7042c8ef8025003e021c1ab80110b261914014c015172a32cc6658cd119be00d42b180d2803f100c09a80df1472009408588eb06ae28fc512867123be112c0e880110c4e18cc0d28029003e199c0c68a0905120db20d2d167066228f4333877314120a247f8401f947e289419f8a1500520b9c3338a0906ce007a09ac10b23be004406f86710f0a04965128a3903d6459c1468a3d0bde418a06fc10b004a074400886330b4a16d43388645068208b447585fe804b19bc0124077a0ba155c8304025804a10c408580110c4e19242d285b5058a009421880110c4e042c32485b706ca01dc313864901be042c2db83fb065901de3138011004a10c408586490b6e0d942da85a522820a8437091e7106217fa039cba919660694665401380262d6a012c0250216049401f80110c4e1924217807318a201da039c0250c4e1924217841d024a19c4085801100e61bcc3308235026a0f1c4538c9e826b1bcc11a813507422a020fcc5e903f108d61539167064615fc1258789065d04d601f878a80e700443138649085e107408581fb046a00fc163813504f6459c0398323874206b2163c0110c4e192421782c70afe092c1978a2b14ba1da452d42c7821606dc17782a0854f0d640d6427b8c4e07c48c78534826b189c938800f026a25dc33541b7874222aa0d6c3731fe9009608585b7024a00fc01281ad0dc201de1fd8076835b0494012810b0b6e00443228327228201ce2bf824b00e60cba012c10b0b6a16dc2c981250ce20044313837b0dc21bcc19482a707de0df4012864504f60d942ff8195035a066c0f181b71501009601f82dd059608bc9f2802524850a9e008810b0b2616dc2da86f30652189c319864506ca0d54333882f06e61e24191857f06b206340f182c7054d0dee008810b0b6e189c322914106f506de0db835e86f70d941fd829a86e7094c7f1436da0ba417c8278cc71e550d9686890ab034a392a1aad05d209e069470e43518402229a197d0d121ae42ac6638f4c824b189c09284310c92042c2da85a5024a484c1ff84310ce207440088633065e23ac1a086e123ce17fa1a0c32522ce1004014432f8b6a169421882c58ca631448f3412588060cbc09282c50022198451d8a39147a0bf62f4901a858b0b14197810b024a19c400883250533189c20e8299060a0bf40f5429990820af41e482990dc62bc466c432585360b968688d9f21c23fc4a418e4a81430df4370844f0cce02844138305001d0b161978633058a0b9204ec09d089e199c8a293a5232e003a172c0110ce2042c09291df05ca0cbc313841d06820c940854341866228fc51e829b144a16743c243379b2242a4110904e86630bfc15e432f82160494177432583a218cc014ca3f142a290451286f90ed200a2172cb4f16660b943b48b50824b00442c9810b0b6e0b9409283ff0c8a0c94196c8eb05360fbc2ff4325824a042c2db83ff0c660c94162c6f3058a063415f43258022164c08585b705ca049415042e5a1a2435c6cf90ab122a4372092c10b0b6a1bc4172840122ce16dc1ff8593002218cc0928a3f144a285415f832506b21aec0c686f30a722902092ca3f144a04941914329a2ce1004194835906450cae04790a88653459c200822886473fdc8478ffb210e00e49dd4317923a1a9c1829117114d0b1650c8a25147e0cac51e42bf849615fc51b424b84960afc1628e511ea10c3e1878e391e86053c767430f80ba377c0a88dca860f133445a42b3860a0aca177d167228e07aa174ca2d2b8a2952168c305057906b60d68906858f0a341438a06854f0a9c501424b8496153c7ac4085a39a0214630877714d50b162ad854d1e9d0b0651f8a370eea289215fc56f06ca155c7ad42bd8d4e0a7c126911703fa19aa0cac19511ae0a1c46d42a7854e281206cc64701b207aa155c2ab065e2c4c19b8b1885572ad454e8331153507e60fc8884854f27d419589f6854325ec1a08a31145d0a7653589ef0a42294214dca3f147a1d945204299813a2fb214ac3a31fed045e1ef811684530ca41148b17065a2c6a145d43128a63ca2139c0a90086476c064424b94da1062124c1730eae14fa0e3c71d038d091e42c87b9285508661ce8d32841700c4a7f4033843a00cc21e94d716cd) (ReplayFast.packedGroup 6 0x347044291825204cc75782fb1fed0a260d28fea84f715a4374885d12e5004e15c80128257415ca75907481bf037c82d411b823620e2001d2bb1c3e4ab475784c10005035638f83cf0982411c40a884710d204aa001c44300a603f40a181bf029a035400192d684c303f4498424d887a21fa122d3cd2729037e01c80df1c5100562a580150a0908fe70f81591d5d055e837855902ae01ba11ad06f001a41920fcc85910ae1ee488d825903f2539470141f99aee352ca1581f91a55055e0ab9352846300347f1422f84b23e32116c40f0836090a041c04123e63dbc243813f0152020a105c00d20bd03de38f80f6840356cc9d1407d8ab201f2040c14d010107e6265814129f61b043df9524834f10fc0d3407d80fa11720f8c47524ce46c20f6c00d200907a6006901683c7003480e41dd84a23de20dcc13302523ffc17d8ee6836f1d74ab880c8836b17cc95a41a5887a564a085c10b204904ae095931909dd031e07e80c6833716dc5fd4195802e2fb20c3c03905d505b62c6842a82ab0534a7d830e824b160439b410b801a4062084c40724d503e61a3833d0ef503de09987aa81d753ac7e640dfa9fe41e206cd40110fa149a058c1b51fc502be7fb800d1fe9029e810800d2059028605380c6813b050c07e95ba802319b40084085812e0f4a03fd14105dd01ce60482f8802f0b4c00b406b8c2a568a031c43701ed00a62d28154804b1654058402380224a6a00bc2dd00c50056099801e802319bc01486330022091400a810b0c4e005c2179277008e16dc0118087089e194c30684f724aa01ac1a98c7f03e20c9c2c788a68047042c00b85b7004a47cc313810b0ce2112c217890b0b6e011c01486330022091400a802318fe07ec04e8353010a066c13d40258216005c2db91f30022042c00b867124ee00a43198245002a15e441994c7035a477c2db8353021207aa00bc6330022091400a807f005218cc0088245002a042c012867100e6190c050810b0c6600441228015004a021c0398643005219c422786270c8e01ac3298017024a0a7c353831702da133407c4073821618cc0088245002a00a40128671089e021c32180730c8e01ac1938305052101ce3198011048a00540128643021600a4338844f010e189c323865307de0b44035c1eb06a60362012c0290c660044122801502160094225867100d600fc3218073045e02741a9827b0dc202140cd409da13e2a04456916f04f5021601f87350e4e0d4c1d483c3015d01ce321803f0c8e008a035c0110ce200942258633048a005401481e90216189c1ff8a3d11d6190c51c806b13f20c148a5829f0d4e0af439a8727222e191c3019551045900960088671035a18cc0088245002a042c014867100e600fc012835303e20fec7df82bf037220cc51b407383d218cc12283ff147a190c51c806b0f0a0c1414f86a7222e0bf451d406b866e17bc8658d9d1c8a082c8694029805218cc0088245002a042c039842f24ee1bbc04e80870ca6005c1ab925501d64aec03582f90b06021466f409d821601cc3198011048a005401486710896189c4858433035901ce3198011048a0054039807f8e7219c40d64073805200943198011048a0054085807300fe021c95d80592a5a02740be953b1966332c6688cc717fd02762258c9f01b101fe1fd86330022091400a810b004a00a43388073007e191c011915f0c4e289451e809d00fd008e225862703d607b4367890b0046072c0af839a80e719c4014844b004a18cc0088245002a042c31380df010e191c0af842b099a01cc14f86a7024a05b435595510bb645841d293a5228905b639a81ac824b0b3c16f824c81f31aacaa885db22c20e949d2958481bf0ffc51282e50c8e01cc04e915f1479027647587770eda28dc31c8a40805318cc0088245002a02748af80250216189c014927701be1c9427f9021010a1b84330820481bf042c01480df013903ae63f810a81bf477c93b94c7069100a600880290ce218cc122801501a71ce40d6402981a618cc0088245002a042c06f80290afe191c193402981a602743198011048a005481080290c660044122801522be021206fc6330022091400a8671204202748af86a7055e15e41ff882f01d5034e3388011035a042c15c8579021600443198245002a027433880d3007e00940f8858f0396008c8af864b01be092c1978a2b05d2285c52b8a5903ba16142f488870ba5037e3198011048a005439387350c8e19c404e915f004a042c0db80df0cca0212075cb45030e2cc206fc63300220914313890b08561aac233846918c9034e8af820f07fe1a9c1578a3d144a29043b690d12156367c3658e4a813b004433881ad0216009464f407387fe04944fc4029855e0e241c3904a804b18cc00882450c8600563378627013a0054324401f9d7a04a48474015821602743388029003e0094039805925760054a9682cf079101ce04e86710052007c012844b0c4e01cc48580d322fe0d440ca40d38032042c2da85b70b4a00fc3138e71089608bc100918f04c219ac3ab80ae813b00a400f802502161914338809d0143016495d952d078e0acc1e4409d885e0fec08580250896007c01486450ce2189c04e83c7046203e4453409d8c8a00a40858025003e00fc0fd8b01002210c42178231047e01fc14d86e10eae4464a82407fa1a2))))) (q (q (q (ReplayFast.packedGroup 6 0x12c883855d06f250d412d8ef701da549485041178506096c80040f782a60802019c04b087a041401980f724ee16dca76885910ae216c3dc911b063634cc8fe8091125e047c099814d041e4d1c61692710daa072c15c8cb1022e3b1a07bcd1529da21643dc8d3323fa3be409980f68067012c21e8105208608040198c370aba53b4a1a885910ae011407687b9223634cc8fe80911d2204cc0a68d251f420a8c91e834d263a2f0a100c04b087a1574a76943510ae216c07780f522360c6c79c8091125e0dc41008c35115d0806108826b0ffe31dc3e941fb801a407a050c0a103ab00440adc00d1d89054e018804b087a06349ed94cf16be040c42b94630a9612f488d82130446087c048815b06e209ac3ff8c170fa50286008800d0142407207bc1131ffd02860dc818d020a03dc33a80a08213044c7fa40a1802219dc26c93f518d20ecc05040f78062012c21e93db16be040c42b946301ee152c25e83792236084c111821f012205740ad826b0ffe1f4c5e58c3f16fe044a081c031009610f49ed8b5f10b2215c0ff94630f72446c1098d3301220dc4067815280c707b403181b88143050c95982b91bc21c3439d86950d26122cad782ba80c7028470a810903aa018c08141d5801a09646fa4109806200340fd8129021207520fdc00d255a37320f7c1290211075633b8e4a82074f2c42c825b0f7234cc0818dc48213158c38d810904ed06e614c8cbb020d040e7028baf0225028600680a0814b1c741c9827a814339240088e46810b003474d406b80224042030c43b26fd009e15c8781027a009c34b925907be0c5439a835e804f0ae41394013876e1cc412185770f3e1b848f3400380e2000c01385b1034a09040094027804e0184001807125860292013c00300e206940358003004e003403892c32271009e0018071034a009c035c2410b62004e0a1801280c301c400192c3004e41bc12c8f8e804f01c400192c3054d000e0138683034a0acc3ec8061000600340818f8c80c3009c34181a505661f640ee8002804f01c40d282b3010a01840138231000501861db8105085a051c398822d2746090c2bb8061084a1324050805900d607548a240a188fe15dc216951d12160812013c085034a0acc1db80fd02860ae417d8027113e01ac157869906b5009e03881a505660214001800d01fa050c15c80c508de031c05580e3004e028417d80110082041474d81b90aea1d442258249249e0e9c212890b2a7648bc0f741b9801a095486a90d9025217ea042c011010a000c052c00d045e4192042c1b9000740547f280030582029434181a500e216dc0fd836f0109000e159829104020a248358eaf00e2069403090690aea0edc0014061885a0182001c1a50252000a148c20105123abc06d8e1e85130acc0d282c10d061f640524205a45e338c10281c10e8622e43024201834a0bec0528fe483ab1b7c44a41a582ee06fc7f24177a38a00341298ff482571cb42bb84872b3101c60bb80710349020621b927280e3075403882010e72020409582bd0cf23fc42b4858908b9080604082bd0072003414f4071840201c40ea81470102003401c8e1d20ca4f6c12c88591fa23e32100c0710102080419a8e20840300e40388081053501c60ea812b010241bc10082891f1e09040a380fd00e10a26040825920dd0806040906f20d211d412c8f8f0522469a095c12b034b02047f0412b83aa0b1415987d9010207540958fe50566380c01c843d04020692095c1d5058a0acc040906d1c4a10f41448011058e04aa144c08120da0a2484041d5857a02047ef80391c0610f49ed93b110b211bc3dc808b024e0752169c43b1c510b161598081057a0b141698fdf274611bc01c8feb2762109c21e80110f310b4e12b8f72858b020415e8039058a3fac3cc93db087a11b442c93b111921ee42378599275e14f2162c081057a004416281a51bde096403741a5807210f40d2955f27610b164049080857b3f94040c08103da401c040c2bf010200e415e92bb136e004443182c5001a0b4c2d593b108de0d8c0d642d3801a0afc008808105660b1c0d642c5857a11dc04082bf057a26dc00882b3058e4712126c43904990af616282bf057a0904006809d03590af615e82c5057e020415986830e5a0b1c1ea82d18b124e52163c4310e5a15dc0828ba7289e090c9f687610992131c5e1879f0dbe514215ec011057a0b1670582c1007202048159015122e094c98187c51fee20ec0a3903e85830044981401381fa004a15fc0a503bb00340ee426d83da401a0dfc00d035906d610b81b483730034008913882ef2eec23b83fa8103020423b9579010302040f681b881834474331408183720afc0bb80fd01020b0413682bc81030afc0bb814301fa00f40dc82b3076e020415c80c501821b34a2b4081a14e00440408e591caa00ec6fc408181fa10f41288fcd04ca0204ae08e8d029a05640df85751f8d05de15f8176858300341288fb08103542438a846f01010afe19a81b8857b09540f142af8f2251f20dcd007037202941578763056616ac12983a11fed06e681182a704aa06e2159c68900221a1a157d00705660954157902885670acc05286870d061f648e242b380220acc12a90eb037343340dc92be85670044153c255054d0abe33c902c854f09447e0429f9c3a0a6e21e95628533) (ReplayFast.packedGroup 6 0x1dc080845727621ae442c846f0b261ee495093ad1fbe04b478941018022005408086870bce115c42d831b10ae446c42c87b90d72164c01a93b108de10c408793ad25423f7c8ca8127030e4e14a7d8547029a06c49a98a77008606820c3cdc717a622ba080c145002200540d44077801e054c006805d003e418403b8107281a21643dc93ad1df604b439c8fde80ef00440069067002a00d40a288971d5a06a47f88077030e04020d4c0350aee1cb4ad9850e82db10c4265813f02da54a20c3d3b10d72049c237859325c23f7a0a9c153001e007c0c380351e26512c7014187801e054c02e801f001a30e40838ead0afa04840c38ff082a70174007801f174e3f7c2628431002237940a292ad08de3b24a218ff1107a216c8f28eb9024e469a07cc43d08720da202ec00f0416560400f4021804a1ae200ac43b087241fa007c00f002a007c01a8021002210c402e80f9001a218c33e81db08aa21643dc883b07b60f742378593275a50ac08f812d25c23ecc75e41118f7220ec9d683db07ba047c096846f0b264b8480140f980ba004401a83d7020e003433e867b07fe03e487290df21b606a40a98fb681f30044431867d08ae21643dc8efb275a1ce43929187112e0c845208a19066608947fd40859eda00ec788405d80ba004461c856b001a407c21d8085048e115202ec4c5086200440838835041215cc60a817d230a142c1388d0f0501008600f859703c5003e00a801f00420f2c008824d001e017408880f91bd2503442c87b9275a3bec09687391c6503e61e58111002209342188035272a216442f93b10f7221cc23793ad0cfa3bec39c81b301f21e340968fb31b9103e66f58ddd0e8e03e20d9c55908bd04460088de31cc24e5442c87b9275a3bec09687391ff501766859189029a0444a7d805c83471b444be411199763c7a007c3cb00220934006800f08ae216442f87b91df621cc9d68e4307961ce438c808f002219f40888e6f1c66057619e827a82230f2c33e8719011e00342a881a31c95003e04781b306860f2c008824d1a1646240a68b89287e19f42f383d7080a04440dc807f0d961ae410785ef0b262bc4938800f131205720dcd4031d2104462f38011006a0f34a8a93950222216442b86cb0aee3bec2f79187294a2d5c28f86512b9106ce04781b307950446218939510b23becad484fb022106ce2f3801107ae101481d85e7006a54549ca88590d9619f477d85ef294a28f20d1c6e90e8e1de2010c015003e00d41e5808f002215f401081a3036637a4737856f12fa323c42c846f0f720bdca158dd28367179c2be8011006a0f5ca8a939510b23beca528405147a17bc2f489f9049e28ea0d1c57d0862004426285732b5221649ca89731cdd008604783cb0afa00d41eb943f0042563c1ee843d0096179c65d945f0bde3bf4202807f1479008621e83cb086213142b995a90041054e03f9464829710f49a9942d02964622067d11b044e46243f683710a59028630f843b272a217c44d95a510ae446c01a93d91f3e012c36581150f524e6c8c480cf05ea09a41339176802b054c00f80110796068c00a80a0834700442694153803e07a40068153203d065608f8c0d1ce905762e280430059054e21d94de829712b4aa287c4803f007c1184075824201d209cd373029e3a7a08bc147076615cc9b34111809610ec018939503fe215c076911b25ba06f200fc1ed003e07a4766817502b5040621d850481eb1d845a6872f06b901a624395a080bb01745ee401f803e08c2030c43d05a5007e00f8033801a359a00fc1ed006601840828069003e065c0838d1110b21ee46998633001a3b1462881b31d3501a600f825b001a3fd4319800d05063b1200fc43b03ee003426c815300d2100c68888590f7247f408f8133003e3ffc6508165008a4874217931d07d901a621d93d1001a136474d83b302ca04e444681c10af204e41d9836b02ca32bca6080ff08360c540ca867d19b9018621d803127160184082810700d2100c68888590296003412d861f0c66056c7fa83b32566378438c870d0c76164c63a8543039631449184069801a096c0348e2d04b20a0c6fa40698bce003412d825900d216c411e80ef993e3fd2034c04b001a10ec60e8c1f0aba50d4a2f939b01de03d41cf826704d2448a030c061020a041c0a981011a2221643dc91fd0266003420191df1a66044421780452422207c2d1846f090601a49568ffb19ae0e42034c5b3085e0034325851708a2045c5dc92b10bf601a40948110822f192c28b84510b6610bc006803100960de40888117256201a208bcc21299e3362080c00d006210ec66e811702b6157408981010a09054e33d81e2822f003476f82192729044676e8e89299e3732019c03303f5040e02294d9103e16a420140638fca1f9c3eb831b266a0442019c03300c60286083878f014103de00881e2814309d4018937d025e1eec3de831b0fd203cc8e894170345018e0fd8015a22205948e78049268209d40318677001a00c400a90dd03de3b6a00ac00d0062136421c945f002a083c4054063801a44440b293410022436476f8c4d1a6500ce0f681b900c602846398033031a03dc08b810302a653b442c92ad0f7234cc77b41038062012c21e93db16be040c42b945f03fe152c25e911b0426088c077821f01220574a4c41538062)) (q (ReplayFast.packedGroup 6 0x13a010c0a5004100ce01c843d011a075c04740218002003c038843d011a0184008802127b6216441d803b006600e4047926301d500ee03093db10b21ee421e803300724ec446493ad08de164c08f806f241d00ce000806b00c1008621e808d004200cc03b80f90076033c2bc94eb1f9e032c8a3809281f3000400780f7811e01c203bc0330002003c038843d00ee033c2bc80f7006e141408f80fd08c2024a07bc061002200047d38f811f5a1d1c065875914b9035e33e8060806700cc21e803900c254549ca93b1048a164c42c846f023e3bec037d2e1001e03f406b8092806701bc01b843d019e00cc282811f0002003c03880610022034480983b30e7203d493a8303054100ce000800f00e201842a3803304ae0eba067c0610002003c33e807080df01842188001001e01c40088fa71f0215449ef885f10ae216c439885110aa19f47d687470dd2149c3bc877d1d0e1c641c584cb02765474289846f0dde2e1c53580ed0dae06ea010c001001e01c4046802101ee033c07b8039087a01ba07bc001001e01c40688c4b00d1033e01d808e804302342628573019e0082068c001177d008603084310002003c038800d07f6522c0108a3d06561ba485540cf8002003c03883bf12350296000800f00e219ec03040a1807a03f419d814523ae0b3c00d92ae80c3078c12a804f001e0b54030800d0b2e3872030c061011a0f2c02740258986009204ec23b01270004605800e80ef00042ae8551217101d60008f7680d3041401e801e80b7000478b404f800207b2004c0031e25000600480f70001002612a800d00123f8a00fc3b32252050c07e8173003e528a004c0010022078c00780970532016c0008011001a0024083804f1d8a1f5474d8c510225013e027800d001e08ec02d81af202d002602d800f0012013e0ea8000803f006c210400183f600340004005812e2e9c1d9911301a20b8416d818b225100060008005003e49fc0ce848724fe18cc0d5873902920eec0c18640803f0014000927f02d600048f985b3001e49fc7b78487012e18cc0d592c3085a1ce40a482b500d2144c33e8e3d0dea131c26287110f06337c24d8cd705b63364374818b0539001e0659002800b001400086832382003a002c005020e00040ad800f0476336a002d01d00020014007823b000206bc0274005801e025c21d800f04b237d47b793db00ea3a22000c00d202e003480f800d000a003c0008097035900160068001001e025c002843b0006041c9c5803700ed0016007809722124072000c1e903f6007c0028001001a003c00192a902d5000600f800f00060ecc000800f04c2151c22c4001800a007c0008e0910ae211442f87a710b21f5c007800307664b0c70885cb2456012400382612252475c0a6820f27a617d433e8579255a1ba46ea4001801a007c0029395001e000c1d9843b10b2215c3dc911b0126000496e91288127309c007800307663a6c13092ad0331007e002801f037e02740068e1d17720944049409d820e10ec006934f10ae446c9c58001006e44bc7c68c8700e5007e002801f020e003c00692c31fea406c052867d2041024e0398df4803f0014083800d003e01de7bc8c5100e5007e21d88d2800b003480f800d203a003c00f810700060014006825b1c5a003c12c8df5001308ec04e40058aba007c083800f0006116442f8857113601dc002815b0012016e006804f84b63fd2004c00f2236187c21d805b04be1a048ff8093068a1d8c004804f1eca0dd47758161097e230a002c45910ae21643dc9543000a309a03bc2a5001d01860069108803f00340ad8e09001a1f5480e8c511d36096c084400f801e007c12a800d203a018403b800f0142007a014c44d0b8e057c0149230814300341428c5100e606b203bc00f03ba007a030c00f03d900565078a130bd22842007c00f04aa0052007c0a1001e01840078077050a26dc14c40c1a856053c06040a19ae201de00680771acd0206008901e80ef003c0068011203e0034142803508764e5435c93b110b209442c9846f0f7247f408f81ad0f863de2037c00d27663ec2030c43d27b61b2c42b82870fb5017602e8621102e196432b87010b0a207202ec6d90db6196a019c1470e7249d40b180bb069d009630f929f0a4d0086ad49480802b00cc007c01f07ae003c00a802101f2018405084570d7226dc02e80252a1632ec0fc834a80c3007c1eb800f002a008407c807700ba00d4342864b00c24f6435c84570b36215c88d806f00961b2c08a9189273607d417a8371044e14b43f6406f936e380a030c3d701f2115c42b911b10b61ae42c9806f20fa50045ee86cb22c63adc0a6820f0bbe3e52010c01f001e00540108061001e01dc7f8801f002a020432589b70566179c701843d00961b2c08a86b908ae4e6c0fa82f50b36033c42b408187ae01bc0d18f3280c326dc01a83d700c21ae422b88590f7220ec9d6811f0202009465d806f04b230347b94025936e2fd45fb8ddb004a3cca010c01f002a003c02e857300ee3fc44db800d029638740408c85190600820a5c03507ae01bc2b4814b028a480ca1040a19e66055c83e407780ee003c00f8015006a19cc4db8081014104067ef950b025a3cca050c00d20ca4f648314077803e003c00a89b7001a419470e80a120cd0056007801102a6005402e801f006a) (q (ReplayFast.packedGroup 6 0x15ccad4920481bb0364018844900d601d4132924104aa232c3e287cb03d2146441d8efb10e619e48dd871900c20a3425784ad0efd03660018020818b003c00085e70143023c136400f8002003c0328405003a028402d8101287e062a00ec01d251902862248051003202840138031043a50fc9fb814d043653ec0ae40a1974e01f612b80ae80330f2c0ec400f804a000403e81050042051432580fd1aa62e940078018804f023c0ca40198862051407e8d53000a00f46dd83fb08a2125c759913514e2006406184f30856057c2c6400f974e246c14b80a0800b459c37780c4800347cc002800123824a8c2cf85ad001e009c02d821502c1003e10c800e800300142168487089203640328031003a090c9fb81611bca444c000816281b3001403e8241020101f600187c100ed001600292a3046e009e21684871bca444c013825903ba055c06d81e2804f01bc0a980db0195003e216848700fa082c0f580cf028a379488991e7079e14340d68147001e15dc0404005800a0094018842d090e11246f2911301b2096406e812b02b2029c013815a82b3121c2168de5021503760f681dd07ce055a06cd113090e10b46f28145008a01bc0a98159047203b406180c50eba0c0c44e85470aee03640304005820a00941228021000a0372122c64b0042051407e8d530d01017e0ef805f04d9090e9068518848305848988134847f214ca3b423d80d644c40654231a3f64e3ca3b4001800208fa117c00105290076000801c845b000463d422780020ab2112c001107d088e000921e843f0004a55421b80024f8210cc001172d084e00090f884230004675420b80022e62102c00117c108060008cf083ff000467041fb800233220fcc0011ead07de0008cf883eb000467a41ef8002339a0f6c00121ed07ae0008da683d300047e041e3800243320efc0012051077600090f083b7000487d41d7800241c20eac00120d107360008c8a8397000464441bf800232320ddc00121d506e600090e88367000487341b180023d420d6c0011b4506ae00090b28353000485241a3800242b20d0c001215d067600090b6832b0004858418b80023cfa0c3c001196d060e00090b482e70004879416d800236a20b5c00121f9058e000906a82c30004796415f8002315a0aec0011d95056e0008e9c82af0004773415580023ba20a9c0011d15052e0008ee0828f000469a411580023b62088c0011d5d0426000906c820f0004877410180023d4a07cc00119d903be000901481d7000481340df8002382a06bc0012055034e00090ce81a3000486440cf8002365a065c0011f5d02e600090ca814b0004863409d8002417204ac0011995024e00090d0810b00046d04081800236aa03ec0011a8101de0008d7880eb00047d1406f80023ef2035c0011f1d01860008fc480b70004783405180023dea027c0011f7500ee0008fc28067000461140278aa60362012c0011e35008e11d8cdb181500860008d68801f11242a98024801b408c000c00d0042008c0078001012e000c21d8107001a013c01c938b202d008e006804f001e000404b806101a60b42000c00d00023822010c08100c1001e0a48a9e8003018400881fb001e0084000824100c216ac006800704a603ba003c007046100060038033031a000401c8021087a4e54a8a95232762216442f88570b2611bc3dc883b100e446c9d6811f025a008c0ca802704ca01f4331814d03220a3c10792710c3640ba013c46f0435008e3dc93ad023e018431f80228003001c0008033004210f401d802700b64f6a000c08d00c2004400087dc80770184218808d000e00cc0c6843d002200043ee93db0566215c02d872d2236047c04a933b02a9001e046803b009e02340478051009e00e40308021001e08ec019818d2a2a09142c9812d03d60c0c33e8583193e001a028c04f011a023c01c8061021e0084142803303a210f43199395048a0b4442c885f10ae04b438c872d022221cc88d856f04f64a5c0c8838d072e1b6404880510ff20972013c18d00c218cc0d58001001e04bc09681df1972009c844405b90b2215c3dc911b1342022a019c10700420184007800100e219ec04e402180b601ac0198021087a023403080110002037c03a825100724e2c7e6405b80de00cc010806b087a01d403b805a80eb01ac0308011000209447d5406f80d600cc030801100023e5c03b905a80d700cc21e806b00de00e403a82512ac501d621e802100de00e49c5806b00663e4413280c100fa094cae0814d0a6101be0358033004210f4000806f006e09449c5905280df01ac019802100023e947c58265017101ae019806b001a01841688739033901ae03a80330002173a02dc03900c200442b58c8f119214142378593023e04b49708fa08067016c0198021001a01ac21e805b00724e2c7d8406b80b600e40308021001a10f42b58c8f119207340b5405b804210f40008075006e4e2c8048075006e008421e80d7031a018431981ab000215ac28281211896034474c873901121cdca7d853302d90086010805b00d601bc2a0807780c24f6c42c8cbf232901be02d803300d7008403584e51dfd01ae02d808d0602008402d8039087a4ec4237806b29d63c22035c06100223c3c7c08245023e00e4a8a859305a219f49708719010a0574780405b8042016a01dc5e7011e) (ReplayFast.packedGroup 6 0x35c000c00f001600dc060815b006e023400a801d003e00040bb813d178e0c640548089001a00840af84cb05e600f49dc92d50d8212043559201110601fa00ec1df04aa00da00ad4e1001700dc00e826d0c96002c132803f003e005401592c302ee013c89880a5012a07ec320404f8372084407c8640807f09f446d402b810a49fc3e04015801602340008265003e192c01092c3007e16dc93b848304fe00ac03986e30dbe005407c402b89b215845068583015e0e3c0988a07139600ac3cd80b70936284c4de84a9141500fe3e4800b04a208f200ec03704da002c00f801d0c9600fc2dd8682807f002c21340378162002e005801f801e03cc0188449003e4dcc0a6814f29f6056a00fc00f01e600c4224801f0cba4b240f293730f6240bc0a687b909a2524c045401f80621974079813880271974006400b8026008400585bb006d002e00f800b001e009ea70826c801703ac005800f003e04bc11d803f0c96077c9a385b724ee3bcc18180bd03c1002e00f800f0c3e002c12d80e4803f007c01380378bce023405040278a0e003200fc08d003e009c00f800d01de023401b8311047600fc007864b0b9651dc99483fb1de62bcc423884d109e042c13687b910763bec43987cd0afa4eb41068719265a029c0c981910bde1dfa01bc08d0c6601f200fc0eb001a08ec077842d001e488c0ad8487035e3eca009c013004203ac046821f03be4b0c0504013803e004c029800f009e04bc01b40138026007c038805381de014c92e826c80ff56c417892a080e301c4057873900ea032c77d884728ed01c6007812d04ae00de03a80cb047e4eb200fc01f00a203bc01b8070803f179c8f884031ede007a038c00f28ee211c3dc937b0019007e077800f2446056a009c013011a0f2c18540138026007c7b7821f001e07a40f181bb006e51dc429937a803f003c00f825903c6488c0ab401f801e032c9118152802756d40f5400f804a0006046818d001e00040098159007211d400f804b246a45248d3884302661ed47ef892f00ce083c076840c803f003c0ac8039003e07c406a8d66803f007c0ac800f00fe01c480c407f8026023a017c871248d004e07b80310096063404680010086004c00784d900fe056491a91ad1086047c09987b5015e019c95982b901da00ba07bc18d011a0004009807f004219ec07d400f81ee02340c680d500fe0564087800103a218cc010800f016103de006808d031a035403f81450cfa19ec0028013080a009c51e86e9014d03560ac818d011a000400980f701f5023e00f8fe880ff041c0b0407781aa03ba007c039079a09942249241124e1f143e5883b1136003c1ee401f831a0234009801f00ee09b403f9149004101fe03b810704a602bc5d3800c80ef023400f844902b2058403f8077060246b4094818680ef0234180807703aa10c4112812a80ff063404681590072004c000801f00fe11d48dd88431902023c6138187a55a0442047c18d011a004c00f8159000201fc23a91bb10722114047947701dd05860ac808d02c202341e5818e82c3179c04780b082b30634046801304d9007e046818d003d049e1e781a6800b2bf400240838112020a00bc2cb002d046e154828a80ff09b401c8449080a01fc03b81d5021215cc1129205025620ec218913f046901fe04783cb255a00340ad8ba70cfa0514057807f014e049c27a4071823648da00fc013000204140ac816101ee136401f844900e2061c33d81a90356014c30f92ad003e0574057822f01a905860b080f78bce03da0b0c071030e0cec0d141598026000407dd3bf00e1004e00084490026000c07d8021006204342db82271e72232c3e280ed0f72098c0458133015d0436058810784aa077a07dc00302ea0032072c0c7015d004e00980ee818f057c089815a80270004009867b03be0a0c048c25b015d004e00080e50002031c0758403020a011c22494771096213c43c87cd01f6004c04881eb03ba4a542498233097a152432885228123014c224861f05b20432009c403002647c40dd4013a8ee213c3e6884d1136172c02984490c3e4d3432a80130366147c04840138c96462c2168e810b26169c118825b0dce1a0400980ae81f7100c023851701f604340f58031020e051e9568156821b51dc426889b0b960a14224864b0c3e44049a6825b04d2195425f80af07663bcc59a86810ec61d348dc82c281f751dc42787cd0b96014c2248175255a06ec042814b269a48cc0868090818f4aac00d80c7015e096c0ef40e5a3be4aa420140dd8b66122ca6c4001804a014400080c584a202c200ec25503d500662f38403003900060288001020a031406e8019014101f61e5826c8033006403e80e5287e09b2072c5e701f6061c07286a908ea166452240fb80420ecc01e801f0332098206ec0c500a2000408280dd00fa03bc07d81470cf603aa0a3c0370042041c0ad81df255a187c119810a820f0f3c22484c10252309c91987b7223620543278f3881f7050c1d98045089203f41529129038a03e40a68547003e041c2bc84bd266219f443a80fb03d9037606e829301dd03760778257015e00841d99477109621e4022844901fa44a45db814d0a8e4cc40af801f02150316000800c80bb1c7c1378066801f46ec238847900b90006012800f0002031406c80dd042a02c2095c031098a)))) (q (q (ReplayFast.packedGroup 6 0x21c004844d098a20dc2b88d0f005e05bc9d040098056010421683eb093a002403480af085a014404b809d000604d41c7804107d60fe4a0492770b66007404c80151e6201e457385be802b014404b805900f607f49608014801310b424e80a7005601041f583f92812164c0288097000601640298065001204040d8805b00cd01960578051012e01641c781630246020c088405b802249dc0fc81b500b5014e020842d07d60fe4a0480650f3a1e5c029406987f2014404b805900cf4bb4341406580a2025c001805900ca014c30886c5056101967988f5f078100ae020842d07d60fe40288097000600ac159873129ea31640c2405d885a01041f583f900a2025c02ac763056500ae020842d2812014402c808700aa11342628c010856162c01580e3093600b410184e9039d00ae2268087098a10ac84b85450ae219a4015875a80ab014402c80550136052490c405580a2025c00185810e62016404d81490a35014e5138a2f094228a2028c00101bd013e04b80b08097055431a81148093065c069404780020044006404589262d94953403f8c3e035a017c6a1099e00ac073853a8057133c387842a8053094c05840278aaa05449d687b70f7a21443f4952721c6469a006c0df0017002c00640238986049a00dc2130c6a078a00bc0ef0c6a035a005c00b002e008c06b819703bd005e00b801b075604bc8d6803126fa1eec18d81f3035202543de913d0ac2041404b808701ba040c2378483005e13ac9588d2f0031008e00b80248037025c0b68635019d00660d8817301e2034200bc0270032008c0228143020a025c00b801a80471764117802326d2012405780d727e2077c077861f088201da011c0970037008408580d703be0c740774019804e011400c83b3028600a40a183b3012e008c33e80f5003620cc2bc808102da02fc9e081ac8047050c0828017889a30540b8817d002e079c138815f05c5006e0a183b3045a19f4419857903820534085944701dd00662ec80970042009c057802b26d2006c60a8271089a005c0be81710a2e0114082808701ae057c0ad820722da0ee40e18575014e071c43488450032008a015c22f015e042c077852508de49dc011402982ca4ab40cc81c0804f017c06b867b04da025c0109235107221140758c9301dd008e12b805080170034058800b020e02c40d28025004e00a415f400b801a002c0d280030042035c011842701d201140158b9f02ca549494280a905460c5407f841b02be021c02a402b8062056c2608c270f6e077c8cf80ee804726dc136400b81ae069400580230053057c03940238286010c0018b9d004203a43ec8043010e008c0af815b02ca549494280a901fe106c0b38054804700c42608129184e46b43db87bb0f7a0674422831b227a157c27591f50351006693b842f010e03bc0af8105021600a4a34400b818a0142000c00b00220002007c7411b620032000c0190002008c01f81bb001e000c0f5804b00624ab40ab84c10252309c3db87bb0f7a211418d913d03c6110c1fa94e924fa019a007c6750046006400081ed001e000c11a81eb0442012c018892f0f621ee401f81bb184e051a007c02303da33bc1008019089600ac000803f0376003c0f5867703b6078c1e78443255a055c2608069015e071c4348845102a145430e82570b8e07a427c8cd4801f00040258031255a055c0948c27247e4bd43dd87bd03d2083c18d913d00ce03b4137840d015e19dc0074023803200ac023804f004601c40188085001a09543398111011a3fc2027c675008f006403e8047007e0acc000857502d200c4025800104aa07540888c270f761ef418d913d00ce0174076945d015d011e015807d007e0194201804f0cee096402380af0e82003438f8a3e808f012c018800100a6022400081ff076a4acc02386951bf50236094871b0abe231a044cc2702521eec3de92f5063644f410780670a5603b42068060810b4ab40004047808e04141d992b302860ae46f0870d0e7648bc245954a80fb000406c803f0042006433b804f0122000403e80f900d101f6000807d00d2050c34786990dbe08140fb873b02521c6c3748ad480fb07fc034404f80024ab400c403f803200ac011cd99000100660ef8023009e01f4011801904aa179c223809d0396073401f407d804601c606c80008033008c00c804f84aa3fa200cc255004600ac0008003013a042420180190926036c0238a350222531c7da8a768047042c011802b009e012c018837904b602bc063821e80a709640638152809f008c2a480210cee014c26c85790002152425e80fd026e06f40e2814d009e0462029c15b0a5e03ba027ccbd0129008e0068675004500fea6a884f0f6a1f3427e4023805610a401080010046087a01bc55323dd00ae086805f0003009400580110001007e24b8fb51b75007605c8217019500564df8a290946289a009c42d008a121c09f80a90da654a40ba80c9199a52b2000c1070001003e38e81da8003000404683cb016100060ef8001001e087c13680b10476004c00a825b001a06bc057401581de0c240ad40138476004c0488113035e07fa009c23b025e03ac0488113193e04f43c086e30dbe0f9435140018002004c10986750469004e00780130b7609b2009c8f30cea0004449400f801e008413681750025003e10f81de8017) (ReplayFast.packedGroup 6 0x5c35681e8802f121c0018103000600840268007002e04740ee403780ea09440074035800e068400c815d0986000c01080110cf2060c19c819c804f001c0134033803606aa014c21f008e561c00b400b84aa002a002c005005100c600282b2805f0014086402d800a139a011c0051fe1006e0288005136d006644b8050802f001411a4015800a075a009c00502c5003e0028fe0801b0014058400b80d600160288013002200140038016800b004c33d8051012e100c00280130022005400440058016056c009801102160024431800f028a03bc02880970042004c008800502160024018804d29aa124c934884708de20ec106859325c2088a002c0050cf6004a002c0eb00a2010c00c80130216004404b85e7080a3bcc002800f0019001600980110bce042c00481450036007c33e80d302d60014a83401b802600442f3810b0012051400f867d000a2cfca3280928033014400980110012025c0bc40138032004c003810a802703bc028810503be002c04b80210b2e09b400982051ce60034a1c8259029601b40a94013804a014404b80210062004a00cc01b00a2077c016801900be002404b81752b710066028802d0032077c04b8021007e008a016c0512222053400c84c3012e008407794470aa619dc053401b8032003e012800f00a10066005815a8027048497c400f8242025c0108031098646fc0a88062801b0144025800b80a2003400d80af005e025c010803100160044007826d0f6604b404587bd0fd2004c0a6817b0b2e076c05681dc8027014400d80af00160044007800d04da1ecc0968097004200c404587bb063609d4a719114801f0bb4028400b80a2002409f800d0016059400d80af0032025c1ff83ab025a2742005c05129f6002a006c051001a059488888970011003602880970026014400680110015003600d802f0e8202bc006800f03b606ec38e92e4801b0144017854704961134006400f805e160c017801b001e02ba00dc05100360bb4028801b0066050461c802c8067014400c802f012e51642bf824b08c900b6028802f0b02004400c80970026001413684050b2e07740f6803703b5006e00c802f0d02014400d8165001200b40178124803700242658cae803319d40048051112e19d433d80510756025c010802d0032489c00d402f805e19dc004402f8cfa00cc01a826d007200ba00dc0510092006a01cc051012e004c028803304da00e400887b28073004401680970042165c0ee922703c500d60288097002500ce0288165077e4444005813b0aee0702017c5970037006c028400d82f6027c13a800c805b0144016800b089a05ec8be402d98720142003c00700a100ae01a9268800f00ac004802f106a00b4015844d02fa48ec003402f80560824004402d820a00b4226802b001213143a9802b02e211340cf8180805b15d40b8844d005600244d2874f098a00b4abb8087077e045c066936702fa0ef424d8b91015e0c7c05a86a51a1e18c42158509045100b62ba8171212e0024015c01126820432006c877070621b2003c75b02fe0032001c0070005009e128806e803b10fc022400d870e027a003c09700a100060108051012e000400680af031a001c243800900220432003c03d00a2016404b800104da0b54008800902921ce421880070572222c5c1835f06c20ddc1e4933b036e009c3ce801c804f1b8c0fa809501f207bc1fd8b3e800f001c0df82510065001e00880090862120424480870c1e4ac403f8007003a16043ce8679062617040598882803b10c424480870c1e01fc39c81490e6e144426491e7110602cc0704015a3e209b2006c00d0041001e043869a8003001c028801d000202bc006c051012e00a2000c00102920022000c00704da0004006805105aa009c05580a3002a0164043803d0c1e025c0018431010e00940af815b007250dc085844d098a10ac96a92b0804f000400a803d0056014404b8003018603b4006802d05aa009406b815b285604843de87e90ada029c687810b088a009a016c00704d900560008051000e003417b80148057013c028401d8022005616a826c80130004006400780a2025c058800724ee041a003c00100a2025c003800d0022109a003c007250e001c166940900a2016404381d328a5001e020842d07d60fe4a04805117ca025c02c800905b6007424e8007002a00ac341872d287500ae216804107d60fe4a0482d722ca0b6c5f28059010e113c13c822b0cd610942c5850b0e560622003c05100b20104a048009003a025c00180070b01007616b8087089a54b426294af02fe4e842a2858b01c6126c01686a124be49dc318400780a210b400e804107d60fe4a04800905ae45945f28097010e1cc40158385071200bc341844f000e19aa017c2db0c8100ae216801d0012014416d804107d60fe45f2809700b2021c8c886410d05007600482c9008210b41f583f92812014404b8059015e005401591910d0600741bf809880570054057842d00820fac1fc94090592014404b838507022bfc00ec7910336007200ac05d014d0026020842d07d60fe4028809700aa014404b800300b2029c00480150106061200ec79d04510056020842d07d60fe4a048be5010e113426285711a1e00bc9d0850b126a162c39585bd0d5602ac02c8087005a18940e4811a8013029c216940900a2)) (q (ReplayFast.packedGroup 3 0xac249810a8027002c00181750086001c0a2801f07fa00140078013006a00c2007c01b0066095400740138aee12240a280191d921cb43ec84c9015e0c8415582b70176007453840058006002c0ba814504da006c947800b0036004400284bb002a094c057802d23a9001600d8431028a144c39c80048017002c01b801b0026124c00180070022218c010804d002e11bc0154013800e009c009401da9420c0a00bc00b006e006c01484310022000c0108145009a4a3c0028739069e144c2a384bb002a009c128801d00761d1c0304005800a02ba00ac0030042001c00980150672008a005c01704b2002c00bc0290006) (q (ReplayFast.packedGroup 1 0x3412980af0e723bec8e94007800a000c01280570001000e00180058012004401740038016000c0ba800508de003c00980070022218c0018021009a) (ReplayFast.packedGroup 0 0x1de000415f800c80030014001802500020134003826d0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33272 : (runProg 6 (evenMask 217) (s33272,get4 s33272 0) p33272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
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
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h22 h36 h38 h44 h72 h74 h85 h99 h104 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s33272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R (R Z7586 u21 21) u85 85),(R u1 Z3 1)⟩,⟨(R u91 Z971 91),(R (R Z4794 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z6317 u104 104),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u120 Z2679 120),Z7094,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z191,Z3776,Z7682,Z191⟩,⟨(R Z1198 u85 85),Z5039,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u74 Z2150 74),Z6452,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u120 (R Z2906 u104 104) 120),Z7305,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4032 u8 8) u72 72),Z7836,(R u74 Z605 74)⟩,⟨(R u91 Z1423 91),Z5400,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2368,Z6664,Z2368,Z2368⟩,⟨(R u57 Z3117 57),Z7400,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z771,(R Z4560 u36 36),Z771,Z771⟩,⟨(R u91 Z1591 91),Z5946,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6826,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u120 Z3292 120),(R (R Z7497 u21 21) u85 85),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R (R (R Z7604 u21 21) u85 85) u99 99),(R u65 Z28 65)⟩,⟨Z1008,(R (R Z4846 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u101 Z1898 101),(R Z6368 u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2712 37),Z7112,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z352,Z3841,Z7728,Z352⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5131,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2226 44),(R Z6500 u99 99),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2940 121),(R (R Z7327 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u6 Z673 6),Z4160,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R Z1498 u85 85),(R Z5670 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2401,Z6738,Z2401,Z2401⟩,⟨Z3180,(R (R Z7419 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z796,Z4666,Z796,Z796⟩,⟨Z1630,Z6022,Z1630,Z1630⟩,⟨Z2571,(R Z6857 u104 104),Z2571,Z2571⟩,⟨Z3317,Z7520,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R (R Z7629 u21 21) u85 85),(R u65 Z65 65)⟩,⟨Z1031,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1031,Z1031⟩,⟨(R u37 Z1970 37),(R (R Z6406 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2784,Z7136,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z506 74),Z3884,Z7758,(R u74 Z506 74)⟩,⟨Z1355,Z5169,Z1355,Z1355⟩,⟨(R u37 Z2285 37),Z6564,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2956 57),Z7348,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z707,(R Z4276 u36 36),Z707,Z707⟩,⟨Z1516,(R Z5765 u36 36),Z1516,Z1516⟩,⟨Z2432,(R Z6785 u104 104),Z2432,Z2432⟩,⟨Z3208,Z7447,Z3208,Z3208⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4744 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1653,Z6160,Z1653,Z1653⟩,⟨Z2591,Z6882,Z2591,Z2591⟩,⟨Z3380,(R Z7543 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3696,(R Z7655 u99 99),(R u65 Z126 65)⟩,⟨Z1154,(R (R Z4891 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u57 Z2074 57),(R (R Z6430 u21 21) u85 85),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u120 Z2837 120),Z7165,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4000 u8 8) u72 72),(R Z7793 u99 99),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),Z5354,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2341,(R Z6608 u104 104),Z2341,Z2341⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7371 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z747,(R Z4476 u36 36),Z747,Z747⟩,⟨(R Z1552 u86 86),Z5809,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u44 Z2448 44),(R (R Z6806 u21 21) u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3263,Z7477,Z3263,Z3263⟩⟩,⟨⟨Z918,(R (R Z4767 u8 8) u72 72),Z918,Z918⟩,⟨Z1750,(R Z6264 u104 104),Z1750,Z1750⟩,⟨(R Z2644 u99 99),Z7076,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3463,(R (R Z7568 u21 21) u85 85),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3563,(R (R Z7591 u21 21) u85 85),(R u1 Z11 1)⟩,⟨(R u91 Z980 91),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),Z6329,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2684 120),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3792,Z7691,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u22 Z1203 22),Z5076,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u74 Z2162 74),(R Z6461 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z7311 u99 99),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z619,(R (R Z4044 u8 8) u72 72),Z7846,Z619⟩,⟨(R u91 Z1427 91),Z5415,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2375,Z6689,Z2375,Z2375⟩,⟨(R u121 Z3136 121),Z7405,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z775,(R Z4578 u36 36),Z775,Z775⟩,⟨(R u91 Z1598 91),(R (R Z5978 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),Z6833,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3300,Z7501,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u65 Z32 65)⟩,⟨Z1013,(R (R Z4851 u8 8) u72 72),Z1013,Z1013⟩,⟨(R u101 Z1903 101),Z6388,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2732 101),Z7116,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3861,(R Z7737 u99 99),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5148 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2233 44),Z6522,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2944 121),Z7332,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u6 Z680 6),Z4178,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u22 Z1502 22),Z5693,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2411,Z6765,Z2411,Z2411⟩,⟨Z3194,Z7423,Z3194,Z3194⟩⟩,⟨⟨(R Z803 u8 8),Z4688,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1635,Z6113,Z1635,Z1635⟩,⟨Z2579,(R Z6861 u104 104),Z2579,Z2579⟩,⟨Z3327,Z7528,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z7637,Z88⟩,⟨Z1037,(R (R Z4874 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u37 Z1974 37),(R (R Z6410 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2804 u86 86),(R Z7143 u99 99),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u74 Z510 74),Z3891,(R (R Z7771 u99 99) u104 104),(R u74 Z510 74)⟩,⟨(R u91 Z1379 91),Z5176,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),(R (R Z6570 u99 99) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2976 121),(R Z7353 u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4302,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1523,(R Z5773 u36 36),Z1523,Z1523⟩,⟨(R u44 Z2436 44),(R (R Z6793 u21 21) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3220,(R (R Z7453 u99 99) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4752 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1657,Z6239,Z1657,Z1657⟩,⟨Z2597,Z7057,Z2597,Z2597⟩,⟨Z3386,Z7553,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3742,(R Z7661 u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨Z1168,(R (R Z4901 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u121 Z2102 121),(R (R Z6436 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2847,Z7169,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4008 u8 8) u72 72),(R Z7804 u104 104),(R u91 Z558 91)⟩,⟨(R u27 Z1396 27),Z5365,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2350 u38 38),(R Z6613 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u44 Z3069 44),(R Z7375 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z754,Z4502,Z754,Z754⟩,⟨(R u27 Z1559 27),Z5840,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2452 44),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3268,Z7482,Z3268,Z3268⟩⟩,⟨⟨(R Z930 u86 86),(R (R Z4775 u8 8) u72 72),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1754,Z6276,Z1754,Z1754⟩,⟨Z2649,Z7080,Z2649,Z2649⟩,⟨Z3472,(R (R Z7573 u21 21) u85 85),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R (R Z7595 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z992,(R (R Z4821 u8 8) u72 72),Z992,Z992⟩,⟨(R u101 Z1890 101),Z6338,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2688,(R (R Z7103 u21 21) u85 85),Z2688,Z2688⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3811,(R Z7700 u99 99),(R (R Z322 u5 5) u8 8)⟩,⟨Z1232,Z5082,Z1232,Z1232⟩,⟨(R u44 Z2172 44),Z6472,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2931 121),Z7318,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4114,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1469 u21 21),Z5587,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2379,Z6695,Z2379,Z2379⟩,⟨(R u121 Z3143 121),Z7410,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z780,Z4610,Z780,Z780⟩,⟨Z1621,(R Z5993 u99 99),Z1621,Z1621⟩,⟨Z2537,(R Z6839 u99 99),Z2537,Z2537⟩,⟨(R u120 Z3304 120),Z7506,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3615,(R (R Z7619 u21 21) u85 85),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1019,(R (R Z4857 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u101 Z1939 101),Z6392,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2748 u85 85),Z7124,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u74 Z488 74),Z3873,(R Z7744 u104 104),(R u74 Z488 74)⟩,⟨(R Z1331 u10 10),(R Z5152 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2242 44),Z6528,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2948 57),Z7337,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z687,Z4210,Z687,Z687⟩,⟨Z1507,(R Z5710 u36 36),Z1507,Z1507⟩,⟨Z2416,Z6769,Z2416,Z2416⟩,⟨Z3200,Z7429,Z3200,Z3200⟩⟩,⟨⟨Z810,Z4724,Z810,Z810⟩,⟨Z1642,Z6124,Z1642,Z1642⟩,⟨Z2583,Z6871,Z2583,Z2583⟩,⟨Z3352,(R Z7533 u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R Z7644 u104 104),(R u1 Z100 1)⟩,⟨(R u22 (R u6 Z1107 6) 22),(R (R Z4880 u8 8) u72 72),(R u22 (R u6 Z1107 6) 22),(R u22 (R u6 Z1107 6) 22)⟩,⟨(R (R Z2009 u99 99) u104 104),(R (R (R Z6416 u21 21) u85 85) u99 99),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨Z2821,(R Z7149 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3980 u8 8) u72 72),(R (R Z7775 u99 99) u104 104),(R u27 Z522 27)⟩,⟨(R u91 Z1383 91),Z5181,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),(R Z6580 u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2980 121),Z7358,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z728,(R Z4384 u36 36),Z728,Z728⟩,⟨Z1538,(R Z5778 u36 36),Z1538,Z1538⟩,⟨(R u44 Z2440 44),(R Z6797 u99 99),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3245,(R Z7463 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z883,(R (R (R Z4758 u8 8) u36 36) u72 72),Z883,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6245,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2613,Z7065,Z2613,Z2613⟩,⟨Z3403,Z7557,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z176,Z3749,(R Z7665 u104 104),Z176⟩,⟨Z1182,(R Z5013 u36 36),Z1182,Z1182⟩,⟨(R u44 Z2119 44),(R (R Z6440 u21 21) u85 85),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u120 Z2889 120),Z7293,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z582,(R (R Z4016 u8 8) u72 72),(R Z7809 u104 104),Z582⟩,⟨(R u27 Z1400 27),(R Z5376 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2355 u38 38),(R Z6620 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3100,Z7387,Z3100,Z3100⟩⟩,⟨⟨Z759,(R Z4516 u36 36),Z759,Z759⟩,⟨(R u27 Z1570 27),Z5855,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2464,(R (R Z6815 u21 21) u85 85),Z2464,Z2464⟩,⟨Z3276,Z7488,Z3276,Z3276⟩⟩,⟨⟨(R Z934 u86 86),(R (R Z4782 u8 8) u72 72),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1763,(R (R Z6298 u21 21) u85 85),Z1763,Z1763⟩,⟨(R (R Z2668 u36 36) u56 56),Z7084,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3510,(R (R Z7577 u21 21) u85 85),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,(R (R (R Z7600 u21 21) u85 85) u99 99),(R u65 Z24 65)⟩,⟨Z1003,(R (R (R Z4839 u8 8) u36 36) u72 72),Z1003,Z1003⟩,⟨(R u101 Z1894 101),(R (R Z6350 u21 21) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2693,Z7107,Z2693,Z2693⟩⟩,⟨⟨(R Z347 u72 72),Z3823,Z7719,(R Z347 u72 72)⟩,⟨(R (R Z1248 u72 72) u86 86),(R Z5105 u36 36),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R Z2219 u108 108),Z6484,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2935 121),(R (R Z7322 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z668,(R Z4150 u36 36),Z668,Z668⟩,⟨Z1483,(R Z5615 u36 36),Z1483,Z1483⟩,⟨Z2388,Z6733,Z2388,Z2388⟩,⟨Z3158,(R (R (R Z7414 u21 21) u85 85) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z787,Z4648,Z787,Z787⟩,⟨Z1626,(R Z6000 u104 104),Z1626,Z1626⟩,⟨Z2557,(R Z6850 u99 99),Z2557,Z2557⟩,⟨(R u120 Z3308 120),(R Z7513 u99 99),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3632,(R (R Z7624 u21 21) u85 85),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1026,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1026,Z1026⟩,⟨(R u37 Z1960 37),(R (R Z6401 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u22 Z2771 22),Z7132,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u74 Z499 74),Z3880,Z7754,(R u74 Z499 74)⟩,⟨(R u74 Z1350 74),Z5160,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6548,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2952 57),Z7341,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z700,Z4250,Z700,Z700⟩,⟨(R u22 Z1511 22),(R Z5758 u36 36),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2427,Z6779,Z2427,Z2427⟩,⟨Z3204,Z7438,Z3204,Z3204⟩⟩,⟨⟨Z822,Z4732,Z822,Z822⟩,⟨Z1649,(R Z6136 u99 99),Z1649,Z1649⟩,⟨Z2587,Z6878,Z2587,Z2587⟩,⟨Z3373,(R Z7538 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,Z7649,(R u65 Z115 65)⟩,⟨(R u22 (R u6 Z1114 6) 22),(R (R Z4886 u8 8) u72 72),(R u22 (R u6 Z1114 6) 22),(R u22 (R u6 Z1114 6) 22)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6425 u21 21) u85 85),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2830 u56 56),Z7161,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3988 u8 8) u72 72),(R Z7788 u99 99),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z5199,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,(R Z6588 u99 99),Z2329,Z2329⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7362 u99 99) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z739,Z4444,Z739,Z739⟩,⟨(R Z1548 u86 86),Z5789,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2444,Z6802,Z2444,Z2444⟩,⟨Z3258,(R Z7467 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u22 Z896 22),(R (R Z4762 u8 8) u72 72),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6252,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2627,(R (R Z7069 u21 21) u85 85),Z2627,Z2627⟩,⟨Z3446,Z7564,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z187,Z3754,Z7676,Z187⟩,⟨Z1194,Z5022,Z1194,Z1194⟩,⟨(R u44 Z2131 44),(R (R Z6444 u21 21) u85 85),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u120 Z2896 120),(R Z7299 u104 104),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4024 u8 8) u72 72),(R Z7815 u104 104),(R u74 Z593 74)⟩,⟨(R u27 Z1404 27),(R Z5381 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2362,(R Z6628 u104 104),Z2362,Z2362⟩,⟨(R u57 Z3106 57),Z7395,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z764,Z4542,Z764,Z764⟩,⟨(R u91 Z1584 91),Z5866,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6821 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3285 u56 56),(R (R (R Z7492 u21 21) u85 85) u99 99),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u27 Z954 27),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1860,Z6304,Z1860,Z1860⟩,⟨(R u120 Z2674 120),Z7089,(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3530,(R (R Z7582 u21 21) u85 85),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3542,(R (R Z7587 u21 21) u85 85),(R u1 Z5 1)⟩,⟨(R u91 Z973 91),(R (R Z4796 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z6318 u104 104),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u120 Z2680 120),(R (R Z7095 u21 21) u85 85),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R Z192 u72 72),Z3780,Z7683,(R Z192 u72 72)⟩,⟨(R Z1200 u85 85),Z5065,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u74 Z2152 74),(R Z6457 u99 99),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R Z7307 u21 21) u85 85),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z608,(R (R Z4038 u8 8) u72 72),Z7837,Z608⟩,⟨(R u91 Z1424 91),Z5401,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2369,Z6672,Z2369,Z2369⟩,⟨(R u57 Z3118 57),Z7401,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z772,(R Z4564 u36 36),Z772,Z772⟩,⟨(R u91 Z1592 91),Z5966,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6827,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3294,(R (R Z7498 u21 21) u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,(R (R (R Z7606 u21 21) u85 85) u104 104),(R u65 Z29 65)⟩,⟨Z1009,(R (R Z4847 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u101 Z1899 101),(R Z6372 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2714 37),Z7113,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z406,Z3854,Z7730,Z406⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5132,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2227 44),Z6510,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2941 121),(R (R Z7328 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z674,Z4162,Z674,Z674⟩,⟨(R Z1499 u85 85),Z5675,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2403,Z6742,Z2403,Z2403⟩,⟨Z3181,(R (R Z7420 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R Z799 u8 8),Z4668,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1631,Z6028,Z1631,Z1631⟩,⟨Z2573,(R Z6858 u104 104),Z2573,Z2573⟩,⟨Z3319,(R Z7523 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3641,(R (R Z7630 u21 21) u85 85),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1032,(R (R Z4869 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u37 Z1971 37),(R (R Z6407 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2790 120),(R Z7140 u99 99),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u74 Z507 74),Z3885,Z7762,(R u74 Z507 74)⟩,⟨(R u27 Z1363 27),Z5171,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2291 37),Z6566,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2973 121),Z7349,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4278,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u22 Z1518 22),(R Z5766 u36 36),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2433,Z6789,Z2433,Z2433⟩,⟨Z3210,Z7448,Z3210,Z3210⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4746 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1654,Z6233,Z1654,Z1654⟩,⟨Z2592,Z6883,Z2592,Z2592⟩,⟨Z3382,(R Z7544 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3710,(R Z7656 u99 99),(R Z139 u99 99)⟩,⟨Z1156,(R (R Z4893 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u57 Z2080 57),(R (R Z6432 u21 21) u85 85),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u120 Z2839 120),Z7166,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4002 u8 8) u72 72),(R Z7794 u99 99),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),Z5360,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2342,(R Z6609 u104 104),Z2342,Z2342⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7372 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z751,Z4478,Z751,Z751⟩,⟨Z1553,Z5814,Z1553,Z1553⟩,⟨Z2449,(R (R Z6807 u21 21) u85 85),Z2449,Z2449⟩,⟨Z3264,Z7478,Z3264,Z3264⟩⟩,⟨⟨Z924,(R (R Z4768 u8 8) u72 72),Z924,Z924⟩,⟨Z1751,Z6269,Z1751,Z1751⟩,⟨(R Z2645 u99 99),Z7077,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3465,(R (R (R Z7569 u21 21) u85 85) u99 99),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R (R Z7592 u21 21) u85 85),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),(R (R Z4818 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),Z6333,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2685 120),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3799,Z7693,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1206,(R Z5078 u36 36),Z1206,Z1206⟩,⟨(R u74 Z2163 74),(R Z6463 u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2923 57),(R Z7312 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z621,(R (R Z4046 u8 8) u72 72),Z7850,Z621⟩,⟨(R u91 Z1428 91),Z5416,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,Z6691,Z2376,Z2376⟩,⟨(R u121 Z3137 121),Z7406,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z776,(R Z4580 u36 36),Z776,Z776⟩,⟨Z1606,(R (R Z5980 u21 21) u85 85),Z1606,Z1606⟩,⟨(R u121 Z2519 121),Z6835,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u120 Z3301 120),Z7502,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3603,(R (R (R Z7610 u21 21) u85 85) u104 104),(R u65 Z33 65)⟩,⟨Z1014,(R (R Z4852 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u101 Z1904 101),Z6389,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u101 Z2734 101),Z7118,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3862,(R Z7740 u99 99),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5149 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2235 44),Z6524,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2945 121),Z7333,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z681,Z4180,Z681,Z681⟩,⟨Z1504,Z5696,Z1504,Z1504⟩,⟨Z2413,(R (R Z6766 u21 21) u85 85),Z2413,Z2413⟩,⟨Z3196,(R Z7425 u99 99),Z3196,Z3196⟩⟩,⟨⟨Z804,Z4700,Z804,Z804⟩,⟨Z1636,(R (R Z6117 u21 21) u85 85),Z1636,Z1636⟩,⟨Z2580,(R Z6862 u104 104),Z2580,Z2580⟩,⟨Z3339,Z7529,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,Z7638,(R u1 Z89 1)⟩,⟨Z1038,(R (R Z4875 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u101 Z1998 101),(R (R Z6412 u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2806,(R Z7144 u99 99),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z3974 u8 8) u72 72),(R (R Z7772 u99 99) u104 104),(R u74 Z511 74)⟩,⟨(R u91 Z1380 91),Z5177,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),(R (R Z6572 u99 99) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2977 121),(R Z7354 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z721 u70 70),Z4304,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1527,(R Z5774 u36 36),Z1527,Z1527⟩,⟨Z2437,Z6794,Z2437,Z2437⟩,⟨Z3233,(R Z7458 u99 99),Z3233,Z3233⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4754 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1658,(R (R Z6241 u21 21) u85 85),Z1658,Z1658⟩,⟨Z2600,Z7058,Z2600,Z2600⟩,⟨Z3388,Z7554,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3743,(R Z7662 u104 104),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1170 u21 21),(R (R Z4902 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2106 121),(R (R Z6437 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2858,Z7170,Z2858,Z2858⟩⟩,⟨⟨Z560,(R (R (R Z4010 u8 8) u36 36) u72 72),(R Z7805 u104 104),Z560⟩,⟨(R u27 Z1397 27),Z5370,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2351 u38 38),(R Z6614 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u44 Z3072 44),Z7383,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z755,Z4506,Z755,Z755⟩,⟨(R u27 Z1560 27),Z5845,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2453 44),(R (R Z6812 u21 21) u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3270,Z7483,Z3270,Z3270⟩⟩,⟨⟨(R Z931 u86 86),(R (R Z4776 u8 8) u72 72),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1760,Z6284,Z1760,Z1760⟩,⟨Z2651,Z7081,Z2651,Z2651⟩,⟨Z3475,(R (R Z7574 u21 21) u85 85),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R (R Z7596 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z999,(R (R Z4823 u8 8) u72 72),Z999,Z999⟩,⟨(R u101 Z1891 101),Z6339,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2690 120),(R (R Z7104 u21 21) u85 85),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3813,(R Z7701 u99 99),(R (R Z323 u5 5) u8 8)⟩,⟨(R u120 Z1234 120),Z5083,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u44 Z2175 44),Z6473,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2932 121),Z7319,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4116,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1470,(R Z5588 u36 36),Z1470,Z1470⟩,⟨Z2380,Z6696,Z2380,Z2380⟩,⟨(R u121 Z3144 121),(R (R Z7411 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z781,Z4616,Z781,Z781⟩,⟨Z1622,(R Z5994 u99 99),Z1622,Z1622⟩,⟨Z2541,Z6842,Z2541,Z2541⟩,⟨(R u120 Z3305 120),Z7507,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R (R Z7620 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z1021,(R (R Z4858 u8 8) u72 72),Z1021,Z1021⟩,⟨(R (R Z1957 u70 70) u104 104),Z6394,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2753,Z7126,Z2753,Z2753⟩⟩,⟨⟨(R u74 Z495 74),Z3874,(R Z7745 u104 104),(R u74 Z495 74)⟩,⟨Z1344,(R Z5154 u36 36),Z1344,Z1344⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6536 u99 99),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2949 57),Z7338,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u6 Z691 6),(R Z4216 u36 36),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u22 Z1508 22),(R Z5711 u36 36),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2417,(R Z6770 u99 99),Z2417,Z2417⟩,⟨Z3201,Z7431,Z3201,Z3201⟩⟩,⟨⟨Z813,Z4726,Z813,Z813⟩,⟨Z1646,Z6125,Z1646,Z1646⟩,⟨Z2584,Z6872,Z2584,Z2584⟩,⟨Z3353,(R Z7534 u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3663,Z7646,(R u1 Z101 1)⟩,⟨(R u22 (R u6 Z1109 6) 22),(R (R Z4882 u8 8) u72 72),(R u22 (R u6 Z1109 6) 22),(R u22 (R u6 Z1109 6) 22)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z6417 u21 21) u85 85) u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2824,(R Z7151 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z3982 u8 8) u72 72),(R Z7783 u99 99),(R u27 Z524 27)⟩,⟨(R u91 Z1384 91),Z5184,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),(R Z6581 u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2981 121),Z7359,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z729,Z4412,Z729,Z729⟩,⟨Z1539,(R Z5780 u36 36),Z1539,Z1539⟩,⟨(R u44 Z2441 44),(R Z6798 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3247,(R Z7464 u104 104),Z3247,Z3247⟩⟩,⟨⟨(R u22 Z884 22),(R (R Z4759 u8 8) u72 72),(R u22 Z884 22),(R u22 Z884 22)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6247,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2615,Z7066,Z2615,Z2615⟩,⟨Z3405,Z7558,Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z177,Z3750,Z7673,Z177⟩,⟨Z1183,(R Z5014 u36 36),Z1183,Z1183⟩,⟨Z2122,(R (R Z6441 u21 21) u85 85),Z2122,Z2122⟩,⟨(R u120 Z2890 120),(R (R Z7294 u21 21) u85 85),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4018 u8 8) u72 72),(R Z7810 u104 104),(R u44 Z583 44)⟩,⟨(R u27 Z1401 27),(R Z5377 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2356,(R Z6621 u104 104),Z2356,Z2356⟩,⟨(R Z3101 u108 108),Z7388,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z760,Z4526,Z760,Z760⟩,⟨(R u27 Z1571 27),Z5856,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2465,(R (R Z6816 u21 21) u85 85),Z2465,Z2465⟩,⟨Z3277,(R (R Z7489 u21 21) u85 85),Z3277,Z3277⟩⟩,⟨⟨(R Z935 u86 86),(R (R Z4783 u8 8) u72 72),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R Z1786 u36 36),(R (R Z6300 u21 21) u85 85),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7085,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3512,(R (R Z7578 u21 21) u85 85),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R (R (R Z7601 u21 21) u85 85) u99 99),(R u65 Z25 65)⟩,⟨Z1004,(R (R Z4840 u8 8) u72 72),Z1004,Z1004⟩,⟨(R u101 Z1895 101),(R (R Z6352 u21 21) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2697,Z7108,Z2697,Z2697⟩⟩,⟨⟨(R Z348 u72 72),Z3824,Z7720,(R Z348 u72 72)⟩,⟨Z1254,(R Z5117 u36 36),Z1254,Z1254⟩,⟨(R (R Z2220 u99 99) u108 108),Z6488,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2936 121),(R (R (R Z7323 u21 21) u85 85) u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z669,(R Z4152 u36 36),Z669,Z669⟩,⟨(R Z1494 u85 85),Z5661,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2389,Z6734,Z2389,Z2389⟩,⟨Z3172,(R (R (R Z7415 u21 21) u85 85) u104 104),Z3172,Z3172⟩⟩,⟨⟨Z789,Z4652,Z789,Z789⟩,⟨Z1627,Z6006,Z1627,Z1627⟩,⟨Z2560,(R Z6851 u99 99),Z2560,Z2560⟩,⟨Z3309,Z7516,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R (R Z7625 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z1027,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1027,Z1027⟩,⟨(R u37 Z1961 37),(R (R Z6402 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7133,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z501 74),Z3881,Z7755,(R u74 Z501 74)⟩,⟨Z1351,Z5162,Z1351,Z1351⟩,⟨Z2276,Z6550,Z2276,Z2276⟩,⟨(R u57 Z2953 57),Z7343,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z701,Z4252,Z701,Z701⟩,⟨Z1513,(R Z5759 u36 36),Z1513,Z1513⟩,⟨Z2429,(R (R Z6780 u21 21) u85 85),Z2429,Z2429⟩,⟨Z3205,Z7440,Z3205,Z3205⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4733 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1650,(R Z6137 u104 104),Z1650,Z1650⟩,⟨Z2588,Z6879,Z2588,Z2588⟩,⟨Z3375,(R Z7540 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,Z7650,(R u65 Z116 65)⟩,⟨(R u22 (R u6 Z1115 6) 22),(R (R Z4887 u8 8) u72 72),(R u22 (R u6 Z1115 6) 22),(R u22 (R u6 Z1115 6) 22)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z6426 u21 21) u85 85),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2831 u56 56),Z7162,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3994 u8 8) u72 72),(R Z7789 u99 99),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z5282,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2332,(R Z6590 u99 99),Z2332,Z2332⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7365 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z742,Z4464,Z742,Z742⟩,⟨Z1549,Z5793,Z1549,Z1549⟩,⟨Z2445,Z6803,Z2445,Z2445⟩,⟨Z3259,Z7474,Z3259,Z3259⟩⟩,⟨⟨Z898,(R (R Z4763 u8 8) u72 72),Z898,Z898⟩,⟨(R (R Z1734 u36 36) u38 38),Z6254,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2633,Z7070,Z2633,Z2633⟩,⟨Z3451,Z7565,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3756,Z7678,(R Z188 u72 72)⟩,⟨(R Z1195 u85 85),Z5026,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2134,(R (R Z6445 u21 21) u85 85),Z2134,Z2134⟩,⟨(R u120 Z2898 120),Z7301,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z596,(R (R Z4026 u8 8) u72 72),(R Z7816 u104 104),Z596⟩,⟨Z1420,Z5382,Z1420,Z1420⟩,⟨Z2365,Z6654,Z2365,Z2365⟩,⟨(R u57 Z3110 57),Z7396,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z765,Z4546,Z765,Z765⟩,⟨(R u91 Z1585 91),Z5882,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6823,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R Z3288 u56 56),(R (R (R Z7493 u21 21) u85 85) u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4790 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z6305,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z2676,Z7091,Z2676,Z2676⟩,⟨Z3536,(R (R Z7583 u21 21) u85 85),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3543,(R (R (R Z7588 u21 21) u85 85) u99 99),(R u1 Z7 1)⟩,⟨(R u91 Z977 91),(R (R Z4797 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6320 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2681,(R (R Z7096 u21 21) u85 85),Z2681,Z2681⟩⟩,⟨⟨(R Z193 u72 72),Z3786,Z7685,(R Z193 u72 72)⟩,⟨Z1201,Z5066,Z1201,Z1201⟩,⟨Z2160,(R Z6459 u99 99),Z2160,Z2160⟩,⟨(R u120 (R Z2909 u104 104) 120),Z7308,(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4040 u8 8) u72 72),Z7838,(R Z616 u108 108)⟩,⟨(R u91 Z1425 91),Z5410,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2371,Z6680,Z2371,Z2371⟩,⟨(R u57 Z3123 57),(R Z7402 u99 99),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z773,(R Z4568 u36 36),Z773,Z773⟩,⟨(R u91 Z1596 91),Z5975,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2490 57),Z6829,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3298 120),(R (R Z7499 u21 21) u85 85),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R (R (R Z7607 u21 21) u85 85) u104 104),(R u65 Z30 65)⟩,⟨Z1010,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1010,Z1010⟩,⟨(R u101 Z1901 101),Z6377,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2722 u21 21),Z7114,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R Z429 u10 10),Z3859,(R (R Z7733 u99 99) u104 104),(R Z429 u10 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5135,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2229 44),Z6512,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2942 121),(R (R Z7329 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z675,Z4164,Z675,Z675⟩,⟨Z1500,Z5677,Z1500,Z1500⟩,⟨Z2404,Z6744,Z2404,Z2404⟩,⟨Z3192,(R (R Z7421 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R Z801 u8 8),Z4670,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1632,Z6105,Z1632,Z1632⟩,⟨Z2574,(R Z6859 u104 104),Z2574,Z2574⟩,⟨Z3321,Z7525,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3642,(R (R Z7632 u21 21) u85 85),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1033,(R (R Z4870 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u37 Z1972 37),(R (R Z6408 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2791 120),(R Z7141 u99 99),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R u74 Z508 74),Z3886,Z7765,(R u74 Z508 74)⟩,⟨(R u27 Z1377 27),Z5173,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2304 101),Z6568,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2974 121),Z7350,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4286,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1519,(R Z5771 u36 36),Z1519,Z1519⟩,⟨Z2434,Z6790,Z2434,Z2434⟩,⟨Z3211,Z7450,Z3211,Z3211⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4748 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1655,Z6237,Z1655,Z1655⟩,⟨Z2593,(R (R Z7055 u21 21) u85 85),Z2593,Z2593⟩,⟨Z3384,(R Z7545 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3727,(R Z7657 u99 99),Z141⟩,⟨Z1158,(R (R Z4895 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u121 Z2093 121),(R (R Z6434 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2840 120),Z7167,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4004 u8 8) u72 72),(R Z7796 u99 99),(R u91 Z555 91)⟩,⟨Z1394,Z5361,Z1394,Z1394⟩,⟨Z2345,(R Z6610 u104 104),Z2345,Z2345⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7373 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z752,Z4480,Z752,Z752⟩,⟨(R u27 Z1554 27),Z5818,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2450,(R (R Z6808 u21 21) u85 85),Z2450,Z2450⟩,⟨Z3265,Z7479,Z3265,Z3265⟩⟩,⟨⟨Z925,(R (R Z4772 u8 8) u72 72),Z925,Z925⟩,⟨Z1752,Z6270,Z1752,Z1752⟩,⟨(R Z2646 u99 99),Z7078,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3470,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3566,(R (R Z7593 u21 21) u85 85),(R (R u1 Z18 1) u5 5)⟩,⟨Z985,(R (R Z4819 u8 8) u72 72),Z985,Z985⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6335,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u120 Z2686 120),(R (R Z7101 u21 21) u85 85),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z300,Z3803,Z7695,Z300⟩,⟨(R u22 Z1212 22),Z5079,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R Z2164 u108 108),(R Z6464 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2929 57),Z7314,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z622,(R (R Z4048 u8 8) u72 72),Z7851,Z622⟩,⟨(R u91 Z1429 91),Z5417,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,Z6692,Z2377,Z2377⟩,⟨(R u121 Z3138 121),Z7408,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z777,(R Z4582 u36 36),Z777,Z777⟩,⟨Z1616,Z5984,Z1616,Z1616⟩,⟨(R u121 Z2523 121),Z6836,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3302,(R Z7503 u99 99),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R (R (R Z7611 u21 21) u85 85) u104 104),(R u65 Z34 65)⟩,⟨Z1016,(R (R Z4853 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u101 Z1936 101),Z6390,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2738 101),(R Z7119 u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3866,(R Z7742 u104 104),(R u65 Z443 65)⟩,⟨Z1329,(R Z5150 u36 36),Z1329,Z1329⟩,⟨(R u44 Z2236 44),Z6525,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2946,(R Z7334 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u6 Z685 6),Z4182,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u22 Z1505 22),Z5700,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2414,Z6767,Z2414,Z2414⟩,⟨Z3198,(R Z7426 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z806,Z4704,Z806,Z806⟩,⟨Z1640,(R (R Z6118 u21 21) u85 85),Z1640,Z1640⟩,⟨Z2581,Z6869,Z2581,Z2581⟩,⟨Z3341,Z7530,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,Z7640,(R u1 Z92 1)⟩,⟨Z1040,(R (R Z4876 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1999 101),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2817,(R Z7147 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z512,(R (R Z3976 u8 8) u72 72),(R (R Z7773 u99 99) u104 104),Z512⟩,⟨(R u91 Z1381 91),Z5178,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),(R Z6577 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2978 121),Z7356,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z724,Z4308,Z724,Z724⟩,⟨Z1533,(R Z5776 u36 36),Z1533,Z1533⟩,⟨Z2438,Z6795,Z2438,Z2438⟩,⟨Z3234,(R Z7460 u99 99),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4755 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6242 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2604,(R Z7059 u99 99),Z2604,Z2604⟩,⟨Z3390,Z7555,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3745,(R Z7663 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1174 u21 21),(R (R Z4903 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2112,(R (R Z6438 u21 21) u85 85),Z2112,Z2112⟩,⟨(R u120 Z2886 120),Z7171,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z565,(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z7807 u104 104),Z565⟩,⟨(R u27 Z1398 27),(R Z5373 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2353 u38 38),(R Z6616 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3074,Z7384,Z3074,Z3074⟩⟩,⟨⟨Z757,Z4508,Z757,Z757⟩,⟨(R u27 Z1564 27),Z5850,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u44 Z2454 44),(R (R Z6813 u21 21) u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3271,Z7485,Z3271,Z3271⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4777 u8 8) u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1761,Z6285,Z1761,Z1761⟩,⟨Z2656,(R (R Z7082 u21 21) u85 85),Z2656,Z2656⟩,⟨Z3508,(R (R Z7575 u21 21) u85 85),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),(R u65 Z22 65)⟩,⟨Z1001,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1001,Z1001⟩,⟨(R u101 Z1892 101),Z6341,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2691 120),(R (R Z7105 u21 21) u85 85),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3816,(R Z7702 u99 99),(R (R Z324 u5 5) u8 8)⟩,⟨(R u120 Z1236 120),Z5085,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2209,Z6480,Z2209,Z2209⟩,⟨(R u121 Z2933 121),(R (R Z7320 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z665,Z4126,Z665,Z665⟩,⟨Z1476,Z5596,Z1476,Z1476⟩,⟨Z2381,Z6704,Z2381,Z2381⟩,⟨(R u121 Z3149 121),(R (R Z7412 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z783,Z4638,Z783,Z783⟩,⟨Z1624,(R Z5996 u99 99),Z1624,Z1624⟩,⟨Z2553,Z6844,Z2553,Z2553⟩,⟨Z3306,Z7509,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R (R Z7621 u21 21) u85 85),(R u1 Z39 1)⟩,⟨Z1022,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1022,Z1022⟩,⟨Z1958,Z6395,Z1958,Z1958⟩,⟨(R u22 Z2760 22),(R Z7129 u104 104),(R u22 Z2760 22),(R u22 Z2760 22)⟩⟩,⟨⟨(R u74 Z497 74),Z3875,(R Z7746 u104 104),(R u74 Z497 74)⟩,⟨(R u74 Z1345 74),(R Z5155 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6538 u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2950 57),Z7339,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4242,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u22 Z1509 22),(R Z5712 u36 36),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2418,(R Z6771 u104 104),Z2418,Z2418⟩,⟨Z3202,Z7434,Z3202,Z3202⟩⟩,⟨⟨Z815,Z4728,Z815,Z815⟩,⟨Z1647,Z6132,Z1647,Z1647⟩,⟨Z2585,Z6875,Z2585,Z2585⟩,⟨Z3359,(R Z7536 u99 99),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,Z7647,(R u1 Z103 1)⟩,⟨(R u22 (R u6 Z1111 6) 22),(R (R Z4883 u8 8) u72 72),(R u22 (R u6 Z1111 6) 22),(R u22 (R u6 Z1111 6) 22)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z6418 u21 21) u85 85) u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2827 u56 56),Z7159,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z3984 u8 8) u72 72),(R Z7784 u99 99),(R u27 Z528 27)⟩,⟨(R u91 Z1385 91),Z5190,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),(R Z6582 u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2982 121),Z7360,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z732,Z4416,Z732,Z732⟩,⟨Z1542,(R Z5786 u36 36),Z1542,Z1542⟩,⟨(R u44 Z2442 44),Z6800,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3251,(R Z7465 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R u22 Z888 22),(R (R Z4760 u8 8) u72 72),(R u22 Z888 22),(R u22 Z888 22)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6248,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2616,Z7067,Z2616,Z2616⟩,⟨Z3441,Z7559,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z181,Z3752,Z7674,Z181⟩,⟨Z1184,(R Z5018 u36 36),Z1184,Z1184⟩,⟨(R u44 Z2128 44),(R (R Z6442 u21 21) u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u120 Z2892 120),Z7296,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4020 u8 8) u72 72),(R Z7811 u104 104),(R u44 Z585 44)⟩,⟨(R u27 Z1402 27),(R Z5379 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2358,(R Z6624 u104 104),Z2358,Z2358⟩,⟨(R Z3102 u108 108),Z7389,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z761,Z4528,Z761,Z761⟩,⟨(R u27 Z1572 27),Z5860,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2471,(R (R Z6817 u21 21) u85 85),Z2471,Z2471⟩,⟨Z3280,(R (R Z7490 u21 21) u85 85),Z3280,Z3280⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4787 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1787 u36 36),Z6301,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7086 u99 99),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3515,(R (R (R Z7579 u21 21) u85 85) u99 99),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3587,(R (R (R Z7602 u21 21) u85 85) u99 99),(R u65 Z26 65)⟩,⟨Z1005,(R (R Z4842 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u101 Z1896 101),(R Z6365 u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2700,(R Z7109 u99 99),Z2700,Z2700⟩⟩,⟨⟨(R Z349 u72 72),Z3830,Z7721,(R Z349 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5128 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2221 u99 99) u108 108),Z6496,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2937 121),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z670,Z4154,Z670,Z670⟩,⟨(R Z1495 u85 85),(R Z5664 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2392,(R (R Z6735 u21 21) u85 85),Z2392,Z2392⟩,⟨Z3174,(R (R Z7417 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z790,Z4662,Z790,Z790⟩,⟨Z1628,Z6010,Z1628,Z1628⟩,⟨Z2563,(R Z6852 u99 99),Z2563,Z2563⟩,⟨(R u120 Z3310 120),Z7518,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3635,(R (R Z7627 u21 21) u85 85),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1028,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1028,Z1028⟩,⟨(R u37 Z1962 37),(R (R Z6404 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2780 120),Z7134,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u74 Z504 74),Z3882,Z7756,(R u74 Z504 74)⟩,⟨(R u74 Z1352 74),Z5163,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u37 Z2278 37),Z6558,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2954 57),(R Z7344 u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4272,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u22 Z1514 22),(R Z5761 u36 36),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2430,Z6782,Z2430,Z2430⟩,⟨Z3206,Z7441,Z3206,Z3206⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4737 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1651,Z6149,Z1651,Z1651⟩,⟨Z2589,Z6880,Z2589,Z2589⟩,⟨Z3376,(R Z7541 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3692,(R (R Z7652 u99 99) u104 104),(R u65 Z117 65)⟩,⟨(R u22 (R Z1117 u21 21) 22),(R (R Z4888 u8 8) u72 72),(R u22 (R Z1117 u21 21) 22),(R u22 (R Z1117 u21 21) 22)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6428 u21 21) u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2833 120),Z7163,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3996 u8 8) u72 72),(R Z7790 u99 99),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),(R Z5330 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2336,(R Z6592 u99 99),Z2336,Z2336⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7366 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z744,Z4468,Z744,Z744⟩,⟨(R Z1550 u86 86),Z5797,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u44 Z2446 44),Z6804,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3260,Z7475,Z3260,Z3260⟩⟩,⟨⟨(R u22 Z901 22),(R (R Z4765 u8 8) u72 72),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6258 u99 99),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2641 u99 99),Z7071,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3458,Z7566,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3757,Z7679,(R Z189 u72 72)⟩,⟨(R Z1196 u85 85),Z5029,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2142 u10 10),(R (R Z6446 u21 21) u85 85),(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u120 Z2900 120),Z7303,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4028 u8 8) u72 72),(R Z7817 u104 104),(R u74 Z602 74)⟩,⟨(R u91 Z1421 91),Z5383,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2366,Z6656,Z2366,Z2366⟩,⟨(R u57 Z3112 57),(R (R Z7398 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z768,Z4550,Z768,Z768⟩,⟨(R u91 Z1586 91),Z5890,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2484 u108 108),Z6824,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R Z3289 u56 56),(R (R Z7495 u21 21) u85 85),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4792 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z6308,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2677,Z7092,Z2677,Z2677⟩,⟨Z3538,(R (R Z7584 u21 21) u85 85),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R (R (R Z7589 u21 21) u85 85) u104 104),(R u1 Z9 1)⟩,⟨(R u91 Z979 91),(R (R Z4815 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1879 37),Z6328,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2683,(R (R Z7097 u21 21) u85 85),Z2683,Z2683⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3789,(R Z7688 u99 99),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u22 Z1202 22),Z5072,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u74 Z2161 74),(R Z6460 u99 99),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u120 (R Z2910 u104 104) 120),Z7310,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z618,(R (R Z4042 u8 8) u72 72),Z7844,Z618⟩,⟨(R u91 Z1426 91),Z5411,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2374,Z6688,Z2374,Z2374⟩,⟨(R u121 Z3132 121),(R Z7403 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z774,(R Z4572 u36 36),Z774,Z774⟩,⟨(R u91 Z1597 91),(R (R Z5977 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2499 57),(R Z6830 u99 99),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u120 Z3299 120),(R (R Z7500 u21 21) u85 85),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R (R (R Z7608 u21 21) u85 85) u104 104),(R u65 Z31 65)⟩,⟨Z1011,(R (R Z4850 u8 8) u72 72),Z1011,Z1011⟩,⟨(R u101 Z1902 101),Z6382,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2729 101),Z7115,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3860,(R Z7735 u99 99),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5141,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2230 44),Z6520,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2943 121),(R (R Z7330 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u6 Z679 6),Z4170,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1501,Z5688,Z1501,Z1501⟩,⟨Z2406,Z6745,Z2406,Z2406⟩,⟨Z3193,(R (R Z7422 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R Z802 u8 8),Z4672,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1634,Z6109,Z1634,Z1634⟩,⟨Z2577,(R Z6860 u104 104),Z2577,Z2577⟩,⟨Z3326,Z7526,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R Z7634 u99 99),(R u65 Z71 65)⟩,⟨Z1034,(R (R Z4871 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u37 Z1973 37),(R (R Z6409 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2793 120),(R Z7142 u99 99),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u74 Z509 74),Z3890,(R (R Z7770 u99 99) u104 104),(R u74 Z509 74)⟩,⟨(R u91 Z1378 91),Z5175,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),(R (R Z6569 u99 99) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2975 121),Z7351,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z713,Z4288,Z713,Z713⟩,⟨(R u22 Z1520 22),(R Z5772 u36 36),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2435,Z6791,Z2435,Z2435⟩,⟨Z3219,Z7452,Z3219,Z3219⟩⟩,⟨⟨Z830,(R (R Z4751 u8 8) u72 72),Z830,Z830⟩,⟨Z1656,Z6238,Z1656,Z1656⟩,⟨Z2594,Z7056,Z2594,Z2594⟩,⟨Z3385,Z7552,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3729,(R Z7658 u99 99),(R (R Z163 u8 8) u36 36)⟩,⟨Z1167,(R (R Z4896 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u121 Z2096 121),(R (R Z6435 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2841 120),Z7168,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4006 u8 8) u72 72),(R Z7803 u104 104),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),Z5364,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2348,(R Z6612 u104 104),Z2348,Z2348⟩,⟨Z3052,(R Z7374 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z753,Z4488,Z753,Z753⟩,⟨(R u27 Z1558 27),Z5820,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2451,(R (R (R Z6809 u21 21) u85 85) u99 99),Z2451,Z2451⟩,⟨Z3267,Z7480,Z3267,Z3267⟩⟩,⟨⟨Z929,(R (R (R Z4774 u8 8) u36 36) u72 72),Z929,Z929⟩,⟨Z1753,Z6272,Z1753,Z1753⟩,⟨Z2647,Z7079,Z2647,Z2647⟩,⟨Z3471,(R (R Z7572 u21 21) u85 85),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3568,(R (R Z7594 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z989,(R (R Z4820 u8 8) u72 72),Z989,Z989⟩,⟨(R u101 Z1889 101),Z6337,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2687,(R (R Z7102 u21 21) u85 85),Z2687,Z2687⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3809,(R Z7699 u99 99),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5081,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2170,Z6469,Z2170,Z2170⟩,⟨(R u121 Z2930 121),Z7317,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4084 u36 36),Z7852,(R Z639 u5 5)⟩,⟨(R u91 Z1430 91),(R Z5548 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2378,Z6694,Z2378,Z2378⟩,⟨(R u121 Z3142 121),Z7409,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z778,(R Z4584 u36 36),Z778,Z778⟩,⟨Z1620,Z5992,Z1620,Z1620⟩,⟨(R u121 Z2529 121),Z6837,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3303,(R Z7504 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R (R Z7618 u21 21) u85 85),Z35⟩,⟨Z1018,(R (R Z4856 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u101 Z1937 101),Z6391,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2740 101),Z7122,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R Z7743 u104 104),(R u65 Z447 65)⟩,⟨(R Z1330 u10 10),(R Z5151 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2239 44),Z6527,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2947 57),(R Z7335 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u6 Z686 6),Z4202,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1506,(R Z5709 u36 36),Z1506,Z1506⟩,⟨Z2415,Z6768,Z2415,Z2415⟩,⟨Z3199,Z7428,Z3199,Z3199⟩⟩,⟨⟨Z809,Z4722,Z809,Z809⟩,⟨Z1641,(R (R Z6120 u21 21) u85 85),Z1641,Z1641⟩,⟨Z2582,Z6870,Z2582,Z2582⟩,⟨Z3351,(R (R Z7531 u99 99) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,(R Z7643 u99 99),(R u1 Z99 1)⟩,⟨Z1041,(R (R Z4878 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u101 Z2000 101),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2819,(R Z7148 u104 104),Z2819,Z2819⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3978 u8 8) u72 72),(R (R Z7774 u99 99) u104 104),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),Z5180,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),(R Z6578 u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2979 121),Z7357,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z726,Z4380,Z726,Z726⟩,⟨Z1536,(R Z5777 u36 36),Z1536,Z1536⟩,⟨Z2439,Z6796,Z2439,Z2439⟩,⟨Z3240,(R Z7462 u104 104),Z3240,Z3240⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4756 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6244 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2606,(R Z7060 u104 104),Z2606,Z2606⟩,⟨Z3401,Z7556,Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z175,Z3746,(R Z7664 u104 104),Z175⟩,⟨Z1180,Z4945,Z1180,Z1180⟩,⟨Z2117,(R (R Z6439 u21 21) u85 85),Z2117,Z2117⟩,⟨(R u120 Z2887 120),Z7172,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4014 u8 8) u72 72),(R Z7808 u104 104),(R u44 Z574 44)⟩,⟨(R u27 Z1399 27),(R Z5375 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2354 u38 38),(R Z6618 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3099 u108 108),Z7385,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z758,Z4512,Z758,Z758⟩,⟨(R u27 Z1565 27),Z5854,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2455,(R (R Z6814 u21 21) u85 85),Z2455,Z2455⟩,⟨Z3274,Z7486,Z3274,Z3274⟩⟩,⟨⟨Z933,(R (R Z4781 u8 8) u72 72),Z933,Z933⟩,⟨Z1762,(R (R Z6297 u21 21) u85 85),Z1762,Z1762⟩,⟨Z2662,Z7083,Z2662,Z2662⟩,⟨Z3509,(R (R Z7576 u21 21) u85 85),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R (R (R Z7599 u21 21) u85 85) u99 99),(R u65 Z23 65)⟩,⟨Z1002,(R (R Z4831 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u101 Z1893 101),(R (R Z6349 u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2692 120),(R (R Z7106 u21 21) u85 85),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z346,Z3818,(R Z7703 u99 99),Z346⟩,⟨(R u120 Z1245 120),Z5086,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R (R Z2217 u99 99) u108 108),Z6482,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2934 121),(R (R Z7321 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z666,Z4142,Z666,Z666⟩,⟨Z1477,Z5606,Z1477,Z1477⟩,⟨Z2382,Z6708,Z2382,Z2382⟩,⟨Z3155,(R (R Z7413 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z784,Z4644,Z784,Z784⟩,⟨Z1625,(R Z5998 u104 104),Z1625,Z1625⟩,⟨Z2554,(R (R Z6848 u99 99) u104 104),Z2554,Z2554⟩,⟨(R u120 Z3307 120),Z7510,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3620,(R (R Z7623 u21 21) u85 85),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1025,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1025,Z1025⟩,⟨(R u37 Z1959 37),Z6396,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u22 Z2762 22),Z7131,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u74 Z498 74),Z3879,(R Z7747 u104 104),(R u74 Z498 74)⟩,⟨(R u74 Z1347 74),Z5159,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6540 u104 104),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2951 57),Z7340,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4246,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1510,(R Z5754 u36 36),Z1510,Z1510⟩,⟨Z2424,Z6776,Z2424,Z2424⟩,⟨Z3203,(R Z7435 u99 99),Z3203,Z3203⟩⟩,⟨⟨Z819,Z4730,Z819,Z819⟩,⟨Z1648,(R Z6134 u99 99),Z1648,Z1648⟩,⟨Z2586,Z6877,Z2586,Z2586⟩,⟨Z3372,(R Z7537 u99 99),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,Z7648,(R u1 Z104 1)⟩,⟨(R u22 (R u6 Z1112 6) 22),(R (R Z4884 u8 8) u72 72),(R u22 (R u6 Z1112 6) 22),(R u22 (R u6 Z1112 6) 22)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R Z6420 u21 21) u85 85) u104 104),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2829 u56 56),Z7160,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3986 u8 8) u72 72),(R Z7786 u99 99),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z5192,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2325,(R Z6584 u99 99),Z2325,Z2325⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7361,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z733,(R Z4432 u36 36),Z733,Z733⟩,⟨(R Z1547 u86 86),(R Z5787 u36 36),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2443,Z6801,Z2443,Z2443⟩,⟨Z3257,(R Z7466 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u22 Z890 22),(R (R Z4761 u8 8) u72 72),(R u22 Z890 22),(R u22 Z890 22)⟩,⟨Z1712,Z6249,Z1712,Z1712⟩,⟨Z2621,Z7068,Z2621,Z2621⟩,⟨Z3443,Z7562,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z182,Z3753,Z7675,Z182⟩,⟨Z1193,Z5021,Z1193,Z1193⟩,⟨(R u44 Z2129 44),(R (R Z6443 u21 21) u85 85),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u120 Z2894 120),Z7297,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4022 u8 8) u72 72),(R Z7812 u104 104),(R u74 Z592 74)⟩,⟨(R u27 Z1403 27),(R Z5380 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2361,(R Z6625 u104 104),Z2361,Z2361⟩,⟨(R Z3103 u108 108),Z7393,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z763,Z4536,Z763,Z763⟩,⟨(R u91 Z1580 91),Z5861,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2477,Z6819,Z2477,Z2477⟩,⟨Z3283,(R (R Z7491 u21 21) u85 85),Z3283,Z3283⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4788 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1788 u36 36),Z6303,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z7087 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3528,(R (R (R Z7580 u21 21) u85 85) u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R (R (R Z7603 u21 21) u85 85) u99 99),(R u65 Z27 65)⟩,⟨Z1007,(R (R Z4843 u8 8) u72 72),Z1007,Z1007⟩,⟨(R u101 Z1897 101),(R Z6367 u99 99),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 Z2703 37),(R Z7110 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z350 u72 72),Z3839,Z7727,(R Z350 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5129,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2224 44),(R Z6497 u99 99),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2939 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,⟨Z1496,(R Z5667 u36 36),Z1496,Z1496⟩,⟨Z2398,Z6736,Z2398,Z2398⟩,⟨Z3178,(R (R Z7418 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z793,Z4664,Z793,Z793⟩,⟨Z1629,Z6018,Z1629,Z1629⟩,⟨Z2570,(R Z6855 u99 99),Z2570,Z2570⟩,⟨Z3313,Z7519,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R (R Z7628 u21 21) u85 85),(R u65 Z64 65)⟩,⟨Z1029,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1029,Z1029⟩,⟨(R u37 Z1969 37),(R (R Z6405 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2781 120),Z7135,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u74 Z505 74),Z3883,Z7757,(R u74 Z505 74)⟩,⟨(R u74 Z1353 74),Z5165,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u37 Z2284 37),Z6562,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2955 57),Z7347,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4274 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u22 Z1515 22),(R Z5763 u36 36),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2431,(R Z6784 u99 99),Z2431,Z2431⟩,⟨Z3207,(R Z7445 u104 104),Z3207,Z3207⟩⟩,⟨⟨Z826,(R (R Z4740 u8 8) u72 72),Z826,Z826⟩,⟨Z1652,Z6153,Z1652,Z1652⟩,⟨Z2590,Z6881,Z2590,Z2590⟩,⟨Z3378,(R Z7542 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3694,(R Z7654 u99 99),(R u65 Z125 65)⟩,⟨Z1148,(R (R Z4889 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u57 Z2067 57),(R (R Z6429 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2834 120),Z7164,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3998 u8 8) u72 72),(R Z7792 u99 99),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),(R Z5353 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2339,(R Z6600 u99 99),Z2339,Z2339⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7367 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z745,Z4470,Z745,Z745⟩,⟨(R Z1551 u86 86),Z5799,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u44 Z2447 44),Z6805,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3262,Z7476,Z3262,Z3262⟩⟩,⟨⟨Z911,(R (R Z4766 u8 8) u72 72),Z911,Z911⟩,⟨(R Z1737 u38 38),(R Z6261 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2642,Z7072,Z2642,Z2642⟩,⟨Z3462,(R (R Z7567 u21 21) u85 85),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3763,Z7680,(R Z190 u72 72)⟩,⟨(R Z1197 u85 85),Z5033,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2148,(R (R Z6448 u21 21) u85 85),Z2148,Z2148⟩,⟨(R u120 Z2903 120),Z7304,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4030 u8 8) u72 72),Z7834,(R u74 Z603 74)⟩,⟨(R u91 Z1422 91),Z5390,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2367,Z6660,Z2367,Z2367⟩,⟨(R u57 Z3116 57),Z7399,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z770,(R Z4556 u36 36),Z770,Z770⟩,⟨(R u91 Z1590 91),(R (R Z5902 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2485 u104 104),Z6825,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R Z3290 u56 56),(R (R Z7496 u21 21) u85 85),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4793 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6316 u99 99),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u120 Z2678 120),Z7093,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3539,(R (R Z7585 u21 21) u85 85),Z3539,Z3539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33272 ok33272)
