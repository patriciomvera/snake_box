import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s14133 : Store4 := (node (node (node (node (node (lf 57349) (lf 4362543145) (lf 62129856946225) (lf 1135032458745348196)) (node (lf 9597722761) (lf 14295834821) (lf 70927023743073) (lf 8560172033800502018062)) (node (lf 14832607389) (lf 8120885333) (lf 3227993) (lf 129757942218856)) (node (lf 128105521160357) (lf 128108474425509) (lf 9298023796645367906344) (lf 128105521160357))) (node (node (lf 4630585349) (lf 1548349) (lf 7852564565) (lf 78074720927756)) (node (lf 12147957907) (lf 936859236700815496) (lf 3326217) (lf 120957285662756)) (node (lf 999903581552427150) (lf 68725987057755) (lf 3285391) (lf 122058407919676)) (node (lf 130304007577765) (lf 128108608413863) (lf 1008916279237279788) (lf 130304007577765))) (node (node (lf 4765048839) (lf 4362592303) (lf 140754200461496) (lf 130851279847436)) (node (lf 5838675991) (lf 5436465223) (lf 3408169) (lf 107763951239216)) (node (lf 99517413499013) (lf 123710025162911) (lf 123152819290179) (lf 8191345257408394657840)) (node (lf 131403384938639) (lf 1117020816129425576) (lf 9298276001523035996206) (lf 131403384938639))) (node (node (lf 13490135177) (lf 141300197744817) (lf 141304224653501) (lf 9445669791436188024844)) (node (lf 85232590831888008332066826) (lf 14430150867) (lf 3227973) (lf 130855037943876)) (node (lf 1384489) (lf 141302345490653) (lf 864776897878818844) (lf 1384489)) (node (lf 103916265447589) (lf 16980484269) (lf 1008908578629353530) (lf 103916265447589)))) (node (node (node (lf 548871) (lf 16711622837) (lf 70926084186193) (lf 1114120)) (node (lf 11879424137) (lf 12027664488512300269574) (lf 141304359002337) (lf 120956614574106)) (node (lf 10551960982613777399830) (lf 8120885273) (lf 3342685) (lf 108862657576996)) (node (lf 8560118009301034123428) (lf 128108474179749) (lf 9298167911833444024360) (lf 8560118009301034123428))) (node (node (lf 9463472261) (lf 33539064504365) (lf 16712114357) (lf 8559928838321111941132)) (node (lf 12147990681) (lf 876635) (lf 3260685) (lf 140748495257636)) (node (lf 1351717) (lf 68725987057693) (lf 3252619) (lf 120959433146436)) (node (lf 1062952877965025420) (lf 1071984270166999206) (lf 9298167914032467279916) (lf 1062952877965025420))) (node (node (lf 13355786375) (lf 8523341855) (lf 17114833147) (lf 120955675049996)) (node (lf 10671546515) (lf 6375989319) (lf 3211569) (lf 127555160834096)) (node (lf 8412490009117514285188) (lf 123160269340830) (lf 8265105198911463276568) (lf 8191345268403510935620)) (node (lf 26941189365801) (lf 1941613) (lf 8265006135112823734324) (lf 26941189365801))) (node (node (lf 122891) (lf 141300197695665) (lf 2089087) (lf 1163278)) (node (lf 86871888846994) (lf 6241820741) (lf 3162439) (lf 122059079008326)) (node (lf 57727649128485) (lf 6913040483) (lf 8412499016312405999656) (lf 57727649128485)) (node (lf 16443154597) (lf 61030076833839) (lf 1135009369001164858) (lf 16443154597)))) (node (node (node (lf 1204357) (lf 16711622825) (lf 62129454063665) (lf 127552476479496)) (node (lf 114361021612168) (lf 127008023044231) (lf 1157564759124213952) (lf 96767358402586)) (node (lf 122606218076303) (lf 8120967193) (lf 3514795) (lf 103365904662576)) (node (lf 59926672416805) (lf 9003074085041039229124) (lf 9298275998224501112872) (lf 59926672416805))) (node (node (lf 1351813) (lf 68723839311925) (lf 16443547829) (lf 96766418878476)) (node (lf 14295670937) (lf 1941713) (lf 3211535) (lf 1622086)) (node (lf 99517145063587) (lf 12839492372788973043740) (lf 3416479) (lf 122060555403356)) (node (lf 61027123585039) (lf 57731273498665) (lf 9372062976718496792620) (lf 61027123585039))) (node (node (lf 13355901063) (lf 12819325087) (lf 2072701) (lf 130851279847436)) (node (lf 14429642887) (lf 1712209) (lf 3424567) (lf 120958896275516)) (node (lf 3154452519) (lf 6510338141) (lf 8412471988117571960860) (lf 9445777908613570691140)) (node (lf 11216124826914795126824) (lf 68727060930661) (lf 1008905280094470196) (lf 11216124826914795126824))) (node (node (lf 1206988890263601156) (lf 1153027620231119024) (lf 140204578824415) (lf 129751902421006)) (node (lf 33537051025421) (lf 1761367) (lf 3162443) (lf 127558113624156)) (node (lf 89464347826477860678582308) (lf 126459139874978) (lf 810740299420041256) (lf 89464347826477860678582308)) (node (lf 1515687) (lf 140203773452463) (lf 8265105231896812109908) (lf 1515687)))) (node (node (node (lf 1335443) (lf 138001394393243) (lf 2056419) (lf 96766150443016)) (node (lf 1269907) (lf 128106595147973) (lf 3252619) (lf 96768029491236)) (node (lf 855771350710796430) (lf 6241869851) (lf 3228009) (lf 130853695766576)) (node (lf 33538124849165) (lf 13208364209916567371814) (lf 9297969755648862617644) (lf 33538124849165))) (node (node (lf 1006706695) (lf 139101174472885) (lf 136905641238713) (lf 120955675049996)) (node (lf 954862087519273106) (lf 1613965) (lf 3195163) (lf 1900648)) (node (lf 125906229436579) (lf 52232909938719) (lf 1008901980485607470) (lf 7674728336952530599984)) (node (lf 131403519221927) (lf 66527500738601) (lf 9150422825756193669166) (lf 131403519221927))) (node (node (lf 1188972292462395396) (lf 17114325151) (lf 114852675792889672658419772) (lf 8191237151226128269324)) (node (lf 10268893321) (lf 1513271053890756686) (lf 3522881) (lf 120959433146436)) (node (lf 11745419427) (lf 6510321745) (lf 8264925057125391384604) (lf 9445732879214366670928)) (node (lf 12953460909) (lf 13429788193594314407980) (lf 8265006138411358617658) (lf 12953460909))) (node (node (lf 9961593105863866925062) (lf 1613893) (lf 2105473) (lf 107761669537806)) (node (lf 10537361549) (lf 122609976533143) (lf 3244369) (lf 127558247841886)) (node (lf 101716705222821) (lf 59930430971941) (lf 8412553059507934543912) (lf 101716705222821)) (node (lf 1368215) (lf 139654017630382) (lf 9150593984532266614870) (lf 1368215))))) (node (node (node (node (lf 90117) (lf 3825541145) (lf 62129856913489) (lf 1135043453861691504)) (node (lf 11879440525) (lf 1026937276696404100) (lf 70926889525313) (lf 1261594)) (node (lf 990895282651873420) (lf 5839167513) (lf 3539291) (lf 130857453863016)) (node (lf 128104447385737) (lf 130307497681061) (lf 1008916278968844328) (lf 128104447385737))) (node (node (lf 2483134469) (lf 35738222026805) (lf 16980582645) (lf 78074720927756)) (node (lf 14295441555) (lf 1044949476249731208) (lf 3178765) (lf 122056797306916)) (node (lf 11208532131) (lf 68725718605853) (lf 3309935) (lf 127555966140476)) (node (lf 130304812916909) (lf 131407143526599) (lf 109962706419756) (lf 130304812916909))) (node (node (lf 9597689991) (lf 4228341807) (lf 136905574121656) (lf 140746884644876)) (node (lf 5838725143) (lf 6376005711) (lf 3457321) (lf 114361021104176)) (node (lf 125906229436549) (lf 140202833862815) (lf 7896161310237346398232) (lf 8560280138883256778800)) (node (lf 131404458745999) (lf 1049465172316979368) (lf 7084387492795500675124) (lf 131404458745999))) (node (node (lf 13490266249) (lf 106115557171377) (lf 139104664527037) (lf 8560280119092047478796)) (node (lf 85232590957989897477251082) (lf 14430134419) (lf 3260741) (lf 140750642741316)) (node (lf 22542605918217) (lf 123709958095056) (lf 1026906484464451612) (lf 22542605918217)) (node (lf 12685090997) (lf 138554371768492) (lf 9298167921729048674362) (lf 12685090997)))) (node (node (node (lf 548883) (lf 12953526425) (lf 62129722499121) (lf 96766150443016)) (node (lf 14027202697) (lf 12027736546106338197510) (lf 141304359002305) (lf 127553684439066)) (node (lf 87421577519247) (lf 8120967253) (lf 3162463) (lf 120957285662756)) (node (lf 8560118009301034123400) (lf 134706081079461) (lf 9371954888128416448552) (lf 8560118009301034123400))) (node (node (lf 1122437) (lf 68723570860085) (lf 16980549845) (lf 84671790792716)) (node (lf 14295474329) (lf 12175328519692063621130) (lf 3293453) (lf 1441840)) (node (lf 24741763391523) (lf 12839492374438441861204) (lf 3449251) (lf 130855037943876)) (node (lf 1433647) (lf 1071984270166769830) (lf 9371954890327439704108) (lf 1433647))) (node (node (lf 10134610055) (lf 12953575599) (lf 16980598971) (lf 122055186694156)) (node (lf 14429642899) (lf 7449731143) (lf 3473717) (lf 129754184122416)) (node (lf 8412526037914533249156) (lf 139653010940062) (lf 9150548914451132366872) (lf 8560280149878373056580)) (node (lf 35737416622121) (lf 62129722712165) (lf 8412580087702768582708) (lf 35737416622121))) (node (node (lf 221195) (lf 869299194305118384) (lf 141304358985967) (lf 96766553096206)) (node (lf 102265051635858) (lf 14295916741) (lf 3211591) (lf 130855172161606)) (node (lf 31338833158153) (lf 7181492323) (lf 6862999535715749363752) (lf 31338833158153)) (node (lf 1098981675520925860) (lf 110621361578709332567834702) (lf 9298167925027583557696) (lf 1098981675520925860)))) (node (node (node (lf 1335429) (lf 16711622809) (lf 70926083956785) (lf 129751499767816)) (node (lf 114361021595784) (lf 117661167575174) (lf 1157564758855778496) (lf 8560081968405024210970)) (node (lf 122608365592731) (lf 1549291054145634328) (lf 3391845) (lf 107763951239216)) (node (lf 33538393350157) (lf 1892455) (lf 9372080988917983051816) (lf 33538393350157))) (node (node (lf 1613957) (lf 68723839311917) (lf 16443416757) (lf 103363488743436)) (node (lf 14295670941) (lf 1712269) (lf 3244303) (lf 1704016)) (node (lf 125905424130211) (lf 1135030266232471708) (lf 3539325) (lf 127558113624156)) (node (lf 11142112670088899641358) (lf 62129454243881) (lf 6862999539014284247086) (lf 11142112670088899641358))) (node (node (lf 13356032135) (lf 17114325179) (lf 70926889492573) (lf 7674638245168773726220)) (node (lf 7895918115861830975622) (lf 1513271053890756686) (lf 3522871) (lf 129754989428796)) (node (lf 6912548903) (lf 53332690051153) (lf 756690506821730332) (lf 8191345275000580702288)) (node (lf 11879702701) (lf 62129722662957) (lf 9298167918430513791028) (lf 11879702701))) (node (node (lf 1206988891270258698) (lf 1153027620096901296) (lf 140204578824383) (lf 130851414065166)) (node (lf 51129237069837) (lf 6376054855) (lf 3195211) (lf 129757136912476)) (node (lf 97318121824421) (lf 1876069) (lf 9150395800859894513704) (lf 97318121824421)) (node (lf 1515671) (lf 17047609574) (lf 9150548947436481200212) (lf 1515671)))) (node (node (node (lf 89070240841860) (lf 104466222637210) (lf 2056403) (lf 120955406614536)) (node (lf 1728659) (lf 110514274869385) (lf 3178761) (lf 103365099356196)) (node (lf 999886538786652302) (lf 104576584825608357357961242) (lf 3195245) (lf 140749300564016)) (node (lf 59926403915789) (lf 131407277777123) (lf 7084387488397454164012) (lf 59926403915789))) (node (node (lf 4764803079) (lf 9298023808194401697964) (lf 141303956185273) (lf 122055186694156)) (node (lf 954862087250788484) (lf 1941725) (lf 3440927) (lf 1933420)) (node (lf 95119098552453) (lf 105785658228184424664186958) (lf 105560633008192) (lf 8560172052492199690288)) (node (lf 105015240155279) (lf 66528037642281) (lf 9297996778346138517550) (lf 105015240155279))) (node (node (lf 1188972293469052934) (lf 1581121) (lf 141304224768237) (lf 8560172032700990390284)) (node (lf 12416393353) (lf 1513271053890756686) (lf 3547567) (lf 122058944790596)) (node (lf 15503515811) (lf 8657838173) (lf 8264979100320919928860) (lf 8560289170271767347292)) (node (lf 12953460905) (lf 13429788193594314358828) (lf 8412580091001303466042) (lf 12953460905))) (node (node (lf 9961593105864873598986) (lf 1459221260487139394) (lf 70927023841401) (lf 120955809267726)) (node (lf 12684861595) (lf 122060220809366) (lf 3260753) (lf 129757271130206)) (node (lf 97318121808009) (lf 57731139018789) (lf 837761897184313384) (lf 97318121808009)) (node (lf 104465954029718) (lf 139654017630382) (lf 1117015860944175200) (lf 104465954029718))))) (node (node (node (node (lf 548869) (lf 12953526453) (lf 62129856716849) (lf 76974940848136)) (node (lf 11879440521) (lf 1630279) (lf 70926621089889) (lf 103364428267546)) (node (lf 1302559) (lf 8120967255) (lf 3195229) (lf 140753058660456)) (node (lf 128104984289417) (lf 125909316706469) (lf 1008898683024703528) (lf 128104984289417))) (node (node (lf 4630618117) (lf 35738222026797) (lf 16712114405) (lf 6936615359831718608908)) (node (lf 12147990675) (lf 745551) (lf 3195149) (lf 129753378816036)) (node (lf 15235063971) (lf 68725987057749) (lf 3482023) (lf 140750105870396)) (node (lf 103915460010125) (lf 131407143297191) (lf 1008900882047959084) (lf 103915460010125))) (node (node (lf 10134560903) (lf 4228243487) (lf 8389615707) (lf 90169349013516)) (node (lf 10671562903) (lf 7449747535) (lf 3440943) (lf 120958090969136)) (node (lf 6641602578041397330052) (lf 140202699579551) (lf 8265096191712208519192) (lf 8560226106682844512324)) (node (lf 855780697969049742) (lf 1117020815994978472) (lf 8264979113515059462196) (lf 855780697969049742))) (node (node (lf 7379454317793297612932) (lf 141300197728441) (lf 139104127525053) (lf 8560289126291302236172)) (node (lf 85232590957989897410068490) (lf 117661972979858) (lf 3293509) (lf 114362497499206)) (node (lf 57727112241161) (lf 1153045214564942032) (lf 9150611967044938924060) (lf 57727112241161)) (node (lf 12416622757) (lf 1957999) (lf 1026922977138868282) (lf 12416622757)))) (node (node (node (lf 77978150488493595035746308) (lf 16711688377) (lf 70926084153425) (lf 120955406614536)) (node (lf 114358739894408) (lf 12027736550504384708614) (lf 1157564759124410592) (lf 129752707727386)) (node (lf 122606218076311) (lf 6510256153) (lf 3277151) (lf 127554355527716)) (node (lf 1417261) (lf 130307497435301) (lf 9298185926231953539112) (lf 1417261))) (node (node (lf 11074084997) (lf 68723570860077) (lf 16980549813) (lf 90169349013516)) (node (lf 12147957893) (lf 1712325) (lf 3326221) (lf 1540156)) (node (lf 55528357437477) (lf 12839366271999406669852) (lf 3187075) (lf 122059079008326)) (node (lf 61026184060943) (lf 1071983720075411622) (lf 1116987273641852972) (lf 61026184060943))) (node (node (lf 11208351879) (lf 17114341567) (lf 17114816699) (lf 127552744914956)) (node (lf 10671546503) (lf 5302181903) (lf 3359031) (lf 130853695766576)) (node (lf 8412526040113556504708) (lf 139652943757470) (lf 1008889886931681304) (lf 9445723865418042146884)) (node (lf 62125695688745) (lf 68726792478821) (lf 864790092018352180) (lf 62125695688745))) (node (node (lf 1155085) (lf 1153027620231151800) (lf 141304358887647) (lf 107761669537806)) (node (lf 102265185853586) (lf 16443416773) (lf 3227975) (lf 140750776959046)) (node (lf 57727112224777) (lf 15504023779) (lf 7084360464600666636328) (lf 57727112224777)) (node (lf 1396149973103722518) (lf 110620845065368920025317422) (lf 1135012667536048192) (lf 1396149973103722518)))) (node (node (node (lf 1204359) (lf 9150449853405299277976) (lf 1666398940121808978) (lf 130851011411976)) (node (lf 1204243) (lf 126457260597382) (lf 1157563659344150720) (lf 9445669799132769419290)) (node (lf 122606218043535) (lf 12691900407449786155032) (lf 3359079) (lf 120958090969136)) (node (lf 59927477755949) (lf 61029942616135) (lf 6862999537914772619308) (lf 59927477755949))) (node (node (lf 13221798021) (lf 68723570810925) (lf 2039929) (lf 107761535320076)) (node (lf 810733705035399300) (lf 1810629) (lf 3326223) (lf 1802332)) (node (lf 99517413499043) (lf 1826911) (lf 3383707) (lf 129757942218856)) (node (lf 11142328850567662002214) (lf 66528037642341) (lf 9150395804158429397038) (lf 11142328850567662002214))) (node (node (lf 1122313) (lf 12819226783) (lf 70926889361469) (lf 7231970430594467725324)) (node (lf 1253401) (lf 184724396580942) (lf 3350935) (lf 130854501072956)) (node (lf 6912598055) (lf 6510338129) (lf 9150341751067296202780) (lf 8560280156475442823248)) (node (lf 12953460911) (lf 13429788193594314408036) (lf 1026919678603984948) (lf 12953460911))) (node (node (lf 1171471) (lf 565315) (lf 140203773386943) (lf 90169483231246)) (node (lf 51131384569883) (lf 122609976631495) (lf 3178833) (lf 130856648556636)) (node (lf 92919941079177) (lf 59930162520101) (lf 9297969753449839362088) (lf 92919941079177)) (node (lf 1564839) (lf 16040902830) (lf 9150593983432754987092) (lf 1564839)))) (node (node (node (lf 872488965) (lf 137451705696443) (lf 137455329886418) (lf 8560081958509419560968)) (node (lf 14161207443) (lf 128106595147913) (lf 3211529) (lf 107763145932836)) (node (lf 999903581552459926) (lf 1810525) (lf 3244397) (lf 114361826410556)) (node (lf 59927477723149) (lf 131407277777095) (lf 9297996777246626889772) (lf 59927477723149))) (node (node (lf 4764852231) (lf 9298010295745849426076) (lf 140754200461544) (lf 127552744914956)) (node (lf 954862087519223940) (lf 1810573) (lf 3490079) (lf 1949806)) (node (lf 125906229469349) (lf 105784551419033653416149022) (lf 13422690371) (lf 8781532981377116962864)) (node (lf 131404458762415) (lf 13282160193960349040680) (lf 9298023799943902789678) (lf 131404458762415))) (node (node (lf 1188972293469052932) (lf 96718788228421268288241712) (lf 139105067180221) (lf 9445615748240659480588)) (node (lf 101165338640520) (lf 184725470445649) (lf 3178821) (lf 127556503011396)) (node (lf 15503581351) (lf 70925010313297) (lf 837755300114546716) (lf 9445732885811436437596)) (node (lf 864788446912544936) (lf 16980484325) (lf 864793390553235514) (lf 864788446912544936))) (node (node (lf 11745353871) (lf 1459212463387459588) (lf 70927023808625) (lf 8781442890692871716878)) (node (lf 14832345243) (lf 122060220711062) (lf 3293521) (lf 130856782774366)) (node (lf 128104984289445) (lf 59930162274341) (lf 9150422822457658785832) (lf 128104984289445)) (node (lf 1515577) (lf 62129856946281) (lf 1135030259722092640) (lf 1515577))))) (node (node (node (node (lf 155655) (lf 12416622745) (lf 62129722695761) (lf 84671522357256)) (node (lf 14027202703) (lf 12027736550504854511682) (lf 141304359002361) (lf 114359544709146)) (node (lf 52228882915343) (lf 6510272537) (lf 3277149) (lf 140753461313646)) (node (lf 128105521160329) (lf 130307766132901) (lf 9150593959243499175976) (lf 128105521160329))) (node (node (lf 4630814725) (lf 68723839311931) (lf 16712114389) (lf 7231763265011608305676)) (node (lf 14295670931) (lf 876623) (lf 3244301) (lf 130852890460196)) (node (lf 124255955353763) (lf 53332555767837) (lf 3391859) (lf 108864805060676)) (node (lf 130304812884133) (lf 1071984270166999238) (lf 9150593961442522431532) (lf 130304812884133))) (node (node (lf 11208302727) (lf 8523341871) (lf 8389615675) (lf 96766418878476)) (node (lf 14429659287) (lf 5436465167) (lf 3506479) (lf 122057602613296)) (node (lf 8412526040113757855906) (lf 139653010940118) (lf 9150539907251877609496) (lf 9445669822222513602628)) (node (lf 1450033) (lf 7449976939) (lf 9297996781644673400884) (lf 1450033))) (node (node (lf 106507) (lf 141300197728433) (lf 9445872513900345000124) (lf 9445777877827245113356)) (node (lf 102815008792731) (lf 1744981) (lf 3342661) (lf 120959567364166)) (node (lf 26940786647049) (lf 140752589652176) (lf 1116978477548830748) (lf 26940786647049)) (node (lf 12685058213) (lf 62129856897071) (lf 1116994970223247418) (lf 12685058213)))) (node (node (node (lf 1106053) (lf 12416524441) (lf 70926084153393) (lf 122054918258696)) (node (lf 114361021612172) (lf 127008023060679) (lf 1157564759124410560) (lf 130852219371546)) (node (lf 105014032031887) (lf 8120868889) (lf 3318163) (lf 9445615761434799013924)) (node (lf 26941055082509) (lf 134705543946405) (lf 1134999473396514856) (lf 26941055082509))) (node (node (lf 13221568645) (lf 35738221977645) (lf 16443547861) (lf 1146892)) (node (lf 14295441541) (lf 1810641) (lf 3162383) (lf 1605700)) (node (lf 95119098552483) (lf 12839492374438441861148) (lf 3219847) (lf 129755660517446)) (node (lf 61026049777679) (lf 1908841) (lf 1144008871808729132) (lf 61026049777679))) (node (node (lf 13355835527) (lf 12819325103) (lf 139654890217658) (lf 129751768203276)) (node (lf 14429708439) (lf 7449862223) (lf 3408183) (lf 107764756545596)) (node (lf 8412526040113757855876) (lf 1843297) (lf 9150593950447406153752) (lf 8560289157077627813956)) (node (lf 62125695672361) (lf 68726792478765) (lf 9298023803242437673012) (lf 62125695672361))) (node (node (lf 1206980094170578948) (lf 1153027620231151792) (lf 141304358887615) (lf 120955809267726)) (node (lf 1286173) (lf 1098999269653364932) (lf 3342663) (lf 122060555403356)) (node (lf 89462576903014139050622984) (lf 15504007331) (lf 8412526037910170271784) (lf 89462576903014139050622984)) (node (lf 1564857) (lf 110621361578709332567638062) (lf 123158725001312) (lf 1564857)))) (node (node (node (lf 1335431) (lf 1531963) (lf 2056437) (lf 90169080578056)) (node (lf 1237139) (lf 126458200121478) (lf 3195139) (lf 1343524)) (node (lf 122608365592719) (lf 6376104027) (lf 3539303) (lf 127555160834096)) (node (lf 59926672416781) (lf 57731273252903) (lf 7084360466799689891884) (lf 59926672416781))) (node (node (lf 1105927) (lf 106115557187741) (lf 141303956283625) (lf 114358605185036)) (node (lf 954848893111255172) (lf 1941701) (lf 3162395) (lf 1818718)) (node (lf 125905692565667) (lf 53332690034719) (lf 86868935335966) (lf 7305793455477668479024)) (node (lf 97318524477583) (lf 62129454227497) (lf 9297969756748374245422) (lf 97318524477583))) (node (node (lf 1188963496369373188) (lf 17114325167) (lf 68726792364093) (lf 8117414146134136815628)) (node (lf 1677910025) (lf 184725470322766) (lf 3375425) (lf 114362363281476)) (node (lf 15503532199) (lf 8657838175) (lf 774704905331245084) (lf 9445723872015111913552)) (node (lf 11879686313) (lf 13429734148749317144620) (lf 1116991671688364084) (lf 11879686313))) (node (node (lf 9961593097067773902854) (lf 581699) (lf 1153061709118423230) (lf 103363622961166)) (node (lf 51131384569869) (lf 118211661586583) (lf 3211601) (lf 140752253354076)) (node (lf 128104447402149) (lf 59930430971973) (lf 7084387486198430908456) (lf 128104447402149)) (node (lf 1564823) (lf 17047609518) (lf 1008923971792142422) (lf 1564823)))) (node (node (node (lf 2483101701) (lf 137451705688218) (lf 8389566565) (lf 9445615746041636225032)) (node (lf 14161240211) (lf 128106595131529) (lf 3227913) (lf 108862657576996)) (node (lf 999903581552459918) (lf 53332555817045) (lf 3309933) (lf 120958896275516)) (node (lf 103915728511141) (lf 131407277777063) (lf 9298023798844391161900) (lf 103915728511141))) (node (node (lf 4764917767) (lf 9298023808193998979228) (lf 1153058410180968632) (lf 129751768203276)) (node (lf 954862087519273092) (lf 1941645) (lf 3375401) (lf 2097280)) (node (lf 125905424130181) (lf 105785658228184424664121374) (lf 123152819290123) (lf 8117504237917893689392)) (node (lf 131403519221903) (lf 136904835915977) (lf 1008901981559586862) (lf 131403519221903))) (node (node (lf 11342651529) (lf 11806492703664705568816) (lf 141304224719085) (lf 8560226075896518934540)) (node (lf 50029859659795) (lf 6107619411) (lf 3195205) (lf 129755526299716)) (node (lf 8486285992611741450374) (lf 8657838161) (lf 8265006121918684200988) (lf 9445777921807710224476)) (node (lf 1387141674337476644) (lf 15906676909) (lf 9298023806540972556346) (lf 1387141674337476644))) (node (node (lf 95668115988614) (lf 1459221259480481796) (lf 70927023808609) (lf 8117450176030667472910)) (node (lf 12684861581) (lf 6510272597) (lf 3342673) (lf 140752387571806)) (node (lf 101716168319113) (lf 107598678076773038304280612) (lf 9297996775047603634216) (lf 101716168319113)) (node (lf 3825639465) (lf 62129856946257) (lf 1144037459111051360) (lf 3825639465))))))
set_option maxRecDepth 524288 in
private def p14133 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1fc4411482789da13e2411c03b093a13ac4114825807601bc25184a709d2127c411c28b0766133a410c3d7103f0174281476387ae1d8c038481d803a206e28188198efa01c240bc31905550ec61d8876a8f37036c3cd43a1874207ea3eac0210fa912c6258827e902b04443d14813812e07ea3fdc03d059a01da1b7c0eb0ff603a2128c25101d5056e17f8288824f056c1b78126902304143d142cf859e125a407c1c1038607ea406c1151017045c0fd480985ea0b923e6c1390035012e025804d03f51a1e16587cc897f043c343413b82a612fc09d480784a60d32402c0170295200e016806502f6023a400c0d903f51ffe02981fa8ffb094410e47fb84a2112a3fcc16d0ed51fde01283770a93152403747f5831e01c23f5c4290fd51fce17987f2886702d421980b68fe70b2c1ca82868a93152413f47f1894a01c23f7c28b03560e4c1fa47ed85e60a223f5c20908811fa604d82e48fcb00640a44547831e059c3f284ce817f0a2c2a38768817302fc00880b88a0f063c0b3879f0a0e1e623f3c01d02da1f8429187988fcb141c3cf445f88be10723f1c7ad00dd1f861bd827e88cf04b413f442b8856119a3efc4e909351e3e236878e8fbb11b41a340cd8192033400d47db895e01da3ecc3a905251f5e0798072870304941c0447588ea07ea21ac3b700b10c5621a80d506291f56174827c8fa7048c00d47d185d610721c7c385071e10723e7c7650632038400584968f9b0e5414547cb8072015a3e1c01d00dd1eee012827c8f130bcc28c4753873a0fd21cdc1970f3d0e061c0839b06e1152e01c80788a63013c03f4253889a094c10e452f835a1da2296c019016914ae1ce82948a53013c3a94519807a0a22289c039094612bc03c450b85821f0a281c2c105ad135613a87ba8933019c2a5431184ea12620c3c02b030d0c16188830484fb09d413e427b84ea09ea13fc27504fd039603580e481c701ac071428784ee0a1a146c27705190a2e13b828a81c301ac070407b80d201ea03bc06900ed0a2613b828880df019c037407380ce01ca0f6c52b03d912d626a84b4855714bc155400d8a5e0032280c5310a2513ce294851889e314a428044ed8a5213b224bc52d092d1346296850a8637140c18d42ab89e60aaa24bc4f1055507b626881ec801b125c0064769859a01a43b4452185c61e22286c5210a191f261d2815e8a47137c24e41b7836e1332287c50f0a451266012819b06fa12623e2c0450f891f1e1c983c28f87019c3e147c5808e07ea25fc4bf02e1147628e83d68f8700743e144a189aa12823e1c06f095b12b426a84ff05ad149e22b832e899f00ec3cc441583da105429384ce8d1306040fd414f8352051e0a78013028d1a1e08581fa89b7009424c40f18c6e03c434344d383da136c26944b98a5e12e2342c019017515fe0e6857e8b2718cc36880f30d09141e24e84a58a5e1292271c5070a42138a25bc01d096d16262c8858908fe164a315c68901ee03d431546898c7203c434447c183ca05123dfc39f087607ea3dec3930781144600b8148897b144425e47bb804a0ddc24c47b9865a146e28284f680bb146c29784f680b70174000805a8f6f084c0fd47b583ca07ea3d9c46d07ed112e225821c8f63082c13547af81b607ea3d6c4d50959141629785048f57071c04947a980fe010c04947a788da0d841a547a586be0b723d1c09901d11e8625684d509fe0b723cfc01d00e11e76153875c8f3705fc03244b780de128c252852d0a5e12dc24e80e1000e016221cc43908391e6600e80588f2f0d6436c479586b218e23c9c02f00c91e46024829b052907460b481d08f1f0e741f9475d8eba01c23c6c457033a03dc1ec876300e51d763b183d88eb30d643774753873a0a6414a474d86be1d321adc46d09190d5e27f850905aa0a94196435186ae0d441aa83590eb90d461ab875706a21d621abc35706be0d6c3a94187830e036c032413b82a604ea28fc50f0a3d1e2e01a82828f13032c17d44d784a6135a3c3c09900351e1631880f30d891e0e26f84f68f0300943bfc07105aa1df625684d509fd1dee128821a893f14a424f47798a5e146a303c1f303de0462258c4b109bf14bc26f454b84ea00942a5806e8a9f09d4038854b84fa152625684d509cd151e2768529096514ce285852d09e9136626c84db0a6514d612a81c48a4b03cc30344c384ae0fd208fc5250985046e08d81f7023d14562168466887f10a4104843e89af113423b44bf8a2a14d425f44cd8246057a1d4c0c705c20bea12fc25f03da133426b427382b60dbc1d4426f84e607bc137442f8422109c2214391885e0e422a2c24d08ed150e134826103f5147628e84e18a521382262c1ed098a14ac268443d882e106c17743ab841e0c2e06380dc82af055c1d543018602151c2a582ff0a9d0c06182854906021512182c3050616150a212c42508791326067834504b20bec20d847683a3008c0c7807103a2129429784c88eef09d41bb802104fd126603884a70932138413f477589521dce29085068ee309d41be827e8edf09d41be802704fd1db600f816d00b101c603380708ed700ec02c407980d201e2293c5310a4d13a629684e8899b14d42664769807a01e23b3c4a3095f14b425747658a5a12da3b1c51f0a1e12aa3b0c133027e006a09dc369073104be097813b0035) (q (ReplayFast.packedGroup 6 0x23861498297073a0a8a46fc3a5052d22d617483591169236e35d88db057a102c16e88dd86b21ad246dc60909ee0af426f87d50d69236641d86b4909713dc26f884b09f2127c27a84e905820a24181889286170084160883a840f148405e80b7040e0c2a405c80908390f361ac82dc86570aa426f850504f60f34195420f88e2113a0c8c40b032104064678092815f04040f3827d04fe0b9c1b980af017a083c39a476f81b61dba249c80f00fe2324405436188da0d8424948d78b0a0ee42fd48d58f06228220ac4450829234e0bf817503f5234607d80ea906703140fd476f83ca0c3a0d4c14b0292079c0d4442d81b2025c069437d822218ea0c8c76f004e0df40c884e1106610b2467c0810c5d0e8614e818707420a523e0c02d02fe1f0244ac019028902be0f380ae8f6b045c087c1c30a6103f607e8895013202f4085810f0f6923360f3823a9197070c08b807e8d1305dc34448c9873e1332463c09901f60c3a3e6c79b03f5050e0a187cc8fcb00443f248c582f207940a348c3863203cc19746d58daa03dc37a48c185c20bba232c46507c5206640c82d6917f0b1416086ea917b0b041d8c03b0761221e0df87b2886305e42184523910e0cba0a6c0c9018a0c3a02dc031028e05340b08019061e02f406a82e700b6148c42548bb85d2153a408c0fb102122e604c80fb0062079c05e48b7894a22c245ac27d0f060b72459c2c3107522c627b82da915f20fc03748ad80e20b14256443183c2051a0f5c43103d522ae06781fa915308ec073823e914f0e74451489b804a226c28148a58f06222a219c45107c5032e06584328f9f01ac3e7450b803a142a3b1c19b0ec51e36033878c8f130b343c441e38056078a451c1bf07e9228601387e090ef007c3f04875805621d2421c02d10ed14761668842860f109c183442d8a3a09fa12bc11704ae01fa11cc2390859227e0f38146913b0b5c44dc78304fd140613f87830a010cf618b833c8a6714cc19f4433818e0bdc21944c389860fca44cc025112f0b1c41d487b806221ea2f8c4070be11e2e1c4878a912b03f43d148938076215a435c2c110d50eb61d683c2912300f40ad488f858e2102446c3cb092d0286050801a91170b0c1a982d48f6b11643da4889804220ea443c2a505a9221616283ff05ad20b6160882c90c70cb4161877310c5211e07987c3094a211a43ec16d003e21f23f6c09901d90b3e18b82ce8c57101c281445980a61f4a223c2c90fd90f4620f844707a211622c9c62b0b25093e12781c4885b081421681ea8853093c1fb42d98f060b62104c4290411220e20882d68413082422147ef859a1fba440c02d03c205fc0a2487f86b20b623fac0230fe912de03384b68fbf00ec3ef85028f3700b43cd451b8a360cba3edc4f109f114463ed8056886710cc17780b6801f003c28843a7802e09cc14a436d86da0e9a43ec2c700720b5c3efc82300b11dae01d876b0fbe1a1a43dc1e7028921e607d881490ef05d4091814490eb025c06c80ba8eeb1dd4039487387160e0c20e42db86a60b6a438c02f05050ec601084f709ea13e426f84e9093e0ec413f486f858a0ffc16c486d88220b7203bc2cd00ed17c62f888508fdf00f425784e90fde01e2425c02104f914661af82d480ef13a4257803d0a3201dc178884a8fcf00e43f3486b80760a2a434c19700e11e760cb879c8fc70e1c1f14509865e1f8c28447ff88c20f8a028c0510ffd219e20682dc8027006400980ba8d0b00c4342814c90cb0874075486389f60b52430c04f052509b6105826c900b003c402485f858a217620282d690b70a2c41382d68ffb03ac3fe80e890b300c405d87358032052a2cfc2cd0a31167616382d4815f040405c40a3815e028c00d459b8e6a0674391459985860d5416a4597873a0fd40e2804f05f60a5a2cac5950b3e1664111859c8b2b16542cd822b0b2d165611382310b29215e010805690ab00940384853858e01e2428c37704fd152601285488c03032c00d45f9858e01ea2fac35505b70b0c16d45f3858e0b5a2f8c78305ad17963c1827a8a9f00942a745d580720162187c03101690c1e1df8442860b18042f2822b0ba90c061808305061e0c1c18185f4861f17cc18685f8860b0c3c18283090be1204e0188813016d213e1e382c5092d213620582d88803065c20083d8909704141a4484981e60c64070484789ee2102422c31705860aaa421c03d051521061ac82d4907b1294257883d00dd138e13e84e3065920fe3be82d883c7036c0f180b4907b000403b428980760a2241dc35905d20b5441cc78304f9056600d815903f520de0078017029914ae14e80490a551d8e01183790ec5136e13a84da906b14cc19d4833854e13e416b48318816140a417c2c705ae209403c4771889211da09dc4a7094a13843b8813b04fd1f46011819b00e11406162840305ad132e23683f8898300ec24ec68708060dfe4138502827700ec24e84eb00ae016414582030275047e08f84ca84a309443d1417182e20dfc28084c085db0bb43e8482d803a20b23edc7db093512f625e8108905b01c4415c4a5105613dc16a482b8076128c25384e9093e015c183828890531f6c27a4825896a13fa3fcc4070ff10b4e27a82d28ff3007c3fc85031047128427f43b187620a2a285c2c1104a142a40ec44b01d91fc6160801d103a) (ReplayFast.packedGroup 6 0xb2c46c431b90761bca02dc05b05761aea02dc0850c5e016c357415789a60c6a0a4c15706da09cc0a4452d878e14b207ec19b01f9183604c81028a5b0ffc41044cf803a079c018803b099e015c0b080d50a5a21ea1ebc17d07120f5a0acc17d02b117d642288b08b37044403f4525879601c2291c1110fd913ce00f816d0ed502c60588146866f100c3f984ed11c5017602e8336877b0ef427984f88a270d4c31d450181aa0c4a272c83f00e110ce3f2817382f205cc0fd44198da603dc3794237846e03b21f3c2c105a90f4e08681fa87970b0441543c386e61f1a0adc02502b50a3614682b104e90efe37980f30d190c7e1b783e286070a74149428d8cd21acc13a80250576225c35a427580f61aea0acc38707ad022e2198522810f1494306407b810e022c0ac807b051905660ac8087033a1c74042819d00f6056401283030f0609d2181c19d0792166c30a867684eb214439141e3849a0fda03dc08700f6022c359407b810e021404383d30a56078c0c2802500e2136c251837309d201ec1e18393083101ee04383d303c6136c0128071094a13dc25184e90a9e14ac13a866907960b1c2ce8303069e0c7c44886e70dda01ec0d481ab0dd21e9c23687dd07f2033c1df839f0a860d821e9c1e3004a03f435e431185fe167a0f1c19d02b21ab20dcc1b903c50566289808702f60564188432981f61e8a0acc087010a021c045815883c706f40fd4159804a021c26a817b07ae0dcc13f84e109f2063443d80170032079c01686690d660ca42f985f501de0ffc35f80b503c61af442b80d9037a0562194c02500de152425283d309ee17ca187c76907ce1472043c60900b7016c1878087065113560cd8696865313540ce85130cd21ab43bb84e7094200e43cc816109aa06343fb80ef075e0f2413c8328872303bc40a430f861e016c2a782e907211066334851d0d610e4615786b4861f016c04386b90a2606740be818d004a19a435683d703ce21ec1b9801904fe152427380ef09420c3c06a87ca80b71acc02d8608866720340dbc04f02e60e940db410188b212fa02dc10100b60a3626a86b880b704040c6819d0a260a3402d43298062079c1eb887b003204941c880bc80b70f2401282790d721ab41bb84070eee17c43fb85011136139427082a7058e0b0c07786bd0d62147c27c86690d6e14c43da83d505ba04442288329069e1ad419981e700b608f41c88419043d0a3601281ab051a1ae43348377037e140435e44b189d2128a080c1010d650c4647783d682030404304414f833e051c0ee82670fd504ee21d880c82031e3c01284b100e2071c1d780fd02760c4441c869f02fa0402026c04d1191040601280fd0dd601c425284f7094e138424f84a309d2136c1b9854f062209e40d487d502020a840a786e90dce0f0c1e287a7022e04543df478f907212c401280fd0f1e14c402782790d7a0e7447083f903520d1435b478f804a03f40df86bc896320e428984b102fa06740c6885f0d5a1ac40ee82670f1e1afa425c84b0a05217e0df86b10f021af2258c8390a2606740c6827910be12c43568531009e05f435e839d03ba23841fc8267099112c60be80250961217e0be8025037e1af4258c6ad0962221242bc26703b9144e1888696851b0094163828d0a2601c241cc06d01191ef645e85028863067c218479d87e2143c27e88848f1f212c080478190962212396c19f03b91a3e02882f9052d185620385f28beb10242f945118072144224bc1e7092d12c627b84df04fe0dcc1eb449791b621ea1e5c4090795056e03882c7007a128c3c0854f09d2056a1ecc1e500a10f5e0cf889e87970b1c40c43a1878e0ffc1ec4337878e0ffc1eb432590720b5a03dc02500ce09d416380710f02206426d84a3079612bc24b807b0ed2041419b87a70e590c0e03382c7111a17ca146c039004a0b1c417854b07a612c209dc0250275053e17380250d521bb401d84cf00ae0584181814f051a1fac3de425783ce231a080c4090f4902be05786aa81fb0ffc45640af815e1aca070c4f70be902be08080250d7621a425284f7094e127c2518765032e102c47a806d0322206c40c854f10be0b7415282c30f3a0b9c1a7832508a20c3405786a70dfa1bd437580310666013c07e80ef0d1e03841a4834b01260be412b83a081c3013c0828115022e03841d0800710ae1852057c101004a1aec43484a509ee102c16e835f032e2064161881b032223d4057869f0d461e3c35440af82021aec0cb854f004a21a425284f708160b741af88190f3a0c94161881b094e138447a806d11ee1ba437680af0dcd06a616183550f0102be018802504fe0dcc03687a7022a045c34481a9002e02ba47bc52b012523d608086bb004a21a425384e110a21ae2479c4110e0123ae092801a8ac70ee42b143f1858a23aa09dc2c102750d1e1f8834691e308140fd48ef86e6136a143c393050d0bbe04d82ee91db0fc41e048eb878e0fb2474c43d043d0cf617881050679239e0f280b885a70ffc16282d2888f17d41edc827088d06560ca845707b5239627b888a887307ec344843907810cae174835904ea17d427b84df065609f4001884491c713e42fa410182021aca46dc019061d21661e382cb092d124e1e382cb0555053e02b805901aa058442c40af89260794057814e8203233c08088db0d55))) (q (ReplayFast.packedGroup 6 0x212c204864305420b5402586210a8e0b043d384dd020a09f41868510809701ec02681bf0096151c3d3813b06c1012e1308269009620342a3c3550c750c6e406804a82e3059c34f86b105820c6c03d854682b310841b4869f02ce1ac415d82c100aa0b440ac817100b60a342a3c83b0c71056604681590fb110861b4869f02ce1ac401d862d00f60a3435285150d4e228c1c9886b05160aec27586a1094a137c3e1832704f90da615e83690d5d0f0e160884086d31ac401082c111b10a86010805505a213dc27a84df09d209fc43582a107850c6e160831a82e30b0441d86f482a70b0444e83250a061ef41bf87df06d2108427c8153093e05c4101889287370f2c3e841678d560e6c3bb86b102ce0ad442586ae87370aec0b3c6b105820b44389868f0736007c0b386310d96066c361877e82cf007c2a3816710c61f7a1cdc39b0c621a6439186c487371aec41884f7094a0e6c317468f8d621c4c347477788161aea347c2b90d6a0b0434788890d811a3e35a868f0eed1e1643c86828eef0b043bb840b10761b7a3bbc50309ee137c3ea86ae8ecf222c3634723803a0b0416886c310820f2c3bf84f90f86063424f80ef01ee133c3884713857e015439146ed88ca206a34fc01d004218d2185c6a106161a72347c0210d5d18ce411888a8a4f03dc293447f88ca11fa28ac2d100b61ac20acc777037e06840be83f703ba11240ac848b0a2916c604c869e8b5f119442a45ad8f52023a2d5c2c110b5057e3c28682808f011c0af44b185362182242c86b09621e7a1f3c48507e10e0e1a9838285170b041f388270515169e31c84570c6508ce0248292845b08cc11641c1804a09fa026c1c100990b361668788892707cc34740fd804603f2125c2770925078e12581e2890b19e442f871289031bb436c447f880a2062187c4af09d20c3a0a0c7670f3d04d609a814100350c0e0248302813f027c3fe42ef81720bbc05a447d870e193204fc09f10e507fe206871a83bf077c0ff85ab08fa169a0ffc481090a16c20efc5ad0b5e11fc2d2416f85820c4c3ed82d4823f07fc0b7811f03bd1b0e36283590d851f063e080190edd1806105824b0c0207ec063834c895b12b4039486580a20a5a025c04b00fd218e318840b0c7d05761f9815d07ed217e0d6872a8f431e843fa485986b2139616384e4907f20fc3fa477d90d21df44264853831e2062090c1f303de0482414c2c7112e21040008828876700ec02c83b310d521461a9831710c5213e024829d00c91fce3fd88250c5517ce26a862e89bb1374270807709f20d3c1f34465832e119435d44b385ea0a5a232c46506e6063c34b83870d720e3435784b305621aca259c0250822152413f84e109f20b5c2f982c30cd21adc15d87f30d6911960c981c7031a119435a82b10d660adc41686ae88cb1194356440180721004259885280a7014c1d28294907b0d643bf483986ba219a3f9c0ef01e61fca419c31901e60d64033827705aa13dc2528505055601cc1e7c3cf118520b641682e90f76138427c888b0d6d20b61ac82e909c6009403682d1011e0f44415c3910d05138e01280f30632138a410c16d0d49207e15188608fef117420e47f3902a1a0a3bdc3630f660d9a243c4870ee1180612a883281cf039c3bd40d181a2180205bc0b70176079c08147e582fa051a3b5c4af09ea222a3acc1ab10a51bb61ae86d68d17192438a818f0e151a1e049876b011d135626a86ba8d031a2c37880f30c7918a61aa87588bd702bc04845c780a6237a2c5c0850c521efc34044d9849a23c2075c0eb023107ae23d858a815b050c0f540a1815a0282262c503104e167a241c8d50b3110b6013889684bb00f4343840304b902fe01e82cd017d0f4617486ed107506ce26281b285fb174c11185ea8523148400d829101a20bf21c1c7fb104a0f9a169c4a511c9097e42782d284bb209c2f9405d80ba21ba0e1c1c300fd08d6241822704ba13641e842018402054c12f422d846a08b42e1422f844a08cc11785c682ef00bc14d804900c901360bb804c86e30e0c1b8425181320942022c04508591f660d087e28f33026412887988fa7129427b886c862313a41884789807a11b405fc3f707e606ac1c980be87b70b1c3c442c9859200ec1aa83da87e30ffc1f847cb84ee21621fec32307f91e4e012881a8bab0a6c024818307121e4c3ec8870874723544414371824a0e8c1b8446789760422190c4f7064221ba200c021093e138423385d4838b130c0e243fd878e100219dc46906750b2e1fe8395078e0b2c1f643db87b60b523c4c35505aa209c3c447c781e61f0a3e2c04300fd1efe042828c8f3302643b7802d0f8a1e6406c87d303f51e6604c843d04ae2192037c0f300dd0dfe1bf886a8f1f101c011819b0ec60a9c40c4783809e0a522a5c2c70a951dde0d0817d070e051a220c44107811dae04280ae8dcf1b9c03c41d188220742391c2d101251bb615284e28dd70aa419846e989ee20f427a46e7895e13d442046d38042225a34fc0330035037606e80b48d1b0014427428386e60b9c1414219813208644684615833e233202dc08300b50db6011881a80b70214304805b06da1aca02dc05b0c5e1acc416861507ae19dc00e80fd0d2d185630a8677856e1aea30ac19d0d59130640f83a086db130435c405b8d66016c31786af003a) (q (ReplayFast.packedGroup 6 0x1a0a07ec80f088e04ac37740a381aa010c379835902de061c06c82f303f6232c37d408781ea0adc03480870816119416082b502ae000401186a1088e20cc256882b0d45021e034846501ea0b0435280230efe0d6415a86f2801b01a407a800d08ca0b0415b80870c2501061fb807d069500fe00782d1011e003400780f500d2042409d8043005e01d416082d1024a1b341ff83c7110a03f427e86990a1e028c3648395093a0cdc16583eb0002010401f86c70356091c40c85ad0366063408b811503fa05240fd88d3099904b61e383ff00ce008c0cd87d10eba128c25283210f950496084806901ea0b040078465081604940a9812d103612b400080ef088e1be440a82b50d01054e15a8154824b0424034800d01ea04ec021815301470a7c017818300ca0e2443880a3024604941d6415788161bb20aac2c10dea206c41984ad00021a0c36a844710f21bf20a9c40b08ca055415a815282ab0db435341538816119403382c1110a03f425684f70d421de41fe824a82770b043058465010f102c40d84ad000203bc223860f056a2054043412d893a000437641098cee03d2083c46d06c503d607a8069020e03d403481090d5d04ae168880d0f51042608481970d5504261e482d1015e1e4c0ad840b0cd5041e03d86ae81f309d436f40e9846e03a207ac6af001e01a407a87bf007503d635d80f5057603e402d40ff905a1bc207cc5af094613a4232854f004a0b043bf86ed082620b416086f70c5211b417f828707e503d615d8025058203d423f805b80b61b1207ac82d0de90246174827a80d3003c317405b905a18c2025c82d0d41003e00780890075003e15e86ab00d2003c1688091057e012c15c86b101ea016c3bb850309ea12bc40887fa80b71ddc35a868301ea1aec01e86af00b6140c41781910d6e13d40d58697095e13a40d287fb0a3a167c082839305e203fc0f3804507f61f04421847480d31aac03482bf01ea1ac43bb82c705ae13d425787fb020a03e43d140f5801e19a206fc40b11e501a603486aa81730ba41924069801e0afc35a86b10cd21a0c18c86ad0d7603d420584570a0613dc27a850506620c44197405b820e0e0a025c00f117e19a435e86b10d5614bc412885c80770034304400f801a0204304400d8d62003c025801f073618bc15e800d0096003c35881550cd20f9435a83c30ff20422006c2bd0096003c00f86b100760b0409d800d00b60ffc44284c10a5a1f7c27b84f509f2107c1ba816302d613a424f828900ae03043348069105e092c0d882df0829016e3fc82c10dea054c339400d803e00ec16082770d7a0ffc1e388850fbe13dc27a84f902c605ac096812b0ef212bc274849f07aa0a2402b80c10cd201a441787fb049600340d882df01be0ce4222805b02ad012e025800f003e1ac405c81590c7d02e615d804b01720154168808d02c2003c0b386b10076228c1c9886b09de12843b686b882c3003c35886bd09e61ae205cc04b001e1ac405c863f003e056629281290be502e615b8167075e012c00786b102b20f9405c818d02c205c40be81af03820d4c289828d0db5070631c828d0db106be00f82c10efe1674084863882fb0b0416687ef094613d43cf82d50c720d7432141618582228c1c9886b09d613b425284f90f3e0b5431c851306ba221c32140b9803e04a402a82d1011a00ec16081bf11460fdc1c9839f10d613ac27784ed09be128427c805900ae0b540b080d503ba02e41f1837304fe1e5a05cc24d037e122c224823908ee0c6c1318449085602e408182530a450566025816702b218bc14686ae82e31884146866c82b3003c00f81670d620b0428a86f510761b8202dc069003e0b0413b84f709ea12bc274830f0ed21fec43582890fbe06bc1f481b1018605ac15582cf00b50556041816682a72104084c069003e00ec160827709ee13d427c84af09d2127c3b487fb10d60a2402c8155048a030c0b581ed09a612ec28b839906d60aac42283190211016e0f6831908cd012e15f86ba801f054c34b86b100b6003c02582b50d7218ac27c849f0d6a18bc28587f101de03dc0c684cf0d59054e02582b500b6003c02586b1058205640b882b70c7e1bcc00e8153108105c615b870082b3016c34b800f00961ac428184f9093e0adc31f87010a161fc40778419031a133a0a9c4f509f213a424f83b2829f122c3b8400f80960154168805b0d2e054c0468167056e05f4358804d037e003c31781590812053c1c98485031a067435f88570d59053e00e8167037e0e240be86b10782053c356819d0a49056600e838902fa0dfc40d8393033a0f040a786ac801f0e240be863f003a0b241e586fb0f3e06343f2800f03ba01fc102880c82a7016c02a82d1011a04ee0b385150d79016e15c804b8d5e012c1b4869f02ce1ac4160805b04ea18fc2f8863c80b7012c1b4869f02ce071c35882d10792054c09d815900b6100c146863c82b31a7c15d815902e207041c988a30519070601d886b051613ac27784a509be12843e181c104fa10d419386f082e30b0431c863d081a0ec432182d50a26221c166862082b3068438186f50c82142c20680f301de1b54383868304ce11840f38099115203a209dc6b105760c2a025c6af06d2059c3588159009609d43c0863e80970da4210815902e2059c0be869f0d620b0435d807b0c82) (ReplayFast.packedGroup 6 0x1bc01b8238810f0b0c29982d480df086443b401f807200dc000801f06aa05ba00fc039003e00dc000806f024a045c04385290e51021e16180230e86063c043406f8002007c01b803900de1a2c0d4406f851a229c3784039803e00dc000808b007201bc3f3887d0eda103424d84af0a9606ac0a087b30ded050615b874880df00e403a81410072141c037816f0e660adc1ce83f308da1d320b7c59d09ea12bc2a581ab0ea61bc2037c075051a1d0c3a981ab00dd050615b8749051a141c3a04125856e19fa045c04b0002007c01b8093011608e443b84e109f20494398867b110e1bda045c08b022f0adc33f88a70e95022e13c828d037e229c29883f70eb601fe1a2881e806f00dc03cc04b011901be2a58401028100de00f8001009601e401b807f00de0b0c08b861880ff0c5c1a981990096008c0458353058601fc30e403780f20c5c1a982c30002007c0cc816f022e00dc35541998586013c1ce83f3052e11a4178883505a905be000801f00f201bc1a982c300461dfc0c787168117229c30840798002007c03c808b034905b61a282968117229c045835d0df2221c382408b837e0fdc298825911460e9445380230df20c6c1a1811103fa0adc340816b095212943b984f705aa0a9428486dd05ba071c2a4808b0346076412981030ab2157c2ad8241046901e600f8001009601e4049860f037e14c4011888702220adc0b584a7094a138427b88a11072187a03cc35900f103d60798319096d01e600f80010096024c15b81bf07ee14c412c88a3074a05b41d7804b05461dec4308583068a132445581db03ae084424a85a108c20664390401f8c9205bc18b8353058601e4000801f009e222c27a84d10c9a0e7407a83f282df012c000801f00f205bc0d2c04b012505be0df88a707ee14c433280ff868a0adc40f40f581ea0a5a03cc01f0002012c07f8093037e00dc29883f7056e01e2084c63b08da190a03cc3af054621841a2863a80df0c5c1a982c3037e14c4084850d09f6166200fc00101fe0adc0378623003e225a037c627058e00e4037865900f2196c3a981ab0dcd01e601c887d0eda103424d865d095e1d643d9406f80720b1c037865b0ea606ac3b5807881ff012c302407f831e1dfa01bc31706a60b0c0df806f006e222c03f816f09e901be319876c80971acc0da8081057601bc0da8237010a012c322406f836a02040e88023000214ac0da808500de0aec02d87f5094e13843f080fe80df074401180010a5607140da808505760adc34186dd0d821b640d2806e83a3000429581b5010a0aec31e86310c72104415b8635004e22d20e2c1b505760214000852b056e071408887a9035607fc02d81d101fe18f20e8c1d10c5d07fe36e86c103a218d20e2c0010a5602140ff81c501fe009c3f084e709c21eb427c85af0ece1b120e2c1c50c7107fe36c86dd0d8218d436d8411116e1fd20dac1b50d6507b629586b8836b0afc15d81b50cd100ae0158786836b0b1c0e0852b03fe07b40da82050d421bc401383a306f61f84362889d09c2103427c86f705aa099c230846d069e12420dac2050d421bc436881b50c710816216820484730adc36c4237856e1a720ffc1c10a5607b40ff86a10de2120c377421989c213e42cc41ff83da07fc102c8990c5907fe21681ed856e1aba0e2c0270c7618f445287e081170dcc04541c182c2000437241b586f6066426d41b18b8e07ea0d7c41103fd06961ac87d283130ea40bb818903e60bea0c3c353062e1ee416d4185903a0f8a0bec3f704a61fb20b8c06d011d05be2688109820a01f4084833e82d701bc34141678f7e1d120b1c1a703ce1a120b0c0bf0d65056e3c3810282b312243b84157838a0fd20aac0310176183406141498aa615441da8554806b026401a819f03ce05244758385106d054e209875e8293086417688b88277064c38f412d834e1ffa095c37705d21792093c0110e69049620687a4822f008c2088852821311a41fb40fd88ae1bac3c640f585e20cea06fc31706a6146c16d40c391ce204a048c377012102fe1428000815721e42918111100d028e0d3889e80ef09641fb406985a20232021c075001900f604086788077049c00d400f80d6205a000c6b10086000407a800f0076021431786b900d20adc33482b5007a0f940e386bb080e1fcc41784c50b56030c1cb86b5048a0b040da84c707b620cc25e40698cd21ae412e86bc8087000402180f500760a7c0c2808500d20e2443883c5084e0e0416082eb083a19a41ed87ef017e13d423584710a321bfa034c00101ea00ec034800f00ed021e1aa877e80ef021415b8087056e135415a869700461f4425284f70146223c1ed80770ddd028e160883d0cdd021e33886a507b6008c37d85f300ef0b04038877f09460d3c03b403f881200fa021c0f5000201a433b8043056a1ad435e83ff078e1e341eb86ac808719dc15a86b50d2e04b435e403f86ba22ba006c2d1011d000600082d1001e023a000c6ab00d203d4006803f056a1194205881b0002010c22386b680870b0425680ef102a1a0c41986b4807f0ad4232803f056e037a01fc81b00020b0415b8447095a1bec0778815077d0036006804301ea00bc034803f001e0adc14f808703060e2402682b500ca21c417380a30816055c000804d0086061c06c80ab01fa0b0441981fb04a2)))) (q (q (ReplayFast.packedGroup 6 0xe3401b8103011e00ac056816107ba0b9c460843d015601e40a780a881cf03740228049003e00b4023813702b503760238045006e007c1c683df10861f0400f809f03f602b404740d3892a041c247401180222252067c47b0bfd022e029808a819b124424a846f0f6d02a638e80a9019e021a056c0ad021d032e1298429043503161b1877b08da01f407540b38b1207ac2c340a58d2a1d5c2718660813308943564047808a011c02480ad038602ca023c0450092007c02380370132079405280cb089600c4081808f020203b2054c7110e4221440624099803e00c40228049056e011c077803702060264015845902c20b9c06980e7019a109c2178443028e0834047807d031a0f84088877b0152033c06e862901e203fc0898125044616f42c081cd0bd904962e78575039616da089c5e90afe16ea07fc0ff0456089c2e5856d076e173207fc0ff0462176c2bb83b70bb903fe2e1856b039616ca06ec0dd05fa178a06ec0dd046208ac2ec40dd8b8a089c2e440d38206026415b843d00f203b2066c0470206007c01880e7008a026422c80490056058417382b701de00dc047807d0216148c46981470ef606341f080cd019e034c07880dd060a03fc1dc858f0ae208ac2bd40ff8bae180c11585e681bb03740e680ff076a15e42c6822b0add03fe2c8857d045615ca078c7390ca622ec39f40dd81ba0ed41dd856881bb16d42dc822b0b81034e314814111ae0edc1da8586819f1c743888721058610440c384ad0cad033604387450cbe22ec3aa40cb826a0f8a062c13b0cad02d624a846b08bd011e02380ad021e02ce01b808e8153021c32f84990e89021e04384990e9e21443a540878cca21443314047806e023c00f80a9008a07940438019012e07ec40788d3074a011a043c01f015207940288031003604d409880870b26082408986b8815302a400f8045056e02cc469809f809200c404f40b38062052c00c8123016a1dbc40040a9815a07bc0fa81f7003e00dc05480490386023a056c25904aa0fda054c0310316052c00c80dc813f025c06580d9029a034a022c093006f007c0d0837100ee011408180990062116401b80b3015207a40f28051015a0f8c0c2812511561fa420e845b087e0d941804037808a027c077803706e60adc061c6d7017b152431b409f803e011408180310132116403b81a1056e23140a3809f030901de0de80ff00ee14c203fc1bf0119011602281f503de06f407f8531097e01fa022c01f0342005402280cf003e068400a8031016a02f43e08843100102f600f80310342005405e804507160adc15188c110c20232022c01f0342005401880370e3a0adc18f88c501e201fc028804508b2006c08d8119018a03340618493029a0c1c09881130546059c32f41179182034a089c14902260eec2b141138ace0edc2b2410d80320f74107880a81d70fcc147834c813f03340bd82a2806f027c00f803701fe086c08181a1056e043400a8113003e068407f80150c0e03ac02881430299005601880150032025c0b9814503ca07ec0dc87c8822702343e08044821b007c018803701fe027c081859303420adc46283e3021a116402281fb020a046c45580c5016e0b9c21e842b0f661f740d5834f022618e41ab84b50bf21882089c499022613fc1ab859d0cfd044e25a85f90cf1043604b8432808b00c422c804481ff007c0d080ff02f60232022c1fb00a2032c14980450545027e00f8117022600c404c8459024a033c00f8117022602640188459024a047415b81a1013e03bc1ee8373006e05140468161087a0b9c03c80ed020a04340bc81d50a861dec0b7817d08fa18d413d84e109f218e441c864282fb152436c86e3090211542d485e30452174a0bcc16f029f053c2ca822d0b9e08a42ef416f82de195c32a88290c4905be2a486ce813f02640188087013e10f405e4125813206844628124822706f4089817c824b0f4c0c2411d82f201443b04117806e007c0d0811d06c6049408b8086824b007c0d0817b01fe0124015803101321164092816081ff06f407f4125803e0adc0bd81a1028e0494077837302a5058600988750f5d054e31482e702830504161885105aa13dc26f827b0db1053e12d822f0b29050631d85490db5049604c80310f3202f208ec0370119045e00f80310132116402481a103ca02a405981430412200c180828f098622ac0c240ff87ee09340ee40cf87b2050a066c08b037a01da045c8ab00a20a4a043c09903ca09441b7805102860f8a01bc2b7010a06fc29883f704b2021c01b81bf07ee14c404280fe80ff06fc29883f7003e021415b807f006209640d0811d019a053409c813107c6053c0ee4087803e06dc0df8531097e06840bc81dd04d20fdc12c826d021613640888477056e10f40aa407984a610a410e406f85460a4a025c15703f20bec2e34039835e054c3a1401f857e1acc15d801e806f0474067881e803f012c00f8617003e1c2c00f8645006e007c0b08708806f069400f803700f206fc29883f7020a11a401c8353062e021a01cc01d00721f0c0b583910d4500e6453870d094a13dc41c86a3110e0adc3874037834a007400f803711661a8a01bc01f003a00dc44b8674806f00dc44381bf0a6204440b584a509ee20e4354403780721c3200fc04b006e007c30d4039914e0a3200fc039003e) (q (ReplayFast.packedGroup 6 0x114c013803e80df0ae40344065880e0f32031c39d02da0fe202fc0f7032601cc25584a90a3e1dcc02f40618f1a0aa4018405f81ee065414180fc80ab0b1433e4051854e12b2026c0d5008d00ae01586aa80830ffc020404b880e17ba020c54104bd00ae0158041057a1a1a023c183109d010602086ba808b02fc393404180561ad435986b708160caa015c02b0d5d00e605f872e805700ac35d4003800600142fa402b857218bc15a86b70d6600ac01c8041094a1fd435040418816038201cc40b05860d4c41f869680571acc000808f0126175414d81970d6600bc20586b709621e0c1aa8291056a0d8c015403790c20cf4298402b8b4a00ac09b8870806303dc3ba852680570a6c02485a5011e12c401583a905c214840298177025e0622015c29b005e12c40158782805b06b41f8402b874e0a42013c2a50a1100560138014802300440e0401f80da057a00cc031016d005e1ac83d0802b0b1c05c4013814e049a008c01f0022004c1ce83f30892130c1c38371002a124c236868907821fac21188050966107200ac39d09860fcc1c3875306e21dc40ac8487091623b405a81810d120bdc43240138022007c1c3839d07e6130c1b88013092611b4238868907821fac0938805052e0bd400b84388027004400f83870fc60e741f987d909860dc4009846b002a055c2e38521002f00c422c4015873a013c02682970a4204bc1e0843b086e07ec17b841c80270e7426184770836105c025839d0986013c02682970b2e14840f9812f0881004615d80170022004c031805f0092007c05682bf100500460158011002e004c00f81a70092234c1b8806305260bdc0374013803e00ac0518011803e0e2c00b802b07ba004c008877b06ce11b40ae80150886034c0f182670c0200dc075880d0a69005600980170022007c01583dd06ce11b40d381f303de078413280d3042600dc07580c500a1004600b801307ba007c1c5802b0022110c00a81e300320d6c13840198056005c009801f002200540f1833500920afc1b982b70442099c0ea83f507ee0e9423881fb10e60be404e83490286041404f80ef0032011c3714019803e05ec0e382bf06e601540948039005a030c2068018805b16142e885bf02a2047a00cc2bf08fa162c16386e90b39005600f82bf034e005415f801f011e0104238887305ea171c4068348802b007c0bd81dd00ee06e417c83470925004600f802b002e004c19a83dd057e0e2c1b982b7034e0dc40f881ef03fa05fc44081e10022005413182650416023c03a8019008211c4439821f05ea043411e834905ce03bc03e802d007201143cb80478a920422022c0bd0e8d00e61af80bd090100b615f8039005a1c6c0238411011500e62d285850a9a17842fb85bf0182090c0e48151036500b615f8373005a103c20980bd0e8900b615f8373014a0afc206803908fa1cec2718692803304440744015847608fc0b080fb11d1004e1b1801f0716004c00b8443008a078c01683dd057e0dcc15b801504e21234032846b0032048c09c887303f60bdc17282e7013e03bc0308629018501860a080c2802b004c02281e3003e005c024838b056e00ac0d3808502f6079c00a887b108607ec0b080d9022e095c08d4013808a0f7415f801f07160dcc00b82b70056069c0bf888103c2098c106826504160d941a88257092e004c07782e7118210f42a280610e3601fc03c406183be02cc03085fb019e17f2030c087039e0292022c363003e0e2c046802b002e110c02483dd034e1254022817b027a05d43b0823b09ae0fdc04b880f049d011600f838b011a00ac00b844307ba125415f81a700c201140f380d9108608ec0fd84d70851011600f82b70056069c04780ad03ce095c43d80450025018600f802b002e023415f81a703ba01dc0dc809b018e0184119409b834e00b41ee82b703ce185412b801511d202ea046c363003e00ac1ee81a703c208ec0f781f103e6023404d40a5817a1ce204dc01f002e00ac0f0817f084a036c10a408d892203342268257043d01be1f184630fed01464548118808f199c24c8750802f0afc049801f057e005c0158047025a0d9a023c2bf002e00ac023826706cd011e03b801f034e005404d4017803e00ac00b8077056e069c1b8804707c610c4231845d00a2107417a806e808f007c0158017008e098c0ea808d066614c2023c01f00ee011c04d813f026605cc06480d10691026e00f8077023a011a043c40d010d01fe03f808b814a1d1a03fc411010d01e62fb85fb06121532032c46b08de21cc028801b013a0b8c0d8404591d208ea00bc02b003e079c15b81a706e2005c231845d07ba028c41b841d00de0b841d58162802f0adc151802b003e069c15f82b7008a0f8c0498053003e0e2c01882b7057e069c03b8015023a21ec00b8293008e098c04581fb018e045c05b404780fe1cb2022c25701f60ca445c825105460ea40458861024100ae15f802a806f01240168065052604cc06888d2805700ac00f8037008a07940f1826a808b00ac0228049003e011c1c5838d06e600dc0f187b100f203bc137826b011e07c43cd820d018a05541ee848d08da054c0614079805a0bba015c047003e0114024802b005a04e43c380cb07ba07940a1809b012e21cc107844f0a4211cc0d8402b803e0114073884301ba03bc02480470716) (ReplayFast.packedGroup 6 0xa5439e839310de13f428783e68043005c168801d015e006435a802b0d72102c010402b8d8a002c33586c901220b1c20382d88027020400940158d320054335402780061b62011c2e90625006615e8018803f0644353401d80061aba00dc1ad0f39006600b82d10d0e004e0018634800f0114001c00305a2004435d801905a2000c002800700020ad414d852b06b20d8c02586b8800f001400080490536000c14982f900a6004c46581fb0f36006c0028001000e102c00e802f0536017c0118003002614ac00f87a10e19007e0cb8027003e13dc34d84a510f21f5c3414007800a000414d80030a56001c024801b05260be40298013119607ec00286c90f1e1e6c34c402386b2007200fc40b0ec60a9c41f401d800a000414d8049000614ac00982b500360a4c17c8053119607ec00286f10f1e1e6c350401b800a000c0008013010214ac32682d1000a000400982b500360d8c04087950536012a00dc0050002004c001801d000a000c000852b0f220e4c009808100360ad43ca840b0c7a18b40b48379077a009a00ec04905360a4c02988cb05f21f3200dc00500260204003864680270b4401980078006007400d8007001f00140428668800f001400080070026067c14d84070b4600640098017058e0014000829b080e001c1ac888f0a7a13dc28280350d060f3c0074013803e101c00b80130d2e008c42c4013800a0b4400180110025007e15a8017080e1c2c011819b11ba1392003c0070037000400281ed0005001e20380170032001c3564003856a00040018676802f0014044862e802702242f940038d7a00ac00b801f00061c54009818d033600dc38540138006005c015871511ba0174437837309ee13e425284f10fa21c2c002829b10e2012414982f10f2200bc0bd8013003600e4139402b802e0ae43244017802e00ac00f83c90076063401b84d48077019c46e886f09ee13d4252877900e601c41d083230d1900de002829b00920ae401782d102f6200c01b8389074e02840a24037853602c4438402b8572003400fc01f000a021416883c90055007e001801f058a00da00fc005010a000c01d871507fe0f1c002829b0f060e4c04280810092002c43784fd09ea143c1f681ab0f8a166c0828631003e1f3c348403b800600de01b800480730a6c017818307121e2c02383c505ce0c5201bc0850e31000e00181c705a200ce15c808e800700e4002829b006e020401986b508161af41e386b706a6000c3be40338c921e0c1c9840b0a26213427e84f50a1e134432883c707da00cc325403780720ae401b81970c5d00de15c81c705a2237404780050536213427b84a5002e1ad42058005005e017c3eb87850d59005e15c862e800b001415c8016806706ac01b4017802e1aba002c2d1002e1eac0024017802e1822010c35902560b7200bc2d1002e071c2f58609002e0b4415f87aa802f1aac0108083002e0aec0194039858a1af2019c0050d7600c603d862e804301a415e8017802e020c33480050da61ad200bc2d1000a00c400b801104e9005e00280310066005c31c8021116618ea00bc2d1002218fc0008639007206fc298811104f20b4401082a310c20d041ac801700961a0201cc001037e013c03185308067001432486d30c4100c600286b50d7a0b144444027880e0b7200ec2d100221aea002c6af000a006615a86b4800b0014355400b863a0b443614009858e0152002c0050c11001e07b878d033a0142002c6af00de020c357800700de000400c801d000201bc013835910f21a0c18c806b009e01d418e886f04be13dc27e84f9000a002400584a50972143c24f87c700ae016410180d70062041403e80e500720d04430829705320e4c31e83f102ca00ca01cc25f0a720544019c243036500c643784fd0a1e097c1ff83c7058a0b442988537008206ac0ea836707de0fb429d847904920802013c06f003a21e416282b70d06211c31f401d803a0b441ff83c7063a0d8c314853f0a8217d435b401d858a0c7431482b705aa13dc25280770c7d006633b83ff078e0b141f2831d0032210427b84f5094a009c07785930216013c40a85b1003a218414b829904e5009e082831d0f861f3c2d3868301be0df200cc2c50a6206ac0dd81d503a6210427e850f07e20e4c3c1829907fe0f9418e801901de221427b84a50f8618ba00cc0190b26086c2b085570132157200ec033040e0bac17d4019902a013c2d8803304e60e9c14b8281040d001e35e86af007e001c0008019010618ba00cc01d037e14c4082804f0a52006401c816b0d06128c25484a5063203cc3b2877309ee009c42480e3012a085c03087b5022a00ec0db81fb06b200c4284832d08a20b9c1078809071e10c43d98724807700740798027037e019438280330076132a030c0650df100e618e81110c521be4203878f0d4600d4390819d00c1006600e8353062e0b4c01887d102d61a5c01a86ac800f0b4400880830c9e06fc01c80830a620b44008807705a601fc03c835905a2004418e83bf037e020c03b84a7093e128c3b287ad003a14c4082868306ae21241738095000e015c06a801880ff14c4082852900fe0b44008868301ea2084380407f8a6201e6168801102221bea03bc01d063a1f0c0b58077006a106203bc5f30f3d00e61688011007100fe03786ae80630674018402786ba))) (q (ReplayFast.packedGroup 3 0x7403a828c8013002415f80008013005c02140078576000635d8001003a0b440368687000209d400e4001802e0b4400c8021000e02bc0028001009214ac14e8303052a0bc41c980090016003401483590cd20004002829d00920a541c9830305e214ac163884d09fa13e428784f1005a007c0268022801b0084168801700321a1c003400b881619bc00d86f480130014000852b0d8a002c02d86cd00120ba401483ff10fe005427c804709e21402003c005004e004c00283590056003400380490a560a7414a8393005e000c01e8004805f000c163884d09fa143c016872a805700141ac8003017e1cdc024852b053a) (q (ReplayFast.packedGroup 2 0xba400387ba8013000400482b101f218fa004c0310d5d001e27387ad0b5e1aaa002c2ad0001000e15780018d660b440028009010a0034003800b0002004400186f5105a1b82005c2c50016101400e800d004a119440c400d8012233c0024009801219a2005c6ab001e0026005807500120b440b8400b8012) (ReplayFast.packedGroup 0 0x1400082b30d5e0024001862f0d6a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14133 : (runProg 6 (evenMask 217) (s14133,get4 s14133 0) p14133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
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
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h72 h74 h80 h85 h102 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6297 u16 16) u21 21) u80 80) u85 85)
  have u89 := (R (R (R (R Z6298 u16 16) u21 21) u80 80) u85 85)
  have u59 := (R (R (R (R Z6299 u16 16) u21 21) u80 80) u85 85)
  have u123 := (R (R (R (R Z6300 u16 16) u21 21) u80 80) u85 85)
  have good : Claims4 f s14133 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u27 Z1399 27),Z2863,(R Z5858 u120 120)⟩,⟨(R u72 Z380 72),(R u102 Z1749 102),Z3272,Z7133⟩,⟨(R u74 Z716 74),(R u44 Z2226 44),Z3727,(R (R Z7483 u16 16) u80 80)⟩,⟨Z1030,Z2571,Z5371,Z1030⟩⟩,⟨⟨(R u1 Z39 1),Z1500,(R u57 Z2954 57),(R (R Z6886 u16 16) u80 80)⟩,⟨(R u74 Z488 74),(R Z1866 u108 108),Z3359,(R (R Z7405 u16 16) u80 80)⟩,⟨(R Z775 u80 80),Z2332,Z3823,(R (R Z7583 u21 21) u85 85)⟩,⟨Z1134,Z2630,(R Z5466 u36 36),Z1134⟩⟩,⟨⟨(R u1 Z104 1),(R u27 Z1558 27),(R (R Z3101 u108 108) u123 123),(R (R Z6944 u16 16) u80 80)⟩,⟨(R u27 Z522 27),(R u37 Z1959 37),Z3509,(R (R Z7424 u16 16) u80 80)⟩,⟨Z926,Z2415,(R Z4659 u120 120),Z7673⟩,⟨Z1193,(R Z2695 u120 120),Z5584,Z1193⟩⟩,⟨⟨(R u72 Z185 72),Z1641,Z3199,Z7015⟩,⟨Z640,(R u121 Z2093 121),Z3635,(R (R Z7451 u16 16) u80 80)⟩,⟨Z989,Z2464,(R Z5144 u120 120),Z989⟩,⟨Z1344,(R u102 Z2799 102),(R Z5689 u120 120),Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u91 Z1424 91),Z2873,(R (R (R (R Z6780 u16 16) u21 21) u80 80) u85 85)⟩,⟨(R u72 Z391 72),(R Z1787 u36 36),Z3293,(R (R Z7301 u16 16) u80 80)⟩,⟨(R Z747 u16 16),(R u44 Z2233 44),Z3749,(R (R Z7492 u21 21) u85 85)⟩,⟨Z1037,Z2583,Z5401,Z1037⟩⟩,⟨⟨(R u65 Z62 65),Z1505,(R u121 Z2976 121),Z6897⟩,⟨(R u74 Z497 74),(R u37 Z1885 37),Z3376,(R (R Z7410 u16 16) u80 80)⟩,⟨Z883,Z2345,Z3854,(R (R Z7591 u21 21) u85 85)⟩,⟨(R Z1145 u85 85),(R Z2642 u123 123),Z5492,(R Z1145 u85 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u27 Z1572 27),(R u121 Z3132 121),(R (R Z6965 u21 21) u85 85)⟩,⟨(R u91 Z550 91),(R u37 Z1969 37),Z3546,(R (R Z7430 u16 16) u80 80)⟩,⟨Z932,(R (R Z2430 u103 103) u109 109),Z5029,Z7754⟩,⟨Z1202,Z2753,Z5601,Z1202⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z1650,Z3211,(R (R (R (R Z7069 u16 16) u21 21) u80 80) u85 85)⟩,⟨(R (R Z666 u69 69) u109 109),(R u44 Z2128 44),Z3642,(R (R Z7456 u16 16) u80 80)⟩,⟨Z1002,(R u57 Z2490 57),Z5334,Z1002⟩,⟨(R u74 Z1353 74),Z2819,(R Z5703 u120 120),(R u74 Z1353 74)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1429 91),Z2878,(R (R Z6789 u16 16) u80 80)⟩,⟨(R (R u72 Z404 72) u80 80),Z1811,(R Z3314 u120 120),(R (R Z7320 u21 21) u85 85)⟩,⟨Z765,(R u44 Z2242 44),Z3763,(R (R Z7567 u21 21) u85 85)⟩,⟨Z1108,Z2588,Z5415,Z1108⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1513,(R u121 Z2981 121),(R (R Z6934 u16 16) u80 80)⟩,⟨(R u74 Z501 74),(R u102 (R u101 Z1934 101) 102),Z3384,(R (R (R (R Z7414 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z911,(R Z2354 u38 38),Z3875,(R (R Z7618 u21 21) u85 85)⟩,⟨Z1168,Z2651,Z5507,Z1168⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1591 91),Z3158,(R (R Z6969 u21 21) u85 85)⟩,⟨(R u91 Z558 91),Z2011,Z3575,(R (R Z7438 u16 16) u80 80)⟩,⟨(R u27 Z941 27),(R u44 Z2436 44),Z5082,Z7765⟩,⟨(R Z1224 u8 8),Z2764,(R Z5634 u120 120),(R Z1224 u8 8)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z1657 u80 80),Z3251,(R (R Z7079 u16 16) u80 80)⟩,⟨Z679,Z2170,Z3661,(R (R Z7475 u16 16) u80 80)⟩,⟨Z1011,(R (R Z2537 u97 97) u117 117),(R Z5348 u120 120),Z1011⟩,⟨(R u91 Z1380 91),Z2850,Z5789,(R u91 Z1380 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1483,(R u121 Z2939 121),(R (R Z6806 u21 21) u85 85)⟩,⟨(R u74 (R u65 Z437 65) 74),Z1847,Z3322,(R (R Z7399 u16 16) u80 80)⟩,⟨(R Z771 u80 80),(R u37 Z2285 37),Z3795,(R (R Z7576 u21 21) u85 85)⟩,⟨Z1112,(R Z2616 u59 59),Z5441,Z1112⟩⟩,⟨⟨(R u1 Z89 1),Z1539,Z3093,(R (R Z6940 u16 16) u80 80)⟩,⟨(R u74 Z508 74),(R u102 (R u101 Z1938 101) 102),Z3443,(R (R (R (R Z7419 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z918,Z2395,Z4395,Z7644⟩,⟨Z1181,Z2662,Z5529,Z1181⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R u91 Z1598 91),Z3180,Z6996⟩,⟨(R u74 Z593 74),(R (R Z2035 u8 8) u38 38),Z3619,(R (R Z7447 u16 16) u80 80)⟩,⟨(R u91 Z973 91),(R u44 Z2446 44),Z5108,Z7811⟩,⟨(R u72 Z1241 72),(R Z2777 u38 38),Z5656,(R u72 Z1241 72)⟩⟩,⟨⟨(R Z323 u8 8),Z1712,Z3264,(R (R Z7097 u21 21) u85 85)⟩,⟨(R u74 Z702 74),Z2214,Z3691,(R (R Z7479 u16 16) u80 80)⟩,⟨Z1026,Z2554,Z5357,Z1026⟩,⟨(R u91 Z1390 91),(R (R Z2857 u103 103) u120 120),Z5820,(R u91 Z1390 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u27 Z1402 27),Z2865,(R Z5869 u120 120)⟩,⟨(R u72 Z382 72),(R Z1762 u97 97),Z3279,(R (R (R (R Z7294 u16 16) u21 21) u80 80) u85 85)⟩,⟨(R Z721 u80 80),(R u44 Z2227 44),Z3741,(R (R Z7484 u16 16) u80 80)⟩,⟨Z1031,Z2574,(R Z5375 u36 36),Z1031⟩⟩,⟨⟨(R u1 Z41 1),Z1501,(R u121 Z2973 121),(R (R Z6888 u21 21) u85 85)⟩,⟨(R u74 Z489 74),(R Z1870 u108 108),Z3372,(R (R Z7406 u16 16) u80 80)⟩,⟨(R u65 Z859 65),Z2339,Z3824,(R (R Z7584 u21 21) u85 85)⟩,⟨Z1136,Z2632,(R (R Z5469 u36 36) u120 120),Z1136⟩⟩,⟨⟨(R u65 Z115 65),(R u27 Z1564 27),(R (R Z3102 u108 108) u123 123),(R (R Z6945 u16 16) u80 80)⟩,⟨(R u27 Z531 27),(R u37 Z1960 37),Z3512,(R (R Z7426 u16 16) u80 80)⟩,⟨Z929,Z2418,Z5021,Z7674⟩,⟨Z1194,(R Z2696 u120 120),Z5587,Z1194⟩⟩,⟨⟨(R u72 Z186 72),Z1643,Z3202,Z7023⟩,⟨Z642,(R u121 Z2106 121),Z3637,(R (R Z7452 u16 16) u80 80)⟩,⟨Z992,(R (R Z2483 u80 80) u108 108),(R Z5179 u120 120),Z992⟩,⟨(R u74 Z1345 74),(R (R Z2801 u117 117) u120 120),Z5691,(R u74 Z1345 74)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u91 Z1426 91),Z2875,(R (R Z6781 u16 16) u80 80)⟩,⟨(R u72 Z398 72),(R Z1788 u36 36),Z3294,(R (R Z7303 u16 16) u80 80)⟩,⟨Z761,(R u44 Z2235 44),Z3750,(R (R Z7495 u21 21) u85 85)⟩,⟨Z1040,Z2585,Z5402,Z1040⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z1507,(R u121 Z2978 121),(R (R Z6917 u16 16) u80 80)⟩,⟨(R u74 Z498 74),(R (R u37 Z1888 37) u38 38),Z3378,(R (R (R (R Z7411 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z884,(R Z2350 u38 38),Z3861,(R (R Z7595 u21 21) u85 85)⟩,⟨Z1148,(R Z2645 u123 123),Z5493,Z1148⟩⟩,⟨⟨(R u65 Z125 65),(R u91 Z1584 91),(R u121 Z3138 121),(R (R Z6966 u21 21) u85 85)⟩,⟨(R u91 Z554 91),(R u37 Z1970 37),Z3568,(R (R Z7431 u16 16) u80 80)⟩,⟨Z933,(R (R Z2432 u103 103) u109 109),Z5033,Z7755⟩,⟨Z1206,Z2754,Z5602,Z1206⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z1653 u80 80),Z3239,(R (R Z7070 u16 16) u80 80)⟩,⟨(R (R Z669 u69 69) u109 109),(R u74 Z2152 74),Z3644,(R (R Z7459 u16 16) u80 80)⟩,⟨Z1003,(R u57 Z2499 57),Z5340,Z1003⟩,⟨(R Z1355 u89 89),Z2827,Z5736,(R Z1355 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1430 91),Z2879,(R (R Z6790 u16 16) u80 80)⟩,⟨(R (R u72 Z405 72) u80 80),(R (R Z1813 u97 97) u103 103),(R Z3315 u120 120),Z7339⟩,⟨Z766,(R u44 (R Z2245 u36 36) 44),Z3776,(R (R Z7568 u21 21) u85 85)⟩,⟨Z1109,Z2594,Z5417,Z1109⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1515,(R u121 Z2982 121),(R (R Z6935 u16 16) u80 80)⟩,⟨(R u74 Z504 74),(R u102 (R u101 Z1935 101) 102),Z3385,(R (R (R (R Z7415 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z913,(R Z2378 u109 109),Z3879,(R (R Z7619 u21 21) u85 85)⟩,⟨(R Z1169 u21 21),Z2654,Z5509,(R Z1169 u21 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1592 91),Z3172,Z6974⟩,⟨Z560,(R (R Z2032 u36 36) u38 38),Z3579,(R (R Z7441 u16 16) u80 80)⟩,⟨(R u27 Z945 27),Z2437,(R Z5084 u120 120),Z7803⟩,⟨(R u72 Z1230 72),Z2766,Z5636,(R u72 Z1230 72)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z1658 u80 80),Z3252,(R (R Z7080 u16 16) u80 80)⟩,⟨Z680,(R u44 Z2175 44),Z3663,(R (R Z7476 u16 16) u80 80)⟩,⟨Z1016,Z2541,Z5349,Z1016⟩,⟨(R u91 Z1381 91),(R (R (R Z2853 u103 103) u117 117) u120 120),Z5793,(R u91 Z1381 91)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z1494 u85 85) u89 89),(R u121 Z2940 121),(R (R Z6812 u21 21) u85 85)⟩,⟨(R u74 (R u65 Z441 65) 74),Z1848,Z3351,(R (R Z7400 u16 16) u80 80)⟩,⟨(R Z772 u80 80),Z2299,Z3811,(R (R Z7577 u21 21) u85 85)⟩,⟨Z1114,Z2621,Z5443,Z1114⟩⟩,⟨⟨(R u1 Z92 1),Z1548,Z3096,(R (R Z6941 u16 16) u80 80)⟩,⟨(R u74 Z509 74),(R u102 (R u101 Z1939 101) 102),Z3463,(R (R (R (R Z7420 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z921,Z2403,(R Z4539 u120 120),Z7648⟩,⟨Z1182,Z2665,Z5530,Z1182⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z1606,Z3186,Z6997⟩,⟨(R u74 Z605 74),(R (R Z2036 u8 8) u36 36),Z3620,(R (R Z7448 u16 16) u80 80)⟩,⟨(R u91 Z977 91),(R u44 Z2447 44),Z5131,Z7833⟩,⟨(R u72 Z1244 72),(R Z2779 u38 38),Z5657,(R u72 Z1244 72)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z1733 u36 36) u38 38),Z3265,(R (R Z7101 u21 21) u85 85)⟩,⟨(R u74 Z703 74),(R (R Z2219 u108 108) u123 123),Z3692,(R (R Z7480 u16 16) u80 80)⟩,⟨Z1027,Z2557,(R Z5359 u120 120),Z1027⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z2858 u103 103) u117 117),(R Z5847 u120 120),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u91 Z1421 91),Z2869,(R (R Z6718 u21 21) u85 85)⟩,⟨(R u72 Z385 72),Z1765,Z3281,(R (R Z7296 u16 16) u80 80)⟩,⟨Z724,(R u44 Z2229 44),Z3743,(R (R Z7485 u16 16) u80 80)⟩,⟨Z1034,Z2577,(R Z5399 u120 120),Z1034⟩⟩,⟨⟨(R u1 Z42 1),Z1502,(R u121 Z2974 121),Z6890⟩,⟨(R u74 Z491 74),(R u37 Z1879 37),Z3373,(R (R Z7408 u16 16) u80 80)⟩,⟨(R u65 Z866 65),Z2341,Z3830,(R (R Z7587 u21 21) u85 85)⟩,⟨Z1138,Z2639,(R Z5490 u120 120),Z1138⟩⟩,⟨⟨(R u65 Z116 65),(R u27 Z1570 27),(R u57 Z3111 57),(R (R Z6946 u21 21) u85 85)⟩,⟨(R u91 Z544 91),(R u37 Z1961 37),Z3539,(R (R Z7428 u16 16) u80 80)⟩,⟨Z930,Z2427,Z5022,Z7744⟩,⟨(R Z1195 u85 85),(R Z2699 u120 120),Z5591,(R Z1195 u85 85)⟩⟩,⟨⟨Z191,Z1645,Z3204,Z7027⟩,⟨Z644,(R (R Z2112 u97 97) u109 109),Z3639,(R (R Z7453 u16 16) u80 80)⟩,⟨Z999,(R Z2485 u80 80),Z5180,Z999⟩,⟨(R u74 Z1347 74),Z2806,(R Z5694 u120 120),(R u74 Z1347 74)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u91 Z1427 91),Z2876,(R (R Z6787 u16 16) u80 80)⟩,⟨(R (R u72 Z401 72) u80 80),(R Z1789 u36 36),(R Z3311 u120 120),(R (R Z7304 u16 16) u80 80)⟩,⟨Z763,(R u44 Z2236 44),Z3754,(R (R Z7497 u21 21) u85 85)⟩,⟨Z1095,Z2586,Z5406,Z1095⟩⟩,⟨⟨(R u65 Z64 65),Z1509,(R u121 Z2979 121),(R (R Z6932 u16 16) u80 80)⟩,⟨(R u74 Z499 74),(R u102 (R u101 Z1932 101) 102),Z3380,(R (R (R (R Z7412 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z896,(R Z2351 u38 38),Z3866,(R (R Z7600 u21 21) u85 85)⟩,⟨Z1158,(R Z2646 u123 123),(R Z5503 u120 120),Z1158⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1586 91),(R u121 Z3144 121),(R (R Z6967 u21 21) u85 85)⟩,⟨(R u91 Z555 91),(R u37 Z1971 37),Z3572,(R (R Z7432 u16 16) u80 80)⟩,⟨Z934,(R (R Z2434 u103 103) u109 109),(R Z5038 u120 120),Z7758⟩,⟨Z1208,Z2758,(R Z5604 u120 120),Z1208⟩⟩,⟨⟨Z247,(R Z1655 u80 80),Z3245,(R (R Z7072 u16 16) u80 80)⟩,⟨(R (R Z670 u69 69) u109 109),(R u74 Z2163 74),Z3645,(R (R Z7460 u16 16) u80 80)⟩,⟨Z1005,(R u121 Z2516 121),Z5341,Z1005⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2829,(R Z5748 u120 120),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1446,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z6791 u16 16) u80 80)⟩,⟨Z406,(R (R Z1814 u97 97) u103 103),(R Z3316 u120 120),Z7376⟩,⟨Z768,(R u44 Z2246 44),Z3784,(R (R Z7572 u21 21) u85 85)⟩,⟨Z1110,Z2600,Z5431,Z1110⟩⟩,⟨⟨(R u65 Z71 65),Z1518,Z3052,(R (R Z6936 u16 16) u80 80)⟩,⟨(R u74 Z506 74),(R u102 (R u101 Z1936 101) 102),Z3390,(R (R (R (R Z7417 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z914,Z2382,Z3881,(R (R Z7627 u21 21) u85 85)⟩,⟨(R Z1170 u21 21),Z2658,Z5518,(R Z1170 u21 21)⟩⟩,⟨⟨Z141,(R u91 Z1596 91),Z3174,Z6982⟩,⟨Z565,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3613,(R (R Z7442 u16 16) u80 80)⟩,⟨(R u27 Z954 27),(R u44 Z2440 44),Z5085,Z7804⟩,⟨(R u72 Z1235 72),(R Z2774 u38 38),(R Z5639 u120 120),(R u72 Z1235 72)⟩⟩,⟨⟨Z300,(R u37 (R u1 Z1666 1) 37),Z3257,(R (R Z7082 u21 21) u85 85)⟩,⟨Z681,Z2207,Z3689,(R (R Z7477 u16 16) u80 80)⟩,⟨Z1018,Z2548,Z5350,Z1018⟩,⟨(R u91 Z1387 91),(R (R (R Z2855 u103 103) u117 117) u120 120),Z5799,(R u91 Z1387 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1495 u85 85) u89 89),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z6825⟩,⟨(R u65 Z447 65),Z1854,Z3352,(R (R Z7401 u16 16) u80 80)⟩,⟨(R Z773 u80 80),Z2329,Z3813,(R (R Z7580 u21 21) u85 85)⟩,⟨Z1115,Z2626,Z5452,Z1115⟩⟩,⟨⟨(R u1 Z101 1),Z1551,(R (R Z3099 u108 108) u123 123),(R (R Z6942 u16 16) u80 80)⟩,⟨(R u74 Z510 74),(R u102 (R u101 Z1940 101) 102),Z3465,(R (R (R (R Z7421 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z924,Z2404,(R (R Z4575 u36 36) u120 120),Z7650⟩,⟨Z1183,(R Z2670 u36 36),Z5540,Z1183⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z1628,Z3193,Z7000⟩,⟨(R (R Z616 u80 80) u108 108),(R (R (R Z2037 u8 8) u36 36) u38 38),Z3632,(R (R Z7449 u16 16) u80 80)⟩,⟨(R u91 Z980 91),Z2449,(R Z5134 u120 120),Z7836⟩,⟨(R Z1249 u120 120),(R u102 Z2796 102),(R Z5659 u120 120),(R Z1249 u120 120)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z1734 u36 36) u38 38),Z3269,Z7116⟩,⟨(R u74 Z704 74),(R (R Z2221 u108 108) u123 123),Z3694,(R (R Z7481 u16 16) u80 80)⟩,⟨Z1028,Z2560,Z5360,Z1028⟩,⟨Z1394,Z2860,(R Z5848 u120 120),Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1423 91),Z2871,(R (R Z6764 u16 16) u80 80)⟩,⟨(R u72 Z389 72),(R Z1786 u36 36),Z3291,(R (R Z7299 u16 16) u80 80)⟩,⟨Z739,(R u44 Z2230 44),Z3746,(R (R Z7488 u16 16) u80 80)⟩,⟨Z1035,Z2580,Z5400,Z1035⟩⟩,⟨⟨(R u1 Z45 1),Z1504,(R u121 Z2975 121),Z6891⟩,⟨(R u74 Z495 74),(R u37 Z1880 37),Z3375,(R (R Z7409 u16 16) u80 80)⟩,⟨(R (R Z878 u85 85) u89 89),Z2342,Z3835,(R (R Z7588 u21 21) u85 85)⟩,⟨Z1139,(R Z2641 u123 123),Z5491,Z1139⟩⟩,⟨⟨(R u65 Z117 65),(R u27 Z1571 27),(R u57 Z3112 57),(R (R Z6959 u21 21) u85 85)⟩,⟨(R u91 Z548 91),(R u37 Z1962 37),Z3542,(R (R Z7429 u16 16) u80 80)⟩,⟨Z931,(R (R Z2429 u103 103) u109 109),Z5026,Z7747⟩,⟨Z1201,(R u37 Z2703 37),Z5596,Z1201⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z1647,Z3207,Z7033⟩,⟨Z647,Z2117,Z3641,(R (R Z7455 u16 16) u80 80)⟩,⟨Z1001,(R (R Z2487 u80 80) u108 108),(R Z5187 u120 120),Z1001⟩,⟨(R u74 Z1350 74),Z2813,(R Z5702 u120 120),(R u74 Z1350 74)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z1428 91),Z2877,(R (R Z6788 u16 16) u80 80)⟩,⟨(R (R u72 Z403 72) u80 80),Z1799,(R Z3312 u120 120),(R (R Z7305 u16 16) u80 80)⟩,⟨Z764,(R u44 Z2239 44),Z3756,Z7530⟩,⟨Z1107,Z2587,(R Z5413 u120 120),Z1107⟩⟩,⟨⟨(R u65 Z65 65),Z1511,(R u121 Z2980 121),(R (R (R (R Z6933 u16 16) u21 21) u80 80) u85 85)⟩,⟨(R u74 Z500 74),(R u102 (R u101 Z1933 101) 102),Z3382,(R (R (R (R Z7413 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z910,(R Z2353 u38 38),Z3868,(R (R Z7602 u21 21) u85 85)⟩,⟨Z1167,Z2647,(R Z5505 u120 120),Z1167⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1590 91),(R (R Z3155 u109 109) u117 117),(R (R Z6968 u21 21) u85 85)⟩,⟨(R u91 Z557 91),(R u37 Z1972 37),Z3574,(R (R Z7434 u16 16) u80 80)⟩,⟨Z935,Z2435,Z5039,Z7759⟩,⟨Z1214,Z2762,Z5606,Z1214⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z1656 u80 80),Z3246,(R (R Z7076 u16 16) u80 80)⟩,⟨Z671,(R Z2164 u108 108),Z3651,(R (R Z7474 u16 16) u80 80)⟩,⟨Z1010,(R u121 Z2529 121),Z5346,Z1010⟩,⟨(R u91 Z1379 91),Z2830,(R (R Z5770 u36 36) u120 120),(R u91 Z1379 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1447,(R u121 Z2931 121),(R (R Z6793 u21 21) u85 85)⟩,⟨(R u74 (R u65 Z434 65) 74),(R (R Z1817 u97 97) u103 103),Z3319,(R (R (R (R Z7398 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z770,(R u37 Z2278 37),Z3792,(R (R Z7574 u21 21) u85 85)⟩,⟨Z1111,Z2604,Z5432,Z1111⟩⟩,⟨⟨Z88,Z1529,Z3089,(R (R Z6938 u16 16) u80 80)⟩,⟨(R u74 Z507 74),(R u102 (R u101 Z1937 101) 102),Z3441,(R (R (R (R Z7418 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z916,Z2386,(R Z4239 u120 120),Z7643⟩,⟨Z1180,Z2660,Z5519,Z1180⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R u91 Z1597 91),Z3178,Z6986⟩,⟨(R u44 Z574 44),(R (R (R Z2034 u8 8) u36 36) u38 38),Z3614,(R (R Z7445 u16 16) u80 80)⟩,⟨(R u91 Z971 91),(R u44 Z2441 44),(R Z5098 u120 120),Z7807⟩,⟨(R u72 Z1239 72),(R Z2776 u38 38),(R Z5647 u120 120),(R u72 Z1239 72)⟩⟩,⟨⟨(R Z322 u8 8),(R u37 (R u1 Z1672 1) 37),(R Z3260 u123 123),(R (R Z7096 u21 21) u85 85)⟩,⟨Z691,Z2211,Z3690,(R (R Z7478 u16 16) u80 80)⟩,⟨Z1019,Z2553,Z5352,Z1019⟩,⟨(R u91 Z1388 91),(R (R (R Z2856 u103 103) u117 117) u120 120),(R Z5819 u120 120),(R u91 Z1388 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1499 u85 85) u89 89),(R u57 Z2951 57),Z6847⟩,⟨(R u65 Z450 65),Z1860,Z3353,(R (R Z7402 u16 16) u80 80)⟩,⟨(R Z774 u80 80),Z2330,Z3816,(R (R Z7582 u21 21) u85 85)⟩,⟨Z1132,Z2627,Z5462,Z1132⟩⟩,⟨⟨(R u1 Z103 1),Z1552,(R Z3100 u123 123),(R (R Z6943 u16 16) u80 80)⟩,⟨(R u74 Z511 74),(R u102 (R u101 Z1941 101) 102),Z3508,(R (R (R (R Z7422 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z925,Z2406,(R Z4657 u120 120),Z7661⟩,⟨Z1184,Z2681,(R Z5568 u120 120),Z1184⟩⟩,⟨⟨(R u72 Z184 72),(R Z1631 u16 16),Z3195,Z7012⟩,⟨Z631,(R u57 Z2076 57),Z3633,(R (R Z7450 u16 16) u80 80)⟩,⟨Z985,(R u44 Z2452 44),Z5141,Z7839⟩,⟨(R (R Z1328 u10 10) u25 25),(R u102 Z2798 102),Z5661,(R (R Z1328 u10 10) u25 25)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z1735 u36 36) u38 38),Z3270,Z7131⟩,⟨(R u74 Z714 74),(R u44 Z2224 44),Z3696,(R (R Z7482 u16 16) u80 80)⟩,⟨Z1029,Z2563,Z5361,Z1029⟩,⟨(R u27 Z1396 27),Z2862,(R Z5849 u120 120),(R u27 Z1396 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14133 ok14133)
