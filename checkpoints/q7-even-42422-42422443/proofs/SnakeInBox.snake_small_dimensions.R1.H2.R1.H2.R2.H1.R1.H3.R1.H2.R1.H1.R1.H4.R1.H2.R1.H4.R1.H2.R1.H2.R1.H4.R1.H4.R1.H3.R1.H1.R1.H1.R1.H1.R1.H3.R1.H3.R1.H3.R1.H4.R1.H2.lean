import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s13029 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 792723701618835492) (lf 57349) (lf 57349)) (lf 1564839) (lf 16980549845) (lf 1144000075715575836)) (node (node (lf 1450121) (lf 108858899660870) (lf 1450121) (lf 1450121)) (lf 17114325167) (lf 141304359002361) (lf 11677728814)) (node (lf 2080612377) (lf 68725718556701) (lf 3162443) (lf 135804584968204)) (node (lf 8560118009301034123400) (lf 136904835899561) (lf 105563317338136) (lf 96764271394828))) (node (node (node (lf 4630814725) (lf 13288128580) (lf 4630814725) (lf 4630814725)) (lf 12953526425) (lf 9445854497302812360888) (lf 1134993975838375966)) (node (lf 954862087519273092) (lf 1459221260487139394) (lf 3178765) (lf 126456722931776)) (node (lf 15235080355) (lf 794719) (lf 3457381) (lf 135802974339142)) (node (lf 1433647) (lf 62129856897071) (lf 92369446043676) (lf 108858899480588))) (node (node (node (lf 11208351879) (lf 140752387571806) (lf 11208351879) (lf 11208351879)) (lf 95509714830349899919622172) (lf 140754468946164) (lf 136350717116456)) (node (lf 837756402579759250) (lf 7449731143) (lf 3244321) (lf 917600)) (node (lf 8412490009117514285188) (lf 1099005867797004452) (lf 3424627) (lf 792708307382304776)) (node (lf 62125695672361) (lf 70926084202545) (lf 9150359765465805717532) (lf 9530015758))) (node (node (node (lf 221195) (lf 999902477678247996) (lf 221195) (lf 221195)) (lf 139100905906333) (lf 70927023808625) (lf 954857686519414828)) (node (lf 12617752730) (lf 1108003719927611542) (lf 3359035) (lf 9298185950421209350228)) (node (lf 26940786663433) (lf 9076843046387410583718) (lf 6346382606463792283672) (lf 90164517175308)) (node (lf 93091568025198314593337380) (lf 2056419) (lf 864776896805077020) (lf 1071941381092048922)))) (node (node (node (node (lf 1106053) (lf 1071946878650384420) (lf 1106053) (lf 1106053)) (lf 2023591) (lf 16443416757) (lf 9150620974244193681436)) (node (node (lf 10537345171) (lf 1153030364848816198) (lf 10537345171) (lf 10537345171)) (lf 8657575985) (lf 141304291885304) (lf 136351119769646)) (node (lf 6509813785) (lf 1826911) (lf 3277145) (lf 84670382178330)) (node (lf 26941055082509) (lf 136355080093864) (lf 10201464856) (lf 891816085010481164))) (node (node (node (lf 1105927) (lf 884804) (lf 1105927) (lf 1105927)) (lf 16711622809) (lf 8389615675) (lf 94569274638376)) (node (lf 10671546515) (lf 1630279) (lf 3293453) (lf 139650862661696)) (node (lf 95119098552483) (lf 1859683) (lf 3178861) (lf 846751500762972168)) (node (lf 1071961176731410598) (lf 110621361578709332567638062) (lf 756690506821730332) (lf 130849266434060))) (node (node (node (lf 1188963496369373188) (lf 846773494217146416) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 139100906021045) (lf 115457138711704186634747966) (lf 7084333445201925619756)) (node (lf 102265185853586) (lf 7449731087) (lf 3359023) (lf 126459138850916)) (node (lf 6912598055) (lf 134155989721252) (lf 3424633) (lf 792718200033984524)) (node (lf 11216124835161333678124) (lf 70926084153393) (lf 7084333436405832597532) (lf 10335322138))) (node (node (node (lf 9887652997285959254020) (lf 122052099670084) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 4228341791) (lf 70927023743041) (lf 1116987273641721900)) (node (lf 6375596047) (lf 8120967253) (lf 3440961) (lf 139646433362016)) (node (lf 57728185999369) (lf 66527500755045) (lf 86871619387416) (lf 11811553292)) (node (lf 12416622757) (lf 8121131109) (lf 10469769244) (lf 84669643849754)))) (node (node (node (node (lf 1335431) (lf 11811913776) (lf 1335431) (lf 1335431)) (lf 4362543145) (lf 974935) (lf 1144000075715706908)) (node (node (lf 14295474329) (lf 1071984262045827164) (lf 14295474329) (lf 14295474329)) (lf 141300197728441) (lf 3252619) (lf 105565196386356)) (node (lf 6510092317) (lf 69825364418591) (lf 3277149) (lf 1466436)) (node (lf 59926672416781) (lf 62129722662957) (lf 7084261378811794538524) (lf 108856349327372))) (node (node (node (lf 4764803079) (lf 140750776959046) (lf 4764803079) (lf 4764803079)) (lf 855787295844221082) (lf 17114816699) (lf 95668786282536)) (node (lf 1253401) (lf 15436792007) (lf 3260687) (lf 1135012667535917120)) (node (lf 99517413531813) (lf 15504007331) (lf 3211631) (lf 6493992579054663139336)) (node (lf 1450033) (lf 17047609574) (lf 6862963500321660567580) (lf 1071978764487606284))) (node (node (node (lf 10268778631) (lf 999895880608481328) (lf 10268778631) (lf 10268778631)) (lf 106115557138605) (lf 140203773386943) (lf 105564659515436)) (node (lf 6241361947) (lf 6241820741) (lf 3309873) (lf 136354877866086)) (node (lf 15503532199) (lf 108203214755541699262988326) (lf 3375485) (lf 84668569567244)) (node (lf 12953460909) (lf 2023669) (lf 783712104586002460) (lf 7305703371390492999706))) (node (node (node (lf 9961593105863866925062) (lf 122053039210564) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 12953575611) (lf 70926889590849) (lf 1135001672419770412)) (node (lf 122606218076303) (lf 1549291054145634328) (lf 3227973) (lf 1466380)) (node (lf 128104984289445) (lf 66527500754985) (lf 9371702677753190219800) (lf 753676)) (node (lf 516135) (lf 8389566549) (lf 138548935098396) (lf 1071941381092376602)))) (node (node (node (node (lf 2483101701) (lf 122058407919676) (lf 2483101701) (lf 2483101701)) (lf 12416622761) (lf 2023639) (lf 105563719991326)) (node (node (lf 954848893111255172) (lf 1153052355081388124) (lf 954848893111255172) (lf 954848893111255172)) (lf 1153027620231119024) (lf 3211529) (lf 116561118134336)) (node (lf 1297089473536049180) (lf 14967029918) (lf 3277151) (lf 12013371460)) (node (lf 103915728511141) (lf 13429788193594314407980) (lf 9371657643955939688476) (lf 7248314380))) (node (node (node (lf 10134560903) (lf 15972810844) (lf 10134560903) (lf 10134560903)) (lf 35738222026805) (lf 114852675792889672658419772) (lf 864783493874843688)) (node (lf 12416393353) (lf 745551) (lf 3195163) (lf 1144019866925006912)) (node (lf 125906229502117) (lf 57731139018789) (lf 3375473) (lf 9127559176)) (node (lf 35737416622121) (lf 62129856946281) (lf 774704904257503260) (lf 140746079174668))) (node (node (node (lf 11342651529) (lf 8560289146082511536176) (lf 11342651529) (lf 11342651529)) (lf 139101174472877) (lf 2105473) (lf 9150449846254446313516)) (node (lf 6241361933) (lf 122609976631495) (lf 3473717) (lf 138555109113976)) (node (lf 15503581351) (lf 128108608413863) (lf 3359103) (lf 1071941381091704844)) (node (lf 1482931) (lf 2007219) (lf 837755299040804892) (lf 84668569911322))) (node (node (node (lf 11745353871) (lf 130849266565188) (lf 11745353871) (lf 11745353871)) (lf 12819325103) (lf 70926621089889) (lf 102266258800686)) (node (lf 855771350710796430) (lf 6241869851) (lf 3162439) (lf 16576446476)) (node (lf 128105521160329) (lf 66528037642281) (lf 7822194189957278826520) (lf 17180917772)) (node (lf 1515687) (lf 16712114405) (lf 9371909845535072895004) (lf 127554355527716))))) (node (node (node (node (node (lf 155653) (lf 8781442902787499622436) (lf 155653) (lf 155653)) (lf 1564823) (lf 16980549813) (lf 1026906484464451612)) (node (node (lf 11812323464) (lf 1071965570348056646) (lf 11812323464) (lf 11812323464)) (lf 17114325151) (lf 141304359002305) (lf 125356003328046)) (node (lf 4362330141) (lf 12839366271999406669852) (lf 3195211) (lf 10335182874)) (node (lf 8560118009301034107016) (lf 136355080093924) (lf 864774697781821464) (lf 1071953475719790604))) (node (node (node (lf 1122437) (lf 753732) (lf 1122437) (lf 1122437)) (lf 16711688377) (lf 1153058410315284664) (lf 1144001175227334686)) (node (lf 5838725143) (lf 1459212463387459588) (lf 3195149) (lf 12885819456)) (node (lf 1017911383462019235) (lf 794717) (lf 3359079) (lf 12013371484)) (node (lf 61026184060943) (lf 69826572574767) (lf 7822176177757792567324) (lf 122052099670028))) (node (node (node (lf 13355835527) (lf 15570141288) (lf 13355835527) (lf 13355835527)) (lf 106115557187765) (lf 140754468946108) (lf 954855486422417448)) (node (lf 86871888846994) (lf 5302181903) (lf 3277089) (lf 16643981408)) (node (lf 8412526040113556504708) (lf 127558718603428) (lf 3252619) (lf 999873890375729160)) (node (lf 62126769446957) (lf 70926084186217) (lf 9297933718055750565916) (lf 9530212366))) (node (node (node (lf 1206980094170578948) (lf 103361341521980) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1564735) (lf 70927023808609) (lf 9150539918246993887276)) (node (lf 1302559) (lf 1108007568553853078) (lf 3309885) (lf 1135032458745249888)) (node (lf 26940786647049) (lf 9076870067985174806694) (lf 7084252369413516525592) (lf 90167201529868)) (node (lf 11363716799950966136882) (lf 2056403) (lf 864776897878818844) (lf 1153006175592677402)))) (node (node (node (node (lf 1204357) (lf 1071946878650515492) (lf 1204357) (lf 1204357)) (lf 9076653869361316282518) (lf 991351) (lf 9371981903129110954012)) (node (node (lf 12147957907) (lf 122053039210588) (lf 12147957907) (lf 12147957907)) (lf 96718788228421268288241712) (lf 141304291885248) (lf 138550143057966)) (node (lf 6510092319) (lf 69825498701911) (lf 3178845) (lf 1071955127940530202)) (node (lf 59926672416805) (lf 136355080077480) (lf 138548666662936) (lf 103360267517964))) (node (node (node (lf 1006706695) (lf 13288308806) (lf 1006706695) (lf 1006706695)) (lf 1531963) (lf 8523833403) (lf 774711501327269928)) (node (lf 14429642899) (lf 12027664488512300269574) (lf 3326221) (lf 954868681635692608)) (node (lf 99517145063587) (lf 6913040483) (lf 3195245) (lf 999873890375270408)) (node (lf 1071953480082833550) (lf 110621361578709332299202606) (lf 9150341751067296202780) (lf 140746079043596))) (node (node (node (lf 1188972292462395396) (lf 96764271558704) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 103916399599773) (lf 115457138711701987074490430) (lf 95669054717996)) (node (lf 1286173) (lf 14430150867) (lf 3178801) (lf 15301738596)) (node (lf 11342766243) (lf 1892455) (lf 3449251) (lf 846761396367736844)) (node (lf 11216124835161333661736) (lf 111225898279995991999184944) (lf 95667980976156) (lf 10335518746))) (node (node (node (lf 1171471) (lf 7248511044) (lf 1171471) (lf 1171471)) (lf 8523341883) (lf 70927023611969) (lf 1135001672419639340)) (node (lf 87421577519247) (lf 6510256153) (lf 3522881) (lf 1135043453861691488)) (node (lf 92919941079177) (lf 57731273498665) (lf 711652310450946072) (lf 12616957964)) (node (lf 12685058213) (lf 8121131093) (lf 125354795368476) (lf 1071941381092245530)))) (node (node (node (node (lf 1335443) (lf 11812044848) (lf 1335443) (lf 1335443)) (lf 8120705081) (lf 2040055) (lf 9372062967922403770396)) (node (node (lf 12147957893) (lf 1153049056546455644) (lf 12147957893) (lf 12147957893)) (lf 141300197728433) (lf 3547567) (lf 12080513076)) (node (lf 6510092313) (lf 105784551419033653416149022) (lf 3293533) (lf 16577790056)) (node (lf 33538124849165) (lf 68726792429613) (lf 7895918118056491204636) (lf 6174572556))) (node (node (node (lf 1543626759) (lf 14898937948) (lf 1543626759) (lf 1543626759)) (lf 1126004373065261234) (lf 2072701) (lf 783718700582027304)) (node (lf 1677910025) (lf 14362927238) (lf 3293455) (lf 1144019866924875840)) (node (lf 95119098552453) (lf 1876069) (lf 3285391) (lf 96766150443016)) (node (lf 26941189365801) (lf 16040902830) (lf 7084324429206577840156) (lf 1071984262045827084))) (node (node (node (lf 92919001325703) (lf 1044931877553274928) (lf 92919001325703) (lf 92919001325703)) (lf 106115557138589) (lf 9445881521099734106334) (lf 7822284272944942678060)) (node (lf 51129237069837) (lf 16376307922) (lf 3326257) (lf 16643981424)) (node (lf 11745419427) (lf 128108608643271) (lf 3416479) (lf 999883785980035084)) (node (lf 12953460905) (lf 2056437) (lf 9150368772665060474908) (lf 792718202986954778))) (node (node (node (lf 9961593105864873598986) (lf 1071978764487606340) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 12953575599) (lf 70926889525345) (lf 1144008871808729132)) (node (lf 122608365592731) (lf 6376104027) (lf 3260741) (lf 96760446189580)) (node (lf 101716168319113) (lf 66528037642341) (lf 6420241640352802766872) (lf 14898937868)) (node (lf 93696104730989123072213014) (lf 8389566517) (lf 954848889352650780) (lf 9445804907121590779930)))) (node (node (node (node (lf 4630585349) (lf 127555966140476) (lf 4630585349) (lf 4630585349)) (lf 12416622745) (lf 2039929) (lf 864777996316704798)) (node (node (lf 954862087519273106) (lf 1071978764487721054) (lf 954862087519273106) (lf 954862087519273106)) (lf 1153027620096901296) (lf 3227913) (lf 117660629778496)) (node (lf 1297089473536032792) (lf 17047478430) (lf 3318163) (lf 130853897093188)) (node (lf 11812577444) (lf 13429788191944845590572) (lf 6346436651858344083484) (lf 130849266237452))) (node (node (node (lf 11208302727) (lf 17180917852) (lf 11208302727) (lf 11208302727)) (lf 68723570860077) (lf 114852675792889672658288700) (lf 11275075624)) (node (lf 101165338640520) (lf 876635) (lf 3277083) (lf 9372062987713613070400)) (node (lf 125906229436549) (lf 59930162274341) (lf 3457393) (lf 127552476479496)) (node (lf 62125695688745) (lf 70926084202605) (lf 8412490002516081475612) (lf 1153052355081388044))) (node (node (node (lf 756688309476966532) (lf 1044931877821808688) (lf 756688309476966532) (lf 756688309476966532)) (lf 139101174472861) (lf 70927023841401) (lf 11543511084)) (node (lf 6241624093) (lf 118211661586583) (lf 3522869) (lf 139654620758136)) (node (lf 15503515783) (lf 131407143526599) (lf 3383707) (lf 1153006175592333324)) (node (lf 1532083) (lf 2056439) (lf 837755300114546716) (lf 999883785980379162))) (node (node (node (lf 95668115988614) (lf 140746079174724) (lf 95668115988614) (lf 95668115988614)) (lf 12819325087) (lf 70926621089857) (lf 105564793733166)) (node (lf 999886538786652302) (lf 68725987057749) (lf 3211591) (lf 135802974158860)) (node (lf 6789194545579406164104) (lf 136904835916005) (lf 774702705234247704) (lf 891809487940616204)) (node (lf 1515671) (lf 16712114389) (lf 1026906483659112476) (lf 11006738468))))) (node (node (node (node (node (lf 155655) (lf 846766897147379748) (lf 155655) (lf 155655)) (lf 2023615) (lf 16443547861) (lf 9298185919634883772444)) (node (node (lf 1204243) (lf 8781695123058330501190) (lf 1204243) (lf 1204243)) (lf 1581121) (lf 141304358969537) (lf 126455514972206)) (node (lf 6509813789) (lf 12839492374438441861148) (lf 3342667) (lf 98416626008090)) (node (lf 1417261) (lf 1117020816129425576) (lf 116558433779736) (lf 1153018270220419084))) (node (node (node (lf 11074084997) (lf 14898937924) (lf 11074084997) (lf 11074084997)) (lf 12416524441) (lf 1121531563521933496) (lf 6420241649148895789096)) (node (lf 10671562903) (lf 1459221259480481796) (lf 3244301) (lf 136352327729216)) (node (lf 1351717) (lf 8657838173) (lf 3408231) (lf 130853897093212)) (node (lf 91277957943850287122137102) (lf 110621361578709332567834702) (lf 756690505747988508) (lf 127550328897548))) (node (node (node (lf 13356032135) (lf 15972810860) (lf 13356032135) (lf 13356032135)) (lf 139101174472891) (lf 139105000128700) (lf 9298113868637915480104)) (node (lf 102265185861787) (lf 7449862223) (lf 3293473) (lf 16912449632)) (node (lf 8412526040113757855876) (lf 1099005867797004452) (lf 3375481) (lf 9529573388)) (node (lf 62126769446953) (lf 62129722695729) (lf 9371720694350722990108) (lf 891790797719519246))) (node (node (node (lf 1206988890263601156) (lf 1071960072789917756) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 4362592303) (lf 70927023808577) (lf 9298113870836938735660)) (node (lf 2080595983) (lf 6510272597) (lf 3350935) (lf 136347495825504)) (node (lf 31339370061833) (lf 1908841) (lf 702645111196188696) (lf 1071946878649925644)) (node (lf 11363716797751741530148) (lf 1728691) (lf 9150449837458353291292) (lf 891797395863027738)))) (node (node (node (node (lf 1335429) (lf 103365904662576) (lf 1335429) (lf 1335429)) (lf 4362543157) (lf 1040503) (lf 1116978477548830748)) (node (node (lf 10537345157) (lf 1071978764487606364) (lf 10537345157) (lf 10537345157)) (lf 106115691421873) (lf 141304291852480) (lf 139649654702126)) (node (lf 4362313753) (lf 53332690001951) (lf 3195229) (lf 98417297293348)) (node (lf 33538393350157) (lf 7449976939) (lf 6198817663272125448220) (lf 103361341259788))) (node (node (node (lf 1543577607) (lf 122059079008326) (lf 1543577607) (lf 1543577607)) (lf 11585104751533025091634) (lf 17114833147) (lf 774711502401011752)) (node (lf 14429708439) (lf 12027736546106338197510) (lf 3162383) (lf 105560633245760)) (node (lf 99517413499043) (lf 15504023779) (lf 3309933) (lf 78074452492296)) (node (lf 1071961176731410574) (lf 110621361574202983892762670) (lf 9297915703657241051164) (lf 1044957166320730124))) (node (node (node (lf 1188972293469052934) (lf 891809489417191472) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 139100906021037) (lf 141304358887647) (lf 783720899605282860)) (node (lf 1946378253) (lf 14430134419) (lf 3211569) (lf 136354743648356)) (node (lf 11745435815) (lf 108203214782563847118798918) (lf 3187075) (lf 84666958954508)) (node (lf 12953460911) (lf 13577380161132323209264) (lf 783712103512260636) (lf 10335649818))) (node (node (node (lf 9961448981879698046982) (lf 130849266434116) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 8523341871) (lf 70926889590897) (lf 1144008871808598060)) (node (lf 122606218076311) (lf 8120868889) (lf 3178821) (lf 1144050653250650208)) (node (lf 128104447402149) (lf 66528037642343) (lf 8486258962213521129496) (lf 557068)) (node (lf 9002857885867424759972) (lf 8121131061) (lf 10469900316) (lf 8560289133987883630618)))) (node (node (node (node (lf 89070240841860) (lf 140749300564016) (lf 89070240841860) (lf 89070240841860)) (lf 8120639529) (lf 2089207) (lf 92369580261406)) (node (node (lf 14295670937) (lf 130849266565212) (lf 14295670937) (lf 14295670937)) (lf 869299194305118384) (lf 3383707) (lf 105565599039546)) (node (lf 1297071879068287000) (lf 140202699579551) (lf 3342685) (lf 108856349327411)) (node (lf 59926403915789) (lf 13429788193594314408036) (lf 711654509474201628) (lf 122052099473420))) (node (node (node (lf 4764852231) (lf 15570108508) (lf 4764852231) (lf 4764852231)) (lf 9224227824150620029082) (lf 70926889492573) (lf 105564391079976)) (node (lf 204809) (lf 15436669062) (lf 3326223) (lf 1116998268758130752)) (node (lf 125905692598437) (lf 55531981545509) (lf 3309935) (lf 103363220307976)) (node (lf 35737416622125) (lf 17047609518) (lf 94568469331996) (lf 1153049056546455564))) (node (node (node (lf 10268778629) (lf 96764271755312) (lf 10268778629) (lf 10268778629)) (lf 139101174472885) (lf 9445881521099734106302) (lf 864785692898099244)) (node (lf 51131384569883) (lf 1761367) (lf 3375413) (lf 16912449648)) (node (lf 15503515811) (lf 131407277777095) (lf 3441021) (lf 1044919782924828684)) (node (lf 434227) (lf 2007267) (lf 9297942725255005323292) (lf 846761398515499034))) (node (node (node (lf 10671480967) (lf 1071984262045827140) (lf 10671480967) (lf 10671480967)) (lf 12953575583) (lf 70926889525313) (lf 9372062976718496792620)) (node (lf 122606218043535) (lf 6241869907) (lf 3293509) (lf 96765009592332)) (node (lf 128105521160357) (lf 62129454227497) (lf 7084324427007554584600) (lf 884748)) (node (lf 1515699) (lf 7852564533) (lf 8412670146501176623132) (lf 96768029491236)))) (node (node (node (node (lf 2483134469) (lf 12617351228) (lf 2483134469) (lf 2483134469)) (lf 16711622837) (lf 113643749955258445950943288) (lf 10603986974)) (node (node (lf 954862087250788484) (lf 1071984262045859944) (lf 954862087250788484) (lf 954862087250788484)) (lf 565315) (lf 3260681) (lf 12885688384)) (node (lf 11208532131) (lf 6510338141) (lf 3342687) (lf 108857825738803)) (node (lf 12617908397) (lf 1957999) (lf 6420223628153316507676) (lf 140746078846988))) (node (node (node (lf 13355786375) (lf 127558247841886) (lf 13355786375) (lf 13355786375)) (lf 35738221977629) (lf 141304224768189) (lf 125355600674856)) (node (lf 85232590831888008332066826) (lf 12175328519692063621130) (lf 3178785) (lf 14227865684)) (node (lf 6641602578041397330052) (lf 107598678076773038304280612) (lf 3482023) (lf 9127690248)) (node (lf 62126769446959) (lf 62129856946225) (lf 8486276978811053899804) (lf 90169483231246))) (node (node (node (lf 106507) (lf 1071953475720282160) (lf 106507) (lf 106507)) (lf 103915996946589) (lf 70927023841393) (lf 11543642156)) (node (lf 51131384569869) (lf 122609976533143) (lf 3359031) (lf 139654889193596)) (node (lf 8486285992611741450374) (lf 131407143297191) (lf 3473791) (lf 11006148620)) (node (lf 1466531) (lf 2023651) (lf 9150422815860589019164) (lf 1044919782925172762))) (node (node (node (lf 1171593) (lf 1153052355081388100) (lf 1171593) (lf 1171593)) (lf 17114325179) (lf 70926620958785) (lf 7822284274044454305838)) (node (lf 999903581552459926) (lf 53332555767837) (lf 3260743) (lf 12013240332)) (node (lf 8560118009301034123428) (lf 128108608659625) (lf 9150359763266782461976) (lf 96763197653004)) (node (lf 1564851) (lf 16712114357) (lf 85769423945756) (lf 7305703376888051138596))))) (node (node (node (node (node (lf 548883) (lf 90167201988644) (lf 548883) (lf 548883)) (lf 1368215) (lf 16443547829) (lf 1035913683719208988)) (node (node (lf 1269907) (lf 1071965570348187718) (lf 1269907) (lf 1269907)) (lf 4362575921) (lf 141304224751809) (lf 11677859886)) (node (lf 4362330137) (lf 12839492374438441811996) (lf 3211609) (lf 84669643513882)) (node (lf 33538393350181) (lf 128108541542568) (lf 10201333784) (lf 103358656905228))) (node (node (node (lf 1351813) (lf 15570108484) (lf 1351813) (lf 1351813)) (lf 16711622825) (lf 8523849851) (lf 7084324435803647606824)) (node (lf 14429659287) (lf 11953940565910645915652) (lf 3260685) (lf 138551351017536)) (node (lf 55528357437477) (lf 1056865) (lf 3457383) (lf 9126903816)) (node (lf 855780697969049742) (lf 110620845065368920025317422) (lf 8486258964412544385052) (lf 7248510988))) (node (node (node (lf 1122313) (lf 17180917868) (lf 1122313) (lf 1122313)) (lf 103916399665325) (lf 140754468896956) (lf 1134999473396383784)) (node (lf 102265051635858) (lf 6375989263) (lf 3326241) (lf 17046683744)) (node (lf 6912548903) (lf 134155788370084) (lf 3408249) (lf 10334978060)) (node (lf 11216124826914795126824) (lf 70926084186161) (lf 6862972507520915324956) (lf 738675008532152346))) (node (node (node (lf 1206988891270258698) (lf 108857825738820) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 4362592287) (lf 70927023743073) (lf 94565516967980)) (node (lf 6375596059) (lf 5839167513) (lf 3375425) (lf 138546787516512)) (node (lf 57727649128457) (lf 62129454243941) (lf 7084261376612771282968) (lf 1153011673150554124)) (node (lf 12685090997) (lf 9224480056518695862450) (lf 116558702215196) (lf 1044919782925369370)))) (node (node (node (node (lf 1204359) (lf 11811717168) (lf 1204359) (lf 1204359)) (lf 8120639541) (lf 974951) (lf 1134992876326748188)) (node (node (lf 12147990681) (lf 127550597431388) (lf 12147990681) (lf 12147990681)) (lf 141300197744829) (lf 141304157634752) (lf 954858784957300782)) (node (lf 6509797401) (lf 69825498701855) (lf 3244381) (lf 12013928496)) (node (lf 59927477755949) (lf 68727060930661) (lf 6346391615862070296604) (lf 1071960072789655564))) (node (node (node (lf 2617319431) (lf 13288439878) (lf 2617319431) (lf 2617319431)) (lf 105016045559963) (lf 16980598971) (lf 9297933724652820332584)) (node (lf 14429642887) (lf 127008023044231) (lf 3211535) (lf 1116998268757999680)) (node (lf 125906229436579) (lf 15369789603) (lf 3342701) (lf 90169080578056)) (node (lf 8781505959783715618958) (lf 140203773452463) (lf 6420241642551826022428) (lf 122053039210508))) (node (node (node (lf 1188972293469052932) (lf 8191246178216592326704) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 139100906021021) (lf 141304358756543) (lf 783720900679024684)) (node (lf 4093878299) (lf 1744981) (lf 3244337) (lf 15435956326)) (node (lf 11342766215) (lf 108203214782563847118798886) (lf 3219847) (lf 891797393312530444)) (node (lf 11879686313) (lf 111830139851395718072385586) (lf 8412499009715336232988) (lf 130852219371546))) (node (node (node (lf 9961593097067773902854) (lf 1044957166320730180) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 8523341855) (lf 70926889590881) (lf 1116987273641852972)) (node (lf 105014032031887) (lf 8120967193) (lf 3195205) (lf 1144050653250650224)) (node (lf 128104447402121) (lf 62129454243881) (lf 756688307798474776) (lf 13288128524)) (node (lf 466983) (lf 8389566565) (lf 136349911810076) (lf 999883786920116250)))) (node (node (node (node (lf 872488965) (lf 12617220156) (lf 872488965) (lf 872488965)) (lf 12953526453) (lf 2023655) (lf 94568603549726)) (node (node (lf 810733705035399300) (lf 140746079174748) (lf 810733705035399300) (lf 810733705035399300)) (lf 1153027620231151792) (lf 3178761) (lf 12483166266)) (node (lf 1297089471254331416) (lf 17047478486) (lf 3162463) (lf 108863664209988)) (node (lf 59927477723149) (lf 13429734148749317144620) (lf 711654510547943452) (lf 127550328700940))) (node (node (node (lf 9597689991) (lf 884828) (lf 9597689991) (lf 9597689991)) (lf 1548349) (lf 68726792364093) (lf 7822284270745919422504)) (node (lf 10268893321) (lf 126458200121478) (lf 3162395) (lf 1135012667536048192)) (node (lf 125906229469349) (lf 59930430971973) (lf 3342703) (lf 9127362568)) (node (lf 62125695688749) (lf 139654017630382) (lf 7822194192156302082076) (lf 130849266565132))) (node (node (node (lf 92919001325701) (lf 1071953475720151088) (lf 92919001325701) (lf 92919001325701)) (lf 106115557073053) (lf 9408965512754617893054) (lf 864785693971841068)) (node (lf 4093878285) (lf 6376054855) (lf 3391797) (lf 17046683760)) (node (lf 11745419399) (lf 131407277777063) (lf 3539325) (lf 84669643309068)) (node (lf 483379) (lf 2007251) (lf 102265050841116) (lf 8781496940485470027802))) (node (node (node (lf 11745222791) (lf 1153049056546455620) (lf 11745222791) (lf 11745222791)) (lf 17114341567) (lf 70926889394241) (lf 98967723868206)) (node (lf 122608365592719) (lf 8255152219) (lf 3342661) (lf 12013043724)) (node (lf 128104447385737) (lf 66527500738601) (lf 94568200896536) (lf 15972810764)) (node (lf 1564857) (lf 16980582645) (lf 963856088607408156) (lf 11006607396)))) (node (node (node (node (lf 4630618117) (lf 140750105870396) (lf 4630618117) (lf 4630618117)) (lf 12953526441) (lf 141303956185273) (lf 10604118046)) (node (lf 954862087519223940) (lf 581699) (lf 3326217) (lf 125357211287616)) (node (lf 15235063971) (lf 6510338141) (lf 3391845) (lf 108859637858374)) (node (lf 103365905588388) (lf 69826572574823) (lf 7084306414808068325404) (lf 108857825738764))) (node (node (node (lf 10134610055) (lf 14899052638) (lf 10134610055) (lf 10134610055)) (lf 68723839311925) (lf 141304224719037) (lf 11275206696)) (node (lf 102815008792731) (lf 6375989319) (lf 3211553) (lf 138552693194836)) (node (lf 8412526040113757855906) (lf 134155989721314) (lf 3539313) (lf 130851011411976)) (node (lf 35737416605737) (lf 62129856913457) (lf 774704905331245084) (lf 103363622961166))) (node (node (node (lf 122891) (lf 1071960072789721148) (lf 122891) (lf 122891)) (lf 139100905971885) (lf 70927023841377) (lf 954857685445673004)) (node (lf 12684861595) (lf 1108007568553951382) (lf 3473719) (lf 1026937269984690260)) (node (lf 1384489) (lf 9076870068535266394278) (lf 5829873772398985314328) (lf 846766893925957644)) (node (lf 1466515) (lf 2023635) (lf 105563585773596) (lf 84669643653146))) (node (node (node (lf 1450127) (lf 999907975236386886) (lf 1450127) (lf 1450127)) (lf 12819226783) (lf 70926084087873) (lf 864786792409727022)) (node (lf 999903581552459918) (lf 68725987057693) (lf 3342663) (lf 16576643084)) (node (lf 8560081976655523119240) (lf 136904835915945) (lf 95667712540696) (lf 1044931877552914444)) (node (lf 1466519) (lf 16980549861) (lf 1116978477548699676) (lf 792723700545093668))))))
set_option maxRecDepth 524288 in
private def p13029 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x227e44f813e920304fc01882bf05ae240244fc4990946227a097c12f0029010601f8041041503be0778934929b00ac493443d85f2039421e807292970a7c292492d925a04fa4a4c2c701d201ba457c03505860394066806f115e018a4a3c21b0175251605a88a49287007c19b85098a12018a4a0c355070d22c60c4806481430ff405044af895e22c249fc21f02f91496168805c8813025c20480988a13234415244af895e128c03244e585ae0aaa050c21d0845026e49f893680170284005809a867b1494284833c84f309e427248bd831222f449fc92d11e924f62ac8048886312bc251806684fb09f4218842483e713740f9491385e6244a48bc4f70956018a28cc3130a3213f218bc44d062d12c6256806e887b10f4258806e92270c741814399886a0f1c1cc4901892e13e415548eb87c60b82474c01f11b30b4415148d3823a005226fc2bb0609001e25b82f900e6001c26f48a58056012244fc01700c514f616b853c8ab7064447a4553808601ea2a7c31b0a9b10c413e82328a97068c45843a9871a068c1d4454186aa0ad229ec0350555017602e88d28a67063c498452180ba244a28fc29d122d146e02e88d889230a74248444b804623aa20ec40f113d0d462078350869b103c1a6434f881e0d3a151c29d05450a9e14e82a685430a7415042a5853a0a92205c40b08391126206844a86d3103422442ad853e0ab205ec369114901ce03080bc80bf017c03941e183aa07820f2c1d503c901b602f806c80df017c03742ab853e0aaa031c05d00c5019e02e806680d3017403444e583b624021e7c54b079d12d627284b4857b153c15e45178a7a1482284c5530a3d13262ad84c889c7146c27145038a66142226fc54d09bd14062a68516879f15041e742bd8a060af226fc501057907ce26f81f291630b0c02f88b0884f09b42134457859a23a20d6c41503591086113842086c3105c1b04425882a115a1b1c41308490d7e20b836283bb105c1af412383ba048a450c41911410b7e20c82de85c71064171434987020d2228cc5330a3124ee27784988a6b146c29a4491803e065419d8490807300e401d820a893f139424f4939886e0c1249bc031087d051605a8323023504fe0188924801b0514006813e926b03ac1054919803e12420bcc1790415240e2458903091912e62a784b88987246426147f580260272286c7f50a1924ce3ea874b01a21e2a3eac0cd01b21f52498c1910ed524be0b3804c925b1264251c54f0945207e144881e9257064440e45118a2214cc27948c7802e059c03288c7039524a60ce8650924f128c2a78499124b02d4024475181ae033c06d875092470c94182423583b608d2490c4371071247e0fc81a889a71394269491d83d204f248dc009002204f248cc5330939245e00f833709212456191830291fb02d4026454381ce0c8405a81168937122c47e83b4809f150c24d804d809e0004026491385a22362488c2030529243e05288a6921b129c47d811a921705340d4490989de12fa119c1db0465131e27284c691af106446b4907850e0462482c44d0769240e1fb8444920310bc11948ff84420a5247ec1a1050a07223d0c18f031a1e82255c4e5095523ee29984c291f3153c28642e188320b8247bc087018523d600b806491e7106420a8316897705cc02d443f802e012a21ec53309750f9e21e843f07cd23be477806491e3077c0ee801491df22b41cc42918522082a476c0b10226016c0af81ca89a3146c26848eb82f202e402d452d8a3614b2474c0ab05bd109e213840d08ba0e8c22448e78056239603284a30a9e126402445058a0a0af2211c413084515662a1849a8a9315242ac452b8a9e14aa45dc4131175238e06c87d291c307ec0fb80f891bf156c2ac48dd84060a62277c54f09dd236e25b84a091b30a74469c01f11a6018a46bc2cb05c1235614e806511a70a8c468c4ab09ca13da467c20701f113862ad84e083c703fc0f1442188260e0421044db84ea0a62249c49309b5078e0ea81e288a7105421684528a93156c2a244e989d2152c2a440ff89ae151a07dc0fb040603fa465c1171167128c3fac54f097d0f861f0844089d7124c27547e784ee0a62293c7e7019a1e9219fc32d067d137629e852686c30cb41b044d78aa6135a24ac49509ba07ca291c55b0a4514ee29e853a8afb10b41f341ed83b207b22bcc7f5102606543b44455832e2032116c1d7045906b62168454835706ac10081ac89cf15f41748578888f076c11983db0415110e22383d308850d2620983f9119508c60ed8230868707cc45984e68663105c0aa833106bd0a6e1a183d506910a5e14d81f7052d1ba635986e908f61bb2202c405067d2336112818089e3150c278450789de153c283418387a60f8c169417f82fe07e40c148cb844e1092464c1c7118f128c2a784cc918b0a7419b801b0549124603284a5092213c415248c3894e23062998510917f068c038406580ba019245ec02102c600c402548bb87ee108a038c05f00e122e6113817a916f088414c44f98a9a13e21cbc3bd072d22d60f984d51167156c26e48b1806a01c2457c4a1095b153425644b78a9a12da456c52d0a3612a221dc2fb07e210ea455c089011a0052454c41702a2082a453c221017522961b386d291470d9c195833c839f073c0cf48a1814e0b7a44fc32b069d) (ReplayFast.packedGroup 6 0x37c47b411f882e104c1c4405d803e047c19b82a509ee12ac02e897d0e71047e08f805d02e319041688738823f047c02e873b02e21ce406c87350a11047e397805d80ba01fc46284f7093e0d944a1851f019606140cb819913061efc08f815f11f906664c189b480bb01fc00f805d0c8202d416888e70f8504f60ec821680bb007c14e8405027a201431e80630a1201742528333059e15640cc463d81b220d209ec40500fe05c40cb813d0a120ccc00f8063094a15640cb8983137104f60c280d9019605c43e18817003e26740f5813d0666004c152863d09ee02c424f88a4880b01fc248801f0f7a00ac202892700c5101606c87f6833306643fa411f804e07ac4ce813d0026047c202809e8e6b0ccc0cb8734935b26b446c49c387c611024e0c3ff088101260158048937f10541db49bd923226ee19d83370ff11cd64ce8734937326743df49b788261054246499d833226724dac4910f791cbe248872e855b0e1c1a582ac936726cc1ff838a93670e2c1c4832d068d26b64d684ec93570364491c43512450e96206840f07491c860f589aa85cb0adc390401d82c6013c00e42e185ca0b824d8c0cd022d266618f899881df03bc2a949af8512046a464c3ff068d15262a483688ff723244c34217842e082a182c1890ff5035621b80d50609120e24181ac935b13e427242cb8596228404b497b92f613ca4b4c4f7093e23f24abc0b512d1050e04f801302850cf6195833d069d07a605c81e8896f000c25b8956840f080c103496985a2141a4adc23f01fd18ce0018956818f037c06341bf837e06d431941e983d218f248ec2d105f203444ad444b889625a415a4173804a05cc48e40cf819e241a181c2f901a20c0a0b7c16f06ae0e224d5c08701be18f24b2c275052924e606d831f12721434483413b81ae0462097c13b025d218646d80e0856f105c20c8043056d1f5606580d70faa259443049a985960b4a4bcc0d91225206e16089788feb07ac3fa800d0162206a0edc1df03b6031a054c0a9014a18f24d3c2d10c81269604380df004e07ac04f49a3880e07b24d0c419015a082a21ec0d90a1101b6055806c86c7034421e400780c2001a15fc0d306c50aae15f82aa896b0b0c25a499f803624921d4c3bd075103fe10780fe832708dc0c9445583221152259c023096526361b3898c82d700940b542ad85860ab21a8c36b06a103de07b828100f5115e20c845688430fe4210499d83d60032189c3bd074d0b6e179831280db029c16d806c8a4b0364292413d804e04f23c6c0310f19266e045801493330bcc182499781b214824cac1910a3d0ae615c84a49327127c09f44e5806213924c8c2c71291147607482c7063e0bcc28e48db810e032213cc24d04f103fe46d80ff0c0d263e04380c089cb0afc272493387de10a41c784388ea31d44499498d82920e8420e4215842a102a4b8c25103a1236e1f681e091a3100c0f644ff890e088c45d4021803e25c4468802086c70be427f88db00cd08761fe821d06c5262e10e83fd03d922c606588f68997095c14b421181b2019a0e3c1c70422072200ec01d116112ee11781a8892f132c0e34409850e036c0a24331844a05ea15cc55911f901ce01284ba8093125c024406d88120b4c04c401180220cc415a405f807a0ad2002c0e5023212fc25e84b9095a017c03682b9000a01ca4c4c0db120d04f60f5813c8a7b010c2a0451981be25920b5c16b023a04f227fc0d300e50d460a3832b06a112d629e8035096a13fa155c03105ae1464155495785f20344039493981b60c7c179893892930bcc28084ad063e2524074802912ad261e0c88064913f005c06c889e9303260403347f5804e1fd40a149858cd20bb432f4983803625124a8c233018d2396066897691ab010c15948498056005c47241d183a20a5a027c04f0949206e0af804c900b210c0cb881a8327063422a8812830f064c0c3478d803601223afc01f00c9064e0c881928a13007c28441938ebe21240c988008ebf06340c48804830f1d7c3c681870ec51d7e0c8818b031e1d7a303c3ed12a10dc61b886068c83007c46a463d804e025a1bac63d06ea1b2c1bb86d286eb0dd41bc86cc8c7b18fc32083730c792606461830292ff0be40688914855b00d4156497d803e12c24bdc8c1060d14461518511060512ce05c81e7012d01be25484b300ca0004037497980620aaa4bbc01f00c5054e00a88f102a6082a136c26d06d125d60048011028525ce01e854092330a7448c4971832a01924b7c00100c510961418424929f253c47b496d802e12c606c8062892f12c424b42bd85f20af24b5c1030391132e25684ca897702e425d496986b2082a4b3c4ad12b9236600d88d892cb03c447b4139880e04e24a9c2d112a508d621782348033006448049638036258616889150a220a8a010c02106760a9a4afc2f91229257601a82c300dd256e48a850b0a1e12dc278807300060a8a4acc2c7006a0b5c28ec3130a3a12d625a8948827304e40f6495786260b5415949558346017a4a9c953054522fe16488be92a714444894951841e102a103c2070351253e13d80c68a07140c27e434386860a2a261c4c3022d252e25a8514922b0b4448a4397871a0e5a283c2a30a0e0bc20bcc16f02f10b9e06c894a85c30b9c08b40f581ea03dc10542cd859a0b8249ac1b90c55)) (q (ReplayFast.packedGroup 6 0x24c0f581ed046204bc0ca811d025907b60e9812c825f094c118812d03b20a340978842823b09440ec828d025e1fe408e83d282b7014c06c8837032a07ac3fb4137914e0ff4029821b043a108c1478059026e0e1a05dc5a7017504e648a815b027219aa0adc30105fe197a0a7c15b029e0bfc17d85a282b7191432382fd0b59053e2cc85a482730bf43324137882e056c09e412f871622a41c1412d860a15e2095c527025603643aa412b81a2149a05dc6050bea0bec2fd405386ee086c02982010529015e1d183a10c15014e05d8365043a179c045808f01760ddc0298231043607b42f3808b011e02ec096837700a6111c09c85a106de172c2da81b31019014e1b2821b02fa233402b805302560052096c3770176086c468812d06ca04ac4668053029d04b62f3808f0176100c10d88d106ea0d9409b833f062102ee10d812d080602ec2438422817704b4201808f0116179c2c9827504c6111c18681ed042a08b422c80bb06120c2c45083e3088902ee10d88d101760254028805904660c6c11d812f071508ee3d6886f05d2146a119c5d906f21802116c377052d08561bb821508b20a5a10ac5e70b26023c186861303da177421584470ba604b4131821506d2183210ac5dd0ba608542e081b70c190856309842b05c608ca096c12d061a0ddc2448296825b086c10a898b025a02ec028814e842b023c2f38447061a0ddc0f68215045a0fac11d829708b20f2c2e1860f0722204a1e5c3cb0726064c3c043cb8b8a16fc1d18427071e14ec1e5423b83da111c2f3808f06ee0c3410a822d07d615240db860f0476176a2a4c21503da179c0478377061a111c11683eb043616fc0dd859b067b016405d422d867a0fc42e185c50b62170422d822d0aa224cc2df43f18b56203219ec80d0b56262c092821b012a170c2db85c50b5e0fc42e3859b0256053c029818106fe16f42df839f02920e3c19e4215811e179c223830d06ee07b42a4880d042a262c2dd81370b5617362d7859b0b8f06ec2df4215901a025410d82150b77173c2dd81b70c0508564d18137042a16ae498881c842b170c2db85c50b6217042cd83f108b608b42a282148a9307b42f3808f06dd0fae2e385d5047616ba1bcc42b0c0217342f985ff0bfa16941f583a30a920de410a42338c26174c30685ab03760da2118c2330bd502f605e82308bcf032c2c9827503da263c3a845d78bae0bf418086c48baf1af417f86be8b4f169c17e82ff0dc1169e36f83010dc5166632183010c8d164e10d83770529111e1bb821b04e60a521edc27501f9055e1398157027905060ad830c823b04740a043d38e2604f21bbc081128d0dc62f385f105f617a21b7c5f10bae08ec2da431186220dbc2d3836d0b510dbe1bc8370862316ac306836f0c110c3620a8277027909c6139841702b204f205ec0bd0da20dcc36742338b420ddc2f742318d9a1b241b686ca82b705540ad41ed843609c411883d303d9056e0ad814e846309c410d81d9011e08c411983db061a00e4487430d843609c4223814e846309c447b823086170c2c18685f706221802186c30f061a17e2185c5950b260c2c2cc43d387a608ca4a4c3a1067924562dc85c305f616da223c11d088d053e049899a8297053c0a5490d802e2522179c0e9063e0bcc4ac440b92a214521f4c96d01b22432171c1311229052e0a58014855f0fa41b9840a82470cbc09140af88ae005415780af05c50da61d18369079a14ee29d855c8a87011c05d451d81a2150a270c2c701b21472116c4e10459245e08986c4922b086446841e387da078c30344e9851613a430343fb82c6059c3fc41938326245a1d4c2c9075109ae043894e845b09ac11642cd87f626a2055c0ab05991cd639a86c48a170c8c4c044b781ca0c8c16882f9122a144425b850a8307021c4a78182929325344b6451d92921474250896e889700f42254955871a0b14189491788aa207240bc2d101b2205c4be47bb85922552064c0ad01910c160c883048f0b1ee43c283bd0f75201e1ff83e1068d125e0c48191100d0f960ff83e505bd0a9e00f8917054d01c624b807092a312ac258492d90c20312493c4ad117d234e078831a880b236400d802b08091bb60c882110952129c29688c107320aec4d546bb802e24b44c34069802e01a226fc0e512b90e6e03384a9094e14b446084df07350f7e238895a8307021c0f483d107b2009401c8183016e234c1054183810e060c390895087a30f441ef43d987ca0f6416946b38d661aec35784690dd91aee233847f0d751ace23d847908c21aca116c42b0459160e19289ae8ac7010c15a41018ac6042408085e08ac7160c0828562924b259c25048e7807a008c47848a58132086c04f44c3898601323f4c0db0fd1113e247848b083e113c1054863822e0b6c28084bc902f129c4608323060d201606687d88feb12942ac899e863303c418c40c7810e031a3f4c437060d0aae17982aa800f001c285463d81b218f23eac0cd0fd5149606c87d4828707ac0138142854b097404e42a381ae14920a1c2a505460ccc16781428f7f00f415947bd82a6055c105473b8456236a39ac6c108ea1a72397c94d00c5149606c886280bb017414ec29d0a4a20da31ec0cd0fd1142649d88d8880b13dc24f892487bf0f7c169405d81020172156c2770769085e27c82ac8333) (q (ReplayFast.packedGroup 6 0x203c024c04901021ce40408049068e265c39b4049816a0d1c00b82c904ce2514024849901c6128c458806284cf005c48680b504cd0eae05a832307d10d1e1a38771080a1db21d4c54f11b50d1e0408726800f0344072800706050c4e1c68312839b07341a341878362061a1b4c1b106d10e8e1c6877680af015c474439788aa23d2008c03d002108d611a87a287271a1c31881c50cf50d0e4cb8856856f0adc37d41b383660d0a008c01100290e26071873a86f306140a1401381be004a150c4f1054102a606f80a885470a8c0cc863c86ef03944d843438c9a24d432a42fd829a010216fc40d081e0eaa16bc41505f90af600d895684cf012407287ca8467139416b82328193115c06482de83070f541f0416b894612e431984b0805f0af427d402d805e00b41338342815307ac0c1401383d6004c0cc826b02d602a4105403380661f120c6c18d125500ce4408987094212b4254853509a21c74019888086eb0644137806486e3068c3bb436f8f4220740c8878886d314cc0c9877484df12a413784a082b7068c41c40338e3e00cc441405780ae13b2012c02502b50d8e492806686a3214c4b9885685970fec31f426f89a214d4256803282b705dc0ad41f388ae0b2c04f41c781d224e20a3c0b51091033e07280ce806706441de838d03460b240ae8001117e0ea42a587bb038e0e9c0a38351006609bc0f94361901203643b24347812a09cc48f417382e60d1a170c6b305c20d8423e846b0ddd0d8617086b30d72118c35a43498d821a7423486c6867b1b4c36b845b0da90bfe35184770da9082623d86c281df0adc0774205882a0cf2091c027024505061fa814083a30d9c0e841a7841208140d382fe837f11e435241b3837e06cc31c4347930a15ea198c3470662183423e85e2866311fc19843478bfe17f423d85e0868b1b6423c86d486830d042f185a9037217421a0c341037a06ec2cf43418b3a07142e44215842a0d04375847b0d610d0623a847308da1aba13fc28304fe0ed219ec4010af90ce620089a885c31acc37486e508ca1ab2163c6c10d8a11b43614183810e009c0c1809e83cf0be44b04093894e230447d84a10a02036407482c7012625e200ac023002904ee143813a81270b84049417d83ce05f2198c4790bc90cbe06c850a865b01ac0414015810e0052188c1910e65035e06c80d710c9035617c80d4861b035c40642a1866e0a820d9c1b30cfd0c2e143881e860b06ec32442bd80c20af2180c3b500f20c6a150c2d1054106be13f88cf035d0bfe20b89be807702dc01d42c385020ebc0d6410382a20df41b041018202042c08381030ac900d63f4880c800700d41618363000622ba17ec2810f790bc6066843109bd0ba606688e285c70f1446342db85b6223c42a83bf11290b6e16d88530772215a16dc3bd078a2242169c1fb12210ad60d1801f095d0ac602c8330845b06f411641d383a6087c3f342ad86720cec42d40a5844a0292152c27709050a564db844e85270c7c431428d81a212da125c24b0a990a2e1fc834684f70fdc216844084c709cc156425f898e1412028c0511051095e11388ba826f088c09b414f841a053a128c21f012904fe284813e849f083427440d385a2034a11dc1fb11b908d625a879e8467140c178407180e208cc33684610cd108ce23384790ce901c6337867308c6199a000c3bd032201c40d180010ff507a6217844482e7139c17582ef0cc5004e0b9801303d107460a48948828307840a088a2827b095c0e840bf817e09ec09e423184be0b8a116c26505150106020807a825b23844b2412b825604b43ba421d87e2064c0c78768825704b4095421b803e261a10ac6e50dce11c4356420f8832105c15841ed927624ba052c0a5050622a20f1c2a50131062e20082d282bb06441cb85290a5e12b425588bf0002261a0adc03d00b50116022835d0569055621b88d905a225ea069c01f01a60be4288414f87e608fc0f041418a2e136209ec24f0469048e04c809d03d6038208ec71101771bc402e870e8143005c4774093863e0b6a045c8f5115a0e5a038c1a3059201c202bc035124d014e10781e28077229c02981eb0075014640781910ed900ee02880bb0436022c0498015065e00ec203833d068a015c0298255091205041c4403b80a607ac10d80bb0116024c02c805700a6076408e828d00760e2408f813d0072055400a403b80a6086c05d808b00b2024c08e828d080e028401d8095068a0cb4197815c8143101c050813c823b0a64028820102460052050c3dd023e0d0204ac273039a0a6202bc05303d6022c04a80930176104c12882530486095410d821d01420d241bd8293090a031c08e81570ee219740a781a1076e18a40dd87d310ae033402b414f829e192a0abc771092e20420a9c8050f25053e139815702a504de13b8485053104be0c888108177025405d4127886a0c94335411d8bae0dc205dc12f00a6094c12a80bb0436014c0f5833d025e0474128825304aa04dc0938760826f047402981eb025e04dc19d825104a6095409c8393029e1d9c19286c4829f0a4c095413780a607ac08e821b067a04bc128825304aa1d8c093c139024e053a097c11d0ee104ae2bc818b0eb9047610d833d00a6047409b825104a616d4097838b00a6090c063812a825f04dc1ba411d826e014c129821b02b6) (ReplayFast.packedGroup 6 0x425188f900de001c4bb87e080df1d644af879a800b016405881b1000201ac00280e50fe21d640c88211094e23ec08d828503560d02002c1170b1a12fc2518597038206ec0e28211000a1d62024c03b0f52017c3f580e5009100e600981b100d6020c05b8003004200040d780f904ea00e4036c323107100e607180590162000401d8117068212fc04884a3007201b4168879b000e1f82036c8950f52086c436403b8076034406c875880771f543d44021802606c4035808300761c8403580df010e000c00981b10002008c04c8097059e06ac0cd812b018e090c0368361004203641b88573021a1922036c5610b66044c2dc403b802606c40358083016e021c06f84b3004601ac0ed8003002606c4000803b059e0f440d5826b0152082c0cd812b029617341b08021064603641b8864c804322543d4802110d900ee01180df010e000c00981b100d6269404f803b018e091c12481ab025601b402c81b3027204440ad864880db16cc2d780590372166a02fc89503221ea201cc03900b71a3c0dc8642807318dc33e81bb0d5500ae19083231119005605881130069000e00a8003002606c4035802b0106005400180130362008c01c829705a6113418b890504c60ec405588d704e223fc04e40398026000c00a8039061606c41b489288073113418b831b120602b4475402b836200e404181b1033e061c011805f0f7e00f44b988e7082e0d7416e802b041602e402d893f044e05cc19c848f0616194201cc1b10106017c3df803d11ce105c1ae82dd00e6082c015c45104fe0c6a00ac015008e004c0d8832c802b005401c8003103a004c1b4802b105e0bcc41f403980062074009836900560c8c01c87af132e21c201cc0e9132212f44c4402b91161e9c435832101d204ec459875e802b000c0098015007200ac036821101262064037874280db1cac0e38728807306c422a818f0e5100ae39c80158006004c015806d002a00e41088093104a0b9c41640818422024c40c406d8f7e25cc16a83690072084427084a5104a0a8441e40398ee6071c3b5402b807202044194015831e0dbc25a88188007004c0d8806b0106005401580bb00da036429087c90006208205dc01500da1db4146874680db00541918013036202a4095819b0cb500ae00a83230026017c3df803d12e6083c022835b00da02ec01582d9019a030c0698828819b036401183230362064403384a7118203340728007057e0c0c0588085059e016c091817d0139033606c819100ce12a426886ed132e1f743f183c5089a126c38283e68187265c3ef402b8f7e0b5400a80bb09c201ac0368973002603ec01580e5123a21c443783c50c3d02ee00a806d12e6004c191874701ca247405d8799078a1b0205dc755123a1e5a036c08701be076c259806c802b004c0d8806b010620dc009801500721dc40c880bb0026005401c87710f96039410d84a1095a257441540bb8fb20bc4433403980261dc441189730322147c41a4015802606c4035808701be076c25980bb018602a413580ed019a069c01c820b02f200541ab816f02420a2c1c340cd8362055c3b889bd104502ee06f80870966076c03682350332038c040886910fe249410d4081896a20aa036c02300be1efc20b835d00da09ac105402b80561f6a037c437102d01762d9812d0b1d015e06a850d019d00d62b5861b021a1652019c093042100ae3a987ef132a1fb200fc3270429004e0098769003e004c0408771080a1c9a00fc76d0027004c02e8855002601744cb884a802700cc015805d003e000400980cd11ca22bc4a184a71182257c1a8884c8027004c4cb8853025e147a009c057017625cc0378177023e00d417387d300261d7c48c84a10666085a01ac05712e601bc3e8884d064625f416884a7118202a401a406f80de124417387fe80df213403787fc80af00041a1402b8066007c02e815d132e1d0401580b5133e126402b884909de032c1bc830c82bb057424887fe82bb101416880210e61017602e803280df0b440104057802e1cba024c8cb00cd00ce0198081101d00ce411890d0e6d004e0c2801308a9001e072816b097e0dda000c007106e001c0ae800106460b441df87cd00660d1c003804901522072024c32302ba068c024839d00d608dc0d5819d06d21932019c15d0646000416883bf068e001c0d182c9006601bc3ab87070e121f1c02b881712fa036415381890fca12a44c083ef066a017c29a82bb05ee0bd41e7834b0aaa0eb41d3845d087101be024839d00d606ac024815d0346001c019881d01be04ac0cd85af01b21dd2019c32302ba068c024839d00d608dc0cf818703561932003c00102ba0ef40d182c9073a01ac1a380070ee2007c0c882b500de00cc189834b00bd001e000815d071a0b2419182d1000e099c3a383bd071a068c164801f032201bc1d2870306e9099e0ae83470092099c05483bd03460e7403581ab0256066c327426782ba0ef40d18049073a01ac0d5819d06d2193a0aec0490ed2012440889970003099c13788290ee2068c16483bd03220574000806f0666057c189834b06d60e1c413406f8a6214dc29a84a309a601bc4b5806684df1db41dc82670e6e20a40c883bd03460b2410884a9094214d425682df0626152c137834b00be1c521dfc0e50606252c3dd43b9808e0d1e024832c84cf)))) (q (q (ReplayFast.packedGroup 6 0x19e3ca8793016e03ac02780b504661e44021891300ce143c28a874d0ab2131c04380f30812045c3cb878701c605fc06f807b0172064a05bc32306421e8a015c0b7009e1dc407587510eda00ac4b182f90e9504064b1804e81f707e40fb813a808f011c08040f9808e03ea02ac04701f100de01b805480cf0c7403340bb836a02ea036c06d000901060ff80408213017c47e40f3925e0012076c48104f5017e0b3800480470c8c011402d8e9a03440a9402380b6043400d805e800b001401180d902b5008e086805b00d6051a002c0ed028e02d408680ed06ca008c27b849f009a05a44cf84f3118223ec27a852d02ee0cdc0bc817b064605540028145005a045a076c10d128605ba003c05b00861504023810d000e069c0794025821a05f4076833b004903a6086812f1231016e086801b00b6051c09f80e880b7016c184810d132e02d4084878d0932128c4728977025a01fc0c3405b80b6043400d89971202057202dc10d02120b4402d40578352051c0688120809f015c02a4021832e013c01087b880eb01d445540c7802e23f424c84a3096220da03ec2b90ab501a603e8068812701f40634035812600d2042c07d010902de05b8034804701f401141af80fa136a00ac07d0029001e03e8006835701f41cb40ef81de00d20d4c07d05d1069e03e82ac80a301f402841a580fa0ac20d1c07d05b5067e03e890a833b01f411d412b80fa04aa0cdc07d116d04de03e8136825f01f4097419780fa20520c9c563006903d607a8034831f235401a418d85ca00d20c4c07d040d061e29280348303154c01a40f781ee00d20bfc53d006905f603e885c80f701ec01a417b80fa1bd20bcc07d0de501de03b8034807f00fc01a417780fa1e020b9c07d10a905c603e885a82df01f4409416b80fa21620aec07d10a1056e03e881082af01f442b414780fa1df209dc07d035104b603e87d2824301f43a4411f80fa0a5a08dc07d0531046603e8852822b01f40ce410f80fa067a086c07d101d042603e884c820301f40c040fb80fa05ea01bc037006903e603e817e81e701f440040f180fa1ffa076c07d100501d603a803480f301e401a40eb80fa1da2074c07d0ef5039603e877e8087010c01a405b80fa016c44f884e804b01f4401878310ae065406c802481c301f40fc8201053102060408034808301f41038040817300d403e807902b202e206ec07d0335036e03e878481af00d415b87010df226b437f40d58f0e20643c589ad0f11033618480e7063e0332069c33d01a61b7423086d881a7117423686da80b7005c02d4001879a14e429f84c909d600040f7822c808300d40fd820301d60102067c7b5112610f443b40cd8f2a0aac3c84069833604ac2cd404f838607140278068818f064c10e87748187185c32881070aed022e18c803480ff146401a407d80fe00d202cc28f0521015e03e8034807b06440454035807a016402b40038006040401a810f0222159a060c1b90c7d01664cb8058817706f40dc862c817312ec06040558e4e015439e831102e21cda05bc0f111a61534496405580fe0152055c8d90f3902a64b488d8812f1d3419182bc81270bf41054083832e037404140858c1e1adc26586708107084446189988103113418040738b021a74084861880df15c42b6839f0add01b60f688c480d7006c191805e80cf0c0c286851c80bf236416880b509ee141c24f82d5133e00a4159405d8d820bac2c4405b881625e2000c0010349016600087c080af00043a2405580021cb2024c6590ca60bb42ba4045883e0e2a01ec0010f8500ee1398281091500e630a863b021618d2019c34b12a9007605a801c8057102448488d8800b248c15d8004804b10d4192839a80471e04462877e80430f143da40078666001c4dd401590ae0f1c44c401387ae270a008c3ff067d001e0228355128222e41c14005886a0f0c1ca40038202157c00a8590800300e40098003000a001c0c68001028e1cfa003c0050006004c0008011004200ac00388950fe20c8c072816b097e033a003c0130002000c0028011004206340158287004603843a881b100d6019c25484a709a223ec01983230fd6001c072803d00ba0454476819f0162009416d40338002033c3f58437102e1f82015c8650fae0c8c069885e804300043db87a90eb21e3c191805680230014001801300020084015818d01ae004444a881d0646084425388fb120e038c1d44011800200ac0c680670952129c27188fb00660a1c01d80e301e603b408c83630646220c47987250896004201dc00111b608ac490824080670004432899710bd00ae3db87a90f1e0c8c21b818f01b600ac01d83068057036c14385130a2a138c263824107122622010c0050006004c0008021031a035c024802b112a00cc44d402b800200ac03384a711f6230448380e9111a1fa4168887280930004040886480431edc01087a880770b443cd40218f1e071c3d840058042000c00981b1000201ac0028083107200e401d80e5004601240c8884480930be419182bf065e021416781e30cb500ee00087ce807300040018776800f1ea402f87eb05e2220a002c0030042000400981b100d6020c01c806d017202dc02c80550162000401d8049000a02440448007097e160c08b811b01ca0a1438587590fc21fcc168881700b610cc16b848a800f) (ReplayFast.packedGroup 6 0xe40e281c10d3a186432881050006177a008c017006a0004027819710f6225c3dc802300ce006c4b6888900f212940188011127900d61a4803b064a05ca011c017009e21ec0358896802f0004027801700b6063c010802300de00cc246807d032d00ce05382290a85008e0278001002e008402d8193031e083c086811d00f202b41da8033032e12341668023028e068c2488359083e03c407780f50a86115c09140238046013a019c3bb06920c940ab4021809e016c0c7810d0036001401080ad062a0a0c07e803502fe00cc07280d9023100d618a842504fa0f8c0644033821a05fc0b5895302310086027805b032606040ac8281075e04ea00bc3c700ce01e401c806f02ca07140b181c10d3a186432881050bbe000c35380170496218434a823704ba10a434883f303c2124c2ab843b01221a6200bc6190d3a0c6c354848b061e2102001c27904c22182000c04f02be000403c8021000600cc07681930636006403a80c6802b0ebc1c140038002000c24689b700f2057c0278011009a126425184ef002a01bc01a855b002e06ac031819900ad00d60a681a5044a0a0403b8079004e23c401a8019089a0622037c01100e615a40858586802b00543cc88d90f4d005600b82a300c5004605880730226041c30e40038042013c00080790022057c221801500de000c058804d0932128c03e887b112e1ee400d84b080fb021c0df869c80df095c010403b85120d2423386a8802b0084027800100f2004401d803301da064c1d8805b078e005201dc15f009e000403c80110042110c001803b00b6065c0c982c305c100ee02780b1009a126427784a3078e156c05587aa8007000c0398261010e030c0e181968043013c00080790022010401d8227044a007c247800300e6032c0e180c300de0f1406e8175019e00841c7891680df21ec44b89a70f7100ee0af804f00de00ec063879901521e9a037c001008201e4008806f108d0106020873480df013c0a6804702be00540bf8779032e064447a84a50ab224dc4184015832e0ef406d8015132e21f201dc04f0002057c247803b0066064c037819e80eb01f402d406f809e016c040807d0031004636086a30216187a000c04f00021b043518687002201bc03a81b5023a016c0cb8113032606042c48033014a123203ac65d022202dc2f6406f88fa11ac36980ed0dad0046351868704ca1b0400886d30066064c367805b081e05240da865d01ba1b543518125026204a434981d5041a053c26a84950166042c08885890c3e01d42f640118daa1b0434386a30836007c0da865d002205440378055026a02f4041406f8d0e06d432e816d01b9004620d86d50d4600441b28083034a01ba041c12502620f7c3494011808e08940374001809e000434e867b01061a9423c8011003e123c35381b70ca2014c1c7869f026a0372029c87b112e1ee417d86408023000434e804f01061a9423c867b015e1a84008869f00a619440db839102dd014e000804f0d3a020c352867b08f202bc35080110d3e0dcc1188691022a08dc029401186fa0042057c34b074205241b6819300b606dc32882310d22181c2a28523131a0d3c34f8329026a2322041c67b0066064c350805b074206dc32880830d4e03b43548467015e263434f813507020a6a057c4dd0aba09b42158115049a1a52041c0330326016c0db86510d4203740928131026a1a4434f83f5071e0742000c04f00021a0404183b303261a1402d81c30c9602bc06e81c30c9611fc0af8125026204d433b8683041a0fd41b3832b017205040f0838f077a1354345852311be03b420e834d0d1a07c404d8449063e1ea205cc237047208fc33c868b07ee07a2057c19300b6070c32586850d0211fc344836d015e04940988677050e03fa057c0dd0c95020e000868108fe013c0a880330d12020c0cb81c30c9602bc02a80f9021e0d9410c823700a619da057c1970386192c0928131026a19dc341837307be03fc34582370885020e000804f00661a2410981510d0211fc247848d0106070c32582310cee0fb405781030d060dcc157854709ae02e42e58261039e04940f240b9847a03fc1778125034a15fa05bc261022902be216804f031e060418a842502fe01540998129015d020e08e805b02260604052857e8003013c0de8265000a016c0c78193030200cc00f8433010e065c246842d062a10941ce817f000203940b5817101060462043c47f0411007e00f848f032d00ce1bf803280df162417786d280cf0e4c03380c10d45019e0dd81bd0c69010617f847f08e61a9a019c151044e011a00cc04f016a1dc400c876d0ee201ac02740198032236427b849f0f1a1dba00cc0b701d6013c05a879500661e440168233059e0062019c0b701d6013c05a87930f2a019c16780330f2e017c07984c3093a039c47d874d08121e1c06f89a500aa1692019c7950f26013c019874d019a01040bf82c50f3500ce03382cf0f2a1e4c075804f016a00640bf879b00660b1403740198f2a1e4c3c884e5003213f43b088fb134a102406a406f8302063c07182d50525010605a80cd01ce0a4c16a818e806706843ca879b00ce0b3c3c980eb009e035c02084c5097a14d427c84e50f22064c01987988083021c03c879b009e02d4204878701be26944c780b90ec208bc13e8163033e010407d854300dd)) (q (ReplayFast.packedGroup 6 0x4001801b11b2004427b89930e9d001616a800505aa006c001832312ad0016000800f0006002c00e87910f36025c14f881b05820e3401740018006004c075800f000a12fc251855b0982156427780010006236408487968003003c00284bf0946156c0004005800a000c0098001841e000c004806b000100160058003004a0344002400b8026000a002c00f003202d400e875500da1d32001c003000a1e9405a800a800b0054001800502310056001800f004e20d2001c8230036003c001805b028e063c05a80e9066604bc03284a50ab223f40af838b00661624011838f09fe162a001c0291056000c0bf8015005206340048017107100260c98359031e00640048006802f003c1c683bd03260d640c7855b007a028425483330866134400f802102be06840228181002e0a0c13a848a8053003c154805b00521aec3c940298ee20aa4007805b00621fd42ad402780ae009a00bc0171341009602b81448047015c2c0402180ae072200fc05703950006000879c802b000441d401380ae0eaa004c01705ba0164004400f8006003c414864105a220da007c0190f321e9c00e80110ead00260c98359031e008c00b82d907ce0022006c0010f3a1eac008875a80171e4c03687a68013005c16e82948003003c22c80010885001e01580188003000422c800f000e096c12a8259048a0024005800d07fe000c062831b00e20094210891b003d00364ba800d04a201ea005c00f04b209540038459085a074c01d4009801e096412a8459000e06bc01f821f000600341ff8441085a01c2003c0070042002400780dd0006000412d80250b7e17141fb84610b81001e0108009000e013c007845900160ebc40380ed01ba005402a83fb00d200d401b400b801200840058007809e003c219805b000a00e4003817f0ff205c408c80e5032a0e6a005c00f08b2004c00b8047040a10b42208403001603b4004802906620984001804105120122020c08d034a02240a5400b801e116412d82770336002a014c34104c2000c014400981ba000c0048000805300a402086570176193a020c1c5060900a63168625037a189a004c0cb0042003c12a80250802002c11080090085009622c800f088210b401280708043013c0078041005200844d98223000101060238029004207e40ee81930081010e22c8042808f003c22c81828083016c02682ca8043003c22c80130082096c0d7809500f6062c0104041801e116445d804105c1010e0d7809500f501060078459085a01041ea84408083037422c800f035a080422980f700860d7c02d82a5005200de0078459100e03b400182890c4e0e141fd4029801e11640148453035a03dc10081f701f200da014c0290082089c1704041809e00a407c815101ba000c0c9805d0cce195c23586728053116410f80e101f2013a007c04700a21164020800f043e0a140d7804f04a2060402d815f0006072c26684cf00f6128c29585590052014c21f804b00361e62029c05b0ab60e8c1cc87930036012a023c4590082003c10f804f0236011c12881d300a5014622c8041001e087c0d7804f0236011c128818100b6074c0af83c70782000c0288053876e0dfc0694051910e026c3db4047840207dc023400f801e0b1c007834508e611bc369403f844606ba01cc04f00b605fc1928118801f003c22c8001004b098c01f400f8006009401c80530002000c0288459039a088c0d7813d12e201ec004c00f0012027a029c6c10006009401c805300af0a1400040538006116402980850d6e088c0d781050c41014e22c845f0002088c09b81af027a188c08286108073014c01c86710cce11dc22f8657026e19ca01cc04f00be014402e81930072043402b8157024e05f201cc459078e0f040e2889d112a0dec192803902710176027805b078e0f0444a83250cb5014602782cf059a063c02d83c7078221e432087b6804b000c02780dd00a60094166865d031e016c0b1805080a718ac31684730c5d009606e8003009e014c086805b004a197402bc3bb00d605ca029c0dd0006013c0b180510ce2198433382fb0fed01461e383c110150136027805b07920f043fc88750f6622f4442403f8446046a01dc9c1001900e632a800d04a6047a01ac25b023d009e0c882e280470d4c0c94021801e002401f88a50a86026200fc19d039a0f6c03d401d80fe00aa00bc3d9009e005c0fa81ff0a8602d42c24017809e00740fa81ff0a86077c1ec81d9013a009c08e818f07ca007c04080170e361c641de805c803f07f40fa811b000100760fa81ff0a86077c1ec81d9013a009c00e82d10dee227c38b401d823a1bf400e870c802f0b4439186fd09221c32001c003002e01444cb812e802f000c14e805080230be4068810080071dc402780930256014400d81850006050c27988c103d6009c00881f30ee626b40c7876e80230144049807f12fe1d1a001c0510126032c06f877103ce1d1a000c001009e000c36086a30c7e042c089811100be187c2c485ed00f2019c343805b04ca063c01986d3003e11f405f808f0d2e1a4c11c824e80070004027801700220084033800300f2010401c806f02ca07140b0816303821a7430c86510d4e041402985df091e092c430825d00661a5411b86910d36075c13483f303c2104405188b48023005c0008011091605bc001c06700f2) (q (ReplayFast.packedGroup 1 0x1fc00640018002000c009808100310006000800b00310006002808b00160004007800300121d343c8802d0f36018417c829f058200941c6825e8013) (ReplayFast.packedGroup 0 0x9e002c0008019000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13029 : (runProg 6 (evenMask 217) (s13029,get4 s13029 0) p13029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u100 := (R u104 (R u102 (R u72 Z2050 72) 102) 104)
  have u112 := (R u104 (R u102 (R u72 Z2052 72) 102) 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s13029 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7509 u118 118),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z1387 91),(R u121 Z2978 121),(R Z5177 u112 112)⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R (R Z7784 u110 110) u118 118),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,(R u91 Z1597 91),Z3291,(R (R (R Z5544 u36 36) u100 100) u112 112)⟩,⟨(R u16 Z778 16),Z2348,Z3661,(R Z6084 u70 70)⟩,⟨Z1040,Z2688,(R (R Z5002 u36 36) u100 100),(R (R Z6979 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z7588 u21 21) u85 85) u98 98),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z1426 91),Z3100,(R Z5308 u120 120)⟩,⟨(R u74 Z511 74),(R (R Z1733 u36 36) u38 38),Z3372,(R (R Z5712 u36 36) u100 100)⟩,⟨(R u65 Z872 65),(R u44 (R u16 Z2442 16) 44),Z3780,(R Z6580 u110 110)⟩,⟨Z1148,Z2813,(R (R Z5078 u36 36) u100 100),(R (R Z7006 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7626 u21 21) u85 85),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1524,(R (R Z3205 u110 110) u118 118),(R (R Z5379 u36 36) u100 100)⟩,⟨(R Z665 u69 69),(R u37 Z1970 37),Z3471,(R (R (R (R Z5770 u36 36) u100 100) u112 112) u120 120)⟩,⟨Z932,(R Z2589 u118 118),Z3837,(R Z6823 u110 110)⟩,⟨Z1214,Z2868,Z5099,(R (R (R Z7097 u21 21) u85 85) u98 98)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z7718 u110 110),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1546,Z3269,(R Z5477 u120 120)⟩,⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R Z2220 u108 108),Z3589,Z5805⟩,⟨Z995,Z2644,Z4906,(R (R Z6949 u70 70) u98 98)⟩,⟨Z1329,(R u121 Z2939 121),(R Z5141 u112 112),(R Z7360 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7555 u110 110),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1391 91),(R u121 Z2982 121),Z5184⟩,⟨⟨(R u74 Z486 74),(R Z7795 u118 118),(R u74 Z486 74),(R u74 Z486 74)⟩,(R u16 Z1626 16),(R (R Z3311 u112 112) u120 120),(R (R Z5548 u36 36) u100 100)⟩,⟨(R u16 Z784 16),Z2382,Z3729,(R Z6283 u118 118)⟩,⟨Z1107,(R (R Z2698 u100 100) u120 120),(R (R (R Z5017 u36 36) u100 100) u120 120),(R Z6983 u70 70)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z7594 u21 21) u85 85) u98 98) u118 118),Z88,Z88⟩,(R u91 Z1430 91),(R u57 Z3112 57),(R (R Z5317 u36 36) u100 100)⟩,⟨(R u91 Z550 91),Z1765,Z3378,(R (R Z5716 u36 36) u100 100)⟩,⟨Z910,Z2488,Z3810,(R Z6720 u70 70)⟩,⟨(R Z1196 u85 85),Z2830,(R Z5084 u120 120),(R (R Z7025 u70 70) u110 110)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z7640 u118 118),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,Z1533,Z3233,Z5420⟩,⟨(R (R Z670 u69 69) u109 109),(R u37 Z1974 37),Z3536,(R (R Z5774 u36 36) u100 100)⟩,⟨(R u27 Z954 27),(R (R Z2593 u98 98) u118 118),Z3860,(R Z6920 u70 70)⟩,⟨(R Z1225 u8 8),Z2877,Z5104,(R (R (R Z7322 u21 21) u85 85) u98 98)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z7754 u98 98) u110 110),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u27 Z1565 27),Z3273,(R Z5491 u112 112)⟩,⟨(R u16 Z733 16),(R u44 Z2235 44),Z3616,(R (R Z5849 u112 112) u120 120)⟩,⟨Z1009,Z2649,(R (R Z4927 u36 36) u100 100),(R (R (R Z6959 u21 21) u70 70) u85 85)⟩,⟨(R u74 Z1347 74),(R u57 Z2948 57),(R (R (R Z5150 u36 36) u100 100) u112 112),(R (R Z7385 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z7572 u21 21) u85 85) u110 110),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z1399 27),(R u57 (R u27 Z3015 27) 57),(R Z5189 u120 120)⟩,⟨⟨(R u74 Z498 74),(R Z7838 u110 110),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1645,Z3322,(R (R Z5598 u36 36) u100 100)⟩,⟨(R u16 Z793 16),Z2401,Z3746,(R (R (R Z6410 u21 21) u85 85) u98 98)⟩,⟨Z1111,Z2766,Z5062,(R (R Z6992 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7604 u21 21) u85 85),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1494 u85 85),(R u121 Z3144 121),(R (R Z5330 u36 36) u100 100)⟩,⟨Z565,(R (R (R Z1812 u97 97) u100 100) u103 103),Z3386,(R Z5736 u112 112)⟩,⟨Z920,(R u121 Z2529 121),Z3820,Z6794⟩,⟨Z1201,(R (R (R Z2853 u103 103) u117 117) u120 120),Z5090,(R Z7029 u70 70)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z7673 u110 110),(R u72 Z172 72),(R u72 Z172 72)⟩,Z1537,Z3257,(R (R Z5454 u36 36) u100 100)⟩,⟨(R u16 Z675 16),(R u44 Z2128 44),Z3550,(R (R Z5780 u36 36) u100 100)⟩,⟨(R u91 Z971 91),Z2618,Z3873,(R (R Z6926 u70 70) u110 110)⟩,⟨(R u72 Z1241 72),(R u121 Z2930 121),(R Z5111 u120 120),Z7334⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z7760 u98 98) u118 118),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u91 Z1580 91),Z3277,(R Z5504 u120 120)⟩,⟨Z765,(R u44 (R Z2245 u36 36) 44),Z3635,(R (R (R Z6050 u21 21) u70 70) u85 85)⟩,⟨Z1028,Z2656,Z4951,(R (R (R (R Z6965 u21 21) u70 70) u85 85) u110 110)⟩,⟨(R u27 Z1371 27),(R u57 Z2952 57),(R (R Z5155 u36 36) u100 100),(R Z7395 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7583 u21 21) u85 85),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z1422 91),(R u121 (R u91 Z3041 91) 121),(R (R Z5258 u36 36) u100 100)⟩,⟨⟨(R u74 Z507 74),(R Z7842 u110 110),(R u74 Z507 74),(R u74 Z507 74)⟩,(R Z1657 u80 80),Z3352,(R (R Z5708 u36 36) u100 100)⟩,⟨(R u16 (R Z801 u8 8) 16),(R (R (R Z2430 u103 103) u109 109) u112 112),Z3754,(R (R Z6558 u98 98) u118 118)⟩,⟨Z1132,(R Z2777 u38 38),Z5072,(R (R (R Z6998 u70 70) u98 98) u118 118)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z7621 u21 21) u85 85) u110 110),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1501,Z3180,(R Z5366 u112 112)⟩,⟨(R u74 Z605 74),(R u37 Z1879 37),Z3443,(R Z5749 u120 120)⟩,⟨Z927,Z2557,Z3826,(R (R (R Z6812 u21 21) u85 85) u110 110)⟩,⟨Z1206,Z2860,(R Z5095 u112 112),(R (R Z7035 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z7678,(R u72 Z184 72),(R u72 Z184 72)⟩,Z1541,Z3264,Z5461⟩,⟨(R u16 Z686 16),Z2207,Z3568,(R (R Z5786 u36 36) u100 100)⟩,⟨(R u91 Z980 91),Z2630,Z3880,(R Z6930 u70 70)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u121 Z2934 121),(R Z5131 u112 112),(R (R Z7356 u98 98) u110 110)⟩⟩,⟨⟨⟨(R u72 Z334 72),(R (R Z7766 u98 98) u118 118),(R u72 Z334 72),(R u72 Z334 72)⟩,(R u91 Z1590 91),Z3281,(R (R Z5522 u36 36) u100 100)⟩,⟨(R Z771 u80 80),(R u37 Z2285 37),Z3642,(R (R Z6064 u70 70) u98 98)⟩,⟨Z1035,Z2665,Z4957,(R (R (R Z6970 u21 21) u70 70) u85 85)⟩,⟨(R u91 Z1380 91),(R u121 Z2974 121),Z5171,(R (R Z7497 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z7510,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z1388 91),(R u121 Z2979 121),(R Z5179 u120 120)⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u80 80),(R Z7785 u110 110),(R (R u72 (R Z400 u70 70) 72) u80 80),(R (R u72 (R Z400 u70 70) 72) u80 80)⟩,(R u91 Z1598 91),Z3294,(R (R Z5545 u36 36) u100 100)⟩,⟨(R u16 Z780 16),(R Z2351 u38 38),Z3663,(R (R Z6241 u21 21) u85 85)⟩,⟨Z1041,(R (R Z2694 u100 100) u120 120),(R Z5005 u112 112),(R Z6980 u70 70)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R (R Z7591 u21 21) u85 85) u98 98) u110 110),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u91 Z1427 91),(R Z3101 u108 108),(R Z5309 u120 120)⟩,⟨(R u27 Z531 27),(R (R Z1734 u36 36) u38 38),Z3373,(R (R (R Z5713 u36 36) u100 100) u120 120)⟩,⟨(R Z878 u85 85),(R u44 (R u16 Z2448 16) 44),Z3784,(R (R Z6662 u110 110) u118 118)⟩,⟨Z1158,Z2815,Z5079,(R (R Z7022 u70 70) u110 110)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z7627 u21 21) u85 85) u118 118),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1527,(R (R Z3208 u110 110) u118 118),(R Z5383 u112 112)⟩,⟨(R (R Z666 u69 69) u109 109),(R u37 Z1971 37),Z3472,(R (R (R Z5771 u36 36) u100 100) u112 112)⟩,⟨Z934,(R (R Z2590 u98 98) u118 118),Z3854,(R Z6843 u98 98)⟩,⟨Z1216,Z2870,Z5100,(R (R (R Z7101 u21 21) u85 85) u110 110)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z7720 u110 110) u118 118),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1553,Z3270,Z5478⟩,⟨Z724,(R Z2221 u108 108),Z3603,(R Z5841 u112 112)⟩,⟨Z1001,Z2646,Z4910,(R (R Z6956 u70 70) u118 118)⟩,⟨(R Z1330 u10 10),(R u121 Z2940 121),(R Z5144 u120 120),(R Z7361 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7564 u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1393 91),(R u57 (R u27 Z3003 27) 57),Z5186⟩,⟨⟨(R u74 Z488 74),(R (R Z7834 u110 110) u118 118),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1628,(R (R Z3314 u112 112) u120 120),(R (R Z5549 u36 36) u100 100)⟩,⟨(R u16 Z787 16),Z2388,Z3742,Z6286⟩,⟨Z1108,(R (R Z2699 u100 100) u120 120),(R (R Z5019 u36 36) u100 100),(R (R Z6986 u70 70) u110 110)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z7599 u21 21) u85 85) u110 110),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1447,(R u57 Z3118 57),(R Z5320 u112 112)⟩,⟨(R u91 Z554 91),(R Z1787 u36 36),Z3380,(R Z5721 u120 120)⟩,⟨Z911,(R u57 Z2490 57),Z3811,(R Z6726 u70 70)⟩,⟨(R Z1197 u85 85),Z2831,Z5085,(R (R Z7026 u70 70) u110 110)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z7649 u98 98) u118 118),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1534,Z3236,(R (R Z5421 u36 36) u100 100)⟩,⟨Z671,(R u121 Z2093 121),Z3545,(R (R (R Z5775 u36 36) u100 100) u120 120)⟩,⟨(R u91 Z964 91),Z2594,Z3861,(R Z6921 u70 70)⟩,⟨(R Z1227 u8 8),Z2881,(R (R Z5105 u36 36) u100 100),(R (R (R Z7326 u21 21) u85 85) u110 110)⟩⟩,⟨⟨⟨Z300,(R (R (R Z7756 u98 98) u110 110) u118 118),Z300,Z300⟩,(R u27 Z1566 27),Z3274,(R Z5492 u112 112)⟩,⟨Z761,(R u44 Z2236 44),Z3619,(R Z5850 u112 112)⟩,⟨Z1018,Z2651,(R Z4930 u112 112),(R (R (R Z6960 u21 21) u70 70) u85 85)⟩,⟨(R u74 Z1350 74),(R u57 Z2949 57),(R (R Z5151 u36 36) u100 100),(R Z7386 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z7575 u21 21) u85 85) u118 118),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z1401 27),(R u121 (R u91 Z3029 91) 121),Z5191⟩,⟨⟨(R u74 Z499 74),(R Z7839 u110 110),(R u74 Z499 74),(R u74 Z499 74)⟩,Z1647,Z3339,(R (R (R Z5613 u36 36) u100 100) u120 120)⟩,⟨(R u16 Z796 16),Z2404,Z3747,(R (R Z6436 u21 21) u85 85)⟩,⟨Z1112,Z2771,Z5065,(R (R (R Z6995 u70 70) u98 98) u110 110)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z7618 u21 21) u85 85) u110 110),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1495 u85 85),Z3158,(R Z5333 u112 112)⟩,⟨(R u16 Z570 16),(R (R (R Z1813 u97 97) u100 100) u103 103),Z3388,(R Z5737 u112 112)⟩,⟨Z921,Z2541,Z3823,(R (R Z6806 u21 21) u85 85)⟩,⟨Z1202,(R (R (R Z2855 u103 103) u117 117) u120 120),Z5091,(R Z7032 u70 70)⟩⟩,⟨⟨⟨Z175,(R Z7674 u110 110),Z175,Z175⟩,Z1538,Z3258,Z5455⟩,⟨Z680,(R (R (R Z2164 u98 98) u108 108) u110 110),Z3551,(R (R (R Z5783 u36 36) u100 100) u120 120)⟩,⟨(R u91 Z973 91),Z2623,Z3875,(R Z6927 u70 70)⟩,⟨(R u72 Z1244 72),(R u121 Z2931 121),Z5112,(R Z7337 u110 110)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z7761 u98 98),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u91 Z1584 91),Z3278,(R Z5505 u120 120)⟩,⟨Z766,(R u37 Z2278 37),Z3637,(R Z6053 u70 70)⟩,⟨Z1029,Z2658,Z4952,(R (R (R Z6966 u21 21) u70 70) u85 85)⟩,⟨(R u27 Z1377 27),(R u57 Z2953 57),(R Z5158 u112 112),Z7397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7584 u21 21) u85 85),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z1423 91),Z3052,(R Z5261 u112 112)⟩,⟨⟨(R u74 Z508 74),(R Z7846 u118 118),(R u74 Z508 74),(R u74 Z508 74)⟩,(R Z1658 u80 80),Z3353,(R (R Z5709 u36 36) u100 100)⟩,⟨(R u16 (R Z803 u8 8) 16),(R (R (R Z2432 u103 103) u109 109) u112 112),Z3756,(R Z6562 u98 98)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R Z2778 u38 38),Z5073,(R (R Z6999 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z7622 u21 21) u85 85) u110 110),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1509,Z3181,(R (R (R Z5375 u36 36) u100 100) u112 112)⟩,⟨(R (R Z616 u80 80) u108 108),(R u37 Z1885 37),Z3446,Z5751⟩,⟨Z929,Z2560,Z3829,(R (R Z6814 u21 21) u85 85)⟩,⟨Z1208,Z2861,Z5096,(R Z7036 u70 70)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z7682 u118 118),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1542,Z3265,(R (R (R Z5466 u36 36) u100 100) u112 112)⟩,⟨(R u16 Z687 16),Z2211,Z3570,(R (R Z5787 u36 36) u100 100)⟩,⟨(R u91 Z982 91),Z2632,Z3881,(R Z6931 u70 70)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u121 Z2935 121),(R Z5134 u120 120),(R Z7357 u98 98)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z7767 u98 98) u118 118),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,(R u91 Z1591 91),Z3282,(R (R Z5532 u36 36) u100 100)⟩,⟨(R Z772 u80 80),Z2341,Z3644,(R Z6068 u70 70)⟩,⟨Z1036,Z2675,(R Z4959 u112 112),(R Z6973 u70 70)⟩,⟨(R u91 Z1381 91),(R u121 Z2975 121),(R Z5172 u112 112),(R (R (R Z7498 u21 21) u85 85) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7519 u118 118),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1389 91),(R u121 Z2980 121),Z5181⟩,⟨⟨Z406,Z7792,Z406,Z406⟩,Z1606,Z3297,(R (R Z5546 u36 36) u100 100)⟩,⟨(R u16 Z781 16),(R Z2353 u38 38),Z3670,(R Z6254 u98 98)⟩,⟨Z1095,(R Z2695 u120 120),(R (R Z5012 u36 36) u100 100),(R Z6981 u70 70)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z7592 u21 21) u85 85) u98 98),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z1428 91),(R Z3102 u108 108),Z5313⟩,⟨(R u91 Z544 91),(R (R Z1735 u36 36) u38 38),Z3375,(R (R Z5714 u36 36) u100 100)⟩,⟨Z883,(R u16 Z2451 16),Z3786,(R Z6666 u110 110)⟩,⟨Z1173,Z2827,(R Z5081 u112 112),(R (R Z7023 u70 70) u110 110)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7630 u21 21) u85 85) u118 118),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1530,(R (R Z3209 u110 110) u118 118),Z5388⟩,⟨(R (R Z668 u69 69) u109 109),(R u37 Z1972 37),Z3473,(R (R (R Z5772 u36 36) u100 100) u112 112)⟩,⟨Z935,(R Z2591 u98 98),Z3858,(R (R (R Z6888 u21 21) u70 70) u85 85)⟩,⟨Z1219,Z2872,Z5101,(R Z7139 u110 110)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z7721 u110 110),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u27 Z1558 27),Z3271,Z5479⟩,⟨(R u16 Z726 16),(R u44 Z2224 44),Z3613,(R (R Z5847 u112 112) u120 120)⟩,⟨Z1006,Z2647,(R Z4914 u112 112),(R Z6957 u70 70)⟩,⟨(R Z1331 u10 10),(R u121 Z2944 121),Z5145,(R Z7367 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7567 u21 21) u85 85),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z1395 27),(R u57 (R u27 Z3012 27) 57),(R Z5187 u120 120)⟩,⟨⟨(R u74 Z496 74),(R Z7835 u110 110),(R u74 Z496 74),(R u74 Z496 74)⟩,Z1634,(R (R Z3315 u112 112) u120 120),(R (R Z5550 u36 36) u100 100)⟩,⟨(R u16 Z789 16),Z2389,Z3743,(R Z6378 u110 110)⟩,⟨Z1109,(R u37 Z2703 37),Z5057,(R (R Z6989 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7600 u21 21) u85 85),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1469 u21 21),(R u121 Z3132 121),(R Z5323 u120 120)⟩,⟨(R u91 Z557 91),(R Z1788 u36 36),Z3382,(R (R Z5734 u112 112) u120 120)⟩,⟨Z914,(R u121 Z2516 121),Z3816,(R (R Z6735 u21 21) u85 85)⟩,⟨(R Z1198 u85 85),Z2832,Z5086,(R Z7027 u70 70)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z7654 u110 110),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,Z1535,Z3245,(R Z5424 u112 112)⟩,⟨(R u16 Z673 16),(R u121 Z2106 121),Z3546,(R (R Z5776 u36 36) u100 100)⟩,⟨(R u91 Z967 91),Z2615,Z3866,(R (R Z6922 u70 70) u98 98)⟩,⟨(R u72 Z1235 72),(R Z2884 u40 40),(R Z5108 u112 112),(R (R (R Z7329 u21 21) u85 85) u118 118)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z7757 u98 98) u110 110),(R Z321 u8 8),(R Z321 u8 8)⟩,(R u27 Z1571 27),Z3275,(R Z5493 u112 112)⟩,⟨Z763,(R u44 Z2239 44),Z3632,(R Z5851 u112 112)⟩,⟨Z1019,Z2652,Z4947,(R (R (R (R Z6961 u21 21) u70 70) u85 85) u98 98)⟩,⟨Z1355,(R u57 Z2950 57),(R (R (R Z5153 u36 36) u100 100) u120 120),Z7388⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z7577 u21 21) u85 85),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u27 Z1403 27),(R u121 (R u91 Z3038 91) 121),(R (R Z5198 u36 36) u100 100)⟩,⟨⟨(R u74 Z501 74),(R (R Z7840 u110 110) u118 118),(R u74 Z501 74),(R u74 Z501 74)⟩,(R Z1653 u80 80),Z3341,(R (R Z5653 u36 36) u100 100)⟩,⟨(R u16 (R Z798 u8 8) 16),Z2427,Z3749,(R Z6533 u98 98)⟩,⟨Z1114,(R Z2774 u38 38),(R Z5066 u112 112),(R (R Z6996 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z7619 u21 21) u85 85) u110 110),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1496,Z3172,(R (R Z5363 u36 36) u100 100)⟩,⟨(R u44 (R u16 Z583 16) 44),(R (R (R Z1814 u97 97) u100 100) u103 103),Z3390,(R Z5747 u120 120)⟩,⟨Z922,Z2551,Z3824,(R (R Z6807 u21 21) u85 85)⟩,⟨Z1203,(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R Z5092 u36 36) u100 100),(R Z7033 u70 70)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z7675 u110 110) u118 118),(R u72 Z178 72),(R u72 Z178 72)⟩,Z1539,Z3259,(R Z5457 u112 112)⟩,⟨Z681,Z2170,Z3563,(R (R (R Z5784 u36 36) u100 100) u120 120)⟩,⟨(R u91 Z977 91),Z2626,Z3876,(R Z6928 u70 70)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u121 Z2932 121),Z5113,(R Z7347 u110 110)⟩⟩,⟨⟨⟨(R u72 Z331 72),(R Z7764 u98 98),(R u72 Z331 72),(R u72 Z331 72)⟩,(R u91 Z1585 91),Z3279,Z5507⟩,⟨Z768,(R u37 Z2281 37),Z3639,(R Z6055 u70 70)⟩,⟨Z1030,Z2660,Z4955,(R (R (R (R Z6968 u21 21) u70 70) u85 85) u118 118)⟩,⟨(R u91 Z1378 91),(R u57 Z2955 57),Z5159,(R (R Z7489 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z7585 u21 21) u85 85) u118 118),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1424 91),Z3074,(R (R (R Z5270 u36 36) u100 100) u112 112)⟩,⟨⟨(R u74 Z509 74),(R Z7849 u118 118),(R u74 Z509 74),(R u74 Z509 74)⟩,(R u37 (R u1 Z1666 1) 37),Z3355,(R (R (R Z5710 u36 36) u100 100) u112 112)⟩,⟨(R u65 Z859 65),(R u44 Z2436 44),Z3757,(R Z6577 u110 110)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z2806,Z5074,(R (R Z7000 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7623 u21 21) u85 85),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1512,Z3188,(R (R Z5376 u36 36) u100 100)⟩,⟨Z640,(R (R u37 Z1888 37) u38 38),Z3469,(R (R (R Z5754 u36 36) u100 100) u112 112)⟩,⟨Z930,Z2563,Z3830,(R (R (R Z6815 u21 21) u85 85) u118 118)⟩,⟨Z1210,Z2863,Z5097,(R (R Z7082 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z7685 u118 118),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1543,Z3266,(R (R (R Z5469 u36 36) u100 100) u120 120)⟩,⟨Z691,Z2214,Z3572,(R (R Z5788 u36 36) u100 100)⟩,⟨Z985,Z2639,Z3884,(R (R (R Z6946 u21 21) u70 70) u85 85)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u121 Z2936 121),Z5135,(R Z7358 u98 98)⟩⟩,⟨⟨⟨(R u104 (R u72 Z386 72) 104),(R Z7768 u98 98),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,(R u91 Z1592 91),Z3283,Z5533⟩,⟨(R Z773 u80 80),Z2342,Z3647,(R (R Z6078 u70 70) u110 110)⟩,⟨Z1037,Z2677,Z4963,(R (R Z6976 u70 70) u110 110)⟩,⟨(R u91 Z1383 91),(R u121 Z2976 121),(R (R Z5174 u112 112) u120 120),Z7503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7554 u110 110) u118 118),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u91 Z1390 91),(R u121 Z2981 121),(R Z5183 u120 120)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z7794 u118 118),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u16 Z1620 16),Z3303,(R (R (R Z5547 u36 36) u100 100) u120 120)⟩,⟨(R u16 Z783 16),(R Z2355 u38 38),Z3726,(R Z6281 u118 118)⟩,⟨Z1106,(R (R Z2696 u100 100) u120 120),(R (R (R Z5014 u36 36) u100 100) u112 112),(R (R Z6982 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R (R Z7593 u21 21) u85 85) u98 98),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u91 Z1429 91),(R u57 Z3106 57),Z5316⟩,⟨(R u91 Z548 91),(R Z1737 u38 38),Z3376,(R (R Z5715 u36 36) u100 100)⟩,⟨Z896,(R u44 (R u16 Z2454 16) 44),Z3789,(R (R (R Z6718 u21 21) u70 70) u85 85)⟩,⟨(R Z1195 u85 85),Z2829,Z5083,(R (R (R Z7024 u70 70) u110 110) u118 118)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7631 u21 21) u85 85) u118 118),Z141,Z141⟩,Z1531,(R (R Z3210 u110 110) u118 118),(R Z5401 u112 112)⟩,⟨(R (R Z669 u69 69) u109 109),(R u37 Z1973 37),Z3475,(R (R (R Z5773 u36 36) u100 100) u112 112)⟩,⟨(R u27 Z945 27),(R (R Z2592 u98 98) u118 118),Z3859,(R (R (R Z6919 u21 21) u70 70) u85 85)⟩,⟨(R Z1224 u8 8),Z2874,Z5103,(R Z7317 u118 118)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z7735 u98 98) u110 110),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u27 Z1559 27),Z3272,(R (R Z5490 u112 112) u120 120)⟩,⟨(R u16 Z728 16),(R u44 Z2227 44),Z3614,(R (R Z5848 u112 112) u120 120)⟩,⟨Z1008,Z2648,Z4926,(R Z6958 u70 70)⟩,⟨(R u74 Z1345 74),(R u121 Z2945 121),(R (R Z5148 u36 36) u100 100),(R Z7384 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7568 u21 21) u85 85) u98 98),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z1398 27),(R u57 (R u27 Z3014 27) 57),(R Z5188 u120 120)⟩,⟨⟨(R u74 Z497 74),(R (R Z7837 u110 110) u118 118),(R u74 Z497 74),(R u74 Z497 74)⟩,Z1636,(R (R Z3316 u112 112) u120 120),(R Z5552 u112 112)⟩,⟨(R u16 Z790 16),Z2392,Z3745,(R (R Z6402 u21 21) u85 85)⟩,⟨Z1110,Z2764,Z5058,(R Z6990 u70 70)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z7602 u21 21) u85 85) u118 118),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1476,(R u121 Z3138 121),Z5325⟩,⟨(R u91 Z558 91),Z1811,Z3384,(R Z5735 u112 112)⟩,⟨Z918,(R u121 Z2523 121),Z3817,(R (R Z6793 u21 21) u85 85)⟩,⟨Z1199,Z2850,Z5088,(R (R Z7028 u70 70) u118 118)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z7655,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,Z1536,Z3247,(R Z5427 u120 120)⟩,⟨(R u16 Z674 16),Z2117,Z3547,(R (R (R Z5779 u36 36) u100 100) u120 120)⟩,⟨(R u91 Z970 91),Z2616,Z3868,(R Z6923 u70 70)⟩,⟨(R u72 Z1239 72),(R u57 Z2929 57),Z5109,(R (R Z7330 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z7759 u98 98),(R Z322 u8 8),(R Z322 u8 8)⟩,(R u27 Z1572 27),Z3276,(R Z5503 u120 120)⟩,⟨Z764,(R u44 Z2242 44),Z3633,(R Z5870 u120 120)⟩,⟨Z1025,Z2654,(R Z4948 u120 120),(R (R (R Z6962 u21 21) u70 70) u85 85)⟩,⟨(R u27 Z1364 27),(R u57 Z2951 57),(R (R Z5154 u36 36) u100 100),(R Z7389 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z7582 u21 21) u85 85) u110 110),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u91 Z1421 91),(R u121 (R u91 Z3040 91) 121),(R (R Z5212 u36 36) u100 100)⟩,⟨⟨(R u74 Z506 74),(R (R Z7841 u110 110) u118 118),(R u74 Z506 74),(R u74 Z506 74)⟩,(R Z1656 u80 80),Z3351,(R (R (R Z5668 u36 36) u100 100) u120 120)⟩,⟨(R u16 (R Z799 u8 8) 16),(R (R (R Z2429 u103 103) u109 109) u112 112),Z3750,(R Z6534 u98 98)⟩,⟨Z1115,(R Z2776 u38 38),(R Z5069 u120 120),(R (R Z6997 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z7620 u21 21) u85 85) u110 110) u118 118),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1500,Z3178,Z5364⟩,⟨(R u74 Z593 74),(R (R Z1817 u97 97) u103 103),Z3441,(R Z5748 u120 120)⟩,⟨Z924,Z2553,Z3825,(R (R (R Z6808 u21 21) u85 85) u98 98)⟩,⟨Z1205,(R (R Z2857 u103 103) u120 120),Z5093,(R (R Z7034 u70 70) u118 118)⟩⟩,⟨⟨⟨Z181,(R Z7676 u110 110),Z181,Z181⟩,Z1540,Z3263,(R Z5460 u120 120)⟩,⟨(R u16 Z685 16),(R u44 Z2175 44),Z3564,(R (R (R Z5785 u36 36) u100 100) u120 120)⟩,⟨(R u91 Z979 91),Z2627,Z3879,(R (R Z6929 u70 70) u118 118)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u121 Z2933 121),(R (R Z5128 u36 36) u100 100),Z7351⟩⟩,⟨⟨⟨(R u72 Z332 72),(R Z7765 u98 98),(R u72 Z332 72),(R u72 Z332 72)⟩,(R u91 Z1586 91),Z3280,(R (R Z5511 u36 36) u100 100)⟩,⟨Z770,(R u37 Z2284 37),Z3641,(R (R Z6062 u70 70) u98 98)⟩,⟨Z1031,Z2662,(R (R Z4956 u36 36) u100 100),(R (R (R Z6969 u21 21) u70 70) u85 85)⟩,⟨(R u91 Z1379 91),(R u121 Z2973 121),(R Z5165 u112 112),(R (R (R Z7495 u21 21) u85 85) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7587 u21 21) u85 85),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z1425 91),Z3096,(R (R (R Z5273 u36 36) u100 100) u120 120)⟩,⟨(R u74 Z510 74),(R u37 (R u1 Z1672 1) 37),Z3359,(R (R Z5711 u36 36) u100 100)⟩,⟨(R u65 Z866 65),(R u16 Z2439 16),Z3776,(R Z6579 u110 110)⟩,⟨(R (R Z1147 u70 70) u118 118),Z2811,Z5077,(R (R Z7003 u70 70) u110 110)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z7624 u21 21) u85 85) u118 118),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1513,Z3197,(R (R (R Z5378 u36 36) u100 100) u120 120)⟩,⟨Z647,(R u37 Z1969 37),Z3470,(R (R Z5759 u36 36) u100 100)⟩,⟨Z931,(R (R Z2588 u98 98) u118 118),Z3832,(R (R Z6816 u21 21) u85 85)⟩,⟨Z1212,Z2866,(R Z5098 u120 120),(R (R Z7096 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z7695 u98 98),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1544,Z3267,(R Z5474 u112 112)⟩,⟨(R u74 Z703 74),(R Z2219 u108 108),Z3577,(R Z5796 u112 112)⟩,⟨Z989,Z2642,Z4904,(R Z6948 u70 70)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u121 Z2937 121),(R (R Z5138 u36 36) u100 100),(R (R Z7359 u98 98) u118 118)⟩⟩,⟨⟨⟨(R u104 (R u72 Z389 72) 104),(R Z7782 u110 110),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,(R u91 Z1596 91),Z3284,(R Z5535 u112 112)⟩,⟨(R Z774 u80 80),Z2345,Z3651,(R (R Z6080 u70 70) u110 110)⟩,⟨Z1038,Z2682,(R (R Z4969 u36 36) u100 100),(R Z6978 u70 70)⟩,⟨(R u91 Z1385 91),(R u121 Z2977 121),(R Z5175 u112 112),(R Z7506 u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13029 ok13029)
