import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s22055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014320159031342) (lf 57349) (lf 57349)) (node (lf 3825639461) (lf 120954265763872) (lf 3825639461) (lf 3825639461)) (node (lf 69825498701911) (lf 846766893925957664) (lf 69825498701911) (lf 69825498701911)) (lf 139104127525053)) (node (node (lf 5704687645) (lf 136352529055856) (lf 5704687645) (lf 5704687645)) (node (lf 68723839311917) (lf 120952453333000) (lf 68723839311917) (lf 68723839311917)) (node (lf 1062977070778040484) (lf 1153011673150816292) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3326217)) (node (node (lf 18144022454295) (lf 8265006123018195828766) (lf 18144022454295) (lf 18144022454295)) (node (lf 12027736546106338197510) (lf 1153049056546455560) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127590605) (lf 1062977062656868420) (lf 139104127590605) (lf 139104127590605)) (lf 3293511)) (node (node (lf 57728185999397) (lf 9150593984532266614870) (lf 57728185999397) (lf 57728185999397)) (node (lf 134155184283858) (lf 1062958370958917646) (lf 134155184283858) (lf 134155184283858)) (lf 16980549861) (lf 3309953))) (node (node (node (lf 1335431) (lf 1116999922454822970) (lf 1335431) (lf 1335431)) (node (lf 2023609) (lf 12013142084) (lf 2023609) (lf 2023609)) (node (lf 1843297) (lf 999902477677985824) (lf 1843297) (lf 1843297)) (lf 9445881521099733975230)) (node (node (lf 14429642887) (lf 7822194189957278826520) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472861) (lf 1153011673150554120) (lf 139101174472861) (lf 139101174472861)) (node (lf 9076870067985174806694) (lf 8781695104366632828964) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293467)) (node (node (lf 53328528793625) (lf 9371756731943835041836) (lf 53328528793625) (lf 53328528793625)) (node (lf 1695949) (lf 103358119804942) (lf 1695949) (lf 1695949)) (node (lf 110620845065368920025317422) (lf 999920069864292432) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3473755)) (node (node (lf 90068884532266470469812234) (lf 4563820552) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5839167513) (lf 1153043558988234766) (lf 5839167513) (lf 5839167513)) (lf 141303956283625) (lf 1135014318682636312))) (node (node (node (lf 1543577607) (lf 125357748936804) (lf 1543577607) (lf 1543577607)) (node (lf 8120639513) (lf 2147598344) (lf 8120639513) (lf 8120639513)) (node (lf 8657838161) (lf 127550328799264) (lf 8657838161) (lf 8657838161)) (lf 70926889394241)) (node (node (lf 32437673631771) (lf 109961364242456) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 1071960072789655560) (lf 4228243487) (lf 4228243487)) (node (lf 136904835915977) (lf 1062970465587003434) (lf 136904835915977) (lf 136904835915977)) (lf 3457321)) (node (node (lf 55528088969251) (lf 7822284277342989189172) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449747535) (lf 1044925280483049486) (lf 7449747535) (lf 7449747535)) (node (lf 62129722695761) (lf 8707908158857985982556) (lf 62129722695761) (lf 62129722695761)) (lf 3309929)) (node (node (lf 15906349229) (lf 103358119960590) (lf 15906349229) (lf 15906349229)) (node (lf 6376087635) (lf 1153006175592464410) (lf 6376087635) (lf 6376087635)) (lf 16980598971) (lf 878300893987373086))) (node (node (node (lf 1286277) (lf 123152819290123) (lf 1286277) (lf 1286277)) (node (lf 1126004373065261234) (lf 846761396367736840) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 59930162520133) (lf 1071986461069115424) (lf 59930162520133) (lf 59930162520133)) (lf 1157564759124410560)) (node (node (lf 2214830107) (lf 9371657643955939688476) (lf 2214830107) (lf 2214830107)) (node (lf 11806492703664705601592) (lf 1153030364848504840) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040960235) (lf 1071965570347876420) (lf 16040960235) (lf 16040960235)) (lf 3195197)) (node (node (lf 6641602578041397330052) (lf 1008922878186094676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 184725470445649) (lf 999902477677985806) (lf 184725470445649) (lf 184725470445649)) (lf 1859763) (lf 3408249)) (node (node (lf 1433769) (lf 127555362160654) (lf 1433769) (lf 1433769)) (node (lf 68725718605909) (lf 990876586591518746) (lf 68725718605909) (lf 68725718605909)) (lf 114852675792886373586534460) (lf 878297596391964716)))) (node (node (node (node (lf 155655) (lf 109964250480692) (lf 155655) (lf 155655)) (node (lf 134702591025317) (lf 98417297096740) (lf 134702591025317) (lf 134702591025317)) (node (lf 140202833862875) (lf 1044925280483049504) (lf 140202833862875) (lf 140202833862875)) (lf 9445872513899808129212)) (node (node (lf 10182981059645284696068) (lf 1144050657881211000) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 95507501207548606221221916) (lf 130849265942536) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1892455) (lf 9445624768634053771300) (lf 1892455) (lf 1892455)) (lf 3260687)) (node (node (lf 18144022421519) (lf 900814494748737576) (lf 18144022421519) (lf 18144022421519)) (node (lf 8486466157489704943750) (lf 738675003700232206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1067481769849749676) (lf 1153052355081388100) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3260747)) (node (node (lf 128104447402149) (lf 9298276029010826690656) (lf 128104447402149) (lf 128104447402149)) (node (lf 1761367) (lf 122052099571726) (lf 1761367) (lf 1761367)) (lf 16443547829) (lf 878300893584719896))) (node (node (node (lf 1597603) (lf 954870336271843392) (lf 1597603) (lf 1597603)) (node (lf 1564823) (lf 135805256138820) (lf 1564823) (lf 1564823)) (node (lf 53332690051105) (lf 5369266208) (lf 53332690051105) (lf 53332690051105)) (lf 70927023841393)) (node (node (lf 270361) (lf 7822203197156533583896) (lf 270361) (lf 270361)) (node (lf 139100905906333) (lf 5369053192) (lf 139100905906333) (lf 139100905906333)) (node (lf 57731273498665) (lf 5369266218) (lf 57731273498665) (lf 57731273498665)) (lf 3211553)) (node (node (lf 10625756950164884652056) (lf 900825490133614636) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1695939) (lf 120952453333006) (lf 1695939) (lf 1695939)) (node (lf 1144045712696983758) (lf 1153042459476590672) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3277149)) (node (node (lf 59926403964965) (lf 108863664209928) (lf 59926403964965) (lf 59926403964965)) (node (lf 8120967253) (lf 1071986461069115406) (lf 8120967253) (lf 8120967253)) (lf 1153058410315284664) (lf 878304192388087836))) (node (node (node (lf 2617368583) (lf 138551888470140) (lf 2617368583) (lf 2617368583)) (node (lf 16711622837) (lf 4563517448) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668572) (lf 999920069864292384) (lf 140752589668572) (lf 140752589668572)) (lf 70926084087873)) (node (node (lf 85232590831888008332066826) (lf 954846691403137048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575583) (lf 120952453627912) (lf 12953575583) (lf 12953575583)) (node (lf 136904835670185) (lf 891816085010546748) (lf 136904835670185) (lf 136904835670185)) (lf 3309867)) (node (node (lf 55528894341157) (lf 1035937877538422836) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302181903) (lf 103358119886862) (lf 5302181903) (lf 5302181903)) (node (lf 13577380161132323242088) (lf 9445795936206219739228) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309933)) (node (node (lf 61027123585067) (lf 108856349188110) (lf 61027123585067) (lf 61027123585067)) (node (lf 14967087323) (lf 84667764604954) (lf 14967087323) (lf 14967087323)) (lf 16846250171) (lf 954870333990141982))) (node (node (node (lf 9961448981879698046982) (lf 1135030264486920288) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548349) (lf 990876586591076360) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 90165322530852) (lf 57731139018789) (lf 57731139018789)) (lf 3162371)) (node (node (lf 6241361947) (lf 864776897878818844) (lf 6241361947) (lf 6241361947)) (node (lf 565315) (lf 129749620490248) (lf 565315) (lf 565315)) (node (lf 16846282987) (lf 127550328799300) (lf 16846282987) (lf 16846282987)) (lf 3440961)) (node (node (lf 8412526040113556504708) (lf 1035951073020133472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698586323) (lf 108856349327374) (lf 14698586323) (lf 14698586323)) (lf 8389599349) (lf 3539321)) (node (node (lf 1581225) (lf 130849870561294) (lf 1581225) (lf 1581225)) (node (lf 12839366271999406669852) (lf 1153006175592775706) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139105067180253) (lf 109964250415148)))) (node (node (node (node (lf 548883) (lf 1116999922052169780) (lf 548883) (lf 548883)) (node (lf 1098981675520925874) (lf 1112516662316040228) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 140202833862815) (lf 5369053216) (lf 140202833862815) (lf 140202833862815)) (lf 70927023726687)) (node (node (lf 10268893331) (lf 6862891440528599253016) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472891) (lf 90164517175304) (lf 139101174472891) (lf 139101174472891)) (node (lf 108203214755541699262988326) (lf 1153011673150914596) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227925)) (node (node (lf 86441664369572614550798358) (lf 1026930677478359080) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1900745) (lf 891797393312530446) (lf 1900745) (lf 1900745)) (node (lf 1957999) (lf 1153030364848586822) (lf 1957999) (lf 1957999)) (lf 3211601)) (node (node (lf 128105521160357) (lf 7986069512) (lf 128105521160357) (lf 128105521160357)) (node (lf 118211661586583) (lf 140746078945294) (lf 118211661586583) (lf 118211661586583)) (lf 974951) (lf 109964250251288))) (node (node (node (lf 2483101701) (lf 1035935129564659776) (lf 2483101701) (lf 2483101701)) (node (lf 9076653869361316282518) (lf 108863664291910) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332689952801) (lf 129749620391968) (lf 53332689952801) (lf 53332689952801)) (lf 70927023808577)) (node (node (lf 2214797321) (lf 7084387477402337886232) (lf 2214797321) (lf 2214797321)) (node (lf 9298010295745849426076) (lf 129749620178952) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66528037642341) (lf 129749620391978) (lf 66528037642341) (lf 66528037642341)) (lf 3178789)) (node (node (lf 1335331) (lf 1008916279237279788) (lf 1335331) (lf 1335331)) (node (lf 1925315) (lf 130849265942542) (lf 1925315) (lf 1925315)) (node (lf 1144045712428351662) (lf 1153043558988234832) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3318163)) (node (node (lf 1417381) (lf 129754385448968) (lf 1417381) (lf 1417381)) (node (lf 1549291054145634328) (lf 738675005847797786) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8523849851) (lf 963877533110681628))) (node (node (node (lf 108862792450183) (lf 1026937276360065108) (lf 108862792450183) (lf 108862792450183)) (node (lf 16711622825) (lf 122052099031048) (lf 16711622825) (lf 16711622825)) (node (lf 17181712604) (lf 1153042459476590624) (lf 17181712604) (lf 17181712604)) (lf 141304359002305)) (node (node (lf 102815008792731) (lf 9150548914451132366872) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 130849266237448) (lf 17114325179) (lf 17114325179)) (node (lf 1117020816129196200) (lf 1071960072789721148) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3391797)) (node (node (lf 88255274414894044026257412) (lf 954873085050912832) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14966972615) (lf 120952453414926) (lf 14966972615) (lf 14966972615)) (lf 111830139851395718072385586) (lf 3375473)) (node (node (lf 11142328850567594852390) (lf 12013142030) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14967070931) (lf 1062934181703090202) (lf 14967070931) (lf 14967070931)) (lf 70926889607277) (lf 109964250382376))) (node (node (node (lf 81605370723245044522893318) (lf 125357412712548) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 68723839311931) (lf 1071941381091704840) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307766132963) (lf 8560136017098110894116) (lf 130307766132963) (lf 130307766132963)) (lf 3318163)) (node (node (lf 51131384602653) (lf 1008892085954936860) (lf 51131384602653) (lf 51131384602653)) (node (lf 1728707) (lf 1044956066809085960) (lf 1728707) (lf 1728707)) (node (lf 62129722662957) (lf 999920069864292420) (lf 62129722662957) (lf 62129722662957)) (lf 3195205)) (node (node (lf 3154436131) (lf 125357748256868) (lf 3154436131) (lf 3154436131)) (node (lf 1744981) (lf 127550328700942) (lf 1744981) (lf 1744981)) (lf 8389566565) (lf 3391869)) (node (node (lf 417827) (lf 990890334647713818) (lf 417827) (lf 417827)) (node (lf 139103322218709) (lf 8560289133987883630618) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719069) (lf 1116999921515298860)))) (node (node (node (node (lf 1204357) (lf 109964250529850) (lf 1204357) (lf 1204357)) (node (lf 1515699) (lf 103366106054716) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161194702) (lf 140746078634016) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358887615)) (node (node (lf 10671546515) (lf 8264843990133075312664) (lf 10671546515) (lf 10671546515)) (node (lf 106115557138605) (lf 999889283538255880) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076870068535266394310) (lf 8781641061171104284708) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162395)) (node (node (lf 122058542669978) (lf 6862999537914772619308) (lf 122058542669978) (lf 122058542669978)) (node (lf 745539) (lf 1071941381091704846) (lf 745539) (lf 745539)) (node (lf 69826572574767) (lf 9445732873716808532038) (lf 69826572574767) (lf 69826572574767)) (lf 3342673)) (node (node (lf 58827026571307) (lf 12012830728) (lf 58827026571307) (lf 58827026571307)) (node (lf 1108003719927611542) (lf 1071977664975962126) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023655) (lf 1026927927625547800))) (node (node (node (lf 4630814725) (lf 1144021520621748288) (lf 4630814725) (lf 4630814725)) (node (lf 4362543145) (lf 999920075568562268) (lf 4362543145) (lf 4362543145)) (node (lf 6510321697) (lf 1044943972181000224) (lf 6510321697) (lf 6510321697)) (lf 70926889590897)) (node (node (lf 12349284502) (lf 954873082366558232) (lf 12349284502) (lf 12349284502)) (node (lf 4362592287) (lf 103359462211592) (lf 4362592287) (lf 4362592287)) (node (lf 13282196226605860028456) (lf 127550328799274) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3326245)) (node (node (lf 87650737709102135901454371) (lf 1026915280557473836) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1810637) (lf 891802890870751246) (lf 1810637) (lf 1810637)) (node (lf 70926084202601) (lf 8560289170271767347292) (lf 70926084202601) (lf 70926084202601)) (lf 3359079)) (node (node (lf 1941677) (lf 84670381506574) (lf 1941677) (lf 1941677)) (node (lf 6376104027) (lf 8707601877799440515098) (lf 6376104027) (lf 6376104027)) (lf 8255135803) (lf 1135014318951071772))) (node (node (node (lf 1188972293469052932) (lf 1144030866671910996) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 94905178124558541550665770) (lf 140746078404616) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15504023779) (lf 1153043558988234784) (lf 15504023779) (lf 15504023779)) (lf 141304224751841)) (node (node (lf 981886983952629915) (lf 6346391615862070296604) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1581121) (lf 999907975236206600) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 990900775847247940) (lf 8255283307) (lf 8255283307)) (lf 3424567)) (node (node (lf 125905692598437) (lf 9150593972437638709312) (lf 125905692598437) (lf 125905692598437)) (node (lf 184724396580942) (lf 103358656905230) (lf 184724396580942) (lf 184724396580942)) (lf 2007219) (lf 3391859)) (node (node (lf 130854635823270) (lf 135804450734094) (lf 130854635823270) (lf 130854635823270)) (node (lf 16846119067) (lf 8117459189826991996954) (lf 16846119067) (lf 16846119067)) (lf 68726792364093) (lf 107213658914856))) (node (node (node (lf 5704458259) (lf 126456924340326) (lf 5704458259) (lf 5704458259)) (node (lf 68723570860077) (lf 103358119804936) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132901) (lf 999889283538518052) (lf 130307766132901) (lf 130307766132901)) (lf 3178761)) (node (node (lf 121508719730843) (lf 6641602572536254922782) (lf 121508719730843) (lf 121508719730843)) (node (lf 1459221259480481796) (lf 1062971565098647560) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429734148749317144620) (lf 1153042459476590660) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342661)) (node (node (lf 15503581351) (lf 136352864600176) (lf 15503581351) (lf 15503581351)) (node (lf 6241820741) (lf 108857020432398) (lf 6241820741) (lf 6241820741)) (lf 16980582645) (lf 3383707)) (node (node (lf 1466531) (lf 4563820576) (lf 1466531) (lf 1466531)) (node (lf 8265136760400524181660) (lf 8707908122574102265882) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224522429) (lf 109964250431534))))) (node (node (node (node (node (lf 155653) (lf 1144021519413788718) (lf 155653) (lf 155653)) (node (lf 4094074917) (lf 127550328561696) (lf 4094074917) (lf 4094074917)) (node (lf 53332690001951) (lf 90164517175328) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513900345131228)) (node (node (lf 10182836931263069306884) (lf 138551552344176) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 68723839311901) (lf 122052099178504) (lf 68723839311901) (lf 68723839311901)) (node (lf 1099005867797004452) (lf 891802891542118436) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3162383)) (node (node (lf 18144022454287) (lf 1008916278297755678) (lf 18144022454287) (lf 18144022454287)) (node (lf 8486466157489772093634) (lf 1071986461069115400) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104127590573) (lf 1071984262045827140) (lf 139104127590573) (lf 139104127590573)) (lf 3342663)) (node (node (lf 57727112224777) (lf 1117015860944175200) (lf 57727112224777) (lf 57727112224777)) (node (lf 16376307922) (lf 1071965570347876366) (lf 16376307922) (lf 16376307922)) (lf 16980549845) (lf 878287699444989976))) (node (node (node (lf 1597575) (lf 1135014320964337722) (lf 1597575) (lf 1597575)) (node (lf 1564851) (lf 16576544836) (lf 1564851) (lf 1564851)) (node (lf 6510338141) (lf 1062952873400696864) (lf 6510338141) (lf 6510338141)) (lf 9445881518900173848766)) (node (node (lf 1253401) (lf 8264916047727113371672) (lf 1253401) (lf 1253401)) (node (lf 103915996946589) (lf 103358119886856) (lf 103915996946589) (lf 103915996946589)) (node (lf 1908841) (lf 9445777891021384646692) (lf 1908841) (lf 1908841)) (lf 3326235)) (node (node (lf 35736342732825) (lf 900822191598682156) (lf 35736342732825) (lf 35736342732825)) (node (lf 1679555) (lf 4563664910) (lf 1679555) (lf 1679555)) (node (lf 140203773485231) (lf 1044956066809086032) (lf 140203773485231) (lf 140203773485231)) (lf 3178845)) (node (node (lf 90068884532267569981440010) (lf 12013043720) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8120967255) (lf 1062977062656868366) (lf 8120967255) (lf 8120967255)) (lf 141303956185273) (lf 878288799225069596))) (node (node (node (lf 2617319431) (lf 126457260564582) (lf 2617319431) (lf 2617319431)) (node (lf 12953526453) (lf 90162369511432) (lf 12953526453) (lf 12953526453)) (node (lf 6510223393) (lf 129749620490272) (lf 6510223393) (lf 6510223393)) (lf 70926621089889)) (node (node (lf 50031738740763) (lf 1117002668952191000) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 1153024867290284040) (lf 8523341871) (lf 8523341871)) (node (lf 136904835915945) (lf 1153042459476590634) (lf 136904835915945) (lf 136904835915945)) (lf 3162411)) (node (node (lf 29140078370853) (lf 864790092018352180) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465167) (lf 1062939679260966926) (lf 5436465167) (lf 5436465167)) (node (lf 70926084186193) (lf 8781695135152958406748) (lf 70926084186193) (lf 70926084186193)) (lf 3178861)) (node (node (lf 1433647) (lf 103366105989134) (lf 1433647) (lf 1433647)) (node (lf 8255168603) (lf 846761396904886298) (lf 8255168603) (lf 8255168603)) (lf 17114816747) (lf 878304192522305566))) (node (node (node (lf 1417373) (lf 123152819290179) (lf 1417373) (lf 1417373)) (node (lf 9224227824150620029082) (lf 84666958954504) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930162520101) (lf 1153051255569743904) (lf 59930162520101) (lf 59930162520101)) (lf 1157564759124213952)) (node (node (lf 33537319477275) (lf 6641602571436743295004) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953559225) (lf 120952453726216) (lf 12953559225) (lf 12953559225)) (node (lf 15906726115) (lf 1153030364848504900) (lf 15906726115) (lf 15906726115)) (lf 3350935)) (node (node (lf 8412526040113757855906) (lf 1117009269243183188) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5839167571) (lf 1062952873400696846) (lf 5839167571) (lf 5839167571)) (lf 1728691) (lf 3424633)) (node (node (lf 1581231) (lf 129754385448974) (lf 1581231) (lf 1581231)) (node (lf 68725987057749) (lf 999883785980477466) (lf 68725987057749) (lf 68725987057749)) (lf 141304224768237) (lf 878300894926897196)))) (node (node (node (node (lf 286727) (lf 1008913530995081268) (lf 286727) (lf 286727)) (node (lf 134702859460773) (lf 990882084149420068) (lf 134702859460773) (lf 134702859460773)) (node (lf 140202833862871) (lf 1071946878649925664) (lf 140202833862871) (lf 140202833862871)) (lf 9335178535360133824700)) (node (node (lf 10182981059645553180676) (lf 1144052856904466556) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 95509714830349899516968988) (lf 140746078552072) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 61029942616135) (lf 990882084149657636) (lf 61029942616135) (lf 61029942616135)) (lf 3326223)) (node (node (lf 34636831121423) (lf 900818892795314216) (lf 34636831121423) (lf 34636831121423)) (node (lf 15570903238) (lf 84665214124046) (lf 15570903238) (lf 15570903238)) (node (lf 1135037413930401964) (lf 990900775847329862) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3293515)) (node (node (lf 15637749927) (lf 9372063005305799114848) (lf 15637749927) (lf 15637749927)) (node (lf 5839151175) (lf 127550328799246) (lf 5839151175) (lf 5839151175)) (lf 16443416757) (lf 837753098071392280))) (node (node (node (lf 873787397950718084) (lf 963877535526600768) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2023615) (lf 130849266237491) (lf 2023615) (lf 2023615)) (node (lf 6510338129) (lf 120952453627936) (lf 6510338129) (lf 6510338129)) (lf 70927023841345)) (node (node (lf 3825410057) (lf 6862999526919656341528) (lf 3825410057) (lf 3825410057)) (node (lf 9298023808194401697964) (lf 120952453414920) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66528037642343) (lf 120952453627946) (lf 66528037642343) (lf 66528037642343)) (lf 3277089)) (node (node (lf 10625756967207516225564) (lf 864785693971841068) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1794255) (lf 122052099178510) (lf 1794255) (lf 1794255)) (node (lf 1144045712696983726) (lf 1044957166320730192) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3342685)) (node (node (lf 59927477723179) (lf 12013142024) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510256153) (lf 1153051255569743886) (lf 6510256153) (lf 6510256153)) (lf 1121531563521933496) (lf 878307490923020316))) (node (node (node (lf 4764852231) (lf 139651400097918) (lf 4764852231) (lf 4764852231)) (node (lf 12953526425) (lf 108856348885000) (lf 12953526425) (lf 12953526425)) (node (lf 15101313244) (lf 1044956066809085984) (lf 15101313244) (lf 15101313244)) (lf 116061638510497148122693696)) (node (node (lf 85232590957989897477251082) (lf 9150539907251877609496) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 17114341567) (lf 122052099473416) (lf 17114341567) (lf 17114341567)) (node (lf 1117020816129425608) (lf 103359462277180) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440943)) (node (node (lf 88253503491431971867082756) (lf 1008905280094470196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449862223) (lf 4563746830) (lf 7449862223) (lf 7449862223)) (node (lf 13577380161132323209296) (lf 8781713156148537688168) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3342701)) (node (node (lf 61026049810447) (lf 108863664209934) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832853203) (lf 990876586591420442) (lf 14832853203) (lf 14832853203)) (lf 16846119099) (lf 107212987826206))) (node (node (node (lf 9961593097067773902854) (lf 1144037459110920203) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35738222026805) (lf 999883785980035080) (lf 35738222026805) (lf 35738222026805)) (node (lf 64328745918501) (lf 990882084149346340) (lf 64328745918501) (lf 64328745918501)) (lf 3195139)) (node (node (lf 51131384569883) (lf 9371810766343270563868) (lf 51131384569883) (lf 51131384569883)) (node (lf 581699) (lf 130849266335752) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 129749620490308) (lf 1941613) (lf 1941613)) (lf 3522881)) (node (node (lf 8412526040113757855876) (lf 123158725001312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14698602707) (lf 5369266190) (lf 14698602707) (lf 14698602707)) (lf 8121131109) (lf 3187075)) (node (node (lf 105564794618024) (lf 140749501890574) (lf 105564794618024) (lf 105564794618024)) (node (lf 12839492374438441861148) (lf 8191345245313766752282) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139105067180221) (lf 1008913530458210348)))) (node (node (node (node (lf 548899) (lf 1135014320561684532) (lf 548899) (lf 548899)) (node (lf 1098979476296319140) (lf 120958292295722) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202699612375) (lf 120952453414944) (lf 140202699612375) (lf 140202699612375)) (lf 115457138711704186634747966)) (node (node (lf 10671562903) (lf 7084252369413516525592) (lf 10671562903) (lf 10671562903)) (node (lf 103916399665325) (lf 891802890870751240) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407277777123) (lf 8191345250811324891172) (lf 131407277777123) (lf 131407277777123)) (lf 3277077)) (node (node (lf 122608365592731) (lf 1035937876733116456) (lf 122608365592731) (lf 122608365592731)) (node (lf 745551) (lf 84667764260878) (lf 745551) (lf 745551)) (node (lf 62129856929839) (lf 8191345269503022563398) (lf 62129856929839) (lf 62129856929839)) (lf 3244369)) (node (node (lf 15637881001) (lf 98416625664008) (lf 15637881001) (lf 15637881001)) (node (lf 122609976533143) (lf 999920069864292366) (lf 122609976533143) (lf 122609976533143)) (lf 974935) (lf 954870333587488792))) (node (node (node (lf 4630585349) (lf 107215269527616) (lf 4630585349) (lf 4630585349)) (node (lf 4362543157) (lf 120958292295760) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329633) (lf 130849266237472) (lf 70925010329633) (lf 70925010329633)) (lf 70927023743073)) (node (node (lf 12349284502) (lf 900822190256504856) (lf 12349284502) (lf 12349284502)) (node (lf 9298023808193998979228) (lf 130849266024456) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129454227497) (lf 130849266237482) (lf 62129454227497) (lf 62129454227497)) (lf 3195173)) (node (node (lf 2885984291) (lf 1026930677746794540) (lf 2885984291) (lf 2885984291)) (node (lf 1925339) (lf 140746078552078) (lf 1925339) (lf 1925339)) (node (lf 62129856946281) (lf 1062977062656868432) (lf 62129856946281) (lf 62129856946281)) (lf 3342687)) (node (node (lf 15906218149) (lf 130849266098184) (lf 15906218149) (lf 15906218149)) (node (lf 1549304248956272664) (lf 738675006653104154) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 8389615675) (lf 1008913529384468508))) (node (node (node (lf 9740061028098481635332) (lf 116561319690324) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16711622809) (lf 127550328258568) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 1044957166320730144) (lf 6913040483) (lf 6913040483)) (lf 141304358969569)) (node (node (lf 120407194837147) (lf 1008889886931681304) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819226783) (lf 140746078846984) (lf 12819226783) (lf 12819226783)) (node (lf 1117020815994978472) (lf 1153024867290349628) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3473717)) (node (node (lf 125905424130211) (lf 1008916280579457088) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040714439) (lf 122052099260430) (lf 16040714439) (lf 16040714439)) (lf 2056437) (lf 3457393)) (node (node (lf 11142328850567594819598) (lf 120952453488654) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16846151899) (lf 1071941381092048922) (lf 16846151899) (lf 16846151899)) (lf 70926889492573) (lf 1008913530189774888))) (node (node (node (lf 1204243) (lf 1117018065000661092) (lf 1204243) (lf 1204243)) (node (lf 33539064504365) (lf 1153006175592333320) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474425509) (lf 891802890871013412) (lf 128108474425509) (lf 128108474425509)) (lf 3326211)) (node (node (lf 6241624093) (lf 9150593952646429409308) (lf 6241624093) (lf 6241624093)) (node (lf 1859779) (lf 1062970465587003400) (lf 1859779) (lf 1859779)) (node (lf 68727060930605) (lf 1044956066809086020) (lf 68727060930605) (lf 68727060930605)) (lf 3227973)) (node (node (lf 6912598055) (lf 1117018065336205412) (lf 6912598055) (lf 6912598055)) (node (lf 6241820741) (lf 129749620391950) (lf 6241820741) (lf 6241820741)) (lf 8389566549) (lf 3416479)) (node (node (lf 417811) (lf 1071955127940530202) (lf 417811) (lf 417811)) (node (lf 123709890928797) (lf 8707863086577828479002) (lf 123709890928797) (lf 123709890928797)) (lf 141304224719037) (lf 1135014320024813612)))) (node (node (node (node (lf 1335429) (lf 954870335869190202) (lf 1335429) (lf 1335429)) (node (lf 1564857) (lf 999902483382517820) (lf 1564857) (lf 1564857)) (node (lf 8265145767599913156766) (lf 103358656905248) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 140204578824415)) (node (node (lf 14429642899) (lf 6641602569237720039448) (lf 14429642899) (lf 14429642899)) (node (lf 106115557138589) (lf 1044925280483049480) (lf 106115557138589) (lf 106115557138589)) (node (lf 9076870068535266394278) (lf 9445723847825856102436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195163)) (node (node (lf 122058542669974) (lf 900818893063749676) (lf 122058542669974) (lf 122058542669974)) (node (lf 876611) (lf 1153006175592333326) (lf 876611) (lf 876611)) (node (lf 69826438324271) (lf 8781695123058330501190) (lf 69826438324271) (lf 69826438324271)) (lf 3211609)) (node (node (lf 90067113590792198824411146) (lf 103358119960584) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9076798001593970114710) (lf 1153042459476590606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023639) (lf 107212585173016))) (node (node (node (lf 1351813) (lf 116561655914580) (lf 1351813) (lf 1351813)) (node (lf 8120705081) (lf 1062971569863491678) (lf 8120705081) (lf 8120705081)) (node (lf 70925010313297) (lf 1153030364848504864) (lf 70925010313297) (lf 70925010313297)) (lf 70926889590849)) (node (node (lf 12349284502) (lf 963880281621315608) (lf 12349284502) (lf 12349284502)) (node (lf 8523358271) (lf 999902477677985800) (lf 8523358271) (lf 8523358271)) (node (lf 136904835916005) (lf 129749620490282) (lf 136904835916005) (lf 136904835916005)) (lf 3375401)) (node (node (lf 11208532131) (lf 8264979110216524578862) (lf 11208532131) (lf 11208532131)) (node (lf 1941709) (lf 90165322481678) (lf 1941709) (lf 1941709)) (node (lf 62129856913489) (lf 8707863122861712195676) (lf 62129856913489) (lf 62129856913489)) (lf 3408231)) (node (node (lf 12684992677) (lf 12012748814) (lf 12684992677) (lf 12684992677)) (node (lf 6241869907) (lf 9445471640749164757018) (lf 6241869907) (lf 6241869907)) (lf 17114833147) (lf 1144021518205829148))) (node (node (node (lf 122891) (lf 1008923977362178134) (lf 122891) (lf 122891)) (node (lf 94905178124558541550665754) (lf 84664543035400) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504007331) (lf 1062977062656868384) (lf 15504007331) (lf 15504007331)) (lf 141304224751809)) (node (node (lf 981886983818403986) (lf 6862900449926877265948) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738222010401) (lf 1044943972181000200) (lf 35738222010401) (lf 35738222010401)) (node (lf 7315742763) (lf 999907975236206660) (lf 7315742763) (lf 7315742763)) (lf 3522871)) (node (node (lf 125905424130181) (lf 9298167925027583557696) (lf 125905424130181) (lf 125905424130181)) (node (lf 184725470322766) (lf 891816085010481166) (lf 184725470322766) (lf 184725470322766)) (lf 2056419) (lf 3539315)) (node (node (lf 12953444525) (lf 122052099334158) (lf 12953444525) (lf 12953444525)) (node (lf 9224371956933029675162) (lf 8191246166121964421146) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658419804) (lf 1116999921246863400))) (node (node (node (lf 3557007385) (lf 1117019164512288870) (lf 3557007385) (lf 3557007385)) (node (lf 35738221977645) (lf 4563664904) (lf 35738221977645) (lf 35738221977645)) (node (lf 134705812644005) (lf 1044925280483311652) (lf 134705812644005) (lf 134705812644005)) (lf 3211529)) (node (node (lf 14832607389) (lf 6862963501421172195358) (lf 14832607389) (lf 14832607389)) (node (lf 11953940565910645915652) (lf 1071978764487606280) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314407980) (lf 1044957166320730180) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3162439)) (node (node (lf 1384489) (lf 8265105231896812109908) (lf 1384489) (lf 1384489)) (node (lf 7852433477) (lf 990900775847247886) (lf 7852433477) (lf 7852433477)) (lf 16712114405) (lf 3408255)) (node (node (lf 1466515) (lf 12013043744) (lf 1466515) (lf 1466515)) (node (lf 9298167940976811278492) (lf 8781695098869074690074) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 139104664527069) (lf 1008913530592428078))))) (node (node (node (node (node (lf 286725) (lf 878304193998700596) (lf 286725) (lf 286725)) (node (lf 93091568025198314593337380) (lf 127551335628832) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825364451359) (lf 90165322481696) (lf 69825364451359) (lf 69825364451359)) (lf 9445872513900345131196)) (node (node (lf 10182981046451145162756) (lf 139651063988336) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 33538661785629) (lf 127550328406024) (lf 33538661785629) (lf 33538661785629)) (node (lf 1099008066820260004) (lf 8117459195324550135844) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3211535)) (node (node (lf 34636831121435) (lf 9371954882630858309662) (lf 34636831121435) (lf 34636831121435)) (node (lf 7896134315035445444742) (lf 1153051255569743880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135037413930598604) (lf 1071986461069115460) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3162443)) (node (node (lf 10920940896786378440740) (lf 1135030259722092640) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 134155184283858) (lf 1153030364848504846) (lf 134155184283858) (lf 134155184283858)) (lf 16980549813) (lf 774702703288090648))) (node (node (node (lf 1335443) (lf 1144021520219095098) (lf 1335443) (lf 1335443)) (node (lf 1466519) (lf 122057803939908) (lf 1466519) (lf 1466519)) (node (lf 53332690051153) (lf 1153024867290284064) (lf 53332690051153) (lf 53332690051153)) (lf 2105473)) (node (node (lf 2214797321) (lf 8412490000317058220056) (lf 2214797321) (lf 2214797321)) (node (lf 139100905971885) (lf 4563746824) (lf 139100905971885) (lf 139100905971885)) (node (lf 62129454243941) (lf 9445795905419894161444) (lf 62129454243941) (lf 62129454243941)) (lf 3440927)) (node (node (lf 53330676293661) (lf 7822257251347178405932) (lf 53330676293661) (lf 53330676293661)) (node (lf 1794253) (lf 108856349032462) (lf 1794253) (lf 1794253)) (node (lf 140203773452463) (lf 1062970465587003472) (lf 140203773452463) (lf 140203773452463)) (lf 3195229)) (node (node (lf 1417261) (lf 7986511880) (lf 1417261) (lf 1417261)) (node (lf 6510272537) (lf 1071984262045827086) (lf 6510272537) (lf 6510272537)) (lf 1153058410315284712) (lf 878297595318222876))) (node (node (node (lf 4764803079) (lf 13423370352) (lf 4764803079) (lf 4764803079)) (node (lf 12416622761) (lf 2818686984) (lf 12416622761) (lf 12416622761)) (node (lf 70925010214945) (lf 130849266335776) (lf 70925010214945) (lf 70925010214945)) (lf 70926621089857)) (node (node (lf 50031738707987) (lf 7896161310237346398232) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953575611) (lf 108856349327368) (lf 12953575611) (lf 12953575611)) (node (lf 136904835899593) (lf 1153051255569743914) (lf 136904835899593) (lf 136904835899593)) (lf 3195179)) (node (node (lf 55528357437477) (lf 9371810779537410097204) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989319) (lf 1071946878649925646) (lf 6375989319) (lf 6375989319)) (node (lf 70926084153425) (lf 9445777921807710224476) (lf 70926084153425) (lf 70926084153425)) (lf 3195245)) (node (node (lf 25841409253391) (lf 103362079457294) (lf 25841409253391) (lf 25841409253391)) (node (lf 6376087579) (lf 7305757414586021543962) (lf 6376087579) (lf 6376087579)) (lf 17114816731) (lf 878307491057238046))) (node (node (node (lf 11611119749) (lf 123158389456992) (lf 11611119749) (lf 11611119749)) (node (lf 1126003273486450842) (lf 891797393312530440) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 59930430971973) (lf 1153052355081388064) (lf 59930430971973) (lf 59930430971973)) (lf 1157564758855778496)) (node (node (lf 51129505521691) (lf 7084360458003596869660) (lf 51129505521691) (lf 51129505521691)) (node (lf 17248559293) (lf 122052099571720) (lf 17248559293) (lf 17248559293)) (node (lf 16846266603) (lf 120952453726276) (lf 16846266603) (lf 16846266603)) (lf 3375425)) (node (node (lf 8412490009117514285188) (lf 1008923977697722454) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107586579) (lf 1071960072789655566) (lf 6107586579) (lf 6107586579)) (lf 9224480056518695862450) (lf 3449251)) (node (node (lf 1417385) (lf 130849266098190) (lf 1417385) (lf 1417385)) (node (lf 68725718556701) (lf 1044919782925271066) (lf 68725718556701) (lf 68725718556701)) (lf 141304224768221) (lf 878304193461829676)))) (node (node (node (node (lf 548871) (lf 1026927929504596020) (lf 548871) (lf 548871)) (node (lf 846777897163571364) (lf 990882085961695268) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123710025162911) (lf 1153011673150554144) (lf 123710025162911) (lf 123710025162911)) (lf 9445872510601273245884)) (node (node (lf 2080579607) (lf 6346382606463792283672) (lf 2080579607) (lf 2080579607)) (node (lf 106115557187765) (lf 90162772344840) (lf 106115557187765) (lf 106115557187765)) (node (lf 57731273252903) (lf 999889283538616356) (lf 57731273252903) (lf 57731273252903)) (lf 3178773)) (node (node (lf 52229017165839) (lf 900825489865179176) (lf 52229017165839) (lf 52229017165839)) (node (lf 1646790) (lf 846761396367736846) (lf 1646790) (lf 1646790)) (node (lf 9298226494919463764140) (lf 999907975236288582) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342667)) (node (node (lf 12416524453) (lf 3422666760) (lf 12416524453) (lf 12416524453)) (node (lf 6376054855) (lf 129749620490254) (lf 6376054855) (lf 6376054855)) (lf 991351) (lf 878304192119652376))) (node (node (node (lf 1089541) (lf 1008913531800387648) (lf 1089541) (lf 1089541)) (node (lf 1368215) (lf 130853897093188) (lf 1368215) (lf 1368215)) (node (lf 8657838175) (lf 122052099473440) (lf 8657838175) (lf 8657838175)) (lf 70927023808625)) (node (node (lf 204809) (lf 7084360455804573614104) (lf 204809) (lf 204809)) (node (lf 9298023808194401697948) (lf 122052099260424) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129454243881) (lf 122052099473450) (lf 62129454243881) (lf 62129454243881)) (lf 3326241)) (node (node (lf 10625756967207516225560) (lf 9371810775139363586092) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1925327) (lf 127550328406030) (lf 1925327) (lf 1925327)) (node (lf 1076488969238724782) (lf 1062971565098647632) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3162463)) (node (node (lf 59927477723173) (lf 120958292295688) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120868889) (lf 1153052355081388046) (lf 8120868889) (lf 8120868889)) (lf 1153058410315186360) (lf 109964250284060))) (node (node (node (lf 13355901063) (lf 963886881576763476) (lf 13355901063) (lf 13355901063)) (node (lf 16711688377) (lf 5368823816) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668572) (lf 1062970465587003424) (lf 140752589668572) (lf 140752589668572)) (lf 141304359002361)) (node (node (lf 85232590957988797898440714) (lf 9298113859841822457880) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819325103) (lf 127550328700936) (lf 12819325103) (lf 12819325103)) (node (lf 1117020816129425576) (lf 990895278289092668) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457327)) (node (node (lf 88255274378863047984037892) (lf 1035937877941076026) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6375989263) (lf 108856349114382) (lf 6375989263) (lf 6375989263)) (node (lf 1007733) (lf 9445804952201567518828) (lf 1007733) (lf 1007733)) (lf 3285391)) (node (node (lf 61026049777679) (lf 108859637678094) (lf 61026049777679) (lf 61026049777679)) (node (lf 16846135515) (lf 999883785980379162) (lf 16846135515) (lf 16846135515)) (lf 9372081034554964132026) (lf 878296496611885096))) (node (node (node (lf 9961593105863866925062) (lf 1144037463741677664) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35738222026797) (lf 1044919782924828680) (lf 35738222026797) (lf 35738222026797)) (node (lf 59930162274341) (lf 1153011673150603300) (lf 59930162274341) (lf 59930162274341)) (lf 3227907)) (node (node (lf 4093911069) (lf 109961632677916) (lf 4093911069) (lf 4093911069)) (node (lf 680003) (lf 140746078945288) (lf 680003) (lf 680003)) (node (lf 68727060930667) (lf 130849266335812) (lf 68727060930667) (lf 68727060930667)) (lf 3547567)) (node (node (lf 3154452519) (lf 1117015866312949856) (lf 3154452519) (lf 3154452519)) (node (lf 14430134419) (lf 120952453627918) (lf 14430134419) (lf 14430134419)) (lf 8121131093) (lf 3219847)) (node (node (lf 434227) (lf 98416625795098) (lf 434227) (lf 434227)) (node (lf 12839492372788973043740) (lf 8560280126788628873242) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139105067049149) (lf 1026927928967725100)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144021519816441908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1098981675319574692) (lf 120954265763882) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 140202699612319) (lf 122052099260448) (lf 140202699612319) (lf 140202699612319)) (lf 141304358985967)) (node (node (lf 10268893319) (lf 900805697581842456) (lf 10268893319) (lf 10268893319)) (node (lf 103916399599773) (lf 90165322481672) (lf 103916399599773) (lf 103916399599773)) (node (lf 131407277777095) (lf 8560280132286187012132) (lf 131407277777095) (lf 131407277777095)) (lf 3293461)) (node (node (lf 104464276209814) (lf 109962437984296) (lf 104464276209814) (lf 104464276209814)) (node (lf 876623) (lf 1044919782924828686) (lf 876623) (lf 876623)) (node (lf 69826572574823) (lf 9445723866517553774662) (lf 69826572574823) (lf 69826572574823)) (lf 3260753)) (node (node (lf 1044936279962468516) (lf 12012748808) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1108007568553951430) (lf 1044956066809085966) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2040055) (lf 963877532842246168))) (node (node (node (lf 303109) (lf 1116999922857476160) (lf 303109) (lf 303109)) (node (lf 3825639465) (lf 140749501890640) (lf 3825639465) (lf 3825639465)) (node (lf 6510321745) (lf 140746078847008) (lf 6510321745) (lf 6510321745)) (lf 70927023743041)) (node (node (lf 1253526) (lf 8264979098121896673304) (lf 1253526) (lf 1253526)) (node (lf 4362592315) (lf 103358656905224) (lf 4362592315) (lf 4362592315)) (node (lf 66527500738601) (lf 108857020432426) (lf 66527500738601) (lf 66527500738601)) (lf 3227941)) (node (node (lf 2886000675) (lf 109962706419756) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173398220994) (lf 846766893925957646) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 70926084202605) (lf 1153051255569743952) (lf 70926084202605) (lf 70926084202605)) (lf 3391845)) (node (node (lf 1548461) (lf 84665818103822) (lf 1548461) (lf 1548461)) (node (lf 1549304248956256280) (lf 8117306067439661121562) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 8523833451) (lf 107212853608476))) (node (node (node (lf 1188963496369373188) (lf 1117009268907638868) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1531963) (lf 129749619949576) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 1062971565098647584) (lf 7181492323) (lf 7181492323)) (lf 141304358969537)) (node (node (lf 837756402579759250) (lf 9150593950447406153752) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325167) (lf 108857020432392) (lf 17114325167) (lf 17114325167)) (node (lf 1925227) (lf 8117459208518689669180) (lf 1925227) (lf 1925227)) (lf 3359031)) (node (node (lf 125906229436579) (lf 109964048597056) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040845519) (lf 127550328487950) (lf 16040845519) (lf 16040845519)) (lf 2007267) (lf 3482023)) (node (node (lf 16040452263) (lf 120958292295694) (lf 16040452263) (lf 16040452263)) (node (lf 14967070875) (lf 1153006175592677402) (lf 14967070875) (lf 14967070875)) (lf 70926889492541) (lf 1026927928699289640))) (node (node (node (lf 221203) (lf 1135032463510175844) (lf 221203) (lf 221203)) (node (lf 68723570860085) (lf 90162369658888) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307497681061) (lf 90165322743844) (lf 130307497681061) (lf 130307497681061)) (lf 3547567)) (node (node (lf 12684861595) (lf 9371954881531346681884) (lf 12684861595) (lf 12684861595)) (node (lf 1459221260487139394) (lf 1071977664975962120) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 68726792429613) (lf 1062970465587003460) (lf 68726792429613) (lf 68726792429613)) (lf 3260741)) (node (node (lf 15503532199) (lf 126457259884646) (lf 15503532199) (lf 15503532199)) (node (lf 761941) (lf 130849266237454) (lf 761941) (lf 761941)) (lf 8389566517) (lf 3539325)) (node (node (lf 1482931) (lf 103358119960608) (lf 1482931) (lf 1482931)) (node (lf 139103322218653) (lf 8781650062872800903194) (lf 139103322218653) (lf 139103322218653)) (lf 141304224653533) (lf 1144021519279570988)))) (node (node (node (node (lf 1597573) (lf 1008913531397734458) (lf 1597573) (lf 1597573)) (node (lf 1515687) (lf 108863664209988) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161129118) (lf 103359462211616) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445881521099734106334)) (node (node (lf 10671546503) (lf 6862963498122637312024) (lf 10671546503) (lf 10671546503)) (node (lf 139101174472885) (lf 1062939679260966920) (lf 139101174472885) (lf 139101174472885)) (node (lf 9076843046387410583718) (lf 8560289139485441769508) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244315)) (node (node (lf 35736342749213) (lf 8412526040109193527340) (lf 35736342749213) (lf 35736342749213)) (node (lf 876635) (lf 90162369658894) (lf 876635) (lf 876635)) (node (lf 69826438291503) (lf 9445777909713082318918) (lf 69826438291503) (lf 69826438291503)) (lf 3227993)) (node (node (lf 90068884478223274941366282) (lf 103366105989128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510272597) (lf 1062971565098647566) (lf 6510272597) (lf 6510272597)) (lf 2039929) (lf 1116999920173121560))) (node (node (node (lf 1105927) (lf 117661167542358) (lf 1105927) (lf 1105927)) (node (lf 3825541145) (lf 1112519965414375528) (lf 3825541145) (lf 3825541145)) (node (lf 53332555735073) (lf 120952453726240) (lf 53332555735073) (lf 53332555735073)) (lf 70926889525345)) (node (node (lf 1507481) (lf 1008916277895102488) (lf 1507481) (lf 1507481)) (node (lf 4228341807) (lf 1044938474622779400) (lf 4228341807) (lf 4228341807)) (node (lf 128108608659657) (lf 140746078945322) (lf 128108608659657) (lf 128108608659657)) (lf 3408169)) (node (node (lf 15235063971) (lf 9371954891426951331886) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 990882084149297166) (lf 5436465223) (lf 5436465223)) (node (lf 70926084202577) (lf 8781650099156684619868) (lf 70926084202577) (lf 70926084202577)) (lf 3457383)) (node (node (lf 130304812884133) (lf 98417296834574) (lf 130304812884133) (lf 130304812884133)) (node (lf 8255152219) (lf 84666959085594) (lf 8255152219) (lf 8255152219)) (lf 16980599019) (lf 774706001822973982))) (node (node (node (lf 221195) (lf 117660831318102) (lf 221195) (lf 221195)) (node (lf 105016045559963) (lf 738675003700232200) (lf 105016045559963) (lf 105016045559963)) (node (lf 8634112179769926238370) (lf 1071984262045827104) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224555201)) (node (node (lf 981886983952621714) (lf 8412426952121298173980) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 70922862567457) (lf 1062958370958917640) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449960491) (lf 1044943972181000260) (lf 7449960491) (lf 7449960491)) (lf 3359035)) (node (node (lf 125906229502117) (lf 9371954901322555981888) (lf 125906229502117) (lf 125906229502117)) (node (lf 1513271053890756686) (lf 103359462211598) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2056371) (lf 3252619)) (node (node (lf 1433773) (lf 122057803939854) (lf 1433773) (lf 1433773)) (node (lf 1810525) (lf 8560181047596826542106) (lf 1810525) (lf 1810525)) (lf 114852675792889672658419772) (lf 1135014319756378152))) (node (node (node (lf 5704491033) (lf 1135033563021803622) (lf 5704491033) (lf 5704491033)) (node (lf 35738221977629) (lf 108856349032456) (lf 35738221977629) (lf 35738221977629)) (node (lf 134706081079461) (lf 1062939679261229092) (lf 134706081079461) (lf 134706081079461)) (lf 3227913)) (node (node (lf 120958896808090) (lf 9371720695450234617886) (lf 120958896808090) (lf 120958896808090)) (node (lf 1630279) (lf 1153043558988234760) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590572) (lf 1062971565098647620) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211591)) (node (node (lf 22542605918217) (lf 9150548947436481200212) (lf 22542605918217) (lf 22542605918217)) (node (lf 134155184283858) (lf 999907975236206606) (lf 134155184283858) (lf 134155184283858)) (lf 16712114389) (lf 3441023)) (node (node (lf 1482805) (lf 7986511904) (lf 1482805) (lf 1482805)) (node (lf 9298154428528259072156) (lf 9445777885523826507802) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139104664527037) (lf 107214061568046))))) (node (node (node (node (node (lf 90119) (lf 878307492533633076) (lf 90119) (lf 90119)) (node (lf 103916265447589) (lf 130849266098208) (lf 103916265447589) (lf 103916265447589)) (node (lf 105785658228184424664121374) (lf 990882084149297184) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513900345000124)) (node (node (lf 10182981059645553180690) (lf 1135043458626453624) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 68723570810925) (lf 129749620097032) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099008067021611172) (lf 8191246171619522560036) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3244303)) (node (node (lf 52229017165851) (lf 9372080983420424912926) (lf 52229017165851) (lf 52229017165851)) (node (lf 8486430125394151096454) (lf 84664543035406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135037413930598572) (lf 1153051255569743940) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195211)) (node (node (lf 11342766245) (lf 1144037459111051360) (lf 11342766245) (lf 11342766245)) (node (lf 16376365269) (lf 120952453726222) (lf 16376365269) (lf 16376365269)) (lf 16443547861) (lf 878296495538143256))) (node (node (node (lf 1597587) (lf 109964250579008) (lf 1597587) (lf 1597587)) (node (lf 1564839) (lf 127555362160708) (lf 1564839) (lf 1564839)) (node (lf 70925010329693) (lf 108856349327392) (lf 70925010329693) (lf 70925010329693)) (lf 70927023841401)) (node (node (lf 3825475609) (lf 9297933715856727310360) (lf 3825475609) (lf 3825475609)) (node (lf 139100905971869) (lf 108856349114376) (lf 139100905971869) (lf 139100905971869)) (node (lf 66527500755045) (lf 9445804912619148918820) (lf 66527500755045) (lf 66527500755045)) (lf 3178785)) (node (node (lf 10625612834976808796184) (lf 837764096207568940) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1925325) (lf 5368971278) (lf 1925325) (lf 1925325)) (node (lf 140203773255855) (lf 1071977664975962192) (lf 140203773255855) (lf 140203773255855)) (lf 3244381)) (node (node (lf 33538124898341) (lf 16576446472) (lf 33538124898341) (lf 33538124898341)) (node (lf 8120885273) (lf 1153049056546455566) (lf 8120885273) (lf 8120885273)) (lf 9445854497302812360888) (lf 878300893853155356))) (node (node (node (lf 1543626759) (lf 136352865214584) (lf 1543626759) (lf 1543626759)) (node (lf 12416622745) (lf 103358119657480) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490653) (lf 140746078945312) (lf 141302345490653) (lf 141302345490653)) (lf 70926620958785)) (node (node (lf 85231410240267290920763402) (lf 8265096191712208519192) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575599) (lf 5369266184) (lf 12953575599) (lf 12953575599)) (node (lf 136904835899561) (lf 1153052355081388074) (lf 136904835899561) (lf 136904835899561)) (lf 3244331)) (node (node (lf 55528894308389) (lf 954873084245606452) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731143) (lf 1153011673150554126) (lf 7449731143) (lf 7449731143)) (node (lf 111225898279995991999184976) (lf 8781713149551467921500) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3244397)) (node (node (lf 34637770743823) (lf 12013043726) (lf 34637770743823) (lf 34637770743823)) (node (lf 104576584825608357357961242) (lf 891797393312874522) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17114816699) (lf 109964250300446))) (node (node (node (lf 112161730035844) (lf 1117015865977405536) (lf 112161730035844) (lf 112161730035844)) (node (lf 1126004372998078618) (lf 84667764260872) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 59930430971941) (lf 90164517224484) (lf 59930430971941) (lf 59930430971941)) (lf 1157563659344150720)) (node (node (lf 4093878299) (lf 7822284264148849655836) (lf 4093878299) (lf 4093878299)) (node (lf 1153027620231151800) (lf 127550328799240) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943843) (lf 122052099571780) (lf 16040943843) (lf 16040943843)) (lf 3408193)) (node (node (lf 8412526037914533249156) (lf 1117010368754810966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430150867) (lf 1153024867290284046) (lf 14430150867) (lf 14430150867)) (lf 2007157) (lf 3473785)) (node (node (lf 1581229) (lf 130853897093134) (lf 1581229) (lf 1581229)) (node (lf 12839492374438441861204) (lf 1062934181703188506) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224768189) (lf 878307491996762156)))) (node (node (node (node (lf 286739) (lf 107214464221236) (lf 286739) (lf 286739)) (node (lf 9002857885867424759972) (lf 1044933530847346724) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202833862863) (lf 4563746848) (lf 140202833862863) (lf 140202833862863)) (lf 2089087)) (node (node (lf 5838725143) (lf 6641530511643681980440) (lf 5838725143) (lf 5838725143)) (node (lf 106115557187741) (lf 846766893925957640) (lf 106115557187741) (lf 106115557187741)) (node (lf 108203214782563847118798886) (lf 1044925280483409956) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195157)) (node (node (lf 52228882915343) (lf 1008916278968844328) (lf 52228882915343) (lf 52228882915343)) (node (lf 15570903238) (lf 84666958954510) (lf 15570903238) (lf 15570903238)) (node (lf 1135037413527748780) (lf 1044943972181082182) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3178833)) (node (node (lf 15637749925) (lf 12012601352) (lf 15637749925) (lf 15637749925)) (node (lf 122609976631495) (lf 130849266335758) (lf 122609976631495) (lf 122609976631495)) (lf 1040503) (lf 878307490654584856))) (node (node (node (lf 73733) (lf 1026927930309902400) (lf 73733) (lf 73733)) (node (lf 2023575) (lf 135805658841156) (lf 2023575) (lf 2023575)) (node (lf 70925010329681) (lf 127550328700960) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808609)) (node (node (lf 31338296188937) (lf 7822230218754297856024) (lf 31338296188937) (lf 31338296188937)) (node (lf 9298023808194401632412) (lf 127550328487944) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66527500754985) (lf 127550328700970) (lf 66527500754985) (lf 66527500754985)) (lf 3391779)) (node (node (lf 10625756967207516209176) (lf 954873083708735532) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1794243) (lf 129749620097038) (lf 1794243) (lf 1794243)) (node (lf 1144045712696787118) (lf 1071978764487606352) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3211615)) (node (node (lf 12684992677) (lf 122057803939848) (lf 12684992677) (lf 12684992677)) (node (lf 8120967193) (lf 84666959003674) (lf 8120967193) (lf 8120967193)) (lf 2056315) (lf 954870333855924252))) (node (node (node (lf 13356032135) (lf 1008922877850550356) (lf 13356032135) (lf 13356032135)) (node (lf 12416524441) (lf 120952453185544) (lf 12416524441) (lf 12416524441)) (node (lf 17181712606) (lf 1071977664975962144) (lf 17181712606) (lf 17181712606)) (lf 141304359002337)) (node (node (lf 85232590957989897410068490) (lf 8265105198911463276568) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325087) (lf 129749620391944) (lf 12819325087) (lf 12819325087)) (node (lf 1049465172316979368) (lf 1044938474622844988) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375413)) (node (node (lf 88255274414891845003001860) (lf 1008908578629353530) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7449731087) (lf 5369053198) (lf 7449731087) (lf 7449731087)) (lf 1007715) (lf 3309935)) (node (node (lf 61027123585039) (lf 135802974158862) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832853147) (lf 1044919782925172762) (lf 14832853147) (lf 14832853147)) (lf 2072701) (lf 878307491728326696))) (node (node (node (lf 9961593105864873598986) (lf 1035953271707844708) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35738222026781) (lf 1062934181702746120) (lf 35738222026781) (lf 35738222026781)) (node (lf 107598678076773038304280612) (lf 846766894463025188) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260675)) (node (node (lf 6241394717) (lf 8265096193911231774748) (lf 6241394717) (lf 6241394717)) (node (lf 1630403) (lf 999920069864292360) (lf 1630403) (lf 1630403)) (node (lf 68727060930661) (lf 140746078945348) (lf 68727060930661) (lf 68727060930661)) (lf 3178821)) (node (node (lf 6912548903) (lf 1035953272043389028) (lf 6912548903) (lf 6912548903)) (node (lf 8043744303020015894674) (lf 122052099473422) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121131061) (lf 3375485)) (node (node (lf 483379) (lf 98416626008090) (lf 483379) (lf 483379)) (node (lf 12839492374438441811996) (lf 9445723842328297963546) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224719085) (lf 107213927350316)))) (node (node (node (node (lf 1106053) (lf 878307492936286266) (lf 1106053) (lf 1106053)) (node (lf 93696104730989123072213014) (lf 122057803939882) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699579551) (lf 127550328487968) (lf 140202699579551) (lf 140202699579551)) (lf 141304358887647)) (node (node (lf 14429659287) (lf 7822122132363240767512) (lf 14429659287) (lf 14429659287)) (node (lf 139100906021037) (lf 990882084149297160) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407143526599) (lf 8707854084876131860516) (lf 131407143526599) (lf 131407143526599)) (lf 3326229)) (node (node (lf 122056462254230) (lf 1117002670025932840) (lf 122056462254230) (lf 122056462254230)) (node (lf 647179) (lf 1062934181702746126) (lf 647179) (lf 647179)) (node (lf 62129856897071) (lf 8560289158177139441734) (lf 62129856897071) (lf 62129856897071)) (lf 3293521)) (node (node (lf 32438747504683) (lf 98417296834568) (lf 32438747504683) (lf 32438747504683)) (node (lf 1108007568553951382) (lf 1062970465587003406) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2089207) (lf 1008913529116033048))) (node (node (node (lf 565253) (lf 1135014321366990912) (lf 565253) (lf 565253)) (node (lf 8120639541) (lf 140754065293392) (lf 8120639541) (lf 8120639541)) (node (lf 8657838173) (lf 108857020432416) (lf 8657838173) (lf 8657838173)) (lf 70927023611969)) (node (node (lf 12349284502) (lf 7822284261949826400280) (lf 12349284502) (lf 12349284502)) (node (lf 4362592303) (lf 891816085010481160) (lf 4362592303) (lf 4362592303)) (node (lf 66528037642281) (lf 120952453726250) (lf 66528037642281) (lf 66528037642281)) (lf 3309861)) (node (node (lf 6644129827) (lf 1008900882047959084) (lf 6644129827) (lf 6644129827)) (node (lf 15906611405) (lf 90164517175310) (lf 15906611405) (lf 15906611405)) (node (lf 62129856946257) (lf 1153052355081388112) (lf 62129856946257) (lf 62129856946257)) (lf 3457381)) (node (node (lf 15906349229) (lf 98416625664014) (lf 15906349229) (lf 15906349229)) (node (lf 1794139) (lf 8560027925209495666714) (lf 1794139) (lf 1794139)) (lf 8523833403) (lf 1116999920441557020))) (node (node (node (lf 1188972292462395396) (lf 1135023667417153620) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 33539064422427) (lf 130849265795080) (lf 33539064422427) (lf 33539064422427)) (node (lf 6913024035) (lf 1071978764487606304) (lf 6913024035) (lf 6913024035)) (lf 141304358772929)) (node (node (lf 981871590655615122) (lf 9371954879332323426328) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325151) (lf 990900775847247880) (lf 17114325151) (lf 17114325151)) (node (lf 7449976939) (lf 108857020432452) (lf 7449976939) (lf 7449976939)) (lf 3408183)) (node (node (lf 99517413531813) (lf 1008911877164236864) (lf 99517413531813) (lf 99517413531813)) (node (lf 1513271053890756686) (lf 130849266024462) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2007251) (lf 3359091)) (node (node (lf 16040583343) (lf 120954265763854) (lf 16040583343) (lf 16040583343)) (node (lf 14698569883) (lf 891797393983979546) (lf 14698569883) (lf 14698569883)) (lf 70926889361469) (lf 1035935127954047016))) (node (node (node (lf 14161240211) (lf 1144039662764933220) (lf 14161240211) (lf 14161240211)) (node (lf 33539064438813) (lf 2818834440) (lf 33539064438813) (lf 33539064438813)) (node (lf 134706081112293) (lf 990882084149559332) (lf 134706081112293) (lf 134706081112293)) (lf 3383707)) (node (node (lf 14832345243) (lf 9372062967922403770396) (lf 14832345243) (lf 14832345243)) (node (lf 1459212463387459588) (lf 1153042459476590600) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13429788193594314408036) (lf 1071977664975962180) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293509)) (node (node (lf 15503515811) (lf 1117019164847833190) (lf 15503515811) (lf 15503515811)) (node (lf 696389) (lf 140746078846990) (lf 696389) (lf 696389)) (lf 7852564565) (lf 3359103)) (node (node (lf 1532083) (lf 103362079457312) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811344076) (lf 9445732849527552720922) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224653501) (lf 878307492130979886)))) (node (node (node (node (lf 1204359) (lf 107214866874426) (lf 1204359) (lf 1204359)) (node (lf 1515671) (lf 135802974158916) (lf 1515671) (lf 1515671)) (node (lf 9371950412022486253726) (lf 990895278289027104) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881521099734106302)) (node (node (lf 14429708439) (lf 7084324427007554584600) (lf 14429708439) (lf 14429708439)) (node (lf 106115557073053) (lf 1071946878649925640) (lf 106115557073053) (lf 106115557073053)) (node (lf 9076870068535266164902) (lf 8707908128071660404772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277083)) (node (node (lf 35736342749209) (lf 810742498443296812) (lf 35736342749209) (lf 35736342749209)) (node (lf 12175328519692063621130) (lf 2818834446) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 110621361578709332567834702) (lf 9445795924111591833670) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3277145)) (node (node (lf 90068884532267570048622602) (lf 103362079457288) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8120885333) (lf 1071978764487606286) (lf 8120885333) (lf 8120885333)) (lf 113643749955258445950943288) (lf 1134990677303123992))) (node (node (node (lf 1006706695) (lf 123158725681248) (lf 1006706695) (lf 1006706695)) (node (lf 8120639529) (lf 84664140283912) (lf 8120639529) (lf 8120639529)) (node (lf 70925010313249) (lf 122052099571744) (lf 70925010313249) (lf 70925010313249)) (lf 70926889525313)) (node (node (lf 1269787) (lf 1026930676404617240) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 1062952873400696840) (lf 4228341791) (lf 4228341791)) (node (lf 128108608659625) (lf 999920069864292394) (lf 128108608659625) (lf 128108608659625)) (lf 3424553)) (node (node (lf 1351717) (lf 837768494254080052) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 999889283538255886) (lf 6376005711) (lf 6376005711)) (node (lf 70926084186217) (lf 9445732885811436437596) (lf 70926084186217) (lf 70926084186217)) (lf 3539303)) (node (node (lf 15906218149) (lf 12012830734) (lf 15906218149) (lf 15906218149)) (node (lf 6241869851) (lf 84667764391962) (lf 6241869851) (lf 6241869851)) (lf 16980599003) (lf 878296495940796446))) (node (node (node (lf 352267) (lf 1026943873429831776) (lf 352267) (lf 352267)) (node (lf 855787295844221082) (lf 84665214124040) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1876069) (lf 1153049056546455584) (lf 1876069) (lf 1876069)) (lf 141303956119745)) (node (node (lf 1286173) (lf 711654510547943452) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568160) (lf 1071965570347876360) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255266859) (lf 1062958370958917700) (lf 8255266859) (lf 8255266859)) (lf 3440955)) (node (node (lf 125906229436549) (lf 9372062987713613070400) (lf 125906229436549) (lf 125906229436549)) (node (lf 1513271053890756686) (lf 990895278289027086) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1859795) (lf 3375481)) (node (node (lf 12953444521) (lf 122053777408014) (lf 12953444521) (lf 12953444521)) (node (lf 53332555817045) (lf 9445624763136495632410) (lf 53332555817045) (lf 53332555817045)) (lf 114852675792889672121417788) (lf 1144021519011135528))) (node (node (node (lf 5704687641) (lf 1144040762276560998) (lf 5704687641) (lf 5704687641)) (node (lf 68723839311925) (lf 5368971272) (lf 68723839311925) (lf 68723839311925)) (node (lf 1099008067021611234) (lf 1071946878650187812) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3260681)) (node (node (lf 1302559) (lf 9371783745845017919518) (lf 1302559) (lf 1302559)) (node (lf 12027664488512300269574) (lf 1062977062656868360) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127639725) (lf 1071978764487606340) (lf 139104127639725) (lf 139104127639725)) (lf 3227975)) (node (node (lf 31338833158153) (lf 9150593983432754987092) (lf 31338833158153) (lf 31338833158153)) (node (lf 14765695186) (lf 1044943972181000206) (lf 14765695186) (lf 14765695186)) (lf 16712114357) (lf 3473791)) (node (node (lf 4094107701) (lf 120952453488672) (lf 4094107701) (lf 4094107701)) (node (lf 1826911) (lf 9445795899922336022554) (lf 1826911) (lf 1826911)) (lf 139104664395965) (lf 1116999921649516590))))))
set_option maxRecDepth 524288 in
private def p22055 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x812034c05b00d101c602d807080d7016c03542ff85d60bfa39ac2b51aa11cc60fb8dea8dc70d546f142178eca085a339c6e30ce51ae637186b88d471b8c35146978dc61a5a345c6e30d151b663b686d88cd71db433546b38eda1aca396c7550e6d1c863b9875882731dcc09c471f8ee61dc238ec7730e691c2e39887808e131d3438f466d8eba19b2383c75d0e391bfe3ae86fe8d5f1dac35746698ed619a2382c76b0e5915463ad8550878f1c841e3431f8e120c7a36cc707063d1b5e385831e8d5f1c1418f42178db2085a337c6d7042d04e63578138802b19bc00a466b8cd60052339c673002919b633680148cd319a400a4d6b8692016c6b54db78b2a36da6e1c2c31b8536be2cc8dae9b8b0db46e247418b2e1d026d4c2511b51365e25d8d969b2b16646ca4d8f8b2a363a2d6c5950b59127e2cc849e86130bbc184430385de0c0a30ec5970c39099e0fb826684cb07dc132461f8b2e187a1b7c2f106dd169e2ca85a68b4b16542d246238b2e188a108c1f5042112762cc849c9aaf16646ab44a18b32128224cc59909310c16177830488bb0bcc22e43958b360e521cdc59b07350e5e2cd8396890f131c2434e1b86e20fe270cc2e9015a0ddc02a82f71c2f1bc433d4e1588be063c0b243cd86a60cd21e5c3cd07951d3e398874e9adf08f46b74e0f805e383a468c8d10309384e3a384f89c2302b438c80550d031b8c3404e0f815a0152706c5d907d505ae0228e0282c70644118401b82d6006c0b14d9b8b02182a1e5c3cb0ac91bb636486a08db7085c37686da8d371db434d47259b361c92705c30d099d382617883349c0f0114669c02f1c05333666685d319a5356e0fb8d5a8e531ca43a686f48b8b17143104df58bb213ea361cdf50d85098e0fb82cf04c5381633d8e0381620152700c43f07d537fe0fb82629bfb0d9c2b247598eb215426fdc02102c937e66f387108e8b1d143b687108d1f1db43474db18b3636c26fbc0a901091a463ae86908d331a646fac76b0ddd0166017805884c307dc1304df3824e37c634c876b0d4d37be38c86ad8dc61ab26f6c4e909ce15926f5c5c104c137a617985648dc31db43704db3884e0faa18bc317062636ca355c74d0d55379e3b687248733166c1cc4de588860d826f1c3c90c2e111c20e4de188760d826efc44506c137762cd8597083d376e2cd85970831376619383211baf1254296469f8e9a1a7a2f9c257181d179e2f385f30ac937561938321092a14a26e9c435088631226e8c7190e560d6418983e8886f10dc6e7cdcf085610d469f4dcf886e34a42118d30886f10b422084371a41373600c8dcb8676019a6e4c16f1a9d1d2621e8360849f1cc43a440bb849e02ea6e3c32d0666106a6e2c09b072d18862cb86209b8716c42c786290a32184a6e0c1f5048e08426dfc0550d071a0c3b586788e1b1c3418f4dbd8de21c422d4c5950b510e1e2ca83868cfb1d7433e4dbb8d0a36e63b687449ae716546b94db784a635ca12dc1ef04b51de610f821b02291dde3bc87769b6b0f1408780c89b6701d406446f18eda1bc21c3c4c9070d36c604f836707311dd637f875d0d0d1bae37586ed0ee91b763bc86dc9b5f05d424e4dad845202ca6d5c4710ac9364e2ca82511b2536a62ca84c70b4d369e2ca8d9285ab0b542964d6f830a085c6b786ba9b4b165c2dd861c9b4703a45d74da183ea0a74121858504211b063aa86c09b3f1ba43b1c7650ec536762c08606842b07d410a46d18b76181208cc6d10ec1045e08b82290231366e3b686a89b33156c30146758cea1baa39ec7550e79365e2ca857b1b2a08742d347578b2a15fc12485a68cef19dc3ab85509b2b116424e46d18ee61b4236ac6770daa085a35fc7650d7d1ce63bc87389b2715e42d347538eaa1d4a6c8c5bb0ac936262c4821285bf1b9416f48d583ee23526aec1f70b2e171c2b2420f83ea083a109c1f50425096615e81970b6607bc12c48d58b8e3572468c7390ef21aea3a0c5bb0c3d1a4e042860d8dea18263a686928b570f3c06b420d83ea08322aac60d0aa6182224dc1f70b820992243c5950af616aa12fc1f704bd12062cc817708b6126a05ec4810aaa121a05ac0bd043e02d2116c95d130e19144c54195849e02ec11681948ce319c43a048cf9b12362c3a3c7470de71d7437945ad849a16b238dc6f10eda1c6a0e9c1d3042e1b2c3b286d8860f0bbc18348cb8b2a0e1e12885ac86ff0dfc2ab83868d9b1dfc3aa86cc893f05d424f45ab84a216aa462c8c5119623441ce88d4918b0ea4467839f118d0ea61d183a91189363e2bd85a4833b017c0ce4d8d8ed61b0a6c5c2e908ca00cc17c4d8988ca13e26c3c24305cd36163a687289b070ba423682f89b030ba4236803905f135fe018818300ad1b2633886c89afb00e417482f902a21bdc35bc7310d6d35ee1e885649af3138428446c58eda1b126b1cd630d8935de1ea83349aeb011402b4d738af216a2036c05b00d91bee3b586fa9ae3085c3678d6f8ef21b526b6c0a5025135ae025806c9ac30b5c2dd8d609ad31dac3414d678ed61a626b2c69b1ac71db434246b58eba1ad26b0c5970822193c3104d5f86aa14c26aec2d104cd356e16885c704c5056e0a9815b005535662cb85251aaf05e42504d55894a25e26a9c4a508a611ba0c5c193031608c26a8c23304d60b826a7c453091d) (ReplayFast.packedGroup 6 0x3be677c835c9eaf03fc20d4f519ea2323a7aacf4f0e953d467a88343168139061f48e410e4d3d4e1dc833f0db13b4e02f8ed29ea30ce464a8f4b1e9f1c443788e289e9b012c1804f4b886a0d6275ac0e11d693d266c283ee9e8f18442034f459ace031a04ec3bf0139108e1ba842287db1ca41f64f4385ee1ca41f44f4189b6068217fc04505fd3cfe21a837306b20c5e6de82f6810b02940708075010a1a346b48d67062d143e311861d0436154c2d445078a0e0c9c28745bf87aa03622dec5bd0b7e0cd279ec2c30c253cee14d82e684c716c430940d181a2098a467cd8b119e1bcc18a871306b53ce61a1835b1dfa01b279bc4e10a153cd62dd86209b670ee46d94f3387920d5419a4f31868214ec1ad4d5f8c2e357a797cdb50a763cb6775875c9e5706c40334f298c22261a793c53d06ad3c9626a85cf0a1506761968dc708320b5c30f4135826a05cc0ce41378cd604cc09b81351e3d1b0636086d29e3f061478f846e87bf0f7c17b4f2386661422790c3cf07f13c7e38e86bc9b3f167c6cf82e09e3b111c71f4f1b8d06124a78cc33d1e2b110c0178f149e2f110c78acf0b1c053c4e33e816a9e2300bc787c33d08863c360b58f0b9de20d62784c2551e0f0f3c06d4e3f86aa38fa71ece3d0cf13c162ca84cc9c2301147084f03887a3c060818eff86863bdc1ac4efd8d161c6277dc0ff08393be6357870e9def1c3c6b484928d7306a435c4e3980ea38e277ac10300d51d2e21e83588d73150426d846709f23bb435c874a9de715040188e8b0eba3bc634087189ddf136c2a08045067a1d74388870f0e2636e437d867d09f23b96772830087ef17d41fb414d8cf619e435986fb029a12941804eed82660532775c6ff0e253ba66fc83ee9dcf0efc36c4e87805e3a1a772c4a91ae9388622383fa8d8700e43618d8296bb0f5408d4ab996ba2ae270cc0331c413816270852e999700cc70c4c1d8d161c325aecb5d183a1bc466580331aa1307601f8c1d199600cc7024ee385f21bdc37c86b70d02053400580569dc300c41a24edf857a074a73ac3471ce93b7622c85649db700e423682fa9db3136c3574ed780960d240354ed58d163a42769c4db0db13a3606d8e8d01ad3b461bc8e290e5238aa767c5d3087e0fba766c2370b3d3b2e0e58d6a9d9301d474b4ec78dea1be430486811d873b0c0424ec587f60fe42c185bd0ac93b0e00480549d2f00dc74b4ea980ea3aa2760c4931d0e1a1a75fc03f006e380c70b8e289d7b1c7c2ee4e9d821a10a474e4ebb808a00bc6da8e431c053ae67118d631ad53ade1c78564862f00fc18b4eb5805e00fc701867b0cf21a6c6b483169d67040c2494e3980ba0bac02581030cd638e200ac69f00291c6e17b871b07613ac61a586ae9d2f0ddc74b860d05ed392e34b872a9c5710a4725434582d601141a2838d1c553abe19a80db0b920982756c38f06dd3aae0aa802a9d53041c1e280c89d4f13740ce4db5868e36d2752c16f11a21d62751c3bf020603246f8cdf1025138ee1df81031c760322750c02102cd37de1ba8df69d3f358c0374e8585de3a1274ece911d3704a474cc6ab0d113a5e1bb8df69d2b013c1184e91869a3a4218bc103062e01aa749c07501093a46086806a9d1f13846bb4e8d859e1cc2745c1831ae93a260588d549d0f19f4701476b86a61daa0dfc33b037e00ec0334e8589c20f32737c57f1cdd3a0e1a6810f00dd3a0627284e30ac939fe28583350b9e0edc1f64e7d82c2059423e82109cf703fc2d54e798bea142a73bc301038612242964e2389ba04cc7114e7589ba1b62739c45f05f11e0627087809cb70d3472d4e7188f20cdc0d9818f0a1e134c00d85fb0bea39be12485a89cdb00940b24e6b84920842734c3010eea35aa733c6f11aa139961eb85649cc71cec38e846e9c1317ec1e5c5e9079638242b24e61859a1cc272fc4e11cbb06cc2844e5b821e01aa72cc3790109395e2f785649cab0cdc2fa85049b5711dc6d54e538c9a181a728c34f03961dca1cbc321065a14221b3c367072d393e34f831e9c9b117c2844e4b87720fa2211c3b90845392623482f89c8f051417c4e4588f21422721c6fb0cf139063798e288d331a6404e4dd58c2e375271fc6170831027603a80e90191026604c809d005538f66b4806a9c771a7c344806a9c731a140354e378b0e121234cc6991bd538d6099819c9c6712541814e318dde0efc357442388460fa26bbc3551aed38be26d81330ce61c32716ce1705f138ae33c86fb05fd38a601b8e209c4f1c8c1f44473827a11ca712c4b300ad388e0e5819c9c430dcc17b4e1f89f6387618e83ea9bd70de417d4de3842e1df26ebc3bf1b9301d40664db589160c02380c3010a421d3c3804d55807e01526a8c37705ed353e1c687648f030d4c6eb4493807e01aa239c473092611723b9c03f00d90b462e382d104c11dc6087875b0edb0024035476b892a0c1a3b2c04b05fd1d7619e835a8eb701746da47598b2237223aac58b07050ea61d783a88337017c0cd41a180be06823a6c5911a9d12462c88490891f164424742f785d20bda0d1c05f0345067e02f819e85f70ba417d42f585d20bd217cc2e905f1167e2c6859e8c27163c30940cf80ba033a063c05d018d033602e80cc81970174065430185d60c0239bc4a71aa9032602e80c880df016c037420583da)) (q (ReplayFast.packedGroup 6 0x1604241501386ee3b32808c2f91b7a3fba71cc3491c7138ee0728e3a8d3300dc34c4ea381ca3a8a7efc5711fbd3a7e0e58e9e8e070d243814f97869a3e5a4a0c34b1281403e19e874a9ceb017c73a4fdd8066380a08cc2370231353e31c8fdc81d7004c07543a98692353a042c02f0109028e05183a89e77090c79d500d85a6046a805c0391c913f860188e489c8b06cc722413983e204e26f5c0371bd53f5e2528fe09e9b0d247a648bb86a622ea6ebc0e91bad1d6625487589c27384c17c4fbb86723eea6e2c29d1fad36de32c8db688e7139c2394da98b3637124f2c57b1b5126ce4d989e4865b0cb4285500989ba0682803cd65019d4016801835a9f830cdc7e050039b7a0be2800c4431ee53ffe3008ff29ffb0be46de8f3087c30f8427b4ffb8a32101a16ac2d50a513fe61a18f3e92cb15044b24a078a820d6a339c34305d2016c0f981f1007e00cc1ad86730e3126ce503802f1365281e503803f1365281e50389b2945710f41f44a0780b607cc0f88a2b05d219a433c8e03140d3fde05280829feb01147b24f89867a3e227f9c3cf01f20ff2768c0ef1da1094e12985a89fe30d0c7a54fad88be35e25b3c4431f592b0e5b38ac28d6b1ad43634fef867e10941ac4f77867e3dda7f6c03f1d213fae1dc83ea9bd30bc46f44fe98df21a040b54ec981c23b22754c0e11d513f960198f3e9d8710f40198379014a03bc612cdd10d021a5c7614b67984a3fa455c8fe51f4e2d9a7f4cab906862d9a7f3c0e11d251ae601886b888230d0429b835a85af14b429582d709d2104431046b983061ae27f2c67d0e263de2456cd8511593bde1a18ef70e953c8619c8f209fb30d0c3a54f1b9e36334a730c03f199514c62a0875c852f0a5c730452b8a620cb429541199fb204643b745238a46149c19a4fe38ae216cc27785dc9fc305cc28b874c9fbf0a0427a85dc8ad715ac25a823f0b3d367e3a985488adf08e425b856f0c8a367a7eec569096e167a7edc16d03093f662b782049faf090c107c585041d3f5632d824d1ae53f4e58f8b2104ae2c1a7e8c3f50aa90b3616682669f9f0b3429748cb9cde232c0b3419f8eee184a066cd8d1ace067c0cd831d001e033274fc34f1d3e388a023c0470092085a7e6c2c905cd3f2e124857f041d39de1a48e769f93085c36581d09f8f1afc0c24fc58e8a13ea7e1c6bb02121b527e0c6010a153efe17782f11f013ef63268d728e671a2c3994fbb81f606ea7dcc0f700cd3ede21a835c9f6b17fc2b24f71869a3dc20ddc03b037537b62b28ded05e63cca7d9c43d06b906ee0dd80669adb03bc6b64fb19de20d82721c0451c861d727d7c24704193eb605481289f570e241844db5809636d2144c0750d1e1a6c3708083018e047c1444df99bf20faa760c03f1d810426023810900d53ea62bf8dc09c7b38f402a4fa7807e334a6fdc0171bf53a2e0188e8a9f4b116424c4fa3868600fc1ad8e439de2015a6bac71106b91a863ae831b9d0e1c4a18cc0451aea390c6da40eb8632004418d80eb04ae1a847d0c6c9034103ae12b80eb019901a6081812b0d521a9c34d8d6900de01a418980090191250626e89409f3f11f423a85649f3b10947b04f9b8396259a7ccc341067e33fa791c3251e450afe0f782bf0db5124622984909f2f04347b44ee580661c4438787130de21bec33e8ee505f13e561a0853706b91d961a487649f27110c0588f0a92cb3d7c4b24f9188f23b5619d8e5e9cef012c6b486fb1cee01b236bc05d09b606ac12b831f0dae1a7c36480cd001e3d026c1c0391b061bdc364824f08da04cc0d484db1afa3d0427e81fd04aa173c15847039a9e012c76a87029f1f0efc07280c89c1b03c421483b91c193e361ae874509f13e2e01982f68ecb1bec6b4804b0eca01ac1c48f56826b04d43a64f89808a0c021f3c72907cd3e1e23c850686df0f541c7807706dd3e162fb85069dbf037c0df43f78792111c1fb4e959dbe0682026c04d1d293c8607b8f209283184428f44418a8a0d821afc44106bd239e0198e88915b1c541ac489391ce224c03e807b1281224e4568892879b0bbc1e64f838406223a456c8ad010222da719c3531c653e0604b83989eff0c141a8844e9e1700fc1a18ea19e1601526d6c0171d41092e1258dad05cd3df61808eeb06b53dee19e8f7988860d627bbc43106b13dd61a4876491cf224c472807f11cd3dce1a183589ee3043c2494f6f8c0217fc23f4f6d88220b5c3114f5d9eba2cdc5a0846516853d767ae846908da2e8a7aecb7308ce2dc248bc33901f6019a489cf5d122e12ac4894f6b83663cda7b4c03f1c7a015a5eec33f08560d625bfc0331c5a3d9204acb7f021e2f72048c095012200aa7b3c2f91b7a0d627b2c03300a936fe1a1806c92cf0d0c01f8dbf00d91dc66b38d69069a1dc24b2c46505f1230e0258f388137026c01548bb892e0c221d3c8bb074e22f41d188c2874f0e9c1d2896c9177259445d83af12cd3d8e1a1806e9ec30cfc1af4f5f9b7a0d6a766c03705ed1dbe2b78ecc8dbb1b743b74f5d896e12b44bb49818b32165c294497f807e015a183c04d060d25f6741875b9aca1d6a462c8c5075225ee4bd83a5074225fa4bdc97d075626021d4c3ad07520e9c4bd4f5b9eb63d744b884b512f13d7625984b712e53d6e48a8917096224427acc4d706821aba7a8cf5118f5) (q (ReplayFast.packedGroup 6 0x121448e511780663fe288ac34120b9108e0778422a21303dc8845113867a011418d874aa22300bc7c9510f87aa0372886c1c11b95442e03a8e3aa2130f3c732502581f618040e09024a14f018c4485009836e063c23c8f87054e006a7acc18300b1001e003800d1eb10fbe07883ee9e53002c8044e1b889e3ca21d8c3c90712103470d83b09f6f16242b2447b828e050c8534209841211ec00d4fa5849e1c5c7db4f679e7e3132705c45f1ecd127e23c84e302ca04ec2508e0a8903127c7d2848102c9441e0d38e3486af06ac1ab4f9d9ea63e722d1c5370d41099e272826686af14dc21e85d90b460d5a829c1a920a51a8602286a0923f069c48f51059d922982881c1b51b0542be85782f6a20302a44604979866e25e287fce0f1de2104287ec5f50a0d42960838ea9078a429287dc4450a7a0d8287cc53d15a543c60d390f0863300c418c50f184ae43c218cc183063143de00781a287df17641f7509b9b021bd4304846d213543d62c282149bc70b6c6f14f8d8352136c23385411f1924ce23389328fdb1f8c0a387eca1e700d40768203010543c60999008a1df113c4c350ed840605423a2c745214d43ae0d590b6a02f00e480b4f5f9ebe3602829c03920a5405617983230662142c80a8508a1d311141ab50a58d361cbc2034f27888a3c9a7dac2031af925e630090a48bdb17b47da4913922625e44ba84af1229389634286871ad21bc433e870f05f238941ad50e78abe120a872cb5d01b5438e2a28b04831b06340c382308edb040c3b68f8ea1c303fc71e50df85f2117c28350dd867a0d6203bc0770705436e05683771171247e101891ea1b307ac0ecc21d0436076281cd03915de10bc57b4db38bae36ca86bc1071625273e81b82610e62139428249cb9396273c2b24f85836e3e1286ac341173d434e1a68e3ca1a31cc42835021a0420be2867c5e30ac93d1e1a783c5021e3d1a866c10d1dad4236244908ca1970b2c29750c9873a3dd2860c1d5218113462cc859509a1431e6b581c3216543160fa81f902c1430e3798713200143060eb8230a17f35ac28b8f4c883f03fc20f50bd83063bb285dcd730b5215f41fe50b982423dca1d9c3b30b3a133285bc2571e82003c063507fa0fe1d7285ac6591cdd42ce17281eaa163150c6ef4e139cce0d6a299c4d708ca14cc709502da05a1d72290c5210e9e1c5c208474788da1d1a1afcfb906bd42be37a8609011538c67188e28a15b01341c983089c7b00fc71e50ab8b2e14aa733ce670e210a2e16c828a8b471c446dc90a8860f16542cb866483170d4c24a85a3060e18640c550a989ae14dc27d50a789ae14dc27c4317862e0d6a3b5d0a70b02134a2d1c353092a1dac2688307009e168c118861983ae186429550a789a6134422c84849c03174c700458f8b1e164428f50a5879e03e41fd4f5f8a6e0d047af4feb88523faa838c1fd00350a4616282910e61015683880549243080c49050a38b021212290c3410a411a661df8698a1430dcc1f68e188a4b1494266452189ae1482829c53720a5427e1a08f3ea13b38a439480e9877e0de407483e8883f0e2420f4d75886a35d276cc05f1db12f767dc8bdca13706b401980a5040603b484d8d7c8e8f0be43a384fca137003c0414e7b80e639ea6f9c1071be63aa284cc305097a0c2284bc3771fcd3b1e01980a51c520de40778ec6871b0e3441e509581524122311c2cb0c45424e1a090918a6e4162847c03312c923463ac816f015e2342846c1c30a5537b62f285f11bd9422e02280a516fd42260228cca919f15044674f499c520de40778f490de9421e2e48264a10b14f44604f0d888600cc19e8f0c8197038c12b80caa1070dcc21a9022a1030cfc4b2507f8e221bc47c587130cfa1c3c37d833d05fe0e847fa507d8de2386283dc033067a3cfa83cc03302d517e62fc8e209d63017c758471b81621c6a83bc0ed1d2f332c0048e96a0eb10945414e2187923882839c4950611387e0788e1ea0e301e43344e6388a6398c247506f8e421cec3ac506d8712110c8324f139e261c4a361c6c320a941960549064a0d70a8c0b3471b86e61c6a834c27f0231414e2369052a0cf117c82b5065806e0ddc38d5063867a4172830cd810de61c4c7bd505f84aa068a82ec44320b73ee41ac50599f720d6a82bc03705f13a4e06f8e92a0ab136c0d48e349b7b36f46c0505389ae384a828c02502c1413e01b902aa09b00dc4b24fb98e221bc48094e5981ca00cc05280751cb11c96097872507dd389e19c8fb883130ee421480ef06f2389a0b1c18902c5412e07b83cf07f94126076812ea08f093c27e4e4f80ba0f147278ea89c5703bc1bc8e2aa08b03dc821c3cf01b1410616e812a9d57057c7554e6d803239b281fce6501b601dc740503d864a0ccc2854e4186f239021afc3410a7a0d7a81dc3bf077229aa81cc42508762bf281bc1b70c02141a81aca890a7a2a2a819c42508763162818c599061140be0db8fc09d4f04cc753432d86420cb2816c33d1dcb0114772502ba0063dda814ca671d522b92758c3b909ba3ac2813c3bf07722f8a065c3c5020e032a812c1f503ee0ac2732c1fb03ee036a1ecc3d91cc93d862188f60a0470bdc810cdbd06c13e763888f9ca03f1614108501d803a00a40b0501b8aa6156c2414f058b323c1280cc2431f99405e2348ffca02b) (ReplayFast.packedGroup 6 0x3cf474880a7008e1df236ec97f0cf61bc47f045e18c7e09c417086eb1fc5096e2d985dd0dba096a2efc4b5028e2372122c245041d15362ef854d0bc12d060258abf9eee3bf47484abb9d223bf47b049eb88da07ea083c10713d525ee21e90328147028c4bd4a9b85d639d209ec4750279262e19d898a841306441044a3b83663e1a51cc23f1a9d2896049900c86cf027c1b34a2180be38ba144c0ed0511286e1998ec4942f170c19a499d814a2672509c0a9076905060a08ab8942300bc21a80ad1e15283e33c8e0e93f71bec86441419846110c6118b631ee61c4c33e8fa7157d0156388870f0e261bc433e8f8b05f2015c0a0805493e73ee480049f18096185c1aa89ed8a5e14a40e184891cd10ea61a183a8801b0d3402d8d690d5e003474849eb9d5210c407080a51be1279e01b8ff893c7040c5b3476d8e221db4387445d85f21ca41f5413d827a125c22e49e198422ae45b091111575277621e802f014a26f24eac35b1de235524e5c0330cfa1bcc723897e938f00c47c949c3887a3c2a4dfc03f00d642e46aa49bd867a3a824ccc02f086a02b44cc49b78a520b542e24367881a0d9a4d8c6f120ad26be8358164812b025468b49ad8b02366424241fb83f6323a4cec0ef1d3907ee54d81fb193a10ac01780ad13390ea621583591dd60ea24d4c2dd025d247681e83fa83f72d0454d8c8f03f6325448e803f1e961c4c33e8cd3181107ee54d802f181202940fd8c9f191e24746aa8f0b1c7a19f422280ff0e26328c20886e319410006036800101de00246fb49a39ac6068a0fdc1fb005e2a6a0fdc9a303f6325244ac1c1122d07ee64781fb01f626a20fdcc8f181226b4638889500c603dc5db81fb135e328c1fb83711682021454d49af923a3d4422282dd135e1aac38a8f271e6e32820fdc91d1ea2284450785e90bea17ec6f48ca303f6111416e8ca11e4e1c6435689af8256040c5a04895981202a405a8311112926b606f89a901da31c24d4c3c91ea20704300891707f60ff4710801d18f610841b88ca303f6408c29e8ca093473024647843d153602944cecf0b168126661ba8c248edb1a6c6b4876c932f3594063499387a20f4c19983550c2e3cdc28485290bde3b724c7c6ef1c51262e0e0895f8bee3cda48ecb410686323a48cc03305f1116e07a81ba87ef0cdc1fb417782ee116c24e48e382063b5a46fce1d09f9237631d906891b71644229906e916322c446d89590c6a262a46dc6330c92257a458c6450c8618b44ae445d89c61172207c3c91c7e36c43714409881e102419a479f866e17d479b477380763caa3a4c57d0b5117360308a208ac73cb47c440eb85960b142e640158266095c01a807501d600546eb45619ac63a9a18fc3430ee50c4e0d9818f08f2006a0fdc4e11e6507e627083371e6504de01780ad12cd02fe21e80371eaa0de4059c3131e8502ae19e8f5480cb09d47a04061932a018403289e3131e02ac4f080b3137a00c405f85430a6e27ac4f389bf026e12544e3846d0d8640ac0e18d5f13b904de4c785610aba15642b189cb1e1a271a05fc06513c602ac4f080b3137a379438886f11b02271a059c1b100764462055c98f044608942a089c70066362c23286f320563ff438989dd13ce42c43a489eb13aa1b8c884811480cb22c46b4831f017e0d0c03289ad007e04dc2494065817e0c7c05588b1068615742ac821903f208940fd88db01ea02cc305879f007a012c01f89a913622674177802b007601944d1891d132d1e7e6b4805b03ee07ec0358e9101fe03741db83d5142e26bc50d8a3b09b61764052879f0d5d236e05f8993007e0c6c7ec40ab815627c44c98ec313dd22c618f86790e1e3f647d389ac89db04cc01a90ec863f02fc8849111132502fe05f831e86f70dec3878fd8863f040c1a1805b1162038403a88db087a0efc71d8f8f001a1a7c6b38715063e1c8c2768fb291b73ad44d648d99bce0d0c02d843d01ca0efc7d986d909db13b41f548918686040c2498d690e1e1a146f3803f00b610f407283bf1c763ecc1f5801109da1b6205fc223044a02fc08a889111633ad44d8489191223ad44cc4891820615842ac889101f63eec0da848501c2236446e84f111bd224608183431122095c4ce84930d121aac455c0e116cd224608181f71122267424986850d3622ac07088da9157037c03a80c69123038c0d588db00c623ea1bdcd691ace1db2055c223044a07dc0fd80d516ba3992030c99503720dec4718061137e3ad44f691091d86284a030c99503720dec4718219044a07dc0fa80a51d8602cc0558eb501c2275481289c304ae2244455889d00c2080c13d89bd116207a486240ab8372238c0528033067613ac0559109136e00fc7cd8b7f1f5a27ca055cec3014a00cc4ea8343007e02ac71e81379d2203fc09b48e3931e26641a188e31eaa26b2471c1f703ea40944ce80ed1232238c4cb4919806e40944ce80ed03f207d401d81bf02d203dc22f899305f2040c03a82571e8a1bba471c203034e238c48c80f704ae264a4ddc25711f50dee4e389a3068600fc78d81f703f603fc081810d13de443c512413783ee07ec4f8910f147102ae01982e9007e0d0c02d86850d0e3894378867d1f160be47b2897f06f601e40558136932b26ec4fd8e61132944660c790c4923b13ac2b0855903ea04fc10181ad08da)))) (q (q (ReplayFast.packedGroup 6 0x1e8c08f87828dab009c19780db05de205c3d480e3024a04745ef8745163516362c687e5102e0a0413d882321ea20122c6c323003a019c3c48faf0daa16343c38c0d0f7e09b413887f28f7f1f9c13c88368b1b163408f87e704f23f4441b47898f121f9c13988068f1309b413587e28f0f1efc13687c48dab1e3c13687868b1b048408f882c857f2b0c191801d03ce078c0f480670b1a0afc1438b6704961b5413987bf0fd604843c346d58f862074090878c857f0c8c00e806715861e2415f87e51046207c2798cc5034e329215fcac3057e1b523c4cb671b8a202c3e0824b02421e2236ac7f31002065c66281ad18d90afe13c87e10fde1f343f187bf02da3f2c7d787f1057e1e1a2c6c323003a019c6d886d51c4e155414387e3102609e440242878b1a1f9414388228b1b09cc13a87f2857f163411f8a39057e1da2606c555041e03dc3bc491998c62ccc1778c3b067a0cc41948c191fb6072c63289191f720d6a48ccc191fb6072c6328c3505de30ec1988029003a0ca42a08e7718be1bbc6c0891918193f6e60c82ef1876012c61a8029003a3ce46b586c30a821a146068c5f0de224660c781b102ca117c48c8a8a8edb10f43b64fb99cee1c3a6c7cd8f0d760612771c331064606dc7714fb59c3a404a7d6c2ef06153e8641f839d07563e3e41e8fbf0f2102e6112821901713e2e05490e09f0f03c46d94f619d721c427aac1791b2a14a2753c3b907cf0de41f38dea92e33a9c3ae465b87da37aa2d3c65b0b4d24561b990db15c51d9e1e88f9e8e8319346d3821b0e811d8624181b308fd1c3648a89708e030ba438646d58ef23f321a3c3470e01153e2dd85790c9a18121f1c63d07c512d60a284f50ae212d42b587670ec21cb438f846f0a9e3f7a305c5c10c151b0604682b90da908162ba8143040a1b047ed4da3840a368c6a943e387c615327a8c63f05c11dbe3b787690cea1cd26cdc5031b35055e1528156921f0adc170449d896e050c08c404d809a0c2215fc08d057d05e629481790a5d05de4b5890f095a25a2015c177093a0bcc015476d86861db41ae4f4589c214a25aeccf516ba31da5dccbb9213a325a4f5c46513d53cb64c189850c76255a795c6011e6d3c9e10f821b02353b8e771850a9e4b136c0d484f88a1b3b8c0e0850c9e2b3c545204f1b8066401278ac2ef164a3c3e0228ccb164517be2c1837c8bc7178c2f78de89df3122c4184ee9870e209a771c5eb0bfa37a276ec0331dc5117628585090b9e117c22e4ec58672019a3a6c1730a3a1d3275ec37905d20fa439187270d5e1bcc26a8e4d1bd53ae66f386d91e4a0faa6e5c1b91b95300621283b91df12cd66008b3515720d0c547803f1e293ac60188f0e9d530f5406b4ea78066011402b84ad1f113a8e6c287151fdd3a860e581a91d7139d61228e6b93c2146e1aa86ef0a3638725d7c4070386183c2974561839636fc5d785609cd33b5c77e85309c8f195430f4e3b853e0b9a717c10f1ee20f148034e2d8eb63dc270ec6ef0de61d94389842121b937e61c78308975f00fc4e586871b7d2c1e0198e2d12fd296e52d8b07175d37d626d81ab1be935d683e8d74931f39dc4c746dd83061b72583ce61160d37de270902e888310ec2204d7183da0ae46b88dd69be3193479a45a7849a169a6f2c2e71f9a0b1406c4dd78aea09fc1024dd38afa094a6d8c29b203109262bf8e6a814315fc12482128137028404d4da38e5a1b4a2e1c5c31b4a142a48ec1c101f6180448e4d9987e20df24e8c061135639844e84d7d80ea3a8a610c18f00351d1e099846d09b636043a38d7d0dee09d46104d6d826606a42368fb49443016c0d48133144235b433686850d8e01ac0618f409ac7358c6df4d8f8582023436a4d6d8d8a04cc769866b018b03147a04d65807e2dfa6a7c43b087e30a2650c4130b89327e16586208d1b35a434649d581de368a4ccc34313a9143619183310a191eb63d6802a92df13bc4cc85488e6f1cdc4b749778856374a05bc247016d25d64ba8ccd028125d62eb85d519e91cde39b8977096225d24b9c45f1942327a4b7c97312de12ac4b84ca3a1ca0352650c4b509621f6264fc7db110212cc4394c9d8a6e350a48ac915095225d264ac75d1dd63dd2344c6890d5635b2647c10d07720d0c21e86850e221cbc0378ffb1f6531ee2098528808f0d0c17490a50c22011a638c05b1ad21abc03583b71ead309608690d298470e241998e3e93db012c1a489ec91b316946c785790a091876270833901ee0f3c0dc8dcd1d1a142a201c343020638ec03580110d0a35a438788d8848b0d0c37786f31ad21bec3898ed71eea100c1ac415782ae09122e1c5c30c39308626d8fa081670dcc0598f3e98130ba47584bb7887a3ba43a54b6787ea0a842aa4b639d7a1d825b0cb611d0217bc23b850696c31424285847708e2433a029c03100a52d76236846719e51bb634d86c5216d032e12b80cb02661bb47a0455f995e095c5e7455b8abe156c1ed48df9bce36e446f49bd806242f22f9c5f3175d1d1e01c87468987130c6d7454b8a2a184c2a589998ea61dfa4bec14703f50dee1a1837a91bb10f46fc8fd88e8b3b5c77e90dc8dd71d147ca469f81de26622dac0451379146e1998e76825306a4711404782060d0c03a80e108623aa43b88e4f214a25f434f86a70b6a0b0c28d86890252) (ReplayFast.packedGroup 6 0x270e3cd807b101d26fe3f987f10c721fba185c1df02460c2c4df853f0a8633a24dfcd010a8a33aa4b9c53f0fde21c427a88828b1b25cc2c6491985e600a400e80bd08fe082c0b048d98b060e0a437c1e706460074033480381822f0a3f6c7ed0286051440647ff904e13143c447f7898a21223d2c7a50f111f96427807f0f2d1f862c18d988fb709446b947bf85e60bbc4188daf0f9d1d862058394895f21ec258886e834b069425788808953129425487d88abf165c2dd8de88a7308cc6eb42218af6120a0efc2210fca236429c83310646077c4df453985de0bcc24c81230432088c4ca8a19143a289c51682e705ba3be20efc3310646048c11088d90ec2142c80a85390fca0bc47cf87f703bd14e617782f30932287c5148539145d077e11081230ec240540ef82d3805200743ab827793ca05820efc3310646048c11088d90ec2142c2e082ef05e612643f2832f004e1efc3f087a31232077c44488250956333c681827704e6157c28b87bb102a037440182d31e75077e31687db1042077c28e87fe923321ec316887e8fb718b428a87db095a340a3f0c123044223643b087bf06620c8c28585c1202a0bbc1798499110221e4442881f0c6220cc28e87fd03be368480e451d832e1474659476185e61d84281857b0fc112be25787d890031ff43ff863910012366110891906620c8c46c491985de08843f285cd06520cc44c0891913861fdc7aa49c386460cc44dfc1b90a112466091833106461f84285430b85de0c2c42247f786620c8c17983291c1216ec6ce47e58442048c19883290fee28a43f28981145d1f961778a1f0b3214e6245853910f1088609182210fca1fde2e68ee28fcb0cc419181b70a1616542cb87e50f462214440863110651f960db8323003a0a84033422182460cc419487e5044208ac2ca859714462604517853d110a220431882e710651f962e683310646391409187f718ea2ae40dc85090a161f9465447f7824606e43fb48178b761e8a3fbc5cd06620c8c72282f10a12142c6d585c10b761fdc40b87ef103e09b413988331b8a203a40bc3310646142c17885091b5616ec194853d102e14bc7a284bb03c61e8a40bc3310646142c2848e4518fe32cc3f2c1a70fca13143f447f786620ca41778cc9061a21145ac853d13da33423f2c33106460bc428487bf0b7636aa3f1cd4f19ca111461540eb86620cbc12680eb05cd1f860f387898f12220c440863b10651f5641f88490c7a21123e2c5bb0f46221431888808f87202c31b88148f7f1fd43f7862d0fe11e8e3d186350c8a22223d4c7a90c6a18fc44547a9910a18ac44147a5898a21123d1c8390c5a20d23c4c747106e18e441a47478c8a18fc44346d58c8a219a1e5c69b0d8a43aa1d1c847074620f204ec0e91fce048404e420f9ad21bec85f41a5895612b43ed412582ea1282091c123041e0f2c69a8c470646007457681a500ce1b54561812519791b5648b80f50da9049609183cb1a6a083c17781a5035604920d2c1a5036206d46488cbd0e8e2b0a286cd291da234c21e5c20f02462bb40198b9105de06e42868a35146e3444198832305e60ca4284850b08be16041e586070b7627b417c8cbd1a6e1e1e3778d691d951436191801d00ce048c51a8a37188e083c44a80f50a1a34a45f4845f0d32040c5c8407980f20bda36acec717de3ad45cd458d90e21f5425b8872841f33bc091c01d024606e41078c3515a62ddc75a80a517aa389c67c802f1385083e09181b905de083c36a8b8514b200cc022858d0df21a0466946d5824606e410782ef06861b5457080330b1a1bbc37c86f31ad21a0438989be8dab048c0dc820f0daa00dc2c646d580962afc19783290dde1be43798e1d1ad21a043898afd1dae43740908ff48b1b048c0dc833106461632107c33106462a2c78a8033041e163672682f8841f0bbc61d832f0652091470e8c5882470c8c177891902461dcc1078ce315a62ddc2c680f71d6a2f522c6cad316ee33e415fd00f0e2619f47d3420f8646048c3b980df0362246410780bf057d083e1078323024606c43b989190052007417780f70b1a2eac5c28a59067a0114052908f16fe38545d3458d85de00a400e858d15c22c1453988e3020600dc3428e690de22c0470a82f88b1b0d0c17782f300520074019858d08be05a40b2824902f6063c6d78f69061e040c39b8bfc8b1b02946b242bf85de0cbc014801d0652352468a8b9b15ee0cf40258033211e2afc6a28d3f031e38747398164841f0c8c091877301be24647dd845b057e02fc5cd8af71d6a2fba091c9190646007409181b5122e019c06f80f5057e083c05f8d49193606a4661420f824606d410742bf9a0e2b4c5bb8cf911222f52107c2ef0249048e5618123041e06b40d38cc4841f32940d58c6c82470bbc0918125861a1fa2091c20f15860cc419481a503ba018c168852f02461ed43d287bb0a323424653858d1a99048e48c81a503ba079c10782d1057e0ca4198852f15860bbc0918125023a1b546718ad319022ddc19e80311c791b5636a858d1a3e1d145d546d599121d145a3458d8e8e3d7c66342bf86520cc42978ac310661fdc41c85191a12329c66387471a99083e5618919065e009c15f858d034a018c06d86d5041e1eac0718bff17aa2eec3a38bc0841f09bc138826b0f721e9c1078779048e)) (q (ReplayFast.packedGroup 6 0x21f429a8ea485a7048c29f888285570a3c1058149053e048c155863f101e09fc0a380fb18dd0aae10581230c7e1eda147c20b02920a7c0ef8123051e0bcc1fa82ab2146217c323887285571dac42f864910e10a3e1058123051e21d431f8870851f048c0ef80bd00d2082c3b587470f49082e03481df02460bcc105828f090a02f42c087fe851f01a4417820b02920a7c03481df024620cc14788370f1213bc63e82ab0f9e051c0a288070f5e1f9a155c0691dd10a3e1fa882d0c66190c41c883501f6153a105c29f00520074105828f05560a9c1548168851f0a3c155c0690416048c3c482ab1cde13d2155c029003a232a147c149053e01a40ef812307ea20b441986330c8620e42a788348417052414f806903be048c105828f07ea1604302882d0b760a8e41c863310650a3e03481df02460bcc3c4857b0555082e0d7829f029203e403481df02460bcc14782a304160aae3ff847e854720dc0918029003a0aac0b089e5106a189c46a8838851f0bcc7b782a7051d052614f806903be048c014801d06160a8c41b8555054e0aa40a4816102d216044f28603102e20ca0a4c069054620dc0ef855505521f9c1538807135a20bc07a81490f750a8e03481df02460b4c15180bd105e2d742e98d011066129425987be8547048c0ef82d30f4e25d4034851d0ed620bc3dc87cf028e051415147b98992209a151c7e70546201a169c1230b9e01a43c4812303be25d42e78e6f00d200a400e84f5035e0b4c0b444f5824600a400e87ff104e13240b3430b853e077c091830b12ea13d4151851d035e048c0ef87a70c7e1dac438880f028e1ede3c187d88f4f31f42e98c768f070e1c422476185e20bbc3b044f5824618fc0ef87a70a3a1dac3f78871014213d43c1880e8f4f048c0ef89750c7e173c0348029003a1e9c4d787a512311e9e014801d0a3a27943d381688a3b048c2e7851c86170a7c03481df024600a400e830b0f6e155415382a90f7205a42c087c50c051ee60ef85550552048c07a87b905de1eec3e68cdf196230c45e88133006a38e45b947cd8352303c6558bbd154a32a44488b4a8f7731dc6018bb1152231d47818b368f731fc432287ee8f6f0c2c3dac51d02451e662c484848a3b01a43c4430b853e0c2c28e87ab0f321ebe1518fca8f331eac3cc881303be1dac43a87dd028e31dc3d78dd306ea215a3d9c7390a6a1d623d7c2f10f5e1ec62be837c8f5f1e8403f88568ed70bcc3b547ab83be0bcc3d5857b0fee11fa3d5c029003a39bc0b38799870e212228ec029003a14743cc816902ca1e9e0c787568f3300a400e89e51cde058228ec1df05e6028428e876b8af6121228ec30b10ea1fcc14f81df0246204c13d814918fa1e9c637430b853e077c09182f10aaa15e415382a906161dac28e87ab101a217c6db8799070a01fc42847ab8c6a0a9c4078635054e0aa4014801d0af21dac0b487830fde1e9e177814901ea31cc5d88c7718060efc70087231ad2238c59b478398fa05243f7451d853e077c2aa82a7055200a400e85790ed605a430185bb0fea205428e887709e228623b5c2f308fe1214263901c8a3b15e40ef86030b762212185c57903be180c2dd81230c9218dc442429f80d2077c09187ab053e0c2c3db851d0c8218dc3dc87bb0af216ec301451d86161edc28e8e6f0f4d14763d9830b0f6e0a7c178851d0f061dac3dc8579070a27b23b5c1fd06161edc14f80690f56077c09182f305e2173c31589750f760ab46ae857d13d9147618587b700d21eac0918db70f7218fc3da430b80d21eac1858122853f01a43d58123053e1edc185c6450f690a7e03487ab02460a7c3d986490f690a7e03487ab053a36dc3c183f10f5e0cbc19182f105de42ec10f839907421ec214ec123065e0c8c17887b907fa18ec3db829b8afa0e0a0edc3a110b9064e44088850c4e220a0a1c85307561e6a034c30b00d2064c0f381e90fde0bbc3ec81db051e203c0a18c73180631d43508a90832701a418581df05e60bbc0f387ef03c61ff40f487d90326090c173822705960b141718885103e128428e887883271fbc147880f028631f463781ab18cd01a603481df02460cc419485cd0ff626040c985791bd216ec50f419380d2064c150886e8327079c185812303be1fec17182e7032601a414382ef051e0c343b54287853a361a034c1df024601a412187fb05c60b9c0edc29b10dd01a6034886f0616048c0ed8543050e0a7c4df8ca9035231d4147c18f20390a1e09181db0a8601a455c85d51026221c316888b03ce0b4414341db83ce048c0ef8069061626fc658828f03b50b8e1988329058e432a147c029003a064c17181610282069c63e41db83be048c3fd8cb100d226fc194833110de078c400852f032e0b2c173828f104218e4411406990de037c16c81df024609343f587fb03b61f346758c31088a288c0e181d705ce2dcc07c806917a1288e1268331003a0ca429782cb122e0b9a3e6c12303be1fec2a187cc83b70cc41948e3b03b6432a3e6c3310052007419482ef1952078c0f4852d02c2365c63a87ed03521f3250fc1e30a5d1fae3f5886e943b078c29647eb849a048c3f184510fd51fee3fd85430a6a33b23fdcceb0a7a34123f5c1df024621a4314886d05960b9c71d828f0fd620742798cb1032e078c3fd4a19829231f24f6c07f0f5d) (q (ReplayFast.packedGroup 6 0x24c07582e70446089c16582c505c637a47378815104a12842b3857b04ea212c1c380c0812701a4126807b06620ca413480931f5a0e1c26084c51cde16a42b3855301820b2c50e8e46818322143ef887f10ee20542778235028e368a049c07b109609a4049842100d2165403381230596274477181e910de03d407d80631e76078c0b4876b018225cc5dc8469108103063f487f90fa2202411a82048127048c3ea806700d20934091807b01822744165859506620cbc178832905de047c2d68f810b5213042a98c9f0c3e106c29680932181047e034824d0e92048c03d80c105960b9c014801d023e050c3ab8299099213140b280a08287202c31e880e823f048c3f2863d028501a614780690376201c2ba8833104e3eb41c384c5094613043e7882f106208d40a3816f09de047a0edc10f14b506ee737828e83270bc43d840c1910a18f4436407b80f6048c30780c1032505261788754818318b4314888680f7048c03d80c110ae18a442940c186ee019a03ec07b107501a616c81230f1201a403e8849098a3eb203ec069024621d4441807b10ae15dc4248fad070e128c26087dd1cde21f411c816f1026114c0a381851e3e1ecc35d407b85e20a6a034c123053e0304034807b00fa0524091863f05e60bbc3d4885310e21d846ac8573108a217443c83870b260d8c25484530fb239bc40781ed028e14e436786d30cee1cb42e8846e8293048c31f857b04a61ea4429879b0ec2076a060c07b024603040a487a9024618fc7b6884506523eb426082d682930a7c09140c18246030414f407d85e215f403e829d06f9047e2298f1e818301ec091863f05e60bc43d487fd0f961d8415b885d0b26023c060887113ca15ec3ec82531aba08e40b6879b103e047c0f782710d820b7a060c1230c7e21141c387d91cde08e40b6880f028e35c203ec2f107e61ec203dc12305b21e22034c0691cde048c31d806700f601f41bb885480fb0bc42c5838480f7037c197832305e201f2034c0df02460b6403482ab0f1101a6091863f06fe214c040880e80cf052406f8067046603040ef82ab00d20dfc0dd40698246077c0348149018218ac409820b00f61e82105c06703be030440981491ba60b4a034c14900ce0304034880700f602043c78dd31051077e11980690246077c10982770545077e12380670b2a0bcc17882a9048e0fc40338db70af203040a4806903be18142e08d7301be009c19780db0ef2082a109c2470182019c0a480df065e0c8c1fc880b1ba601ec3cb420b81be009c19780d71126082c109880500f61e32123c14903be091c2aa4233818201a415382a5100e20dc033814901be077c09182f305e20aac4ba82ad1aba15f411942a780ce052406f81df065e0c8c2bc85bb0abe180c10c90ba854b019c0a480df03be048c1978323054a374c1fe830b0c7e0a9c67a83e510a50c2e0a480c100ce0a946e9881305a7020442b42a58182052415281490182048c31f89c285570cbc19182f105360ff2153c1490506030406f8069199a06d415942a58f4201ec409429f853e220c3248868853f18fc3208864818339bc033c12300d2019c3c4407d8eaa0ff2033c069024601f406081f50b0a157c3d180670c622212033c1f50b0a157c0a480df00d2077c0918323003a20e4317882d00ce0a942aa8dc107e21e3c1d6882884df160c178837c818301a4060880704de0dfc41483ad073e1e3c7df882a84df048c0348149053e09bc41c862f105a0fc4119429f81be0cbc73289ef01c22652137c5bb0b2e37a42c18233810220a2060c12305e218c432288d90292037c0ef8323003a03041198554848f037c191801d046706d403340c18292037c197832307f2030406f832f004e06ec6b080d71ab6082c10988050102206a109c26f1005082e3e080810f910306197832301be0fe417982f1004e17fc0dd85971ac235742f680d713de1f2c060881e83772164040881480fb05240348123106a0aac11983f110aa082c091814900d220d415583f110aa06ec03e879c8377161406f8323048e37040dd821284670bc42f781df0aaa052406f8323003a08cc152806684672154105c08110210526119820b02920a7c0348123054e1e24322864707ea2192153c2330416052414f8123054e0fd4155c48510cd0a9e11987b4851f1e240914233851e082c0a4829f03be048c11983f50a9e09de18586490c6a21b2119c2770466082c03481df02460bcc014801d1cde059c3d5857b0c7e0a9a13bc123041605ec1698276851f0a3c1058123053e0aac11987ab0c7e01a40ef82f3005200744d7857b054f1e9423f428f8416048c155827784661eac31f878282d300a400e827702d108ce11980a10466082c0a4829f00d2077c091878902460fd415385850da20a3a119c069024608cc3c482330416052414f812307ea121436a8864890b19243238880851f0a3c436863110cd0a3e3238637111108ce119828f05a70a7c0a483f50416048c3ed82d28617221431b886485a71f6432487d2855716540a482f305e20aa62f682191ae50a3e1198579053e05241fa828f08be082c0ef812305561574504860505521fb2155c5790b2a0bcc17885ed1bd2153c2e087c3028e31bc135881d0c6e2092119c28f0556204c4248233070e1f72119c20b0466077c091814718fa0b4c0fd84c11106) (ReplayFast.packedGroup 6 0xe541c68cfc81030cf486e8eeb060101fe019899880fb26c4388406985e60bbc1298daf0b1900ae5378af3150e0dec52a401d80f60072014c0f52219009e26981250995008e2b4823b16c6167a00ec023107e009c41388450c92048c00e86630cca15e442582bb060e0bcc17889d10bc6179c2b285af0b82179440c819f10123ea4110401d804e008c41f8827108a1924091833106460bcc178802b1092199c00e84eb0a0a05642bd87d11aba08e440c8271044a1b9c38f83e30a9a20ec1ee8192803b009c011883f104e211432481230056199c42482f305e200740ac857b08fe1dac3e88d5d094612ec09f82391032210c112816f1f8e1ba200ec02b004e008c41f8827108a1924091866710920bcc014801d05e20bbc42084ef0ae201a43e88239096601f44218d590ff20adc2f088191aba15fc2d0816680fb210442287d109660cc4194848908a605bc2678f1f028a1fa40ee87f90a5a091a034c02b109221142778027004620fc41386490246199c0498843094a07843fc8fd70a2e1ce43a88548805727440138827004620fc422864902461934423830705e60bc42af85e70b0a05e4404876f0055009e0138023107e078c0f481e713a221143fc87d10fd205b41488819032e0af4034884b0c6614642db8f3d0d9a0742034c6510abe048c2bc8643108d009e4248069004e1954422884703c607a403e87d10dbe1d8c51c407d8ff201a40f382e50fd2088c015c2d11031009e011832f0652093420c883d004e210c425883f08020cc419488450a521454697844318ad009e425883f049a20f4200832f0652106442483310646009c42282990976210428284ef1a5a110c62a4027874620fa011c02b00fa211c0408023048208dc3c88809029202dc41d8097073e20f2011c07f108e2114425862d0246069417982f105b21984068875f0ed21ce433a81f504d2055c40c81f70b82008c40485850aca08ac398402382ae20642e0826910960cc4014801d00460ca4013827d04f61eb43f483f5052e366c29787f9108204943a6884282af09ac136880902ae1fa20fac2bb0c5a0b82040c845005601f442381a50102189432786571092209c2b4823b0b3e1da433a81e503c21fa43fc8281121d069617982ef094612ac6d788428103048c322807f83d2209a03ec07d1096194c0348219109101f6015825100fa212432c8d7280fb00ac04988451086145421085cf00d218a42d881590cbe210441384ef0ae2129415d82630ef61dfc38e871f0ea6354c2ee85db0a8e00e414180b28057211421082ef0fa20204423807d109201a4312865f0ca6209c42582390b620aec03f82990056210c28a84ad02de152c1318d1b21ba1df43bf87110d7e1d4c37881851b02152203fc081108e01f442480690cbe209c329884b057616c43e888450472189403f8f510dca1ddc6e186130ff21454119884280ff01f44248081108e01a432f882700520074011802705020a0c3f480630f5901f604088471b6e1e4403e90b500fe2022040c7d1108a00a400e859d096e02042698841034a21240fa81230c8a18b4413884b05960a1c0b3c80902ce25f20fac8450c4a193c2b5884b05321d7c13b8842834b210442284b706620c8c2e780690c7228e427785050ed219d40d28657104e177c25a823510121fa440c829305a10696422884b053200ac42185151a9502060408845024601a43168849109616044e8855e810321143e88081104e197432b8849109628e43af87771b86078c3fc40818c4a1f4411f8845096e0bcc17889d1010221242c0864f10960aec06887690cea0b8413a85e30aca1794134858103ea20240d2860b0fd209b440c4275908a0cc419485991302134451e8515108507d6134858104d609ec40c87e90a06182a068c59f0ada0a6c41d408185b218942ce884505e600a400e82f10046009c2e78a3904ea19843b48675046a20642e38d5d03ea161c404883b04fe15bc24e808105721fa43d687c7052a034212cc39f075a3e3a0bcc4a305e60bbc2ac858104b205e210cc5790abe08647de426f8b7615e47294221849a09bc110419f84d61cd455c81410dca14dc0cf429b85e21f820bcc2f305e205e42c68599053216046c8429985e60bbc0158498851f0ddc0f642778e7214543ac41a582ba09da0bcc1a50fae21e425b887a80570cc400e80230652009c1778179005614a212ccdaf04b109de179879883eb0bcc17881f51f6d096e15a825a84eb16542cb866084a7094c440825984a621e4253887084a712bc25284ab10e505662638158824b0bcc17781248443094c3ca82210f25094e1298221074a213a129c85b07562132126c32f05e20ca417783950732027c20e422187420e743cb415986620c8c17982210af60564285847e848f145c6a5423584720ad41388f508467128c034862505e60bbc6ab84bb0a2221044b78612844b0ad413882e084430bcc110419d866606720efc22503bd047e054811e844709e412c421f8cba2d9a109c9d10b99082e2bc85a680d3173c0344205869227c20f7c325132507b601b90ae83bf087c85641bb864e286a0b4c447081d02fe07780be828f00bc7fb4143866e273a08fc037212d03ae0708df281830ccc81f409385e60bbc261406980d201ee177830c80d301a442381230c722112034c069049a165403d82f305de))))) (q (q (q (ReplayFast.packedGroup 6 0x11b40be851b048a40142a18c5881172c8c58f805f0352022c6c180f514b5023e04785111de60cf40ee81e7022330ac4fe89f90221079e6c08d6d0a36091460a41dd964635b458f408f8a223bcc5908c1b13ee307c4fa808f1b023fbc73541d18b3242aa0e2c1b5122d05f66c0846d160e1bbc0bd8d69218d055e0ab814902fa071202ac03100a907168448c3082fb00740dc8339027200c40a4833d032e3cdc6bc84e103f21e7c2f4845f038a0d640e8817d05f22c1c377817b02d239dc2938c9f03d50746595842f166507160dc8d7908be138479b871103321bc417c8b22832f04e40a48045067a3c3c0cb835b038a083c50741c5808a332c619419780623842088cf4b011f016c0188045067a0bac388870f0e2635a437d867d1ad63b5c7c482ff00ae05cc160808f02fe085c36d86a50e7e123c22a86d91ea60efc0884167834e13b20abc149027200c419e815702ce3d9c618416780620cf40dc833b1e6e13840cb8167164606641ac8fef087630b41028c3483330074022870f0e2639dc0b4867d06560d5429185bb00ae05ec0e2419783720cec6bc845f18560be4594851b048a31220abc1490272055c0a4833d032e07447a587110e1e1bc46b48ecb0331074609c803102920cf40e3cf3f1645065e09c803102920cf479f8c0e82af30ac6098c4f165201140cb815713961a1a0e2c1eb0ca2327a0ccce191865065e6278ecb165105be58f8197164104de0e5813682d301146b486fb1b7e42347c4415d8ac605cc7218999047a363a0acc4a51f1104e60a4815d02b204e48448c31180630bc7dd8c1b005e303c0d58eee827300740ac833902ba05242518169036200ec7dd87731c4e037c52d805d033230c44fe89f918362c8c01780751c5a30b409c853718663ccc60785f3210e0c340d5892282730114175875d0ac6390c4cc8711028a05bc11e866b030a115c09c86bc833342240a44169833205220acc15d029205640e28c3113fa27e42a08c0f164605a4615833d1e9507160a4815d02b20cf401981c5038e074429d853718b5071e019833d05d6071c4b28543189628145018c1718be2cb40a283591fde10840ee8c530dfa081461182fe83a331844b28c5c838b00cc0a4815d02b20cf40e285371ecd07160a4815d0066056419e81c5038e150c79f81d083bb1bc41ef8ed283a3128c0198045067a27fc5008c13165231440a28359084225dc1aa82050a360ccc17b8765075619e47b241c780660cf47b341c580660cf479f8c4e82b30564022833d05d61d74388870f1b72071483f8c2b186230bc7978c33181e017c6fa84db1da6300460d83bf185a296c1aa845b064e39dc59141c5a0fe27e4251875d0ac616446078b2302d300bc0a2415d829206e40ae8169033206bc8448c2f0a761514619879f186906660228ccb180505a60ae833b0372052419e82eb02b200ec0df819f01be0c3c0b4853b0a8a06646158b23186630d402d84e1040a30b41dc8fef084a3d820ccc149067a00cc772819908be0be437786f90df61a044b8419982920cf47728359084201140198e251af23c8c2838397189e12045988fef0e6e3b5c62b87411df505a66258c2f140a280c59680330332317460b8033067a05a476541999af2117c17c851b048a314a0b4c1450d0a05a41ac415d803a06e42758149008a066401781a5180600ec0df8e2701be2c8c52d80751c5a30b40fc8c3302ba06be1868e70834b0cf480283170eba40b42b18e4308a615dc389816f0cfa3c7c11e8ff4833306e40a48045067a0bac0ac819f061e06948168c2b16463cbc02d88c30ac630cc0e1848909c214b449a8c0f06aa06646008c2c834b312c83d8c2e833f00ec19d81b91c8a063c7c8849e832f136c0d584f883270f2478e417d985a10bc61a41798aee398a0bac1330352136c74a905482d31bc41ef8a9a82cf0cf40188f3e82bb3cbc6174159980e41ec60141518a863782032c4db026636e435986c509fa01940a8408d807e0d0c02d80311f4626641ad8f3902fa05fc388870f1b721b146b4806b011a0b0433782170d96074409981a909b63d0427d84f90b6615c4231872105da19ac1b28ed282af072c6b18e228293309c7308b24828b00fc1a1870f0e2635a433e806d00d625fc6aa81c7038a02346b7412583e207cc334412382ea12fc6ca410b83963d8a068cb3718e631fc7658c66818b15146ef40b78b0e37f2045c4db0266360437b86ef0d921abc0628668810f022c0018086812f12ec6ca4093803a171450b862080f70cf47be40699eb6365448940678692042476b8d6b02163f22013c3191a09007603d80271076024c013883b1f42211400e80670c4a0cc4194865f0ca61964413884b10920aec04b84870fa202dc42185290a2a12b4131877f00d2367a05bc4bb0531025e00e80670cb22124329884b0b62197c41382bb108a0cc419183290a0a210427780971a0202dc11987f90a5e146468240b79096211400e83310652210c29485151a09025e42284a3094a0a64421409384b2211a013c2f10706161c2be802680d3007427584f30ed61fa40f381af02ba209c668827f1011009e1bf801d004e025c0348a290125025e013837f09961664049c01d00ce210442284ef1092160c2f285cd1bd1009e1bf801d00ce0cc472a82f105de337c4238841108a12c4680802702d2) (ReplayFast.packedGroup 6 0x1d944718ed71eea3d3422380ff07162a9409981a91e8209542dc9045078e2f5439e8543026a13e20b5d0010e2619f47d38a9080e707e412c8acf00d6096413a828103f20cf4018804b00b60bac65880b102d604cc71e867b0cd603fc081807317a203dc754428183f231f213ac25900d60aac7888a9084a70d541e48fb4842f06ac10b41f396de041c587407d80d601f4129827505020ab475881f2855b012c0f890ff15190a060358253050201ac155ceb114910a060358253166d09d6035825304ea0a047588ad0854b0aa4800428180964004389867d19a62a7a13ac06b168a3ac452b4253a126094a0aec4d7067a14dc20887170e9e163c7af80330ce60572129d06104e9083e01b804b19a6029433d86791e161bc44fd8ecc834b00dc0258cd3041e069203ec06500fa01ac1558253050202d418684430e0602a456588bd1182111c87c428180d602d415280311d123bc414042a580960a9418684430e0602c445e844718f1094e568804b067a0bac035825318fd0aae032807d13e601aa154cefd11c5094e018805b19663ad466980a502662f4c33d8e3d0cd603dc73d407d80fa0aa41298a5485532d0c03ec07d055206e42fa806b0a0e117c1558a490072400c7bd42ab816a01ac0188f0d068a2dbc223830d088602c445e42a98552096452442a980d63c3405a806b061a2dd45bb80a9210901f603582a9166e06e487e845f00fa3dea154c2a9166e2a7c1af8b46855301ac0228f0d00d631fc152c2a519010a9e38886f1026d0a966698ef121f504de30081c1112a00b486f4065826e0192151c5430ba63f147d9429f8bb210f47d987111bce36e470f429d815631f214ccabf197d0a4e28d9012842f238c081821684a73ac4035406580d6094c1498299057e2a44567806503e73a84552406595a201ac4d0843d154a07cc55a833d00ca3dca0f9c06b09b60a7456581a9087a06d41868ff112621c3c228861703e50a7602d833d05d60ee460e90cc810f10f41ba80a91ba21a5c043429b81e217641ba8bb6853301ac1498253052f444c524429384a601ac14982971d622b2214bc04b067a0bac54b8c97157e324c14b8c9906aa400438786fb02d239dc17f861709aa0e242288c70852f07c4635429380d62cf47588a4e84a701ac0558252850f137c36c4057808a00cc2da8f8900ae234417c42759e1a2a7a129c06b04a609d47bd4145828a31aa0aec04b082214dc3878f391ad2057476b42758e221bc47868d8115e504de09b806b03720cec13a8d7908be0a5c0fd828705250a5e19d81b91af23cdc2c0806109c201ac23882770156444c565870314910a5605a910085273ac4566427580d60a44788827515a10a46055806a850f403c01c900284eb292419e874b0e1e35a47658aa4826f01ac09b827515e20a0e7868cf284eb0cec0dc8f371af2160422f806109c211c413b897704ea31dc5648ee119e109d6129803904fa40ac13a90dc826f01ac12c8b6d159204dc0188f1319ee0a06221816b041e0d8209bcc99026e31aa13ecf0d149d09de1aa823504a109d6388870f0de239dc17c83550072324a134c0450635098e7cd8caa841f083c33c4259a0c601aa129cf0d152d09461aa89811af60862126c05d1dcd091e83c8a96840b012c102424181ce296a11fc1b70bd63cda04cc6c520a9007600e80988137007404d4091803a024211dc01d1d1d08e600e840883f300740fc4237803a3aaa11ac01d0b7908ce00e8f32844b00747574223803a39fa110c01d1aed056e00e815a8433007419a42178dda1a12102c1cb09ba0d1a0fbc0df1d7107d60d38e2283e7363437d8e35211a3d320f3c75b1cb505f65ee8b2a829715040be406b80d6290453e814b03e606d47dd891714ea00b453d81f703ea079c54341f795123d7c543860121be1e1c53b41f380d6290453e8a7903e629ec0fb901283eb0ce40dc8d7903ee419a0f9c06b151229dc0358a7d1482012c7978a8502963b2c0e584dd03e21a1454386c5220e06bc53a414b80d629f45208a81029629dc53d81f3040a2a220f9c1f303e22a1a0f9c1b5067607cc5448d7908be29ec0fb8dea83e73b2c34286f11c5229ea0a5c06b150229f45208a7903e62a1c0fa8a8914ee136c175834300b605f42a18a8b1fe21c443878ed31ea635a437d83b715063b5c7ba83550c2e107a032c203006a04cc0d582eb0e221c3c3598ed300ca1bec0a583bd077611ac46d8f4c83eb29e429b8a771d9636ec6fa41e79b02079c0fa41f380d62a0453e8a7b042e2a240f98a76842f2904102ce2903ef146c0fac245150507ce0358a7d1482012c7978ecb039613745428685033e1b148838a7483e33b2c77e8410832f095c1e2810f1d061a1434d86c5032e033a0bcc2f702f20be20f3c51b1b0107761bc83e8838f1dc4387419b89c208120cbc00f033505f67d28df482af3d3c7f741498b96099209cc3b9084a0faa088c373086a3d0a047c72701171a44043406b82ae04e40a48197011e14440188045067a0bac08881b5011605f403541118a220cf408881c703ce01ae4fe89f9011a150c61a806b075230b2035c04507921b8c223806b1c7d071e60d8e751b0104460ee8b20811f065c0ab8139011e0522035c0ff071201ac3ba82fe811f00c419e808f036a04440e38b2882231444779833d022205f6018833d1b02)) (q (ReplayFast.packedGroup 6 0x4040b8c1591d762f4a080c2fd00ca01ac0438005020204160ac8bd082030bf403280c580d6021c002802b067206e40fc84e11e6e1e7c01780a5033230940628bf6819b069c0fe4087800a28fc17e802b000a01ac025808714de0a4455f8f2f14d607e453840878056001417e8065067229bc0dc8a5f010e29c429d8204810f29746bc84e11e6e1e7c2c08fc114e608545308545123d00161548f11010e00ac19e82fd03ce00140e28fbb005a01944b28a48800b079c52280870552079c523898d132206ac12b80cd0a621c4400286c51e523cba066c02b010e0aa40f38101148e26344c8833d05fa294c04085110199040617e80650a621c4c33e87110d6629141178a430352119c27640cd9ef2001612b81ab09b60384388870f0d8a1bb406681a1020a04040b8800503a607fc14441f39bde22aa0f3c2a50551021e0f9828d055200ac0f3808714aa3aec5d4408780560aa414681f303ce0cf452a804519a6056433c867d0df61c4c17f80c50712341c0c9808683cf038403a88e31d6a079c3438d6915f21bfc3878db51eea0314581838903262c120f9c1b9051a0aa401582ad03e606e415682b502b20ade75d8b74856b06e41568ec9149107ce0dc802b067207e46bc845f056a05640f942b59492413c52842ad81c201d44718eb503ce1a1c6b486ff0e1e36d406282b5055a2b4215ac1f90f3e2bf2156c03711c61a143438d690de21bfc38782f91e9a12943ae428d80560aa4156828d055a0bf403281af1d922dc2156c33905fa01943b980df1f76238c08186850d360ab40a080751d6a031c12b8ab0855b238c342869b02060ce417e80650ee6037c7dd81af00ea3ad40638abd04ae2aba154c2fd00d50a4e0fc8f91162a2d045f8429185fa29b47c88080851b3b245b9428b9d9201aa102c48b040900ae13a802b17960bf40358ac91d6a2db2141ca9108ce2b3a13ac02b04ea0bf4531911300d509d601582fd00d60dec14b424785fa015a0e3c1c71fdd00ae17e806b00ae0a0c0ac8a4f05fa015c0258f2f00d62afc19e8247050600dc4b28159036200ac5778af5067609d20acc1592059091e17e805700d60a0c123828a82b3011466980a50cf22dfc37d815885172cf452784692115091e14182fd00ae01ac1238bb5006e1b74534424791c61a1434386f10cfa402c123428385fa0a42140c5371c2509f6073807500ba04cc12b866d0d3a372213acd790a3639ca0f3c04b03cd09165ee8b92845f2cd47458a46829b069c099814c842f2dcc5248ef3166d07f602281fd1afd083e0d389bc83fb19ec35989bc83e3110c7c6419b80963cbc6a38c972016091428d8d3a82f336e426d83e11da505ce0cd860702bb0d540b940d987a60862055cf5f167902067dd803b067201ac0d887731c4e037c0d780ab01b205e40f8853702ba0aac10b808083e33344659821717a505e610781790a6e07c420882a9045d05e65598a71042e2b0206cc0d916ea168c52440d9807606c47138fbb067a3c3452b8a3f148e291429b8411006e06ac12b90050e220a2422f81fd184102ae0358141015603647868eb517a103665818ab114de3b2c12b810300ea265a055ca551e1a2dca043cacf17a2041c67e40818d422ad202bc065010e05e4035808104ea09f402b804b067a1d2c389867d0569015e0d8843d00ae03c40d58ff10bb2063c388870f0dc2237c6b4845f1ad630840e181fd051607aa02bcff100ae063c0d8804b00760cf417587110e1e1c4c7698d690cfa0edc6b58ed7038603fc0f580ab02d203d406c80d7051a41420b4ccd31569015e807818f0362012c201843d0a2204fc38b870f0e1635a46b581c303d60b6402b90b301562f5453185430ba6192c307816880af1c4c33e870f0df61c443788a6100ae2f0a13ec17900d609d402580ab13ba2a9213ac17900d60ab4807422f8d42297a0bcc06b02f2012c55f911115920a4c577419f80663e8a0bcc06b04fa2db2040c17900d6067c040828302f201ac0cf808109c20cec035804b00c20a0455f8f0d1cbe3dac67d847d08ea09da0bccf9100d6067c040804b13ba09d2040c0811a820cec0258abf1a7208ec0cd8bed1a8a040c222874482e70f4c274821881033e44288813f0886012c67a8f7301021c4438786f11ad235ac0b9803702f1067e035819f045e3e440558b72833f2e5c7c88b94810f0194043819e856b02ac6698acc810f021c03542ab8d422a920aec6a114c5021e043815c84d3012c05589dd15a1057613482ab02ba07c4655415d82ba07c455542ab99ee3c3457a426984d20aac21e8f95055b1c4c33e80ab1c0e2922155c0ab16e909a65b690931731067e0cf8064845f02ac5b8419f845e09a40cf8280850702ac680428180d602ac566419f80d6067c13ac0ab159d09a61178af100d6067c6a38b971ef61c3c6b48ecb198108be035804513ba01ac141806b033e3c3467a4087827e0dd40434119806640aa043c443067a0d643888de707de1c4c38380ef01523b3c08c80868457110c1348358823304641da416b867633d209ac0ab155501f6117822b022a3772039c3271ced0196032806b00fa09640398275026a1c0c7588aca826b1c0c80087130cfa3e9c54c407384b201ac13a807302d6016c19c823309aa0d541e483ff0a220f7419e82eb1d624004388870f1b721b1436c8d690df6) (q (ReplayFast.packedGroup 6 0x3aa022c33b000a0bac270809d006a40bc119861d1572012c59d8a4d17122d3c5898031008a066a025c0050096033204ec33b000a13840cc8b3b16d62c9c0d2902f013a2e1a0d2c213000a2c9c5b58039067606e479b8d790b021384238827717122ae40d28b8701e210a41dc845c834b001455c8213149a01145b58039067606e479b8d790b021384238827717120bac30e8b13169e066e1e2827c83330cec0dc8f371af2160410984e108e209dc00282fd00960c340cc902f1316112c1bf80b5086e258448a81a483330cec0dc8f371af2160410984e108e209dc0028199067606e479b8d790b02084c270847104ee066c225800515720bf4186821506fe02d448a892f12c2251c45c827b12a23f541d78962834b04d467241a195c603bc53f414b829630f20cdc0051572012c19d81b91e6e35e42c0821309c211c413b861d019b033434286870d3619f40cd8cd32051066e52d8a7f182230fc12b80751c5d06666148c75158e3b8467340cd9dae056400280cd187d0606219904082f33ae4354417382ba36ac6bc4171866e08542c585fb07f905a62c390e70705056608681da829f0574128414d86f23cdc6bc85cf08be196a062c09d164d00d6002803515c600bc69184e1018a053464581831d1619e473b83551a423e5c61e414d867606e479b8d790b0200bc51984e108ea30f413b814b814a309469040cd8096001474888e317c500d60628005006a33a404c8ae6806b00d402584e1000a0cec0dc8d791e6e173c2c08173026a053476f80cc826b2b1c614899d19cd03360a580cd077230fa01ac33b00960d242708005026a05345638c2918ea00d4885818317923e5c11d8ce6829b0014714898f0df20d540a5868114fe3a2c602414b9d7e3b445724135836e012c1a484e1000a0cec01d81bf00523cdc09a80df0b9e052a09ac1351851052e002898f019a0d5481341358052442c5e44125a03604162ad83db0aae120a049c239012504063278f3481b32dbc7638a5081a32cdc7638a42813b38a437a8d850c121bbc6b38379006e3b4404e8b8904762c4a066c37907da38a2062c005170e2dac5268ec7164d029e1bc865a81333b1c62040878a823272040c3371ffd01ee02f83c3050d01de27280d880e70dd4509406581321c42013cba70a7a2e92007c54321d100160078005007601da002c00505fa0962002c073067a003c040807b05fa01ac03284a3061e001401382b7149101ce19e800f010201ec17e806b00ca0ce4251830f000a009c10b861d03723caa013c3cf05fa01cc04386871dae03fc06b80191b9603440138ace810f19f437f8db51f4e2b42039c04b067201cc0da81c5003200b42d580ff1dae1a1c33e8f2b1c062b3a039c61d159e050463e8cb100e600bc4768e8b03060532040c00f01ee001203dc33d05fa019482682fd00ca13ac25180bd042e14c438786fb001e00141e782fd09460c3c2a08e691e9a03fc24480d700323b140f2870c80ef06c4713800480e703b40a0405781ee0f3c19c897907f613fc6e68e8c805701dc746400f80ae00ac00782fd048e01ac039833b00f6293c0ac8b6c80f7012c0408f2f157e01ec57a408182b23aec01780a519ee309403dc23b014d01ce579815919e9015e17e8057067a413417e80570a8201ac00786a11591019e05f806a801f0bf4007806b00ae09d405f8297067a10f41ac870f0df635a48668db504d2444c040400f801e0cf417582fd00d6015c298854104ea1c44378806700e6119484782f502f204d2039c2fd052e01aa033c33d209a0bf403585310e1e1bec6da8269067a012c389867d0a820aac0a5816908b60c84039400f848e01ec033800f149e3a2c33d86f120162db203dc067001e2cf2033c00f067a0bf4033824700d61d2c38887130de219f48058e8b1491019e00782fd00d6444c521400f800a0bf40358057001e01ec043833b018a019c0668ebb202e2b22066ccf702b22bd2062c2fd00ae003c035807b010e0cec025800504762afc053ccf102b22bba043c19b19e901ee0258f2f04d20cf43a587110de2012c55f800500f63ac48058081959e0cec11d8aca80f70cf43a587110de2012c55f8005053a0cec11d8e2918f1019e0258abf1e5e324c11d8c98801f0bf402b806b00ce012c2a0807b091a14c438b86710e221acc3478db9192a1c3c797800f067a4134548406785fa015c29887130cfa3e9c0354005867a0bf4002806700d608ac51f406780960bf40358f1900ce012c002802b05fa01ac55f8a6b010e29c4797808114d9021e1298a6280cf021c00282fd018a0192007c5931ad2012c02d82eb006a119c0928f2500ce029c1008181029e12e4007839f0111031629887111b72150419e904d1762119c7928bbc810f001401582fd010e03140668b1700d62c3c0d78159162903360628087000a00ac0808b17019a2c2418c8b18819b0ce40dc84e11af22c2c817845f16120334586410185fa0192062c087000a0bf4035810102e2040417e806b010e0014082810105fa0312080c101027e0bf40358087000a00ac01780a5033202045fd81a51f362ef20ccc2fd00d6021c022802b000a040466986790df63dd41c4833d005e029471e80ff12ce070c33f86ab184a06c419c8fbb052605045fc8bf3031e08cc0f58dc705b2108484a410185fa01ac043800500ca) (ReplayFast.packedGroup 6 0xcec74283b7013a06e46bc8f370222084c22f85cf15c62b1c08280d48223027455c833b1d0a0d4c04c84e113021e040e183b7037235e479b821302e611dc23885cf01aa0f6406f81111916428463a4111823a42845f08b871a42044465b411d97922dac6548ce70223069c0cb409986a6027404c8111158e02745738ae3152a11a41bc8deb0dea36140e0809d15c60cec27081a10445044604e809915ce2a54563846915c626ac19d8e85076e06e479b80d50b9e041606f80a6818b2424486827b1215028e341806c8133027419d809919162cec062898b0146324411d8c05014a2ecc21f8d7c818b084c04e8099191601146468c751da2301204cc33b013a0414051823b018a02645e48eb51851026601886dd0132348a082c21306760d4c0dc8f37046a35e47428045020a084c022809d067606e46bc8f370b020d4c27089811d0a0f6424b852d018a00fc0e18111069a01b4343867d007e00c40a58d7f013204d2062c09d06762dac0628b86822300c45c48ce70dba34aa04ec035013a047409c8111152504e604e811d006a04e452581f915b21384817833b0c3a06e40e38f36833302b471e4139806a047404e811189c240bc0fc861d037201ac3cf8199022204e40ac8efe8273041c588411d80c20274068c33b1d0a0d4c0fc84e103723cdc4c0879f1c12125c4db409d80c20cec01a809d023a07040688c85152600bc09c81fb1af205cc22f8c87202231ca09cc98b1912110438886f11c5231ca068c11d131602740688a97154210ec54b833b1d0a0edc0e08d7914ea117c54880ef01d5034604e811d06763a141db81c100c235e479b80a30402117c2e7823b002e443406f80d1167a301c75a8bb4823b00d404e811d15262ce401f8061008a321c55f806a824b172c130411d80c2011408e809d14862a6454b842506763a141db835300c213840dc80d51e6e037c2e781390e4606bc0868a74823b027419d8e85076e01840dc80d51af23cdc06f845f0b9e034463b8c930232301a068c0d1014e300a068c8dd01a1027619d8035013a262c092823b03fe047456b8ae114ca10ec84e8ac4823b00c40ff8061013a07040928173067613841aa8219076e08ec4c580351af23cdc7aa806b08be17f413b830f0472105422c852d023a2f6475a8b7a823b10f448181e103c605dc4a9811d03f9080619d84e106aa08640e08f370bfa09dc24b8c7b117507fe030809d024a07040ff8173867613841aa821907a226040b941ff8676138409283550432057404e81c100c23cdc2fe8251092e14a42098311060507f60fe8c5f185e10ec07541fd887a11745b88f03179d049604e898b03820cec01a8125207207f456b8ad9077235e479b8ac508be173c1f34125813a262c0e0833b006a00c40fe81251a26345419f842f1af2382c66c412583fa027401a81c1067635e4035845f024a04645b4810d1ded07f6051809c83df0294624418b86a6138424a89b681470cec7428353131607042708d791e6e26dc2fe8495092e120a04ec0a300c200d404e8ad7008a00d456c842507722adc19d81b91af2117c0c58ac4838f045c0ac8a65156e2a9c0d3849b1375062e07980ea813b018404e8045867613841aa821902ba06e44c08044813b00d4051833b037235e422f809d1a26336408c806a82232df47808bda813b0cec0dc8f370b9e00d4051811100d60274078843d024a22b47f541259d86336a088ccd516b627840d28cc8808b01142848d9d2079034e8109005084a10ec1a18ba08147028c03080d501be0d4c2708981067606e4742903d046a14242c08607008a034c0888acb14922b240e38a6282230f6c1b5845f06a60edc01c81050f0212540e18309007a0be43778d691b7e044452740d381be0cec81e85090b020edc0698215024a2ad45658a4914f62a940868203034e23e2092c50908be00e40928aef20562a02092c45d087a41d2051c06101aa037c05140d586a613844c0833b03723a1481e82350a12160430380451b96373400b80d507b604141b5907281ab16041a9898107b2116445d82d50e62328c04f80d4814700c4030835309c2260419d81b91d0a40f411a85090b02181c02285cf076e07bc0fe83db06d60da40928781092a062c0e181d71e8a131408080a303fe2db2092c33b1d0a01841a984e1130206e481e82350a12160430380450b9e07bc0fe81248147028c4b341ff886a0fac6c287151fde2dba0fec4e1130201841eb83d91b56116429681c303fa0d0c01f806d0d0a1a1c6f3867d1afe33ec09c8cf283fb2db45b78ea3027107be030835309c2260419d81b91d0a40f411a85090b02181c022845f03de04141ed8781092a062c1b5836903ae3d142628309020200f40518b7e83df0cec27081b90a12117c01882f90dde35a437b86b700c20d4c4c08e85207a08d42c083b707ae0f646d584590a5a070c0f7831f172a2d441078b5e83df173c05341e787b23a120edc0331c49033e067800900e1074e20b8308835f0d0c6b48705175e3d8a0d2c2e9007e016c02a8fee83373c9c7e64199888a10c468c40eb9bd61ca40ee40cd9b2a14aa04ec33f06862df2025c42707723902022c4e106aa07bc10c401d803a08c201ac4e1000a084c19d81b91af23cdc2c080451f2200ec23a8035038a09dc3cf861d1572012c5268b89164e2e4458980a505ba)))) (q (q (ReplayFast.packedGroup 6 0x546228611067606e42e1886b14fe0ee41748015188a0d2c59380b31821015622780c480a302dc0698051066e10bc31280150372170c70d8337067e10bc02a835d0e221c3c38c86f11ad21ab409b80d505ba032c0668a568197043406540d596ca3fb456040559662015454440cb81da060205bc015085e014405b861101a60cdc31281b90195034e00a853d17ba02da066c0a52091031619b891c80ab0ba402d803f1dfe3dcc0ac805501ee1dcc60540b798662b4401780a5184a2dd2028c625002a113406a842f0c4a0334028861101890146217886310c21894028842f03720cfc05b4051989e2cc45448033034a3e740698c0b09aa117c02840cd885e18940668611130e0cec0dc85c281ab005429e80cd0a7a10bc31280d505d214f421780d901ba0cfc21783590e221c3c6f38d691fda2e647c38b6481bb0cfc2178ac115ea295c16e80f1067606e41dc805b021a05e409540d9867e06dc05bc0b7067e0d6408c870f08be35a42838fed0b9e3d245cc40b795ea295c19d805b01de02da06ac2e9067e313c598833b03720ee402d9035034a0d64605871103ee06fa066c33f085e2dd467b8c33021a2b4434484928197170c87740c58176261c16c8da50a1e044205dc9870c46255a05bc3b91d7901c61a7810f1e8e1ccc03840b389ba307472840a7929e09cc4a540938126190c31988f6813b049410c409ba10e0472039c43900e50266138825a804718ec011404b80ba012a04bc3371cf102562cd80b681230d440ef406987a23ab2026c33902d5011e218804680970ba47184045886a02ca01ac1a90195005600a8f91006a012c0538099009a17dc2fa801509c206cc01d8051008a117c18780d501220254105806881230054025830f006a029c04c804d0bea17dc02284e100a200ec0a9812303c218640e8852b031a09bc080809080d300d40258015014e026402685f50bee0114270805108be0354187803b036607ac04a81d703aa196404b873102ee01a409c40918122026c1d3406984920312026c0350096029c04c8015009a082c19d81bf0542397c0f4830f08be027405d82e701aa0874034409580d2087404a40bb89c211d423e8501029d025609d8e7c809b00540268ed480a30cec72e404d806a012c0538099002a138423a847d0a02053c01a804b0132005418780951b26048c06c804d07ea06fa026c04b0132005418780951b26061c0a9803b019a08a4028815b017601341d340d9889a10dc4a9896912d625b425586451a39025600a804b061e00d404c850308be13840f581d703aa3cd46ca8f550656025439880d500d21d5c6d38135018a3c9c06e89e1156e2ae45ad8cc903162f1206acd0f15b6345c66e81191871025601a804b0132140400a8df708b6113421b811702ee025448140cd8096048c79a81e10a5503160b980c501d212b44a682731291029e0308a30813b089c16582c7019901361b6804c8133005419d8f6a809b026c1cd404b802a012c04c821306a612547a285bb09c20b544c08479027a01340ef861702c6133473785791b5a37e42b2404d86a6138424a82d51e8a260423c8781027a3cd40808df10ca2149406a819102c60e440264099809628ec00a404b8132012a02fc15921ae2c9a00ec20702aa057c00e404b802a012c109835309c2260419d8e8502ba1d9c72f404b8096005407e81bd0676257c1a984e1047e327c50f404b802a03f40de833b12be112400a813d06a613844c082130676397c23e81e71ed6173c07e81bd12be06fc74280df076e012c6e7814d00be31445f78d3f020e2bda02fc3eb1b0a1c547b98fef01b22cca025c01504260d4c27089810676397c07e823f1f3e3a141db8f6b037e037c23e85cf08be06f44af85a500960da41b58353013a3cd4114805f01762312025c7e3032e012c05380330866109c0a58b26832f11144bd842f1891012e5638ae500962b8a053cd21014e339a0c5c33f007e076c7b840e981d2255207ec015031611f40df833b027a0d4c27082131302079c07e418b8676397c00a41739252246c1358922829b311c2868cee827325dc55c41358032414208ec2d11f9e097a088cf2d02222624322895a822318fc31e863912b104162cd903081d309ec136893e81ab199c30a8e56813b22c411689830c62255a049c8f30c5a23d202fc1d71c0a0b2c0f54053846e407c2834015802a37dc04e8ab9006a024c6418cb5034e2de400a81f91a1a0cec0dc8f370c3a056424d8bd7022e26ea00ac09d006a024c518833b1a16005402981c1131635e479b81731a22117c2e78cd71a1a109c7534053813a2ae404980351a1628c419d81b9008a335c68683b901e6053200ac093013a00d46858d0f002a027401a809319062b540c18b79013a00d40498ad5007e262c6888c83067630dc077843f014a3a740298d0d0cf608ec6f38bd701d2335a00ac09d006a024c6878cb516f20354049809d006a32d45eb805f15aa2de401f8ab91906342c0d3801481ab027401a809315aa320c0c1809d006a024c270833b0442343455c8c83034e2b5401881b91af2117c77686b11ad23fb461b40938132024a068c0b904360b146c482b281730ac415782431b11026610980d081270cec742835309c2026424a8f4505aa03540e0898b1af2062c650809308ee05cc1e88e33070202e426288c481ab) (q (ReplayFast.packedGroup 6 0x36e4347867d0d5a01640448b370ee63eec06f8b590106048c0974089805e0ce4879847b16b2051c04480e106e22c3c7f985cf169606a4854412b807e444487f8c32824f2db467b803f0a6e3ce40e58caa824b06b4375412384fe09ec8544121819a304a08ecb99138e3262088cf931899043e101889a82133c5c60d41019e2e30c207ec53b1f623d62078c17f02e903ae7c98c4e81b33e4c03540d399262aec6034027804e14ec2a28bac81932e6429d8b948007000c0048f16813b001456f409981e603bc53c408f84c2172404e408b81161b1a00ecb19002a2c5a009cb83002a2e02008cb2f002a2cc2006c0ef011e0fba000c213003a034c5528a7b14920d0426e8001077e040c072810b0d0a1a6c12680110191000653d8a4901b22b3c0dc81cb09ba016c21e8a6301de026455a800115960ee40868c8f001a3d4c6f386c50d4e004c7f5812b04e2068a000c0d9159e0cec0dc8005158a269c1ee80010a7a14ec5698acd16c20dfc1b7400183960d047d987110e1e1a3c6b4800081d30f5419d8dcd01b63aa416782248133298c06c8acf0676072c26e843d01ea116c6e68a910266037456583b9021a323c0068de70d8a1a9c3878feb1456068c09590fb0ae6026206ec1cb09ba0f5475480db01fe09544d1810a81b3072c26e843d068214dc7ca80d90eda1c443878ab514c61b146b480dd01ea01b40858acb001603fc82f85be81b30d041ab4065837237347548cac80931b1482f401d8426034c5688015159e29241a189a1134a29ec0028ac506f6298c00e8a9101b22ad40d6829f0a82150c5668ad3009212545658065154903665488005158a00545678343036a2a9426d81a905462b4c06c84951fb21c4438786c501ba41540678aca81b32b3c56680bd0506150449c401d802a2b3c5248a7b0686007414d8ab4803b00545678aa509b606c401d8a4914f6001456280f508b6036400e8acb01ba1c8c21140dd8772003206cca7b07ba0c441bf80b5015203561ba88b8812306d43de40659abe070c0328fd8809f02944cc401d864e0d540c7849508e637644c0801d05aa14a418480910c360e3c86082090ac900761ea801f0042013c6fd8ea901b60584167801c81a7284434f8b2281a312540e9852a819f070c6af40cd9ca23bf479840cb80ea00dc1df80e501d637ac34c81210d2503162ec846d1db6031437b831d208d03161f68eda81770f1408780ce81270cfc04940b9800a336205bc465204102ce2e7866281270d0c86a4049869a10a41dc8e0d00921c8c26b800c809304341dc8e0d01e21c8c3958d690e0a00343568e91021201bc20384d90256012479e82c31bc500ae07b83cf06723c841fd85f1005501c61a9907280bf02a4543405581da3e0a028c0510c4a017c19b81b9012630fc02a89e105ba03b403883cf01ee1dcc6e685ab02e2323479382031bca2392038cc3f13c203b457280a5002a34bc5f18071024e30fc0818b8880e31a9c6b480711711024e02f81b9066e014431280150126111405983cf01ee1dcc6e685ab1e0e03fc79382cf0286362402a89e11bca0b7405b853d11d224ac1428942816f2bec77f8b9e8167111405389e105ba03b4059844521f61c64356812f02560294535810314a1029e0dc8601205e40dc7dd80fb01720344133409380a2005462b835f185901c61a78eb280bf01443128015086e113419d81b90b86017c0388ce71a422b9405380ef06f2029404980f513c20b742eb872481271894478809311de374c44c40a795ca409c5f180e503ba392c72c40718372189403880bb016e14f406289e105ba255c12588d3014e26142eb81ef15dd029e49b8da1014e0b142e08d9d21a1031629e80f511e203bc5778b9303de01fa05dcf9919fe33c4565853d01de02941ae88f10e3203d435689a913c102ce5fa8afb1e022e7a038c1b9067602cc05b853d10c202ec077807081772fac5778f01172501c61a082e900e23b0c81d40b79a7a3b0c57d40b39f3233fc6788bcd0a7a275402e83bf10c601c675c871121f5017e028801518ae30fc6248c2d15060d0429e8d7480a302cc038843300a2189400a80bb15720b7405b8611066e00540dc85c31572017c1e780f70ee637340b885ab1e4e3f34475892d050a251202fcab9002a03b402f81170196031205bcaeb01da02da065c3370b8623f447083f50a16241c843827911fd031602f8117018a188c48040c580be045c48240bb8c4a0152059c0c500e201440598ab905ba18942268433002a0cec0dc85c30176349c308895d170e04340cd8904817706e431280150676170c1748ab905ba10cc1dc80f11b661c8c0658611069602ec435895d0d5e144c0f1893c819703c400a8aeb016f02dc5c740c580e201440598ab919ca03c45638b6b016f04347f68e99030102ce0db862500e2014400a80b30676170c05b834b0c2210cc06280cd019632da066c10d169d032e1dc84070e5e379c71540c58c4a11342198611018a2e1c571810d03960294482893d144a235a062cc09031102de00a8ed11a4d02ce0db8625089a01c42198051002a33b4672861106960cec2e180ef214a23d407a8bc880e3014461480b30c4a01542168625066e00540dc85c3164e304453f803f03722ae419b8015188a18440e5807114b60f3c07b8773180a05c40d38920816730f4312844d086e) (ReplayFast.packedGroup 6 0x334c02c800902f641c40a3405197262ca408c80331eee1c44347845f00a22e6c7c28b5f1e2e002405290f280cb2e64594811900663ddc38886f105ee15dc38c86ad0e2e1d3c387843113ae274c002804905d225940328f5f09ae14dc2308b3d0362063c5a88ed900f60f042a887210e763c5c02180410922148428f8941038607242028b9b21661b6c5af82db015e04b2034c00b007e021c03a8069157e34e40668cbe80eb0004005803f010e016c024803305d2128c03a807f03720224046803b031e11e40b2813112ee0d6478587110de201e4335408d980e2afc6494089807e022414c8c1280ff313455f8d3a80eb00fc03f8074810f313c55f8d3c80eb3d7c29b80d2801700040248033001601d40648e1280eb00cc07580331f2601a60908c4a80cb01240198965010e2e546a18f1b00fe27aa005c005042601d400581b1031e01944ec8b7b172e0cec1898479147639141bf85851cda01a47404065831e06c4019806506760c4c23c8a3b1c8a3c142c28e6d1d020dfc03480d880cb00cc088400b809200cc0328b290886002a032c03300ca3e4c603406580ca00cc0448f931825022601f856080eb0124019807501120a045cc4089894600cc075807f807e04fc29b84111e72067c03f86730e1e073c0e681cb047a35a46098a151f86061203ac07501562e6203ac4a3006601d464c8a0d1416051420840759ebe019608e8c4e80930d0c1a08b98806b150405b401f80661c6a005ce6706b1000e1a08fe48003000c0008ac91492007c01a8015159e29ec566834306722a940058a6301ee1dcc0f88a90801700545678a7b00162b3201ac00315a229ec00f8acd0a760c4414a401f800629240008ac9009200545678a7b000a2b141a98aa5003e2b2c0868035152200ec0d88fbb1c4e2ad404d8a63022e095c0d588fa806b292400f8acb002a2b3c53d8005158a2a9424a8353068604cc0d4803501ee3ddc55f8711007a1b141848f411b523c2201ac1a9149229ec565810d09b6298c08b80351c9e024455a401f802a2b3c53d8005158a2a941a980b50152007c548803b03623eec7138ab50136041c531404d8356227200fc015159e29ec0028ac508862a9424a8353068604cc0d48065009a298c07b8f730e221b1482a8f41038609547839043003e0342032c015159e1aa435586c50e2a415400780648093000c52480011592269c5688a7b00ea2b2c086808d159e06e40288ad30bea025c87e8a3b09aa11dc5488aa5026602240e5810b01ee03040248684811b292453d8acb021a10c47ca870f1ad2042c5524075800629240008ac915a229ec0028ac506720d441e48219088601d456781b9154a072c0468a9100763eec0df83131476389c55a90870b0a08441fa8a6304ae076449d408d94f62a940dc8133011203dc6e680dc8113298c0538103156a069c74f407594f6110c19c8f950e321ab403a8a91007606c43b98e2701be278c531407594f6110c7ca87110d8a04a455240658386357c5694007800e29da005c3430206002a027cab3151a2a8c2218124809b040c455402f8a82438a005c1f3140d001e0e5853709ae0d0c2088f390e221c3c00586c51ad2001c0d180c300dd00ae2158aee8007000c002808916d1000e001802b002a2dcc01f8343005e0402015c0010006048c19c802b009a2dc42a08b4b00ea1ae459b803b03623eec71380fd16b22c3c12b8926809b0ce41a1803f009a00ec0d88fbb1c4e03f4017808d009e0192046cc1b181e17cc0d58311124501360178f93009901966578ccf01722f3a015c0010006048c19c8353092a00ac5918b4b014a01d403280f7016a1dcc221808d036a07144518019002e3c1c2d5830904ba027c206811a811b2cdc0528b5901da080c446888f03ca028410a85890999019659180a506a62c3c07080b500c901d60d481ab166e3eec5ac406580ca06d407d888c80cb2c3c5a5809b16b2095c853889c8057000c00081230a220d0c03280f7005e00ac0e280190b5603fc0cc402b867203dc3b9802f1f2600bc4fe89f91806023405685431e1630d4210802a80cb0d0c03281b5038a3eec01680b5021200fc75a80751806303c51081a9015a1e12032c0650213444452d406586a6026c01f8343024e06c405a802f1d6a042460785f303560192093c1271d6a300a093c02f007e0d0c05a81091d6a01d460785f3144202b43c54123985644445b641078356095c44e40fd8292421c1e6404f8a82013a05cc0e302063bd41e5868480cb02b444e404d9806303c35c8c2e800700040268003000a2da2001c0b9000a33840018cdf00d60294017800506863ad47cd8c251c7a2f1c07f80f700c90226888806a809b0004001804d0112048c5ba8b73037202b405a8b23088603f401d87731f76389c5ac8b0f020e2dbc1a880771696099412b88b511660fd451d831081fb2c8c0dc8b3701fa2dc409383cf01ee389c6e680171e0e16ac1678143025618044bc8081065a0d9c84c412b966e2d640b88054824f2c8c58780a700ea2d64879869516961b248784123805e0d0c09180b1184a38f44b380ff0206049c0e58bd31a0a03dc2d581b91b99049e07f8bbd01ee01946584123986602b47cd8c0e81132db467b802f015a098a041c1031d363aca001c127067204ac5ba8341005e02b459184110006110c38887130e32))) (q (ReplayFast.packedGroup 6 0x3ec54e8019003629bc2d58f07156203fc12a80268037002c0018ec9150d004e0058003150e02fc579400b802a000c005809d0016000c00280070026006c553833708b62a4c099806b005200b407c81c11b9a40dc525845f01ba40ac56c401b8006002c002828b14c9004e00180050016292c4f38ad68017001c0e08013005203d400c80170016180404089790b560d9c00f8311065a0c12005c00b0006005401b8a571ff22bd2009c00b000600545388ec91511002e001800b000e22540e080fb1f76006400b801b003a02044bc85ab1e0e0d9c07f8255003e004c52981fb004f13740e5810b0266268a00fc601206e0cb484c401d8016029c003401b854e3cc2009ca8d202e2aba005c0030026002c1a0905a8027004c221834106b21c443788037000e0cec1a88077036a018400a82f908be3e1422883510a0e142479185fd09c606746ed8eb68027000c00a80371502427c54440119532360c556400f9526360c553400b886a00aa003c0270672001c07b8773000600040058015001e29e45238a8f00260502007c00f01ee0ce43b98011003627cc521401b867203dc3b980111ada2914009cdbd2001004653b8d6d14e9003e00a833901ee1dcc0078a868017009c19c800701ee1dcc00180010016291c5608a8f1546004c0e5814120aa14dc2368d8d0021002e19c80f70ee6004c005800f0036424c54f401b88da35b4027400b9512290453b8a75150e07d435a800a80270ce407b83cf0372373406b8e8d1e0e0b3c196808e801f2a7402f820301da0a3a005c46d02cd001e001800105d2001c00a800b001e29e45308a4713c205041a18aa309b6393a007c00f17ba29aa007cec9002a0ba45208a83150e0d0c1e280e70dae29da005c0070426000400180270016441453c400b867208cc26a8015000a004c52d8a65147e29bc52f800b068606ac539800f0a86007a009cec90025002e1e4835500fa111c0c986e30c2e0e4c1c781151bda002a009c3390466421c273815d002a290453b8a870686095c0d58d6d14ea06c4491831120b20ddc0c78543124a006c54580950325001e0008003000a004c003806b14ca292c56f8ab701c6040c00e8aa68027004c53c899b133e29845238ac1008e2782009c0351d9229045448a83002629da003c2130002000c0138035000e29e45238ac1020640043878d6902162a8a01aca5b13e628fa003c351006a3b24003401d84ae0072003ca411512001c543403586720f2410c81b900ee138c76483c914822a2453b803504ae039c22390fd07ee007404a8f56806b2a241af8a8a804f000c000802700672a044f98a4e804f00040018099006e011200ec4dd0396042c342869b0d8a43dc063401384ae0f1419f805d09ba072c380868b0d4602ea008c7431e49002e1648662801341b4038400380020044004800302fa0054049905c800700040018011001205f419c803502fa02945ee89db13be2e745a98b3f20a6002a008c0030002002400e8011000a06e400a84eb07920ce40199115009a004c10c804908860ddc66580f700ae4194811803d01d2111c1c480271efe0c2425e9036802313ac1e48339006601ac00883510432404c1bb80ad06be1bd45998609088e17d402b8e211d26296a00ec009000200740da81b1008244540588051008641dc0a04051a0ee2cd2021d09b138227140058b4880832cbc5908b1f1ada2c7200ec001000600240208339016a010c00e80358ee6037c74b401d87920ce4002804d0162007407b8e270032005c75480db0226023c0288035169a004c4e689c900162ce201ac0351686110c80990650df20e2434080711eb22e8a01ac0590886419401a838900e207ea02ccd811b061bd437c87090d02110c1d88f5900e22d52028cba913d226cc5a2800b16ad01361aa8351170500760588ec9003a2c244dc89b500162c2a024cec91631010e1e4833900d62cc459783cd015a0ddc2738b1f008600ec7dd8e271642421c7e9804c80872cbc58e846d0352229471b88a0808344541a09091165d006e00d8249099a134c24a830c803f17547e2400b88da36040d486c316fe1bdc76e816d00821b2407840099cc20002001c0030a220004004800b003e3b0c008401f8016002400180010066007c028804321020122028c00100060024005801f006601244b2854108ca362c01a83150dee108421e843b049e2ccc028816e809302fc596401f803e055c021cec31655007e0198355003e019a01ac0330069007e24a80430092007c84180450a86037c5998dd50ee5012658e801f887a386470b801e80870d546c086f90de61a043898151009210f400fc01f00863f72024cb1f1666033c361400b800200cc7fc8009800600047308245002a39845cb8033165202940058b3d00122d4418a8049172a15042328d8b119e408437b81ab084211141278b5f1736014627b861705ca02ca024c00516f60d4c24a844319964194021c03d1f55002e00a8b9713ae274c288846d1b022dfc37b86f900860104364868100b205fc0ba8b50801300145bd8353002a2e5c0198965172a063c24a84431ef23c5c05887110e2600f4378870706120be41c4845f0765000e00480010016000c05f8b308017000488b800980160124000806917262ca408c8f7708be1c44389868f0cfa01945cb81b900a22cf40df80df014a) (q (ReplayFast.packedGroup 6 0xa46e6808112f2007400b85ab06e20d9c001801f05f63fa4008400da206003200cc0231d2e002a004c45f08da40dc0074007801600647dd80090002001c74b4009807606c4713400587ba00140044023800a01c2010c00500c100760028034803700140194019800a00aa009c005004d0046002801c801f0014009400d800a0122005c00500350026013807100363b1c019400781da0902002c007007e00140124007808a001600380150009001e006806d001a39840354005800a001c05a800f00be002c00080ed0011002e07d8fbb00160262007c33901ee1dcc04c800f1cc20222007c33901ee1dcc0548055001706d46c08d830df2014434088e6800f001405a807b00f2002c026803f01520ce407b8773013201540d48133038a006478382551e823a1c3634005801e015c1b98ebf016a0dfc04480a901de225c00388c900a201040d888a109e206ac002800101ea0162007c07900f601dc05880b506fe03bc1ba8085112e019c03180f5114200040d5804c801b003419d800f0ee606e401080110162144405a802d005e0c44011837f01a900b60c78479062628ec8048dfb1cda014c6d090d8804702d4017831106fe436c03b400f801a06e4010801101620d3c00783dd08723afc011804300ce02d41bf837501de228444b80f50002069c026400f869e00b403b804f011d0036010800d00fe01e475f803900f90036010800f01620d3c05a803107ba10e475f837f0046019c1ba80ef112e018c07a88a100021764006827b0e4900c6010800f007e00c401cc02f005900c66658076804b332c03a402381ca020a010c02300f600c4022843906e60f740d8803b069e016c288837f016a02a407788a100720cec75e8051077e072c02c88a9005207640f181e1000239f445b8025004209ec02988ae807303bc1b988970872231c044804b00b203d400085d9001a233413d821f116d00c6011807b002206c401d834f008e389c02c808d03960142011c03d094601ec02e83dd06e60dfc0228041016a02a407788970046001e018800701ea0002011c0ef015200e41b9843905ee39047a481ed0dea0ef410186ab0e1201cc011812e807b010401e804480bb00b402340579cc2011a00fc1b7003d012e1a784d70095013e0e5804e80ab03dc000806500a900b6008805d015203dc1a78057038a006401685ab1e0e03fc12a806900de38f4028406f869e13740e58133134601ba034ce3d0081015e05a80f70002026402b8065867208542c2858b209501761a78091010e0004034805f037201740d38064810f01a4053805e80d300c401f8ccb001500c6018807a80bb00040548091016a017410682150436090c2a985851bfe01a2018c03100b101a6453889f04e2227202ec0b50125015e054805480633604306811e8007000c01783390ee6006c06f8e9700e100be19c877301be03dc004800b80ce3ad403d40099d923a5c02c40038006002c05a802f003600ac038831108d2436c0b4800880170d3c0dc800b007a00c402b80f71b9a3e2c2d54057806200fc0348d7f1d8219ec08186f11c92019a01ec311016a015c03d80a906ee11a445c8169117d002e1a780430082023c0e5803c8007000c01580bd1eba0026017801b0622060c0588911032a22fa001c34f017a017407b8099000600040e281b5003200b42d580ff012e3b04044805103520252001c099000601e404480ad0116021a001c1ad0012000c00540998086398402040979d82015a02ec0b5017a0c4402e806900be119c05488be80bf01e4764805e812b0c44499405d80863b2402e406580a201940588031020638f2034c0571d6a01a2049c0a9021d024602e8eb50081002600480370099023e01f80a31fb9022e1bb808a811b040c08f868d00dd022e0768203011607d2000c001157102260008ae8810f000465d407f8002310a03ec0011a4901ee0008ac680f3000467540778002339203ac001185101c60008b6a80db0004676406b80022baa034c00117c9019e0008bc880cb00045df406180022c4a02fc00117cd01760008bb280b30004533405780022b9a028c0011551013e0008cb6809b0004654404980022d3a023c00115c501160008a7e8087000463a404180022a5201ec00118d100d60008b8e80670004593402f80022e2a015c0011675009e0008b86803b00045bc401b80022932009c001171900460008b27001f00041a78a7f007e383c33c8d6900da072c608400388ce000a005c00119d234cc6b681fa8013000465c8ca90a6632ea003c1ad06f203cc062400586f2032a001c1f50d6a059a000c00100120014003801d00360d0c00181b5038a3eec07d802d12ca2abc6c181fa80130014003801d00360d0c001800b150e2bfc19c81c51f7603ec0168a9d08d240ac8028af90bf200ba002c003000a00440048007003a06d47dd80fb001d004600480130426001c00e800306a6125419c81b5038a3eec07d8019002e01c4082802717ba0042013c233079205741c784e70aca17b40dd83fd081a102c2c585ab0a560b3415840098026001c00e800300162a1c0028add038a005c0044013800e0074001801315120714016801b2186354200ec0030066279c00dc007036a000c005801b1f7603ec5218a551b06291200dc003148202fc5274013a126001c0da8003001629540098fbb122e) (ReplayFast.packedGroup 1 0x1b004600140098007001600dc00c80df01da03840008021001200340078015036e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22055 : (runProg 6 (evenMask 217) (s22055,get4 s22055 0) p22055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h24 h36 h38 h44 h70 h72 h74 h85 h88 h98 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u88 (R u72 (R u70 Z382 70) 72) 88)
  have u68 := (R u88 (R u72 (R u70 Z391 70) 72) 88)
  have u80 := (R u88 (R u72 (R u70 Z393 70) 72) 88)
  have u104 := (R u88 (R u72 (R u70 Z395 70) 72) 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s22055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4416,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u10 Z1321 10),(R Z6327 u80 80),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2388,(R Z7400 u80 80),Z2388,Z2388⟩,Z3204⟩,⟨⟨(R u10 Z478 10),(R Z4712 u120 120),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1515,(R (R Z6787 u68 68) u80 80),Z1515,Z1515⟩,⟨(R Z2590 u98 98),(R Z7530 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3359⟩,⟨⟨Z725,Z5261,Z725,Z725⟩,⟨(R Z1788 u36 36),(R Z6880 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2796,(R Z7763 u98 98),Z2796,Z2796⟩,Z3649⟩,⟨⟨Z1004,Z5820,Z1004,Z1004⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z7142 u71 71),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2977 121),Z3891⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4504,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1382 91),(R (R Z6538 u98 98) u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2435,(R Z7439 u80 80),Z2435,Z2435⟩,Z3260⟩,⟨⟨(R u91 Z558 91),Z4957,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1542,(R Z6805 u68 68),Z1542,Z1542⟩,⟨Z2646,Z7562,Z2646,Z2646⟩,Z3447⟩,⟨⟨Z784,Z5442,Z784,Z784⟩,⟨(R u101 Z1889 101),(R (R Z7071 u71 71) u80 80),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2829,(R Z7803 u104 104),Z2829,Z2829⟩,Z3738⟩,⟨⟨Z1067,(R (R Z5989 u68 68) u98 98),Z1067,Z1067⟩,⟨(R u44 Z2227 44),(R Z7166 u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3089,Z4116⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4568 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z1404 27),(R (R (R Z6733 u68 68) u71 71) u80 80),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2452 44),(R (R Z7464 u80 80) u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3280⟩,⟨⟨Z621,(R (R Z5017 u36 36) u120 120),Z621,Z621⟩,⟨(R u27 Z1570 27),(R Z6837 u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2681,(R Z7620 u85 85),Z2681,Z2681⟩,Z3512⟩,⟨⟨Z887,Z5599,Z887,Z887⟩,⟨(R u37 Z1961 37),(R Z7091 u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2871,Z7837,Z2871,Z2871⟩,Z3799⟩,⟨⟨(R u70 Z1141 70),(R Z6125 u71 71),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u37 Z2287 37),(R Z7331 u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z3138 121),Z4204⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),(R Z4657 u120 120),(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨(R Z1495 u85 85),(R Z6768 u68 68),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2547,(R Z7486 u80 80),Z2547,Z2547⟩,(R Z3312 u120 120)⟩,⟨⟨(R u10 Z672 10),Z5072,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R Z1628 u24 24),(R Z6855 u68 68),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u101 Z2729 101),(R Z7739 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3599⟩,⟨⟨Z930,(R Z5754 u36 36),Z930,Z930⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z7123 u71 71),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z2943 121),Z3859⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R Z6154 u71 71),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2335,(R Z7371 u104 104),Z2335,Z2335⟩,Z3184,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4432 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1348,(R Z6362 u98 98),Z1348,Z1348⟩,⟨Z2411,(R Z7407 u80 80),Z2411,Z2411⟩,Z3208⟩,⟨⟨(R u10 Z483 10),Z4728,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1521,(R (R Z6791 u68 68) u80 80),Z1521,Z1521⟩,⟨Z2594,Z7538,Z2594,Z2594⟩,Z3386⟩,⟨⟨Z729,(R Z5317 u36 36),Z729,Z729⟩,⟨Z1817,(R Z7054 u71 71),Z1817,Z1817⟩,⟨(R Z2802 u120 120),(R Z7768 u98 98),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3666⟩,⟨⟨Z1019,Z5850,Z1019,Z1019⟩,⟨Z2170,(R (R Z7147 u71 71) u104 104),Z2170,Z2170⟩,(R u121 Z2981 121),Z4072⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4520,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1388 91),(R Z6556 u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2439,(R (R (R Z7445 u80 80) u98 98) u104 104),Z2439,Z2439⟩,Z3266⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4970,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1546,(R (R (R Z6810 u68 68) u85 85) u104 104),Z1546,Z1546⟩,⟨Z2651,(R (R (R Z7589 u85 85) u98 98) u104 104),Z2651,Z2651⟩,Z3470⟩,⟨⟨(R Z799 u8 8),(R Z5454 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1894 101),(R (R Z7076 u71 71) u80 80),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2853 u120 120),(R Z7807 u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3746⟩,⟨⟨Z1102,(R Z5994 u68 68),Z1102,Z1102⟩,⟨(R u44 Z2235 44),(R Z7170 u71 71),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3101 u108 108),Z4144⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4584 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1424 91),(R (R (R Z6738 u68 68) u71 71) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7474 u80 80),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3284⟩,⟨⟨Z640,(R Z5025 u120 120),Z640,Z640⟩,⟨(R u91 Z1585 91),(R (R Z6842 u68 68) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2693,(R Z7688 u98 98),Z2693,Z2693⟩,Z3524⟩,⟨⟨Z901,(R Z5612 u36 36),Z901,Z901⟩,⟨(R u37 Z1971 37),(R (R Z7096 u71 71) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2881 u24 24),Z7841,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3816⟩,⟨⟨Z1163,(R Z6133 u71 71),Z1163,Z1163⟩,⟨(R u101 Z2304 101),(R (R Z7354 u98 98) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3149 121),Z4220⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4668,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1500,(R Z6773 u68 68),Z1500,Z1500⟩,⟨Z2557,(R (R Z7493 u85 85) u104 104),Z2557,Z2557⟩,Z3317⟩,⟨⟨(R u10 Z678 10),(R Z5144 u120 120),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6860 u68 68) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2740 101),(R (R Z7744 u98 98) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3616⟩,⟨⟨Z934,(R Z5769 u36 36),Z934,Z934⟩,⟨(R u121 Z2096 121),(R (R Z7128 u71 71) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2947 57),Z3864⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R Z6163 u71 71),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R Z2351 u38 38),(R Z7376 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3192,(R Z4332 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4460,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1356 u74 74),Z6388,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2418,(R (R (R Z7415 u80 80) u85 85) u104 104),Z2418,Z2418⟩,Z3219⟩,⟨⟨(R u91 Z541 91),Z4909,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1530,(R (R Z6796 u68 68) u98 98),Z1530,Z1530⟩,⟨Z2618,(R Z7545 u104 104),Z2618,Z2618⟩,Z3415⟩,⟨⟨Z747,(R Z5376 u36 36),Z747,Z747⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R Z7059 u71 71),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2806,(R Z7775 u104 104),Z2806,Z2806⟩,Z3690⟩,⟨⟨Z1030,(R (R Z5959 u68 68) u71 71),Z1030,Z1030⟩,⟨Z2211,(R (R Z7151 u71 71) u104 104),Z2211,Z2211⟩,(R u57 (R u27 Z3014 27) 57),(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4536,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1393 91),(R Z6570 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2444,(R (R Z7450 u80 80) u98 98),Z2444,Z2444⟩,Z3271⟩,⟨⟨(R u44 Z583 44),Z4991,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1551,(R (R Z6815 u68 68) u85 85),Z1551,Z1551⟩,⟨Z2658,(R (R Z7594 u85 85) u98 98),Z2658,Z2658⟩,Z3488⟩,⟨⟨Z830,(R Z5466 u36 36),Z830,Z830⟩,⟨(R u101 Z1899 101),(R (R Z7080 u71 71) u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2857 u120 120),(R Z7811 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3756⟩,⟨⟨(R u88 (R u70 Z1133 70) 88),(R Z6018 u68 68),(R u88 (R u70 Z1133 70) 88),(R u88 (R u70 Z1133 70) 88)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7310 u98 98),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z3106 57),Z4160⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4600,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u91 Z1429 91),(R (R Z6743 u68 68) u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z7478 u80 80),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3294⟩,⟨⟨Z647,Z5033,Z647,Z647⟩,⟨(R u91 Z1592 91),(R (R Z6846 u68 68) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2698 u120 120),(R Z7695 u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3564⟩,⟨⟨Z908,(R Z5708 u36 36),Z908,Z908⟩,⟨(R u101 Z1995 101),(R (R Z7101 u71 71) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2929 57),Z3826⟩,⟨⟨(R Z1170 u24 24),(R (R Z6138 u71 71) u104 104),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u101 Z2313 101),(R Z7359 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3160,(R Z4276 u36 36)⟩⟩,⟨⟨⟨Z326,(R Z4680 u120 120),Z326,Z326⟩,⟨Z1504,(R Z6777 u68 68),Z1504,Z1504⟩,⟨Z2568,Z7518,Z2568,Z2568⟩,Z3326⟩,⟨⟨Z687,(R Z5174 u120 120),Z687,Z687⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6870 u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2766,(R Z7754 u98 98),Z2766,Z2766⟩,Z3633⟩,⟨⟨(R u27 Z947 27),(R (R Z5775 u36 36) u120 120),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z2117,(R (R Z7133 u71 71) u98 98),Z2117,Z2117⟩,(R u57 Z2951 57),Z3874⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z6270,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2367,Z7388,Z2367,Z2367⟩,Z3196,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4476 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1378 91),(R Z6494 u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2429,(R (R Z7422 u80 80) u85 85),Z2429,Z2429⟩,Z3246⟩,⟨⟨(R u91 Z550 91),Z4914,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1537,(R Z6801 u68 68),Z1537,Z1537⟩,⟨Z2641,Z7555,Z2641,Z2641⟩,Z3441⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z5431,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u37 Z1882 37),(R Z7066 u71 71),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2815,Z7790,Z2815,Z2815⟩,Z3696⟩,⟨⟨Z1046,(R (R Z5978 u68 68) u85 85),Z1046,Z1046⟩,⟨(R Z2220 u108 108),(R Z7161 u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 (R u91 Z3040 91) 121),Z4100⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4552,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1399 27),Z6654,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2448 44),(R Z7457 u80 80),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3275⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R Z5012 u36 36),(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R u27 Z1559 27),(R (R Z6831 u68 68) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2673 u36 36),(R (R Z7608 u85 85) u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3496⟩,⟨⟨Z852,(R Z5495 u120 120),Z852,Z852⟩,⟨(R u101 (R u70 Z1940 70) 101),(R Z7086 u71 71),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨Z2864,Z7833,Z2864,Z2864⟩,Z3784⟩,⟨⟨(R u88 (R u70 Z1137 70) 88),(R Z6107 u71 71),(R u88 (R u70 Z1137 70) 88),(R u88 (R u70 Z1137 70) 88)⟩,⟨(R u37 Z2278 37),Z7317,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3124 57),Z4184⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4620,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1469,(R (R Z6747 u68 68) u71 71),Z1469,Z1469⟩,⟨(R u121 Z2516 121),(R Z7482 u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3302⟩,⟨⟨(R Z668 u69 69),Z5058,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1606,(R Z6851 u68 68),Z1606,Z1606⟩,⟨(R u37 Z2708 37),(R Z7735 u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3575⟩,⟨⟨Z922,Z5735,Z922,Z922⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7118 u71 71) u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2934 121),Z3835⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R Z6148 u71 71),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z2322 101),Z7364,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3178,(R Z4300 u120 120)⟩⟩,⟨⟨⟨(R u10 Z463 10),(R Z4696 u120 120),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1509,(R (R Z6782 u68 68) u80 80),Z1509,Z1509⟩,⟨Z2580,(R Z7526 u98 98),Z2580,Z2580⟩,Z3351⟩,⟨⟨Z707,Z5209,Z707,Z707⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6875 u68 68),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2776 u38 38),(R Z7758 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3641⟩,⟨⟨(R u91 Z980 91),(R (R Z5783 u36 36) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u10 Z2135 10),(R (R Z7137 u71 71) u104 104),(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u121 Z2973 121),Z3881⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6309 u80 80) u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2377,Z7392,Z2377,Z2377⟩,Z3200,(R Z4384 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4420,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u10 Z1324 10),(R Z6333 u80 80),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2389,(R (R Z7401 u80 80) u98 98),Z2389,Z2389⟩,Z3205⟩,⟨⟨(R u10 Z480 10),(R Z4716 u120 120),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1516,(R (R Z6788 u68 68) u80 80),Z1516,Z1516⟩,⟨(R Z2591 u98 98),(R Z7531 u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3382⟩,⟨⟨Z726,(R Z5270 u36 36),Z726,Z726⟩,⟨Z1812,(R Z6881 u68 68),Z1812,Z1812⟩,⟨Z2797,(R Z7764 u98 98),Z2797,Z2797⟩,Z3651⟩,⟨⟨Z1005,(R Z5847 u120 120),Z1005,Z1005⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z7143 u71 71),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u121 Z2978 121),Z4052⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1383 91),(R (R Z6540 u98 98) u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2436 44),(R Z7441 u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3262⟩,⟨⟨Z565,Z4959,Z565,Z565⟩,⟨Z1543,(R (R Z6807 u68 68) u85 85),Z1543,Z1543⟩,⟨Z2647,Z7563,Z2647,Z2647⟩,Z3449⟩,⟨⟨Z789,(R Z5444 u36 36),Z789,Z789⟩,⟨(R u101 Z1890 101),(R (R (R Z7072 u71 71) u80 80) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2847,(R Z7804 u104 104),Z2847,Z2847⟩,Z3742⟩,⟨⟨Z1068,(R (R Z5990 u68 68) u98 98),Z1068,Z1068⟩,⟨(R u44 Z2229 44),(R Z7167 u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3096,Z4124⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4572 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1421 91),(R (R Z6734 u68 68) u71 71),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2453 44),(R (R Z7465 u80 80) u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3281⟩,⟨⟨Z634,(R Z5018 u36 36),Z634,Z634⟩,⟨(R u27 Z1571 27),(R Z6838 u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2682,(R Z7622 u85 85),Z2682,Z2682⟩,Z3517⟩,⟨⟨Z894,(R Z5604 u120 120),Z894,Z894⟩,⟨(R u37 Z1962 37),(R Z7092 u71 71),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2873,Z7838,Z2873,Z2873⟩,Z3810⟩,⟨⟨Z1148,(R Z6126 u71 71),Z1148,Z1148⟩,⟨(R u37 Z2290 37),(R Z7343 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3142 121),Z4208⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),(R Z4659 u120 120),(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨Z1496,(R (R Z6769 u68 68) u98 98),Z1496,Z1496⟩,⟨Z2548,(R Z7487 u80 80),Z2548,Z2548⟩,(R Z3314 u120 120)⟩,⟨⟨Z674,Z5089,Z674,Z674⟩,⟨(R u88 Z1643 88),(R (R Z6857 u68 68) u104 104),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u101 Z2732 101),(R Z7740 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3613⟩,⟨⟨Z931,(R Z5758 u36 36),Z931,Z931⟩,⟨(R u57 Z2067 57),(R Z7125 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2944 121),Z3860⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R Z6158 u71 71),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2341,(R Z7372 u104 104),Z2341,Z2341⟩,Z3186,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4444,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1351,Z6377,Z1351,Z1351⟩,⟨Z2414,(R Z7409 u80 80),Z2414,Z2414⟩,Z3209⟩,⟨⟨(R u10 Z485 10),Z4732,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1526,(R (R Z6792 u68 68) u80 80),Z1526,Z1526⟩,⟨Z2600,(R Z7540 u104 104),Z2600,Z2600⟩,Z3390⟩,⟨⟨Z732,(R Z5342 u36 36),Z732,Z732⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z7055 u71 71) u85 85),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2803 u120 120),(R Z7770 u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3668⟩,⟨⟨(R u88 Z1022 88),Z5851,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u44 Z2172 44),(R (R Z7148 u71 71) u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2982 121),Z4075⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4524,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z1389 91),(R Z6561 u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2440 44),(R (R Z7447 u80 80) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3268⟩,⟨⟨(R u10 Z579 10),Z4979,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1548,(R (R Z6812 u68 68) u85 85),Z1548,Z1548⟩,⟨Z2652,(R (R Z7591 u85 85) u98 98),Z2652,Z2652⟩,Z3472⟩,⟨⟨(R Z801 u8 8),(R Z5460 u120 120),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1895 101),(R (R Z7077 u71 71) u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2854 u120 120),(R Z7808 u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3749⟩,⟨⟨Z1104,(R (R Z5998 u68 68) u104 104),Z1104,Z1104⟩,⟨(R u44 Z2236 44),(R Z7171 u71 71),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R Z3102 u108 108),Z4148⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4588 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1426 91),(R (R Z6739 u68 68) u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z7475 u80 80),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3288⟩,⟨⟨Z642,Z5026,Z642,Z642⟩,⟨(R u91 Z1586 91),(R (R Z6843 u68 68) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2694 u120 120),(R (R Z7689 u98 98) u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3539⟩,⟨⟨Z904,(R Z5634 u120 120),Z904,Z904⟩,⟨(R u37 Z1972 37),(R (R (R Z7097 u71 71) u85 85) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2884 u24 24),Z7849,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3817⟩,⟨⟨Z1164,(R Z6134 u71 71),Z1164,Z1164⟩,⟨(R u101 Z2307 101),(R Z7356 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3150 121),(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4669,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1501,(R Z6774 u68 68),Z1501,Z1501⟩,⟨Z2559,(R Z7495 u85 85),Z2559,Z2559⟩,Z3319⟩,⟨⟨Z681,Z5147,Z681,Z681⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6861 u68 68) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2753,(R (R Z7745 u98 98) u104 104),Z2753,Z2753⟩,Z3619⟩,⟨⟨Z935,(R (R Z5770 u36 36) u120 120),Z935,Z935⟩,⟨(R u121 Z2102 121),(R (R (R Z7129 u71 71) u98 98) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2948 57),Z3866⟩,⟨⟨(R (R u88 Z1249 88) u120 120),(R Z6166 u71 71),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R Z2353 u38 38),Z7383,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3193,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4464,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1357 u74 74),(R Z6426 u85 85),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2420,(R (R Z7417 u80 80) u85 85),Z2420,Z2420⟩,Z3233⟩,⟨⟨(R u91 Z544 91),Z4910,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1531,(R Z6797 u68 68),Z1531,Z1531⟩,⟨Z2621,Z7552,Z2621,Z2621⟩,Z3417⟩,⟨⟨Z766,(R Z5377 u36 36),Z766,Z766⟩,⟨(R u37 Z1879 37),(R (R Z7060 u71 71) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2810,Z7782,Z2810,Z2810⟩,Z3691⟩,⟨⟨(R u88 Z1033 88),(R Z5966 u68 68),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2214,(R Z7158 u71 71),Z2214,Z2214⟩,(R u57 (R u27 Z3015 27) 57),Z4088⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4540 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z1395 27),(R Z6606 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2445,(R (R Z7451 u80 80) u98 98),Z2445,Z2445⟩,Z3272⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),(R Z4992 u36 36),(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,⟨Z1552,(R (R Z6816 u68 68) u85 85),Z1552,Z1552⟩,⟨Z2660,(R (R Z7595 u85 85) u98 98),Z2660,Z2660⟩,Z3489⟩,⟨⟨(R u1 Z836 1),(R Z5467 u36 36),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 Z1901 101),(R (R Z7081 u71 71) u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2860,(R Z7812 u104 104),Z2860,Z2860⟩,Z3757⟩,⟨⟨(R u88 Z1134 88),(R Z6021 u68 68),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z7312 u104 104),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 Z3112 57),Z4164⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4608 u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1430 91),(R (R Z6744 u68 68) u71 71),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2490 57),(R Z7479 u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3296⟩,⟨⟨Z648,(R Z5038 u120 120),Z648,Z648⟩,⟨(R u91 Z1596 91),(R (R Z6847 u68 68) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2699 u120 120),(R Z7696 u98 98),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3568⟩,⟨⟨Z913,(R Z5710 u36 36),Z913,Z913⟩,⟨(R u101 Z1996 101),(R (R Z7102 u71 71) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2931 121),Z3829⟩,⟨⟨(R Z1173 u24 24),(R Z6145 u71 71),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z2316 101),(R Z7360 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3172,Z4288⟩⟩,⟨⟨⟨Z406,Z4684,Z406,Z406⟩,⟨Z1505,(R Z6778 u68 68),Z1505,Z1505⟩,⟨Z2571,(R Z7522 u98 98),Z2571,Z2571⟩,Z3327⟩,⟨⟨(R u10 Z690 10),Z5175,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6871 u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2768,(R Z7755 u98 98),Z2768,Z2768⟩,Z3635⟩,⟨⟨(R u27 Z954 27),(R Z5776 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u44 Z2128 44),(R (R Z7134 u71 71) u98 98),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2952 57),Z3875⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z6286,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2368,Z7389,Z2368,Z2368⟩,Z3197,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4480,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1379 91),Z6514,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2430,(R (R Z7434 u80 80) u98 98),Z2430,Z2430⟩,Z3251⟩,⟨⟨(R u91 Z554 91),Z4953,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1538,(R Z6802 u68 68),Z1538,Z1538⟩,⟨Z2642,Z7556,Z2642,Z2642⟩,Z3443⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z5433 u36 36),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u37 Z1883 37),(R Z7067 u71 71),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2821,Z7792,Z2821,Z2821⟩,Z3726⟩,⟨⟨Z1063,(R Z5985 u68 68),Z1063,Z1063⟩,⟨Z2222,(R Z7162 u71 71),Z2222,Z2222⟩,(R u121 (R u91 Z3041 91) 121),(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4556 u36 36),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z1401 27),Z6678,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2449,(R Z7460 u80 80),Z2449,Z2449⟩,Z3277⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z5013 u36 36),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u27 Z1560 27),(R Z6834 u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2675,(R (R Z7609 u85 85) u104 104),Z2675,Z2675⟩,Z3508⟩,⟨⟨(R u65 Z859 65),Z5525,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u70 Z1941 70) 101),(R (R Z7087 u71 71) u104 104),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨Z2865,Z7834,Z2865,Z2865⟩,Z3786⟩,⟨⟨(R u70 Z1138 70),(R (R Z6110 u71 71) u80 80),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u37 Z2281 37),Z7319,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3132 121),Z4188⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4624,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1470,(R (R Z6764 u68 68) u80 80),Z1470,Z1470⟩,⟨(R u121 Z2529 121),(R Z7483 u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3303⟩,⟨⟨(R Z669 u69 69),Z5061,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1618,(R Z6852 u68 68),Z1618,Z1618⟩,⟨(R u37 Z2710 37),(R Z7736 u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3579⟩,⟨⟨Z925,Z5736,Z925,Z925⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z7119 u71 71),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u121 Z2939 121),Z3841⟩,⟨⟨(R u88 Z1229 88),(R Z6149 u71 71),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2325,Z7365,Z2325,Z2325⟩,Z3179,Z4304⟩⟩,⟨⟨⟨(R u10 Z471 10),Z4700,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1511,(R (R (R Z6783 u68 68) u80 80) u98 98),Z1511,Z1511⟩,⟨Z2582,(R Z7527 u98 98),Z2582,Z2582⟩,Z3352⟩,⟨⟨(R u70 Z717 70),Z5210,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1737 u38 38),(R Z6876 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2777 u38 38),(R Z7759 u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3642⟩,⟨⟨Z989,Z5789,Z989,Z989⟩,⟨(R u10 Z2137 10),(R Z7139 u71 71),(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u121 Z2974 121),Z3882⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6310 u80 80) u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2379,Z7393,Z2379,Z2379⟩,Z3201,Z4396⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4424,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1329,(R Z6335 u80 80),Z1329,Z1329⟩,⟨Z2398,(R (R Z7403 u80 80) u104 104),Z2398,Z2398⟩,Z3206⟩,⟨⟨(R u10 Z481 10),(R Z4720 u120 120),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1517,(R (R Z6789 u68 68) u80 80),Z1517,Z1517⟩,⟨(R Z2592 u98 98),Z7533,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3384⟩,⟨⟨Z727,Z5297,Z727,Z727⟩,⟨Z1813,(R Z6882 u68 68),Z1813,Z1813⟩,⟨(R Z2800 u120 120),(R Z7766 u98 98),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3661⟩,⟨⟨(R Z1011 u24 24),(R Z5848 u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z7144 u71 71),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u121 Z2979 121),Z4063⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4512,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1385 91),(R Z6550 u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2437,(R Z7443 u80 80),Z2437,Z2437⟩,Z3264⟩,⟨⟨(R u10 Z576 10),Z4960,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1544,(R (R (R Z6808 u68 68) u85 85) u98 98),Z1544,Z1544⟩,⟨Z2648,Z7565,Z2648,Z2648⟩,Z3463⟩,⟨⟨Z793,Z5445,Z793,Z793⟩,⟨(R u101 Z1891 101),(R (R Z7073 u71 71) u80 80),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2850,(R Z7805 u104 104),Z2850,Z2850⟩,Z3743⟩,⟨⟨Z1095,(R (R Z5991 u68 68) u98 98),Z1095,Z1095⟩,⟨(R u44 Z2230 44),(R Z7168 u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3099 u108 108),Z4136⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4576 u36 36) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1422 91),(R (R (R Z6735 u68 68) u71 71) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2455,(R (R Z7466 u80 80) u104 104),Z2455,Z2455⟩,Z3282⟩,⟨⟨Z637,Z5021,Z637,Z637⟩,⟨(R u91 Z1580 91),(R (R Z6839 u68 68) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2687,(R Z7631 u85 85),Z2687,Z2687⟩,Z3519⟩,⟨⟨Z896,Z5607,Z896,Z896⟩,⟨(R u37 Z1969 37),(R Z7093 u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2876,Z7839,Z2876,Z2876⟩,Z3811⟩,⟨⟨Z1160,(R Z6127 u71 71),Z1160,Z1160⟩,⟨(R u37 Z2291 37),Z7344,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3143 121),Z4212⟩⟩,⟨⟨⟨(R u70 Z290 70),(R Z4660 u120 120),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R Z1498 u85 85),(R Z6770 u68 68),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2553,(R Z7488 u80 80),Z2553,Z2553⟩,(R Z3315 u120 120)⟩,⟨⟨Z675,Z5116,Z675,Z675⟩,⟨(R u88 Z1647 88),(R (R Z6858 u68 68) u104 104),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u101 Z2734 101),(R (R Z7742 u98 98) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3614⟩,⟨⟨Z932,(R Z5761 u36 36),Z932,Z932⟩,⟨(R u57 Z2083 57),(R Z7126 u71 71),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u121 Z2945 121),Z3861⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z6161 u71 71),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2348,(R Z7373 u104 104),Z2348,Z2348⟩,Z3187,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4448,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1354 u74 74),Z6379,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2415,(R Z7410 u80 80),Z2415,Z2415⟩,Z3210⟩,⟨⟨(R u27 Z518 27),Z4906,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1527,(R (R Z6793 u68 68) u85 85),Z1527,Z1527⟩,⟨Z2604,(R Z7541 u104 104),Z2604,Z2604⟩,Z3412⟩,⟨⟨Z733,(R Z5363 u36 36),Z733,Z733⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R Z7057 u71 71),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2804,(R Z7771 u104 104),Z2804,Z2804⟩,Z3670⟩,⟨⟨(R u88 Z1026 88),(R (R Z5957 u68 68) u71 71),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u44 Z2175 44),(R (R Z7149 u71 71) u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 (R u27 Z3003 27) 57),Z4076⟩⟩,⟨⟨⟨Z35,Z4528,Z35,Z35⟩,⟨(R u91 Z1390 91),(R Z6562 u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2441 44),(R (R Z7448 u80 80) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3269⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4980,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1549,(R (R Z6813 u68 68) u85 85),Z1549,Z1549⟩,⟨Z2654,(R (R Z7592 u85 85) u98 98),Z2654,Z2654⟩,Z3475⟩,⟨⟨(R Z802 u8 8),Z5463,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1896 101),(R (R Z7078 u71 71) u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2855 u120 120),(R Z7809 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3750⟩,⟨⟨Z1113,(R Z6006 u68 68),Z1113,Z1113⟩,⟨(R u44 Z2239 44),(R Z7172 u71 71),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R Z3103 u108 108),(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4592,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1427 91),(R (R (R Z6740 u68 68) u71 71) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7476 u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3291⟩,⟨⟨Z643,Z5027,Z643,Z643⟩,⟨(R u91 Z1590 91),(R (R Z6844 u68 68) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2695 u120 120),(R Z7691 u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3540⟩,⟨⟨Z906,(R Z5667 u36 36),Z906,Z906⟩,⟨(R u37 Z1973 37),(R (R Z7098 u71 71) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2915 57),Z7852,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3823⟩,⟨⟨Z1167,(R Z6135 u71 71),Z1167,Z1167⟩,⟨(R u101 Z2310 101),(R Z7357 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3155,Z4256⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4672,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1502,(R Z6775 u68 68),Z1502,Z1502⟩,⟨Z2560,(R Z7500 u85 85),Z2560,Z2560⟩,Z3321⟩,⟨⟨(R u10 Z683 10),(R (R Z5153 u36 36) u120 120),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6862 u68 68) u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2755,(R (R Z7746 u98 98) u104 104),Z2755,Z2755⟩,Z3620⟩,⟨⟨(R u27 Z941 27),(R Z5771 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2106 121),(R (R Z7131 u71 71) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2949 57),Z3868⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6242 u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2354 u38 38),Z7384,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3194,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4468,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1358 u74 74),(R Z6427 u85 85),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2424,(R (R Z7418 u80 80) u85 85),Z2424,Z2424⟩,Z3239⟩,⟨⟨(R u91 Z546 91),(R Z4911 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1534,(R (R Z6798 u68 68) u104 104),Z1534,Z1534⟩,⟨Z2626,Z7553,Z2626,Z2626⟩,Z3418⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R (R Z5378 u36 36) u120 120),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u37 Z1880 37),(R Z7064 u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2811,Z7786,Z2811,Z2811⟩,Z3692⟩,⟨⟨(R Z1039 u68 68),(R (R Z5970 u68 68) u80 80),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z2217 u108 108),(R Z7159 u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 (R u91 Z3029 91) 121),Z4092⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4544,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u27 Z1396 27),(R Z6626 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2446 44),(R (R Z7452 u80 80) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3273⟩,⟨⟨(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),Z4995,(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108)⟩,⟨(R u27 Z1554 27),(R (R Z6829 u68 68) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2662,(R (R Z7597 u85 85) u104 104),Z2662,Z2662⟩,Z3491⟩,⟨⟨(R u1 Z842 1),(R (R Z5469 u36 36) u120 120),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7084 u71 71),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2861,(R Z7816 u104 104),Z2861,Z2861⟩,Z3776⟩,⟨⟨(R u88 (R u70 Z1135 70) 88),(R Z6105 u71 71),(R u88 (R u70 Z1135 70) 88),(R u88 (R u70 Z1135 70) 88)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7314,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 Z3116 57),(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4612,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1447,(R (R Z6745 u68 68) u71 71),Z1447,Z1447⟩,⟨(R u57 Z2499 57),(R Z7480 u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3297⟩,⟨⟨(R Z665 u69 69),Z5039,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1597 91),(R (R Z6848 u68 68) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2700,Z7699,Z2700,Z2700⟩,Z3572⟩,⟨⟨Z918,(R (R Z5713 u36 36) u120 120),Z918,Z918⟩,⟨(R u101 Z1998 101),(R (R Z7103 u71 71) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2932 121),Z3830⟩,⟨⟨(R u88 Z1181 88),(R Z6146 u71 71),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u101 Z2317 101),(R Z7361 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3173,Z4292⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z4688,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1507,(R (R Z6779 u68 68) u80 80),Z1507,Z1507⟩,⟨Z2574,(R (R Z7523 u98 98) u104 104),Z2574,Z2574⟩,Z3339⟩,⟨⟨(R u70 Z705 70),Z5177,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6872 u68 68),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2771,(R Z7756 u98 98),Z2771,Z2771⟩,Z3637⟩,⟨⟨(R u91 Z971 91),(R (R Z5779 u36 36) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z7135 u71 71) u98 98),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u57 Z2953 57),Z3879⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z6305 u80 80),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2371,Z7390,Z2371,Z2371⟩,Z3198,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1380 91),(R Z6534 u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2432,(R (R Z7436 u80 80) u104 104),Z2432,Z2432⟩,Z3258⟩,⟨⟨(R u91 Z555 91),Z4954,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1539,(R Z6803 u68 68),Z1539,Z1539⟩,⟨Z2644,Z7557,Z2644,Z2644⟩,Z3445⟩,⟨⟨Z780,Z5437,Z780,Z780⟩,⟨(R u37 Z1885 37),(R (R Z7068 u71 71) u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2824,Z7793,Z2824,Z2824⟩,Z3727⟩,⟨⟨Z1065,(R Z5986 u68 68),Z1065,Z1065⟩,⟨(R u44 Z2224 44),(R Z7164 u71 71),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3052,Z4112⟩⟩,⟨⟨⟨Z88,(R Z4560 u36 36),Z88,Z88⟩,⟨(R u27 Z1402 27),Z6696,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2450,(R (R Z7462 u80 80) u104 104),Z2450,Z2450⟩,Z3278⟩,⟨⟨(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),(R Z5014 u36 36),(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108)⟩,⟨(R u27 Z1564 27),(R Z6835 u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2676,(R (R Z7611 u85 85) u104 104),Z2676,Z2676⟩,Z3509⟩,⟨⟨(R u65 Z866 65),Z5571,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1959 37),(R Z7089 u71 71),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2867,Z7835,Z2867,Z2867⟩,Z3789⟩,⟨⟨Z1139,(R Z6114 u71 71),Z1139,Z1139⟩,⟨(R u37 Z2284 37),(R (R Z7322 u85 85) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3136 121),Z4195⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4636 u120 120),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1476,(R Z6765 u68 68),Z1476,Z1476⟩,⟨Z2537,(R Z7484 u80 80),Z2537,Z2537⟩,Z3306⟩,⟨⟨(R Z670 u69 69),Z5067,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1622,(R Z6853 u68 68),Z1622,Z1622⟩,⟨(R u37 Z2716 37),(R Z7737 u98 98),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3589⟩,⟨⟨Z927,Z5737,Z927,Z927⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7120 u71 71) u104 104),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2941 121),Z3854⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z6150 u71 71),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2329,Z7366,Z2329,Z2329⟩,Z3180,Z4308⟩⟩,⟨⟨⟨(R u10 Z472 10),Z4704,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1512,(R (R Z6784 u68 68) u80 80),Z1512,Z1512⟩,⟨Z2585,(R Z7528 u98 98),Z2585,Z2585⟩,Z3353⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5221,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1765,(R Z6877 u68 68),Z1765,Z1765⟩,⟨(R Z2778 u38 38),(R Z7760 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3644⟩,⟨⟨Z992,Z5793,Z992,Z992⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7140 u71 71),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2975 121),Z3883⟩,⟨⟨Z1307,(R (R Z6311 u80 80) u98 98),Z1307,Z1307⟩,⟨Z2380,Z7394,Z2380,Z2380⟩,Z3202,(R Z4408 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4428,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1344,(R Z6341 u80 80),Z1344,Z1344⟩,⟨Z2406,(R Z7405 u80 80),Z2406,Z2406⟩,Z3207⟩,⟨⟨(R u10 Z482 10),Z4724,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1518,(R (R Z6790 u68 68) u80 80),Z1518,Z1518⟩,⟨(R Z2593 u98 98),Z7534,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3385⟩,⟨⟨Z728,Z5312,Z728,Z728⟩,⟨Z1814,(R (R Z7053 u71 71) u80 80),Z1814,Z1814⟩,⟨(R Z2801 u120 120),(R Z7767 u98 98),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3663⟩,⟨⟨(R u88 Z1016 88),(R Z5849 u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z7146 u71 71) u104 104),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u121 Z2980 121),Z4064⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4516 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1387 91),(R Z6554 u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2438,(R (R Z7444 u80 80) u98 98),Z2438,Z2438⟩,Z3265⟩,⟨⟨(R u10 Z577 10),Z4964,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1545,(R (R Z6809 u68 68) u85 85),Z1545,Z1545⟩,⟨Z2649,Z7566,Z2649,Z2649⟩,Z3469⟩,⟨⟨(R Z798 u8 8),(R Z5450 u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 Z1892 101),(R (R (R Z7074 u71 71) u80 80) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2852,(R Z7806 u104 104),Z2852,Z2852⟩,Z3745⟩,⟨⟨Z1100,(R (R Z5992 u68 68) u98 98),Z1100,Z1100⟩,⟨(R u44 Z2233 44),(R Z7169 u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3100,Z4140⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4580 u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1423 91),(R (R Z6737 u68 68) u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2464,(R (R Z7467 u80 80) u104 104),Z2464,Z2464⟩,Z3283⟩,⟨⟨Z639,Z5022,Z639,Z639⟩,⟨(R u91 Z1584 91),(R (R (R Z6840 u68 68) u98 98) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2688,(R Z7632 u85 85),Z2688,Z2688⟩,Z3521⟩,⟨⟨Z898,(R Z5608 u36 36),Z898,Z898⟩,⟨(R u37 Z1970 37),(R Z7094 u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2880,Z7840,Z2880,Z2880⟩,Z3813⟩,⟨⟨Z1162,(R (R Z6130 u71 71) u98 98),Z1162,Z1162⟩,⟨Z2299,(R Z7353 u98 98),Z2299,Z2299⟩,(R u121 Z3144 121),(R Z4216 u36 36)⟩⟩,⟨⟨⟨(R u70 (R Z298 u69 69) 70),Z4664,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R Z1499 u85 85),(R (R Z6771 u68 68) u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2554,(R (R Z7491 u85 85) u98 98),Z2554,Z2554⟩,(R Z3316 u120 120)⟩,⟨⟨(R u10 Z677 10),Z5139,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1655 u80 80),(R (R Z6859 u68 68) u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u101 Z2738 101),(R (R Z7743 u98 98) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3615⟩,⟨⟨Z933,(R Z5765 u36 36),Z933,Z933⟩,⟨(R u121 Z2093 121),(R Z7127 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2946,Z3862⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R Z6162 u71 71),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R Z2350 u38 38),(R Z7374 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3188,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4456 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1355,Z6386,Z1355,Z1355⟩,⟨Z2416,(R (R (R Z7413 u80 80) u85 85) u98 98),Z2416,Z2416⟩,Z3211⟩,⟨⟨(R u27 Z531 27),Z4908,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1529,(R Z6795 u68 68),Z1529,Z1529⟩,⟨Z2616,(R Z7542 u104 104),Z2616,Z2616⟩,Z3413⟩,⟨⟨Z739,(R Z5375 u36 36),Z739,Z739⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R Z7058 u71 71) u98 98),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R Z2805 u120 120),(R Z7772 u104 104),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3689⟩,⟨⟨(R u88 Z1028 88),(R (R Z5958 u68 68) u71 71),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2207,(R (R Z7150 u71 71) u104 104),Z2207,Z2207⟩,(R u57 (R u27 Z3012 27) 57),Z4080⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4532,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u91 Z1392 91),(R Z6564 u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2443,(R (R Z7449 u80 80) u98 98),Z2443,Z2443⟩,Z3270⟩,⟨⟨Z582,Z4982,Z582,Z582⟩,⟨Z1550,(R (R Z6814 u68 68) u85 85),Z1550,Z1550⟩,⟨Z2656,(R (R Z7593 u85 85) u98 98),Z2656,Z2656⟩,Z3479⟩,⟨⟨(R Z803 u8 8),(R Z5464 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1898 101),(R (R Z7079 u71 71) u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2856 u120 120),(R Z7810 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3752⟩,⟨⟨(R u88 Z1132 88),(R Z6010 u68 68),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u44 Z2242 44),(R (R Z7297 u80 80) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3105,Z4156⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4596,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1428 91),(R (R Z6742 u68 68) u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z7477 u80 80),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3293⟩,⟨⟨Z644,Z5029,Z644,Z644⟩,⟨(R u91 Z1591 91),(R (R Z6845 u68 68) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2696 u120 120),(R Z7693 u98 98),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3563⟩,⟨⟨Z907,(R Z5689 u120 120),Z907,Z907⟩,⟨(R u37 Z1974 37),(R (R (R Z7099 u71 71) u85 85) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2923 57),Z3824⟩,⟨⟨Z1168,(R Z6136 u71 71),Z1168,Z1168⟩,⟨(R u101 Z2311 101),(R Z7358 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3158,Z4272⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4676,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1503,(R Z6776 u68 68),Z1503,Z1503⟩,⟨Z2563,(R Z7512 u98 98),Z2563,Z2563⟩,Z3323⟩,⟨⟨(R u10 Z684 10),Z5158,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6869 u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2764,(R (R Z7747 u98 98) u104 104),Z2764,Z2764⟩,Z3632⟩,⟨⟨(R u27 Z945 27),(R Z5774 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2112,(R (R Z7132 u71 71) u98 98),Z2112,Z2112⟩,(R u57 Z2950 57),Z3873⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6254 u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2355 u38 38),Z7387,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3195,(R Z4356 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4472,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1377 27),(R Z6430 u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2427,(R (R Z7419 u80 80) u85 85),Z2427,Z2427⟩,Z3245⟩,⟨⟨(R u91 Z548 91),Z4912,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1535,(R Z6800 u68 68),Z1535,Z1535⟩,⟨Z2632,Z7554,Z2632,Z2632⟩,Z3420⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z5379 u36 36),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u37 Z1881 37),(R Z7065 u71 71),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2813,Z7787,Z2813,Z2813⟩,Z3694⟩,⟨⟨Z1044,(R Z5974 u68 68),Z1044,Z1044⟩,⟨(R Z2219 u108 108),(R Z7160 u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 (R u91 Z3038 91) 121),Z4096⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4548,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u27 Z1398 27),(R Z6628 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2447 44),(R (R Z7453 u80 80) u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3274⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z5003,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u27 Z1558 27),(R Z6830 u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2665,(R (R Z7606 u85 85) u104 104),Z2665,Z2665⟩,Z3495⟩,⟨⟨(R u1 Z849 1),(R Z5490 u120 120),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u101 Z1939 101),(R (R Z7085 u71 71) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2862,(R Z7817 u104 104),Z2862,Z2862⟩,Z3780⟩,⟨⟨(R u88 Z1136 88),(R Z6106 u71 71),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2276,Z7316,Z2276,Z2276⟩,(R u57 Z3118 57),Z4180⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4616,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1455,(R (R Z6746 u68 68) u71 71),Z1455,Z1455⟩,⟨(R u57 Z2503 57),(R Z7481 u80 80),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3300⟩,⟨⟨(R Z666 u69 69),Z5041,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1598 91),(R Z6850 u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2703 37),(R (R Z7733 u98 98) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3574⟩,⟨⟨Z920,(R Z5734 u120 120),Z920,Z920⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z7105 u71 71) u85 85),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 Z2933 121),Z3833⟩,⟨⟨(R u88 Z1183 88),(R Z6147 u71 71),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u101 Z2320 101),(R Z7362 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3174,Z4296⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4692,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1508,(R (R (R Z6780 u68 68) u80 80) u85 85),Z1508,Z1508⟩,⟨Z2578,(R Z7525 u98 98),Z2578,Z2578⟩,Z3341⟩,⟨⟨(R u70 Z706 70),Z5191,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6873 u68 68),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2774 u38 38),(R Z7757 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3639⟩,⟨⟨(R u91 Z977 91),(R Z5780 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 (R u10 Z2132 10) 44),(R (R Z7136 u71 71) u98 98),(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,(R u57 Z2954 57),Z3880⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z6307 u80 80),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2376,Z7391,Z2376,Z2376⟩,Z3199,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4500 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1381 91),(R Z6536 u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2434,(R Z7438 u80 80),Z2434,Z2434⟩,Z3259⟩,⟨⟨(R u91 Z557 91),Z4955,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1540,(R Z6804 u68 68),Z1540,Z1540⟩,⟨Z2645,Z7561,Z2645,Z2645⟩,Z3446⟩,⟨⟨Z783,(R Z5439 u120 120),Z783,Z783⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z7069 u71 71) u80 80) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2827,Z7795,Z2827,Z2827⟩,Z3729⟩,⟨⟨Z1066,(R Z5987 u68 68),Z1066,Z1066⟩,⟨(R u44 Z2226 44),(R Z7165 u71 71),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3074,Z4115⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4564 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1403 27),(R (R Z6732 u68 68) u71 71),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2451,(R (R Z7463 u80 80) u104 104),Z2451,Z2451⟩,Z3279⟩,⟨⟨Z618,(R Z5015 u36 36),Z618,Z618⟩,⟨(R u27 Z1565 27),(R Z6836 u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2677,(R Z7618 u85 85),Z2677,Z2677⟩,Z3510⟩,⟨⟨Z883,(R Z5594 u120 120),Z883,Z883⟩,⟨(R u37 Z1960 37),(R Z7090 u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2870,Z7836,Z2870,Z2870⟩,Z3792⟩,⟨⟨(R u70 Z1140 70),(R (R Z6118 u71 71) u85 85),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u37 Z2285 37),(R (R Z7324 u85 85) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3137 121),Z4196⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4652,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1494 u85 85),(R (R Z6766 u68 68) u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2541,(R Z7485 u80 80),Z2541,Z2541⟩,Z3309⟩,⟨⟨Z671,(R Z5069 u120 120),Z671,Z671⟩,⟨(R Z1627 u24 24),(R Z6854 u68 68),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u37 Z2720 37),(R Z7738 u98 98),(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3593⟩,⟨⟨Z929,Z5751,Z929,Z929⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z7122 u71 71),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u121 Z2942 121),Z3858⟩,⟨⟨(R u88 Z1232 88),(R Z6151 u71 71),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2330,Z7369,Z2330,Z2330⟩,Z3182,Z4312⟩⟩,⟨⟨⟨(R u10 Z475 10),Z4708,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1513,(R (R (R Z6785 u68 68) u80 80) u104 104),Z1513,Z1513⟩,⟨(R Z2588 u98 98),(R Z7529 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3355⟩,⟨⟨Z724,Z5257,Z724,Z724⟩,⟨(R Z1787 u36 36),(R Z6878 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2788,(R Z7761 u98 98),Z2788,Z2788⟩,Z3645⟩,⟨⟨Z1003,Z5799,Z1003,Z1003⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z7141 u71 71),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u121 Z2976 121),Z3884⟩,⟨⟨(R u10 Z1319 10),(R Z6325 u80 80),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2382,Z7396,Z2382,Z2382⟩,Z3203,Z4412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22055 ok22055)
