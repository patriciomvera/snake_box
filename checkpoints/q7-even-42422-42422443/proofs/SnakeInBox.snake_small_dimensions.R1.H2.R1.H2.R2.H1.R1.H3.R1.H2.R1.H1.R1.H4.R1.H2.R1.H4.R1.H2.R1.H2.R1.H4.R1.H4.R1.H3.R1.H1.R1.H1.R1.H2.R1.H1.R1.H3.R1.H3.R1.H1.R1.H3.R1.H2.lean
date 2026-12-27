import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s32992 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195163) (lf 8781532981377116962864) (lf 57349)) (node (lf 22542605918217) (lf 900805697582202904) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 16577232932) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314407980) (lf 81373390077966) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9740205152083657170950) (lf 3293509) (lf 1062971565098647632) (lf 9740205152083657170950)) (node (lf 61026049810471) (lf 1080989265364385892) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695823) (lf 974928) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 84672327663636) (lf 974965) (lf 974965))) (node (node (lf 99516071190661) (lf 3539315) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447589) (lf 9372063014101892137072) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150809) (lf 846761396367736840) (lf 14430150809) (lf 14430150809)) (node (lf 8523849851) (lf 882790193923702810) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882915343) (lf 1026927928699289640) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126004373065261234) (lf 806234502782550030) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15504023779) (lf 1071986461069115400) (lf 15504023779) (lf 15504023779)) (node (lf 8658083953) (lf 108862657576996) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 1335431) (lf 3424553) (lf 8191246184813662093372) (lf 1335431)) (node (lf 58827026554915) (lf 864778000343236638) (lf 58827026554915) (lf 58827026554915)) (node (lf 1153027620096901296) (lf 2023466) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1135039063399366828) (lf 882783596853936142) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11611119757) (lf 3342673) (lf 140753461313646) (lf 11611119757)) (node (lf 1071953480082833550) (lf 9371846796239801221150) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040714383) (lf 16577822828) (lf 16040714383) (lf 16040714383)) (node (lf 2007251) (lf 81369229508628) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 3359103) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 135801497583624) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255168603) (lf 11006148616) (lf 8255168603) (lf 8255168603)) (node (lf 2072701) (lf 107762474844186) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 1135014320159031342) (lf 1335331) (lf 1335331)) (node (lf 11658900736126696767540) (lf 792714906264010772) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 125909316706469) (lf 738667307521572876) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304358969537) (lf 9445804912619148918820) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 8781541999571487998020) (lf 2483200005)) (node (lf 59926403964941) (lf 1144006674798854184) (lf 59926403964941) (lf 59926403964941)) (node (lf 1026930679425286276) (lf 891816085010481203) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140203907735759) (lf 8191237152325639897102) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1163404) (lf 3514795) (lf 1163404) (lf 1163404)) (node (lf 11879702701) (lf 9371783753541599313964) (lf 11879702701) (lf 11879702701)) (node (lf 64327135043605) (lf 999876089398525960) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566517) (lf 8781496937186935144468) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404224882845061103626) (lf 107212988186654) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1515577) (lf 129754385448968) (lf 1515577) (lf 1515577)) (node (lf 16980336797) (lf 1062946276330831880) (lf 16980336797) (lf 16980336797)) (node (lf 141304224719085) (lf 8707863086577828479002) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88253503491431971867082756) (lf 1026927930309902400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557073053) (lf 1071955127537877012) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407143526599) (lf 1152998479011069964) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 1062957271447273514) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3178813) (lf 9445804930211334963268) (lf 2617368583)) (node (lf 130304812916909) (lf 864793393506025530) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512069) (lf 1153029268759904324) (lf 13490512069) (lf 13490512069)) (node (lf 70926084202545) (lf 122055320911886) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14161240211) (lf 3260781) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 9371846808334429126708) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 1071934784021839880) (lf 14295802005) (lf 14295802005)) (node (lf 974951) (lf 1071938082557263892) (lf 974951) (lf 974951))) (node (node (lf 103914386186381) (lf 116561320050772) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711688377) (lf 135799081926668) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451415) (lf 13288128520) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457138711701987074490430) (lf 7305703376888051138596) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8412526037914533249156) (lf 1144030866671910996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341807) (lf 1062947928685772826) (lf 4228341807) (lf 4228341807)) (node (lf 16040960235) (lf 9395896332) (lf 16040960235) (lf 16040960235)) (node (lf 3326221) (lf 1071978764487606314) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 90119) (lf 3178785) (lf 999895880608383024) (lf 90119)) (node (lf 31339370061833) (lf 6641584554839210524696) (lf 31339370061833) (lf 31339370061833)) (node (lf 70922862567473) (lf 103358119960618) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104396091627) (lf 7231817309306648477710) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 221195) (lf 3227975) (lf 15972810832) (lf 221195)) (node (lf 61026049777679) (lf 1117024659453182064) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465167) (lf 129750358917200) (lf 5436465167) (lf 5436465167)) (node (lf 958515) (lf 6493992585651732906004) (lf 958515) (lf 958515))) (node (node (lf 7822122132367603810436) (lf 3424633) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103915996881045) (lf 2023475) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711852233) (lf 999883785980035080) (lf 16711852233) (lf 16711852233)) (node (lf 8523833403) (lf 10335109146) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218043535) (lf 878300894926897196) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 882803942785318926) (lf 1548349) (lf 1548349)) (node (lf 8634112179769926238370) (lf 639588118269378572) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8658067577) (lf 999889283538616356) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335443) (lf 3162411) (lf 9445624781828193304636) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 1116979579476443166) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1614019) (lf 140754065293354) (lf 1614019) (lf 1614019)) (node (lf 62129856897071) (lf 9529802766) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9961593097067773902854) (lf 3473749) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26941189365801) (lf 7379472340983537303592) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 17180917811) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 1071938082556952596) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 3473791) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 107764152565768) (lf 1515671) (lf 1515671)) (node (lf 12765696389844703002650) (lf 103358119886856) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020102025499227619436) (lf 891797393983979546) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 87650737709102135901454371) (lf 954870335466537012) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115557187765) (lf 1112496870032703508) (lf 106115557187765) (lf 106115557187765)) (node (lf 134705543946405) (lf 738667310071709708) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304224686273) (lf 11811553322) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074117765) (lf 3473717) (lf 1062957271447371844) (lf 11074117765)) (node (lf 33538393350157) (lf 864785696924631084) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821735768226848834) (lf 12617932860) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 140203773452463) (lf 9445615749340171108366) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1441932) (lf 3391845) (lf 1441932) (lf 1441932)) (node (lf 132504104607919) (lf 9298023798844391161900) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745107) (lf 1152998479010824200) (lf 1745107) (lf 1745107)) (node (lf 16980582645) (lf 8707745989688981749780) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590957989897410068490) (lf 94568469520428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639541) (lf 140754065293320) (lf 8120639541) (lf 8120639541)) (node (lf 138553096568988) (lf 999902477677985800) (lf 138553096568988) (lf 138553096568988)) (node (lf 141304224653501) (lf 140747824168986) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99517413499043) (lf 1135014321366990912) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 98416625795098) (lf 139100905971885) (lf 139100905971885)) (node (lf 1108016365720846502) (lf 7305757406889440149516) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490055) (lf 999907975236206634) (lf 3490055) (lf 3490055)))) (node (node (node (lf 10134610055) (lf 3309885) (lf 1071965570347958342) (lf 10134610055)) (node (lf 130304812884109) (lf 1116994972639232058) (lf 130304812884109) (lf 130304812884109)) (node (lf 876623) (lf 13288128563) (lf 876623) (lf 876623)) (node (lf 62129722499121) (lf 129751902421006) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 29138736029701) (lf 3211631) (lf 29138736029701) (lf 29138736029701)) (node (lf 417811) (lf 9371846814931498893376) (lf 417811) (lf 417811)) (node (lf 14967038163) (lf 81366679191560) (lf 14967038163) (lf 14967038163)) (node (lf 2023655) (lf 8781650059574266019860) (lf 2023655) (lf 2023655))) (node (node (lf 10537312397) (lf 136352529350776) (lf 10537312397) (lf 10537312397)) (node (lf 1531963) (lf 9396215820) (lf 1531963) (lf 1531963)) (node (lf 1004422578034032798) (lf 122052099571720) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 141304358887615) (lf 8781442902787499622436) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3154452519) (lf 1144039662764933220) (lf 3154452519) (lf 3154452519)) (node (lf 8523341871) (lf 1153006175592538138) (lf 8523341871) (lf 8523341871)) (node (lf 16846282987) (lf 122055186694156) (lf 16846282987) (lf 16846282987)) (node (lf 3260687) (lf 17180917802) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548883) (lf 3326241) (lf 8781650074967428808752) (lf 548883)) (node (lf 97318121824421) (lf 8855211858086892765208) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744817) (lf 108863664209962) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104396091621) (lf 84671925010446) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269899) (lf 3244363) (lf 1153052355081388112) (lf 1269899)) (node (lf 91277957943849737030778894) (lf 6862963501421172195358) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7449862223) (lf 140749501890640) (lf 7449862223) (lf 7449862223)) (node (lf 1007667) (lf 738671708118220820) (lf 1007667) (lf 1007667))) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 135799081369608) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136353804878024) (lf 1153006175592333320) (lf 136353804878024) (lf 136353804878024)) (node (lf 16980599003) (lf 8191147086930162090010) (lf 16980599003) (lf 16980599003))) (node (node (lf 999903581552459926) (lf 900827139401121836) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 33539064504365) (lf 9529876494) (lf 33539064504365) (lf 33539064504365)) (node (lf 64328745918533) (lf 666609716033650700) (lf 64328745918533) (lf 64328745918533)) (node (lf 8658067521) (lf 1153011673150914596) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1089541) (lf 3309867) (lf 129754989428796) (lf 1089541)) (node (lf 33538393350187) (lf 810740302372831272) (lf 33538393350187) (lf 33538393350187)) (node (lf 1613893) (lf 999895880608145456) (lf 1613893) (lf 1613893)) (node (lf 110620845065368920025317422) (lf 792711605111881742) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11745222791) (lf 3408215) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446959) (lf 7379535391378320605224) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151123) (lf 666609712007053320) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056518695862450) (lf 8191147083631627206676) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410057) (lf 878296495538143256) (lf 3825410057) (lf 3825410057)) (node (lf 1466519) (lf 5369126920) (lf 1466519) (lf 1466519)) (node (lf 1794203) (lf 122052099260424) (lf 1794203) (lf 1794203)) (node (lf 14020088513050675347516) (lf 8781541976481743814682) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351717) (lf 1135014320561684532) (lf 1351717) (lf 1351717)) (node (lf 103916399665325) (lf 999880487445356564) (lf 103916399665325) (lf 103916399665325)) (node (lf 1099004218327990436) (lf 792710503452721164) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1157564759124345024) (lf 882808885621522474) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 8707863109667572662340) (lf 13221798021)) (node (lf 59927477723173) (lf 1080958479038808108) (lf 59927477723173) (lf 59927477723173)) (node (lf 7896134315035445444742) (lf 891820490371940420) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9372026984762365821102) (lf 8707754993589701623822) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1812127763) (lf 3408231) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 6862999539014284247086) (lf 12953460909) (lf 12953460909)) (node (lf 14295916693) (lf 78068144259080) (lf 14295916693) (lf 14295916693)) (node (lf 16980549861) (lf 8191246162823429537812) (lf 16980549861) (lf 16980549861))) (node (node (lf 6862900449933387776138) (lf 107214464581684) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 846753699786547212) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 107757508788232) (lf 1826911) (lf 1826911)) (node (lf 16980549821) (lf 846766893926006820) (lf 16980549821) (lf 16980549821))) (node (node (lf 125906229469349) (lf 1026930679290298440) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808194401697964) (lf 846775146571595802) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1925227) (lf 8191237151226128269324) (lf 1925227) (lf 1925227)) (node (lf 3260681) (lf 1153030364848504874) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 8781650087062056714310) (lf 13356032135)) (node (lf 1062952877965025420) (lf 1026930676673052744) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12175328519692063621130) (lf 1071965570347876403) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507192107185) (lf 9445804900524521013262) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182981059645284720658) (lf 3375473) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1466515) (lf 9372026958916594040896) (lf 1466515) (lf 1466515)) (node (lf 14967038103) (lf 891794094777597960) (lf 14967038103) (lf 14967038103)) (node (lf 13872528070710259515448) (lf 140747421515796) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1302559) (lf 878300893987373086) (lf 1302559) (lf 1302559)) (node (lf 67624059232299) (lf 1062926485860220940) (lf 67624059232299) (lf 67624059232299)) (node (lf 9371950412022486253726) (lf 140746078945288) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099734106302) (lf 8781496945983028166692) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11745435815) (lf 1135043458626453624) (lf 11745435815) (lf 11745435815)) (node (lf 12953575583) (lf 846775147242684452) (lf 12953575583) (lf 12953575583)) (node (lf 68726792478821) (lf 140746884644876) (lf 68726792478821) (lf 68726792478821)) (node (lf 3490067) (lf 103365904662576) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 7305793462074738245692) (lf 1335429)) (node (lf 96768366002340) (lf 774706007795662878) (lf 96768366002340) (lf 96768366002340)) (node (lf 869299194305118384) (lf 122052099334186) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1135039063399416036) (lf 6493992582353198022670) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 147337511018506) (lf 3178833) (lf 8781713150650979549278) (lf 147337511018506)) (node (lf 131403519221903) (lf 9371720695450234617886) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714439) (lf 16577708126) (lf 16040714439) (lf 16040714439)) (node (lf 111830139851395718072385586) (lf 792714901499232276) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (node (lf 466995) (lf 98416625664008) (lf 466995) (lf 466995)) (node (lf 136353804779672) (lf 882795691481792520) (lf 136353804779672) (lf 136353804779672)) (node (lf 17114816699) (lf 7305757414586021543962) (lf 17114816699) (lf 17114816699))) (node (node (lf 253977) (lf 1135014320024813612) (lf 253977) (lf 253977)) (node (lf 68723839311925) (lf 806229005626982420) (lf 68723839311925) (lf 68723839311925)) (node (lf 13134604257418382426148) (lf 7305604284502109274124) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141304359002361) (lf 130852890460196) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4630585349) (lf 3440943) (lf 891820483728162884) (lf 4630585349)) (node (lf 24741897609229) (lf 954855490448949288) (lf 24741897609229) (lf 24741897609229)) (node (lf 11953940565910645915652) (lf 16577331248) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203907735787) (lf 7305757407988951777294) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13892968591) (lf 3539287) (lf 13892968591) (lf 13892968591)) (node (lf 11216124826914795126824) (lf 8855220876281263800364) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430134419) (lf 846753699786227720) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 7231970434992514236436) (lf 8121131093) (lf 8121131093))) (node (node (lf 101165338640532) (lf 900827138058944536) (lf 101165338640532) (lf 101165338640532)) (node (lf 1368215) (lf 122057803939848) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 846773490995822600) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768189) (lf 1062934181703188506) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 29140078370853) (lf 1080971125435793466) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021037) (lf 16577101844) (lf 139100906021037) (lf 139100906021037)) (node (lf 61029808365639) (lf 999876089398771724) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195139) (lf 891820483057057834) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 130855037943876) (lf 1543577607)) (node (lf 103915728511141) (lf 954858788983832622) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 16577495108) (lf 44535120453701) (lf 44535120453701)) (node (lf 70926084202605) (lf 9530114062) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10403094675) (lf 3539303) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607913) (lf 9150422829054728552500) (lf 132504104607913) (lf 132504104607913)) (node (lf 16443416773) (lf 78070694395912) (lf 16443416773) (lf 16443416773)) (node (lf 16443547829) (lf 9445624759837960749076) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043618172539877081226) (lf 107215269888064) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 891811141905858572) (lf 12416622745) (lf 12416622745)) (node (lf 8523604055) (lf 1071964470836232200) (lf 8523604055) (lf 8523604055)) (node (lf 70927023726687) (lf 11006197796) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125906229436549) (lf 1135017070347386952) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564735) (lf 999897533902471194) (lf 1564735) (lf 1564735)) (node (lf 7449960547) (lf 108861046964236) (lf 7449960547) (lf 7449960547)) (node (lf 3195149) (lf 130849266335786) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 8781713137456840015942) (lf 40134926082057)) (node (lf 26941189349391) (lf 1117009266290393172) (lf 26941189349391) (lf 26941189349391)) (node (lf 1794243) (lf 122057803939920) (lf 1794243) (lf 1794243)) (node (lf 132507124990128) (lf 7231817312605183361044) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 99516071190675) (lf 3391859) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325524299797) (lf 9371972920119112007752) (lf 64325524299797) (lf 64325524299797)) (node (lf 122609976533143) (lf 1071938082556772360) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114361) (lf 738675006653104154) (lf 16712114361) (lf 16712114361))) (node (node (lf 6375596059) (lf 878296496611885096) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559963) (lf 1153019920293822476) (lf 105016045559963) (lf 105016045559963)) (node (lf 1056849) (lf 1153043558988234760) (lf 1056849) (lf 1056849)) (node (lf 8658083965) (lf 8707745998485074772004) (lf 8658083965) (lf 8658083965))) (node (node (lf 15503581351) (lf 756690509506084888) (lf 15503581351) (lf 15503581351)) (node (lf 17114325179) (lf 98417297195044) (lf 17114325179) (lf 17114325179)) (node (lf 68727060930605) (lf 6493920524759159963662) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227925) (lf 882802289357127728) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 90117) (lf 3244315) (lf 108863462883376) (lf 90117)) (node (lf 26940786663433) (lf 1144000077460652056) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592317) (lf 1062947929356861476) (lf 4362592317) (lf 4362592317)) (node (lf 13429788191944845590572) (lf 8707529813608332689422) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9740205152083657170948) (lf 3342661) (lf 1071978764487606352) (lf 9740205152083657170948)) (node (lf 34637770743823) (lf 1117018062383415396) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436465223) (lf 2023504) (lf 5436465223) (lf 5436465223)) (node (lf 1007733) (lf 8707556838504631844884) (lf 1007733) (lf 1007733))) (node (node (lf 117110136316053) (lf 3252619) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447573) (lf 16576307208) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868617) (lf 882790193923571720) (lf 16711868617) (lf 16711868617)) (node (lf 8389615707) (lf 891797393312661530) (lf 8389615707) (lf 8389615707))) (node (node (lf 87421577519247) (lf 1116999921246863400) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227824150620029082) (lf 98415820488718) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772459235) (lf 1153051255569743880) (lf 15772459235) (lf 15772459235)) (node (lf 70927023743041) (lf 8707755005684329529380) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1597575) (lf 3457321) (lf 108864268189756) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 963857192145567774) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 565315) (lf 129754385449002) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 891790796242894862) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 3375445) (lf 9445804952201567518828) (lf 95118293049477)) (node (lf 1071961176731410574) (lf 6641602578033813061672) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465225) (lf 15972810803) (lf 5436465225) (lf 5436465225)) (node (lf 2007219) (lf 999880487445282836) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 103358119960584) (lf 1515699) (lf 1515699)) (node (lf 6376087579) (lf 1062939679260966920) (lf 6376087579) (lf 6376087579)) (node (lf 68727732019261) (lf 8707745992987516633114) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 2885984291) (lf 878304193998700596) (lf 2885984291) (lf 2885984291)) (node (lf 11658900736126696767532) (lf 846775146168942612) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 134706081079493) (lf 6493992581253686394892) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304358904001) (lf 891809487940616234) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 9445624786226239815748) (lf 4630683653)) (node (lf 33538393350181) (lf 783720903631814700) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670170696942895236) (lf 891816092325429308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203907735727) (lf 107761669537806) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11812323468) (lf 3228003) (lf 11812323468) (lf 11812323468)) (node (lf 106114751783081) (lf 7379562415175108132908) (lf 106114751783081) (lf 106114751783081)) (node (lf 1531270608053633044) (lf 9395339272) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7852564565) (lf 7305793440084505690132) (lf 7852564565) (lf 7852564565))) (node (node (lf 10404368998033136959498) (lf 92369446854696) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4362543157) (lf 130849266098184) (lf 4362543157) (lf 4362543157)) (node (lf 16980287645) (lf 1071953475719790600) (lf 16980287645) (lf 16980287645)) (node (lf 17249050869) (lf 9445732849527552720922) (lf 17249050869) (lf 17249050869))) (node (node (lf 88255274378863047984037892) (lf 1035935129564659776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472877) (lf 1153019920830693396) (lf 139101174472877) (lf 139101174472877)) (node (lf 127008828350631) (lf 792710505600253964) (lf 127008828350631) (lf 127008828350631)) (node (lf 3326211) (lf 1071964470836232234) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3195197) (lf 999907975236288582) (lf 4764852231)) (node (lf 130304007577741) (lf 900822190525055034) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490503876) (lf 108863664291910) (lf 13490503876) (lf 13490503876)) (node (lf 62129856716849) (lf 8707863079980758712334) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 3309933) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434227) (lf 8855301948771138011194) (lf 434227) (lf 434227)) (node (lf 16443416725) (lf 1152999578522468360) (lf 16443416725) (lf 16443416725)) (node (lf 974935) (lf 1153002877057892372) (lf 974935) (lf 974935))) (node (node (lf 10537361549) (lf 126456924700774) (lf 10537361549) (lf 10537361549)) (node (lf 12416524441) (lf 999897532962947084) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 1062958370958917640) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985967) (lf 792723699739787300) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8412526040113556504708) (lf 1080981571400237142) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341791) (lf 1112518860668239898) (lf 4228341791) (lf 4228341791)) (node (lf 15906726115) (lf 1062926485121794060) (lf 15906726115) (lf 15906726115)) (node (lf 3162383) (lf 1153043558988234794) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155655) (lf 3211553) (lf 11811815472) (lf 155655)) (node (lf 10920724719606218145828) (lf 8855193843688383250456) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8657575997) (lf 103366105989162) (lf 8657575997) (lf 8657575997)) (node (lf 139104127639781) (lf 7305604285601620901902) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 352267) (lf 3342663) (lf 17180917840) (lf 352267)) (node (lf 61027123585039) (lf 1144046257217454192) (lf 61027123585039) (lf 61027123585039)) (node (lf 6375989319) (lf 135805524607056) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 6936714443421567451156) (lf 974931) (lf 974931))) (node (node (lf 7822230220957885309074) (lf 3449251) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859460773) (lf 135805658841139) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295834777) (lf 10334978056) (lf 14295834777) (lf 14295834777)) (node (lf 8255135803) (lf 1071941381091835930) (lf 8255135803) (lf 8255135803))) (node (node (lf 122608365592719) (lf 837764098019508268) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026805) (lf 1112497969141694478) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 78074720927756) (lf 1876069) (lf 1876069)) (node (lf 70926889590849) (lf 11006509092) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1597587) (lf 3195179) (lf 12617121852) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 1144001177240715294) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1630403) (lf 1112496871911751728) (lf 1630403) (lf 1630403)) (node (lf 69826572574767) (lf 1062927584633110542) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961593105863866925062) (lf 3490133) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62125695688749) (lf 8412490009113151242280) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 17181892736) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 1153002877057581076) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 135802839924744) (lf 2023609) (lf 2023609)) (node (lf 1827035) (lf 107756703268872) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419772) (lf 8191246166121964421146) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11208532131) (lf 1026927929504596020) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187757) (lf 891811142442729492) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099008066820260036) (lf 90169349013516) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141303956250817) (lf 1062946276330831914) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13221601413) (lf 3506485) (lf 1071964470836330564) (lf 13221601413)) (node (lf 59927477755949) (lf 900814493943660588) (lf 59927477755949) (lf 59927477755949)) (node (lf 98530627489893313900199942) (lf 16577429564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9372026984762366017742) (lf 891790796914212878) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1204243) (lf 3457381) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 9371846803936382615596) (lf 16174686383) (lf 16174686383)) (node (lf 14295916741) (lf 666610811518697480) (lf 14295916741) (lf 14295916741)) (node (lf 16712114405) (lf 8781532965983954173972) (lf 16712114405) (lf 16712114405))) (node (node (lf 102815008792731) (lf 95667981738030) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543145) (lf 806225706555179020) (lf 4362543145) (lf 4362543145)) (node (lf 16913219740) (lf 12616957960) (lf 16913219740) (lf 16913219740)) (node (lf 17249050813) (lf 8781713113267584204826) (lf 17249050813) (lf 17249050813))) (node (node (lf 125906229436579) (lf 1144021520621748288) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100905971869) (lf 135800021139482) (lf 139100905971869) (lf 139100905971869)) (node (lf 1108012517094375590) (lf 103363488743436) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3178761) (lf 13288128554) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3326269) (lf 1153030364848586822) (lf 11208351879)) (node (lf 846773498580074636) (lf 1144016570403504186) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 647179) (lf 13289021510) (lf 647179) (lf 647179)) (node (lf 70926083956785) (lf 130851414065166) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482931) (lf 8855392024062220468288) (lf 1482931) (lf 1482931)) (node (lf 14430134471) (lf 792714901499052040) (lf 14430134471) (lf 14430134471)) (node (lf 2023639) (lf 9445732846229017837588) (lf 2023639) (lf 2023639))) (node (node (lf 12684861589) (lf 138551552606332) (lf 12684861589) (lf 12684861589)) (node (lf 34638710399019) (lf 16577036300) (lf 34638710399019) (lf 34638710399019)) (node (lf 1144036915530088606) (lf 655368) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 140204578824415) (lf 9445525689442251440164) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6912548903) (lf 1117024662070427760) (lf 6912548903) (lf 6912548903)) (node (lf 8523341855) (lf 90163376373796) (lf 8523341855) (lf 8523341855)) (node (lf 1126030764565946594) (lf 8707863078881247084556) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3293455) (lf 1071986461069115434) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391779) (lf 129754184122416) (lf 77978150488493595035746308)) (node (lf 101716705222821) (lf 6862999526919656341528) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115557171377) (lf 135802974158890) (lf 106115557171377) (lf 106115557171377)) (node (lf 132507057823917) (lf 8707556835206096961550) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155085) (lf 3260747) (lf 129757271130206) (lf 1155085)) (node (lf 97318524477583) (lf 7084324430306089467934) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989263) (lf 140754065293392) (lf 6375989263) (lf 6375989263)) (node (lf 811091) (lf 8191093040436098662420) (lf 811091) (lf 811091))) (node (node (lf 2080579607) (lf 3219847) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759956) (lf 98415820259336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117661972889752) (lf 90162772344840) (lf 117661972889752) (lf 117661972889752)) (node (lf 16980598971) (lf 96767358402586) (lf 16980598971) (lf 16980598971))) (node (node (lf 999903581552459918) (lf 1026927928967725100) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723570860085) (lf 12013649934) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162274341) (lf 81373255860236) (lf 59930162274341) (lf 59930162274341)) (node (lf 8658034801) (lf 122056797306916) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3326251) (lf 130854501072956) (lf 872488965)) (node (lf 26941055131661) (lf 837761900137103400) (lf 26941055131661) (lf 26941055131661)) (node (lf 55531042054213) (lf 11811577904) (lf 55531042054213) (lf 55531042054213)) (node (lf 110621361578709332567638062) (lf 96766553096206) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 13892706439) (lf 3424599) (lf 13892706439) (lf 13892706439)) (node (lf 62125695672361) (lf 7379562412976084877352) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430150867) (lf 693631310173929480) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 96766955749396) (lf 2007157) (lf 2007157))) (node (node (lf 10330428896601853558792) (lf 878300893584719896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564839) (lf 12013142024) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 344072) (lf 14967070931) (lf 14967070931)) (node (lf 14020102025498824900668) (lf 9445624763136495632410) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 29139809902627) (lf 1144021519816441908) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399665309) (lf 999897533499818004) (lf 103916399665309) (lf 103916399665309)) (node (lf 9003074083391570215076) (lf 882782497342308364) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1157564758855909568) (lf 891816085010481194) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 882795696851353733) (lf 3424567) (lf 8781650085962545086532) (lf 882795696851353733)) (node (lf 59926403915789) (lf 1116987276057837612) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486430125394151096454) (lf 1112497972765573188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9372026984762097385646) (lf 8781541969884674048014) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5570256915) (lf 3424615) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607917) (lf 9371846805035894243374) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745093) (lf 792711602964119560) (lf 1745093) (lf 1745093)) (node (lf 16980549845) (lf 108861583835156) (lf 16980549845) (lf 16980549845))) (node (node (lf 8043492070650799079562) (lf 102265051504698) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 846753703746043916) (lf 8120639513) (lf 8120639513)) (node (lf 6376087639) (lf 999906875724562440) (lf 6376087639) (lf 6376087639)) (node (lf 16980484285) (lf 891802890870800420) (lf 16980484285) (lf 16980484285))) (node (node (lf 125905424130181) (lf 1035937878545055816) (lf 125905424130181) (lf 125905424130181)) (node (lf 9298023808194401632412) (lf 882803943590625306) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7449976939) (lf 107761535320076) (lf 7449976939) (lf 7449976939)) (node (lf 3293449) (lf 122052099571754) (lf 3293449) (lf 3293449)))) (node (node (node (lf 891803995751956615) (lf 3440961) (lf 129755660517446) (lf 891803995751956615)) (node (lf 1433647) (lf 1144024266984898632) (lf 1433647) (lf 1433647)) (node (lf 1695939) (lf 1112519963132674118) (lf 1695939) (lf 1695939)) (node (lf 141303419363505) (lf 693635709294297108) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 83418980840614172431630340) (lf 3441009) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 9372062987713613070400) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 81369229328392) (lf 14430036119) (lf 14430036119)) (node (lf 1693419988264583224) (lf 8781713109969049321492) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 2080595991) (lf 878304192522305566) (lf 2080595991) (lf 2080595991)) (node (lf 67624059232283) (lf 1071933684510515212) (lf 67624059232283) (lf 67624059232283)) (node (lf 8657821777) (lf 14898937864) (lf 8657821777) (lf 8657821777)) (node (lf 9445881521099733975230) (lf 7305793448880598712356) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15503532199) (lf 1144050657881211000) (lf 15503532199) (lf 15503532199)) (node (lf 17114341567) (lf 882803944261713956) (lf 17114341567) (lf 17114341567)) (node (lf 59930565189677) (lf 9445795892225754628108) (lf 59930565189677) (lf 59930565189677)) (node (lf 3522835) (lf 8781496952580097933360) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 107764756545596) (lf 1597573)) (node (lf 101166882300070) (lf 783713207050420254) (lf 101166882300070) (lf 101166882300070)) (node (lf 1153027620231151800) (lf 122057803939882) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1080994218402152620) (lf 7305649321597894688782) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1206988890263601156) (lf 3211601) (lf 9445804944504986124382) (lf 1206988890263601156)) (node (lf 131404458745999) (lf 6862999530218191224862) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893165199) (lf 1062971569863491678) (lf 13893165199) (lf 13893165199)) (node (lf 2023669) (lf 846758097832984596) (lf 2023669) (lf 2023669))) (node (node (lf 10268893331) (lf 3441021) (lf 10268893331) (lf 10268893331)) (node (lf 516147) (lf 98417296834568) (lf 516147) (lf 516147)) (node (lf 136353670561944) (lf 891802890870751240) (lf 136353670561944) (lf 136353670561944)) (node (lf 16846250171) (lf 103364428267546) (lf 16846250171) (lf 16846250171))) (node (node (lf 532511) (lf 900827139535339566) (lf 532511) (lf 532511)) (node (lf 68723839311917) (lf 806234503185203220) (lf 68723839311917) (lf 68723839311917)) (node (lf 13134604257418382180388) (lf 693631313797922828) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 141304359002353) (lf 140748495257636) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 8191246189211708604484) (lf 1409392645)) (node (lf 59926403964965) (lf 1026913084487008296) (lf 59926403964965) (lf 59926403964965)) (node (lf 125908377215173) (lf 1112518862144634928) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507192090799) (lf 103363622961166) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7600842271574514024582) (lf 3391835) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11216124835161333678124) (lf 6862999537914772619308) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8043744303020015894674) (lf 882782497342062600) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 7305757411287486660628) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 1080971123154092056) (lf 1269787) (lf 1269787)) (node (lf 2023591) (lf 417800) (lf 2023591) (lf 2023591)) (node (lf 16846119067) (lf 882802288551657480) (lf 16846119067) (lf 16846119067)) (node (lf 16980599021) (lf 1071941381092147226) (lf 16980599021) (lf 16980599021))) (node (node (lf 55528357437477) (lf 1135014320964337722) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021021) (lf 1062947928283119636) (lf 139100906021021) (lf 139100906021021)) (node (lf 61029808136231) (lf 9395585036) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227907) (lf 107757508788266) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 140750642741316) (lf 2617319431)) (node (lf 97318390243469) (lf 1116988375569465390) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 1062957276212330564) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856946257) (lf 1062927584633421838) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161191059) (lf 3178861) (lf 14161191059) (lf 14161191059)) (node (lf 16174686377) (lf 9297996781644673400884) (lf 16174686377) (lf 16174686377)) (node (lf 14295802005) (lf 999877188910170120) (lf 14295802005) (lf 14295802005)) (node (lf 16443416757) (lf 999880487445594132) (lf 16443416757) (lf 16443416757))) (node (node (lf 86322065875085) (lf 109961632899144) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 891789700019830796) (lf 16711622837) (lf 16711622837)) (node (lf 6376054815) (lf 1153029265336860680) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186634747998) (lf 1062939679261016100) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6641602578041397330052) (lf 1144024269602144328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592315) (lf 10335182874) (lf 4362592315) (lf 4362592315)) (node (lf 8255299691) (lf 8707754992490189996044) (lf 8255299691) (lf 8255299691)) (node (lf 3244301) (lf 140746078945322) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061028098481635332) (lf 3195205) (lf 9445795924111591833670) (lf 9740061028098481635332)) (node (lf 61026184060971) (lf 1144030864054665300) (lf 61026184060971) (lf 61026184060971)) (node (lf 1925315) (lf 135804584968272) (lf 1925315) (lf 1925315)) (node (lf 1153054011731837104) (lf 7305604288900155785236) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99516339626131) (lf 3424627) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337380) (lf 9372026963314640552008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 1153002877057400840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018041) (lf 8191093043734633545754) (lf 17249018041) (lf 17249018041))) (node (node (lf 2080563215) (lf 878307491728326696) (lf 2080563215) (lf 2080563215)) (node (lf 138001528627387) (lf 806225706689396750) (lf 138001528627387) (lf 138001528627387)) (node (lf 6913040483) (lf 15838576648) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841345) (lf 9445615761434799013924) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15503515783) (lf 774704908015599640) (lf 15503515783) (lf 15503515783)) (node (lf 12819226783) (lf 999897534573559844) (lf 12819226783) (lf 12819226783)) (node (lf 68726792429613) (lf 6936642382528994508814) (lf 68726792429613) (lf 68726792429613)) (node (lf 3277077) (lf 8191237171017337569328) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3277083) (lf 8781541988576371720240) (lf 155653)) (node (lf 26940786647049) (lf 6346436649659320827928) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362575929) (lf 1071946878650048548) (lf 4362575929) (lf 4362575929)) (node (lf 13429788193594314358828) (lf 9445399576558056931342) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 106507) (lf 3162439) (lf 1153043558988234832) (lf 106507)) (node (lf 61027123585067) (lf 1135032460892930148) (lf 61027123585067) (lf 61027123585067)) (node (lf 6376005711) (lf 129749620490291) (lf 6376005711) (lf 6376005711)) (node (lf 958563) (lf 9445426601454356086804) (lf 958563) (lf 958563))) (node (node (lf 117110136348821) (lf 3375481) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 135802974158899) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430052505) (lf 891797393312530440) (lf 14430052505) (lf 14430052505)) (node (lf 8389615675) (lf 84667764391962) (lf 8389615675) (lf 8389615675))) (node (node (lf 105014032031887) (lf 1135014319756378152) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126003273486450842) (lf 846775145766289422) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15772475619) (lf 1153052355081388040) (lf 15772475619) (lf 15772475619)) (node (lf 8658083905) (lf 8781541981979301953572) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1204363) (lf 3506473) (lf 8707755018878469062716) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1026907586928869406) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 581699) (lf 135805524607018) (lf 581699) (lf 581699)) (node (lf 62129856929895) (lf 78070694625294) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 774704907278172292) (lf 3391829) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959783715618958) (lf 6862963506918730334248) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965263) (lf 15973376110) (lf 7583965263) (lf 7583965263)) (node (lf 2056439) (lf 9932455956) (lf 2056439) (lf 2056439))) (node (node (lf 10671546503) (lf 3408255) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 103366105989128) (lf 1564857) (lf 1564857)) (node (lf 6107586587) (lf 1071946878649925640) (lf 6107586587) (lf 6107586587)) (node (lf 70926889492541) (lf 8781532969282489057306) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6644080675) (lf 878307492533633076) (lf 6644080675) (lf 6644080675)) (node (lf 11658900734477227950124) (lf 1112492471986126868) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 134706081079461) (lf 7231862344203410636812) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224751857) (lf 96762392346666) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 999906875724660804) (lf 4630814725)) (node (lf 26941055082509) (lf 810742501396086828) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276495052932) (lf 999902483382517820) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203773485287) (lf 8707745986390446866446) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11812323468) (lf 3342691) (lf 11812323468) (lf 11812323468)) (node (lf 11879702697) (lf 8855301941074556616748) (lf 11879702697) (lf 11879702697)) (node (lf 1531287650685304852) (lf 1062926485121237000) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7852564533) (lf 882786896194338836) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404369013426501148682) (lf 107213659275304) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 3825639465) (lf 130853897093128) (lf 3825639465) (lf 3825639465)) (node (lf 16913219796) (lf 882808885621522440) (lf 16913219796) (lf 16913219796)) (node (lf 141304224719037) (lf 129752707727386) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88255274414894044026257412) (lf 1080971125838446656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472861) (lf 806234503587856410) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407143297191) (lf 96766418878476) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 1153029265336860714) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3244349) (lf 13288210502) (lf 4764917767)) (node (lf 103915460010125) (lf 1026922980091658298) (lf 103915460010125) (lf 103915460010125)) (node (lf 647235) (lf 135802974240838) (lf 647235) (lf 647235)) (node (lf 70926084186193) (lf 8781650056275731136526) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 9371846811632964010042) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 693635708220506120) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 122055723565076) (lf 2040055) (lf 2040055))) (node (node (lf 12684861595) (lf 131954482839664) (lf 12684861595) (lf 12684861595)) (node (lf 16711622825) (lf 9395658764) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 1071965570347876360) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985951) (lf 96768029491236) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8412526040113757855876) (lf 1080989267981631588) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341883) (lf 1071941381091909658) (lf 8523341883) (lf 8523341883)) (node (lf 16846266603) (lf 1071933684510752780) (lf 16846266603) (lf 16846266603)) (node (lf 3211535) (lf 15838576682) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286727) (lf 3244321) (lf 1062946276331094064) (lf 286727)) (node (lf 10920724715757726105608) (lf 6862963498122637312024) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8657575985) (lf 107764152565802) (lf 8657575985) (lf 8657575985)) (node (lf 130307900350637) (lf 693632413309550606) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1155211) (lf 3162443) (lf 1071986461069115472) (lf 1155211)) (node (lf 91277957943850287122169894) (lf 1135043456009207928) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449731143) (lf 130849266335795) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 7231862348601457147924) (lf 1007715) (lf 1007715))) (node (node (lf 7822230218758660702340) (lf 3473785) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 140754065293363) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711852185) (lf 1062934181702746120) (lf 16711852185) (lf 16711852185)) (node (lf 17114833147) (lf 7231916395095520575514) (lf 17114833147) (lf 17114833147))) (node (node (lf 855771350710796430) (lf 878304193461829676) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738222026797) (lf 98415820800014) (lf 35738222026797) (lf 35738222026797)) (node (lf 59930162520133) (lf 8781289767206029213708) (lf 59930162520133) (lf 59930162520133)) (node (lf 8658067569) (lf 1062939679261327396) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597603) (lf 3244331) (lf 122058407919676) (lf 1597603)) (node (lf 1417261) (lf 774711505353801768) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 891809487940640816) (lf 1728707) (lf 1728707)) (node (lf 69826438291503) (lf 1152999578522697742) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961593105864873598986) (lf 3539285) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35737416622121) (lf 8855211866882985787432) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 1153057310265835630) (lf 5704933395) (lf 5704933395)) (node (lf 2056371) (lf 7305703368091958116372) (lf 2056371) (lf 2056371))) (node (node (lf 1677910025) (lf 107212853936152) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 108863664209928) (lf 1564851) (lf 1564851)) (node (lf 1794259) (lf 108856349114376) (lf 1794259) (lf 1794259)) (node (lf 14020102025499227619388) (lf 108861986488346) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 15235063971) (lf 1080971125033140276) (lf 15235063971) (lf 15235063971)) (node (lf 106115557187741) (lf 1112497969544347668) (lf 106115557187741) (lf 106115557187741)) (node (lf 1099008066820260004) (lf 8707601870102859120652) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1157564759124410608) (lf 1071953475719790634) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 11074183301) (lf 3522869) (lf 1153029265336959044) (lf 11074183301)) (node (lf 59926672416781) (lf 954857689472204844) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217785703672605851654) (lf 1062952878165819452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9372026984762366017710) (lf 8191246159524894654478) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675923) (lf 3506533) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766697) (lf 9371909854331165917228) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916693) (lf 693632409685573640) (lf 14295916693) (lf 14295916693)) (node (lf 16712114389) (lf 9445615752638705991700) (lf 16712114389) (lf 16712114389))) (node (node (lf 102815008776339) (lf 107214061928494) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120705081) (lf 738667308125552652) (lf 8120705081) (lf 8120705081)) (node (lf 138553096568988) (lf 1071960072789655560) (lf 138553096568988) (lf 138553096568988)) (node (lf 16980549869) (lf 9445795899922336022554) (lf 16980549869) (lf 16980549869))) (node (node (lf 99517413531813) (lf 954873085252239432) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100905906333) (lf 792718200235491354) (lf 139100905906333) (lf 139100905906333)) (node (lf 1108016365720617126) (lf 8781496932788888633356) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211529) (lf 1062958370958917674) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 122059079008326) (lf 13355835527)) (node (lf 1062952877965025444) (lf 1080969474155085888) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 745539) (lf 16577511494) (lf 745539) (lf 745539)) (node (lf 13577380161132323242032) (lf 140747018862606) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10182836929063844724740) (lf 3309935) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1532083) (lf 9150539929242110165056) (lf 1532083) (lf 1532083)) (node (lf 14430134423) (lf 846758097832804360) (lf 14430134423) (lf 14430134423)) (node (lf 2039929) (lf 129752305074196) (lf 2039929) (lf 2039929))) (node (node (lf 12684861581) (lf 139651064234110) (lf 12684861581) (lf 12684861581)) (node (lf 34638710399003) (lf 1062926485121556492) (lf 34638710399003) (lf 34638710399003)) (node (lf 1144036915530023070) (lf 129749620490248) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 140203773386943) (lf 7305757420083579682852) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6912532515) (lf 1135039060579942512) (lf 6912532515) (lf 6912532515)) (node (lf 12953575611) (lf 98417296883748) (lf 12953575611) (lf 12953575611)) (node (lf 1941613) (lf 129751768203276) (lf 1941613) (lf 1941613)) (node (lf 3326223) (lf 1153051255569743914) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 130853695766576) (lf 1106053)) (node (lf 828759099802173604) (lf 7084387477402337886232) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197728433) (lf 5369126954) (lf 141300197728433) (lf 141300197728433)) (node (lf 139104396091565) (lf 8781343811501069385742) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 147335430619140) (lf 3293515) (lf 130856782774366) (lf 147335430619140)) (node (lf 105015240155279) (lf 7895981169550786134046) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731087) (lf 14898937907) (lf 7449731087) (lf 7449731087)) (node (lf 811059) (lf 90169885884436) (lf 811059) (lf 811059))) (node (node (lf 5838675991) (lf 3375485) (lf 5838675991) (lf 5838675991)) (node (lf 9002839869819446395028) (lf 98416222961672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136353804877976) (lf 792723697592205320) (lf 136353804877976) (lf 136353804877976)) (node (lf 17114816747) (lf 8781442897289941483546) (lf 17114816747) (lf 17114816747))) (node (node (lf 999903581552427150) (lf 1080971124496269356) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723570860077) (lf 9530433550) (lf 68723570860077) (lf 68723570860077)) (node (lf 64328208785445) (lf 6936669403027247153164) (lf 64328208785445) (lf 64328208785445)) (node (lf 8658034753) (lf 8707863092075386617892) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 140750105870396) (lf 1409359877)) (node (lf 59926672416811) (lf 864783497901375528) (lf 59926672416811) (lf 59926672416811)) (node (lf 11953868501719538221060) (lf 12013928496) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 110621361578709332299202606) (lf 8707655914397899292686) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11745353871) (lf 3473751) (lf 11745353871) (lf 11745353871)) (node (lf 62126769446953) (lf 8855301938875533361192) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698586323) (lf 738667307118723080) (lf 14698586323) (lf 14698586323)) (node (lf 8389599349) (lf 8781442893991406600212) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893333) (lf 878304192119652376) (lf 10268893333) (lf 10268893333)) (node (lf 1564823) (lf 7986610184) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 129749620178952) (lf 16846151899) (lf 16846151899)) (node (lf 141304224768237) (lf 999883785980477466) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 55528088969251) (lf 878307492936286266) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021045) (lf 1112511163684077588) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099008066820014244) (lf 891789696731267084) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 1157563659344281792) (lf 12616957994) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1105927) (lf 3506487) (lf 9445732872617296904260) (lf 1105927)) (node (lf 59927477723149) (lf 1135001674567352364) (lf 59927477723149) (lf 59927477723149)) (node (lf 8486466157489704943750) (lf 999906881429028932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9372022478413690945710) (lf 9445624756539425865742) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 82814444134824463330082835) (lf 3457383) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16174686381) (lf 7084387492795500675124) (lf 16174686381) (lf 16174686381)) (node (lf 2007253) (lf 846754799297871880) (lf 2007253) (lf 2007253)) (node (lf 16980549813) (lf 8707754996888236507156) (lf 16980549813) (lf 16980549813))) (node (node (lf 8043618172539944263818) (lf 107214867234874) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 882803942651101196) (lf 12953526453) (lf 12953526453)) (node (lf 6376087583) (lf 13153894408) (lf 6376087583) (lf 6376087583)) (node (lf 9445872513900345131196) (lf 90165322530852) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517413499013) (lf 1080973874818842696) (lf 99517413499013) (lf 99517413499013)) (node (lf 9298010295745849426076) (lf 98416626106394) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7315742819) (lf 891789697402585100) (lf 7315742819) (lf 7315742819)) (node (lf 3326217) (lf 655402) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541666164743) (lf 3522881) (lf 130855172161606) (lf 22541666164743)) (node (lf 26941189349415) (lf 1026937273742819412) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794255) (lf 1153030368271532102) (lf 1794255) (lf 1794255)) (node (lf 141303419347121) (lf 6493947549655459119124) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10182981059645083369476) (lf 3482023) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538930286613) (lf 9371900862525073948744) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631495) (lf 9932275720) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693423836756623416) (lf 9445804903823055896596) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 2080595983) (lf 878307491057238046) (lf 2080595983) (lf 2080595983)) (node (lf 94905178124558541550665770) (lf 1071955127001006092) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778321) (lf 1062971565098647560) (lf 778321) (lf 778321)) (node (lf 9445881518900173848766) (lf 882795692287361060) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15503515811) (lf 1144052856904466556) (lf 15503515811) (lf 15503515811)) (node (lf 12819325103) (lf 891811143516471332) (lf 12819325103) (lf 12819325103)) (node (lf 68727060930661) (lf 5682263785514463297550) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178773) (lf 9445579739234849751088) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3375401) (lf 8781532987974186729532) (lf 1138823)) (node (lf 101166882300068) (lf 810734804814692382) (lf 101166882300068) (lf 101166882300068)) (node (lf 1153027620231151792) (lf 417834) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1135039063399415980) (lf 738668409583337486) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10537246853) (lf 3244369) (lf 130857722298476) (lf 10537246853)) (node (lf 855780697969049742) (lf 7084360459103108497438) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040845519) (lf 1071978769118249054) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 882786895388819476) (lf 2056437) (lf 2056437))) (node (node (lf 10671562903) (lf 3506557) (lf 10671562903) (lf 10671562903)) (node (lf 417831) (lf 3422896136) (lf 417831) (lf 417831)) (node (lf 1794139) (lf 90165322481672) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 7305793443383040573466) (lf 16846119099) (lf 16846119099))) (node (node (lf 532505) (lf 1026927929101942830) (lf 532505) (lf 532505)) (node (lf 68723570810925) (lf 98416223141908) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307497681093) (lf 84671790792716) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304359002305) (lf 8781713118765142343716) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 108864805060676) (lf 2483134469)) (node (lf 33538124898317) (lf 1080956280015552552) (lf 33538124898317) (lf 33538124898317)) (node (lf 1026937276696404162) (lf 1153018270220443696) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 140203907735783) (lf 8781496933888400261134) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11879440525) (lf 3539291) (lf 11879440525) (lf 11879440525)) (node (lf 11216124835161333661736) (lf 7084360466799689891884) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1744981) (lf 891789696731021320) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 103364025614356) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738740763) (lf 1135014318682636312) (lf 50031738740763) (lf 50031738740763)) (node (lf 2023575) (lf 1466376) (lf 2023575) (lf 2023575)) (node (lf 16980336853) (lf 999895880608120840) (lf 16980336853) (lf 16980336853)) (node (lf 139105067180221) (lf 1153006175592775706) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 55528894308389) (lf 900827140743299136) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138589) (lf 1112518860265586708) (lf 106115557138589) (lf 106115557138589)) (node (lf 13208400242012121219110) (lf 1062926485121482764) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3252619) (lf 999906875724562474) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 8781713136357328388164) (lf 4764803079)) (node (lf 130304007577765) (lf 1144009973333737518) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453641) (lf 1112518863486812228) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856946225) (lf 1071934784022380558) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403111059) (lf 3195245) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 7896071253637961613364) (lf 16174817457) (lf 16174817457)) (node (lf 16443416725) (lf 9529573384) (lf 16443416725) (lf 16443416725)) (node (lf 991351) (lf 9932767252) (lf 991351) (lf 991351))) (node (node (lf 103914386186389) (lf 109964250284104) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526441) (lf 1112497969007476748) (lf 12953526441) (lf 12953526441)) (node (lf 8523604047) (lf 108857020432392) (lf 8523604047) (lf 8523604047)) (node (lf 115457138711704186634747966) (lf 1071946878649974820) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8412526040113757855906) (lf 1080980471888609364) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 12013748250) (lf 4362592303) (lf 4362592303)) (node (lf 7449960491) (lf 8781541968785162420236) (lf 7449960491) (lf 7449960491)) (node (lf 3260685) (lf 14898937898) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205143286557491204) (lf 3227973) (lf 9445804931310846591046) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 1117010365802020950) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 655411) (lf 1925339) (lf 1925339)) (node (lf 140753663541424) (lf 693635711844433940) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 99516339658901) (lf 3473779) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 9372062992111659581512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150857) (lf 738675003700232200) (lf 14430150857) (lf 14430150857)) (node (lf 1153058410315284664) (lf 90170288537626) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4228112399) (lf 900827139132686376) (lf 4228112399) (lf 4228112399)) (node (lf 138001394393243) (lf 806229005224329230) (lf 138001394393243) (lf 138001394393243)) (node (lf 6913024035) (lf 15972810760) (lf 6913024035) (lf 6913024035)) (node (lf 70927023808625) (lf 891802891542118436) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 8486285992611741450374) (lf 837755302798901272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325167) (lf 11006271524) (lf 17114325167) (lf 17114325167)) (node (lf 13429788193594314408036) (lf 7305577264003856629774) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424537) (lf 107763951239216) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286725) (lf 3293467) (lf 9445624775231123537968) (lf 286725)) (node (lf 31338833158153) (lf 6420223625954293252120) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362575921) (lf 96760446189610) (lf 4362575921) (lf 4362575921)) (node (lf 132507057873125) (lf 693632410759413774) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 122891) (lf 3211591) (lf 15838576720) (lf 122891)) (node (lf 61026049810447) (lf 1117019161895043174) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449747535) (lf 129754385449040) (lf 7449747535) (lf 7449747535)) (node (lf 958547) (lf 738671705568083988) (lf 958547) (lf 958547))) (node (node (lf 6641530511650192507012) (lf 3408249) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 16576544819) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711868569) (lf 84667764260872) (lf 16711868569) (lf 16711868569)) (node (lf 8523833435) (lf 999883785980166170) (lf 8523833435) (lf 8523833435))) (node (node (lf 122606218076303) (lf 878297596391964716) (lf 122606218076303) (lf 122606218076303)) (node (lf 1126004372998078618) (lf 1112492471583473678) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007331) (lf 7305550241306580729868) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590897) (lf 9445624768634053771300) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1597579) (lf 3522857) (lf 8781541995173441486908) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 1080950782457413662) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 811075) (lf 140746078707754) (lf 811075) (lf 811075)) (node (lf 69826572574823) (lf 999877188910399502) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1171471) (lf 3424597) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 7084324435803647606824) (lf 1450033) (lf 1450033)) (node (lf 1513271052884099144) (lf 16577839214) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2023603) (lf 1062930883167993876) (lf 2023603) (lf 2023603))) (node (node (lf 14429708439) (lf 3441023) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 135802302988296) (lf 1515687) (lf 1515687)) (node (lf 8255135771) (lf 96760244813832) (lf 8255135771) (lf 8255135771)) (node (lf 68727329366077) (lf 9445615755937240875034) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2886000675) (lf 900827139937992756) (lf 2886000675) (lf 2886000675)) (node (lf 11658900736126696718380) (lf 882803943187972116) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 130307497435301) (lf 7305649320498383061004) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304224751809) (lf 999895880608120874) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 13153992772) (lf 10000375941)) (node (lf 59926672416805) (lf 837764099160358956) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 12616958003) (lf 1630279) (lf 1630279)) (node (lf 140203773485231) (lf 8781532962685419290638) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1441934) (lf 3375461) (lf 1441934) (lf 1441934)) (node (lf 12953460911) (lf 9150449846254446313516) (lf 12953460911) (lf 12953460911)) (node (lf 1531287650685190164) (lf 1071933684510195720) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 7852433461) (lf 107762072190996) (lf 7852433461) (lf 7852433461))) (node (node (lf 10404369013426299748362) (lf 94568470110252) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 3825639449) (lf 140749501890568) (lf 3825639449) (lf 3825639449)) (node (lf 14631469212) (lf 891816085010481160) (lf 14631469212) (lf 14631469212)) (node (lf 17249050861) (lf 130852219371546) (lf 17249050861) (lf 17249050861))) (node (node (lf 125905424130211) (lf 1116999922857476160) (lf 125905424130211) (lf 125905424130211)) (node (lf 103915996946589) (lf 84665818234906) (lf 103915996946589) (lf 103915996946589)) (node (lf 1108016365720846534) (lf 8707655913298387664908) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3383707) (lf 108857020432426) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79187223900077411688054791) (lf 3277117) (lf 1062958370958999622) (lf 79187223900077411688054791)) (node (lf 130303739076749) (lf 1080966175620202554) (lf 130303739076749) (lf 130303739076749)) (node (lf 745551) (lf 999907980940656710) (lf 745551) (lf 745551)) (node (lf 70926084186161) (lf 9445732842930482954254) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 46732801122323) (lf 3162479) (lf 46732801122323) (lf 46732801122323)) (node (lf 417827) (lf 9150485886046581620800) (lf 417827) (lf 417827)) (node (lf 12618104422856248672278) (lf 738671705165299720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089207) (lf 8707863083279293595668) (lf 2089207) (lf 2089207))) (node (node (lf 103914386137229) (lf 136349911965816) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711622809) (lf 12013633548) (lf 16711622809) (lf 16711622809)) (node (lf 1144036915530088654) (lf 1153030364848504840) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304358887647) (lf 8707655926492527198244) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1368103) (lf 1135032463510175844) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 1071955127940530202) (lf 4228243487) (lf 4228243487)) (node (lf 16040943843) (lf 1152998479011381260) (lf 16040943843) (lf 16040943843)) (node (lf 3244303) (lf 15972810794) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3277089) (lf 122057602613296) (lf 286739)) (node (lf 10920724719606218145800) (lf 7084324427007554584600) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 96718788228421268288241712) (lf 108856349188138) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139104127639725) (lf 8191048001141289992206) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171595) (lf 3195211) (lf 1153051255569743952) (lf 1171595)) (node (lf 91277957943850287122137102) (lf 1144050655263965304) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302181903) (lf 135805658841168) (lf 5302181903) (lf 5302181903)) (node (lf 1007699) (lf 7305649324896429572116) (lf 1007699) (lf 1007699))) (node (node (lf 7822230220957683957892) (lf 3539321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 98415686025224) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711753881) (lf 1071941381091704840) (lf 16711753881) (lf 16711753881)) (node (lf 16980599019) (lf 7305703371390492999706) (lf 16980599019) (lf 16980599019))) (node (node (lf 999886538786652302) (lf 878307491996762156) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723839311931) (lf 135799216144398) (lf 68723839311931) (lf 68723839311931)) (node (lf 55531981545509) (lf 666609713483513868) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926889525313) (lf 1071946878650286116) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 8707863105269526151228) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 783718704608559144) (lf 26941055131685) (lf 26941055131685)) (node (lf 1859779) (lf 1112497971423395888) (lf 1859779) (lf 1859779)) (node (lf 110621361578709332567834702) (lf 7231916388498450808846) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10671480967) (lf 3359063) (lf 10671480967) (lf 10671480967)) (node (lf 62125695688745) (lf 8855247895680004816936) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107619411) (lf 639588113840177160) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 792714903646765076) (lf 1859763) (lf 1859763))) (node (node (lf 1677893641) (lf 878288798956634136) (lf 1677893641) (lf 1677893641)) (node (lf 1466535) (lf 135802974158856) (lf 1466535) (lf 1466535)) (node (lf 2056411) (lf 5369053192) (lf 2056411) (lf 2056411)) (node (lf 14020102025499227553852) (lf 8707755000186771390490) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1017911383462019235) (lf 1116999922052169780) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139101174472891) (lf 81371847065620) (lf 139101174472891) (lf 139101174472891)) (node (lf 1062975421309026468) (lf 8781388846397831544844) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 1157564759124410560) (lf 1153018270220419114) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 122058944790596) (lf 13221666949)) (node (lf 33538124849165) (lf 1026915283510263852) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466157489772093634) (lf 1071960072789655603) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8855513644349823500462) (lf 108861181181966) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (node (lf 11879686313) (lf 8855464070661142249516) (lf 11879686313) (lf 11879686313)) (node (lf 14295916741) (lf 738668406630367240) (lf 14295916741) (lf 14295916741)) (node (lf 16712114357) (lf 891794095449096212) (lf 16712114357) (lf 16712114357))) (node (node (lf 120409073901723) (lf 98966516621364) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825541145) (lf 738667312688955404) (lf 3825541145) (lf 3825541145)) (node (lf 16913170588) (lf 891820483057057800) (lf 16913170588) (lf 16913170588)) (node (lf 139104664527037) (lf 792723697592254500) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125905692598437) (lf 963880284506996808) (lf 125905692598437) (lf 125905692598437)) (node (lf 7084401006900703232156) (lf 846761396367941658) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076870067985174806694) (lf 7305793435686459179020) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227913) (lf 1071965570347876394) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 8707863110767084290118) (lf 13355901063)) (node (lf 1062946280693858444) (lf 1135012669683630144) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 876635) (lf 1062958375723958342) (lf 876635) (lf 876635)) (node (lf 141303419363565) (lf 8781713106670514438158) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182981044251920580612) (lf 3342703) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466531) (lf 9150666030031676768320) (lf 1466531) (lf 1466531)) (node (lf 14967038151) (lf 882786895388639240) (lf 14967038151) (lf 14967038151)) (node (lf 1693423836756623476) (lf 130851816718356) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 846763051944411276) (lf 878296495940796446) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 33539064422427) (lf 1062947927746248716) (lf 33539064422427) (lf 33539064422427)) (node (lf 1144036915261587614) (lf 130849266335752) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 9445881521099734106334) (lf 103365099356196) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6912598055) (lf 1144046259834699888) (lf 6912598055) (lf 6912598055)) (node (lf 12953575599) (lf 846766893926080548) (lf 12953575599) (lf 12953575599)) (node (lf 62129722712165) (lf 130851279847436) (lf 62129722712165) (lf 62129722712165)) (node (lf 3391763) (lf 1153052355081388074) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 140749300564016) (lf 1204357)) (node (lf 828759099802173604) (lf 9371846792941266337816) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197695665) (lf 16576544810) (lf 141300197695665) (lf 141300197695665)) (node (lf 139104127590573) (lf 9445426598155821203470) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1206988890263601156) (lf 3342667) (lf 140752387571806) (lf 1206988890263601156)) (node (lf 131404458762415) (lf 8855211861385427648542) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972615) (lf 14899634270) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 8707601874500905631764) (lf 679987) (lf 679987))) (node (node (lf 5838659603) (lf 3391869) (lf 5838659603) (lf 5838659603)) (node (lf 9002857884217955877012) (lf 84665818103816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117010369560772760) (lf 846766893925957640) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114816731) (lf 9445525683944693301274) (lf 17114816731) (lf 17114816731))) (node (node (lf 4362330137) (lf 1116999921515298860) (lf 4362330137) (lf 4362330137)) (node (lf 35738221977645) (lf 693635709898276884) (lf 35738221977645) (lf 35738221977645)) (node (lf 13134604257418382426180) (lf 7231817308207136849932) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 8657969217) (lf 129753378816036) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3408175) (lf 8781713131959281877052) (lf 2483101701)) (node (lf 33538124898341) (lf 900812294920405032) (lf 33538124898341) (lf 33538124898341)) (node (lf 11953940559313576148996) (lf 11812134960) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507192090855) (lf 7231970431693979353102) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 13892837519) (lf 3490135) (lf 13892837519) (lf 13892837519)) (node (lf 11215908654132681343016) (lf 9371846801737359360040) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698602707) (lf 76968632614920) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 9445525680646158417940) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393365) (lf 878307490654584856) (lf 12416393365) (lf 12416393365)) (node (lf 2023615) (lf 16576544776) (lf 2023615) (lf 2023615)) (node (lf 14967070875) (lf 130849266024456) (lf 14967070875) (lf 14967070875)) (node (lf 17249050875) (lf 10335420442) (lf 17249050875) (lf 17249050875))) (node (node (lf 55528357404707) (lf 900827140340645946) (lf 55528357404707) (lf 55528357404707)) (node (lf 103916399599773) (lf 12013699092) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892455) (lf 76971182997516) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 1071960072789655594) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3522871) (lf 129755526299716) (lf 1006706695)) (node (lf 90671650296583557193433100) (lf 900815593455288366) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1646665) (lf 13154803780) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 999877188910710798) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 3506535) (lf 10134659219) (lf 10134659219)) (node (lf 12953460905) (lf 8855274923874838855732) (lf 12953460905) (lf 12953460905)) (node (lf 1745045) (lf 891790796242665480) (lf 1745045) (lf 1745045)) (node (lf 16443547861) (lf 8781541973183208931348) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043618171440365453450) (lf 105563586388032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622761) (lf 891789696731340812) (lf 12416622761) (lf 12416622761)) (node (lf 6376054863) (lf 1062957271447273480) (lf 6376054863) (lf 6376054863)) (node (lf 2089087) (lf 999889283538305060) (lf 2089087) (lf 2089087))) (node (node (lf 125906229502117) (lf 1117002671837872200) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808193998979228) (lf 999883785980239898) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315742763) (lf 8191246158425383026700) (lf 7315742763) (lf 7315742763)) (node (lf 3178765) (lf 129749620490282) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852209159) (lf 3547567) (lf 140750776959046) (lf 40133852209159)) (node (lf 34637904994347) (lf 1080980469271363668) (lf 34637904994347) (lf 34637904994347)) (node (lf 1925327) (lf 1153057307581481030) (lf 1925327) (lf 1925327)) (node (lf 140753663541484) (lf 6936669407425293664276) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10182981059645284720644) (lf 3359091) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538661720085) (lf 9371909869724328706120) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631447) (lf 1062930883167813640) (lf 122609976631447) (lf 122609976631447)) (node (lf 17249018101) (lf 738675004102967322) (lf 17249018101) (lf 17249018101))) (node (node (lf 4228112411) (lf 900827138461597726) (lf 4228112411) (lf 4228112411)) (node (lf 94905178124558541550665754) (lf 1071933685114978316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1056863) (lf 1071978764487606280) (lf 1056863) (lf 1056863)) (node (lf 2105473) (lf 107763145932836) (lf 2105473) (lf 2105473))) (node (node (lf 11745419399) (lf 711654513232298008) (lf 11745419399) (lf 11745419399)) (node (lf 12819325087) (lf 90165322604580) (lf 12819325087) (lf 12819325087)) (node (lf 62129722662957) (lf 666610812995141646) (lf 62129722662957) (lf 62129722662957)) (node (lf 3195157) (lf 7305793455477668479024) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3408169) (lf 891816085681651772) (lf 1204359)) (node (lf 32438747504683) (lf 837756402578964510) (lf 32438747504683) (lf 32438747504683)) (node (lf 1153027620231119024) (lf 1466410) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1135037413930598572) (lf 90169483231246) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11610988677) (lf 3293521) (lf 140753327095916) (lf 11610988677)) (node (lf 1071961176731410598) (lf 7084387480700872769566) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966972559) (lf 15839158380) (lf 14966972559) (lf 14966972559)) (node (lf 2007267) (lf 891794094777778196) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 3539325) (lf 14429659287) (lf 14429659287)) (node (lf 417815) (lf 12012830728) (lf 417815) (lf 417815)) (node (lf 6376087635) (lf 999889283538255880) (lf 6376087635) (lf 6376087635)) (node (lf 9372081034554964132026) (lf 882790194729222170) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 158333969612824) (lf 1116999921649516590) (lf 158333969612824) (lf 158333969612824)) (node (lf 11658630518499585720364) (lf 792714901700608020) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 130307497681061) (lf 8707556834106585333772) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358969585) (lf 9445795905419894161444) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 8707755023276515573828) (lf 4630618117)) (node (lf 59927477723179) (lf 1116985077034582056) (lf 59927477723179) (lf 59927477723179)) (node (lf 954873085387358340) (lf 882808893070671932) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132507192058031) (lf 7305793436785970806798) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11812323468) (lf 3318163) (lf 11812323468) (lf 11812323468)) (node (lf 106114751783085) (lf 7084387488397454164012) (lf 106114751783085) (lf 106114751783085)) (node (lf 46734814781461) (lf 76971182751752) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566549) (lf 8707709960891962720276) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738707987) (lf 86871888125982) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361316282518) (lf 2023432) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698586269) (lf 11811553288) (lf 14698586269) (lf 14698586269)) (node (lf 16980598973) (lf 122056126218266) (lf 16980598973) (lf 16980598973))) (node (node (lf 55528894341157) (lf 954870336271843392) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472885) (lf 1071938082557026324) (lf 139101174472885) (lf 139101174472885)) (node (lf 13208400238163494748198) (lf 1071933684510441484) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293443) (lf 13153894442) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543626759) (lf 3522875) (lf 9445795923012080205892) (lf 1543626759)) (node (lf 103915728511117) (lf 864790094971142196) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 1071964475467087940) (lf 44535120437257) (lf 44535120437257)) (node (lf 70926084202577) (lf 1152999578523009038) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14161207443) (lf 3244397) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320616) (lf 9371810779537410097204) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443416773) (lf 1062927584632881160) (lf 16443416773) (lf 16443416773)) (node (lf 1040503) (lf 1062930883168305172) (lf 1040503) (lf 1040503))) (node (node (lf 10537361557) (lf 116558702665812) (lf 10537361557) (lf 10537361557)) (node (lf 12953526425) (lf 98415686582284) (lf 12953526425) (lf 12953526425)) (node (lf 8523603999) (lf 999907975236206600) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186634616894) (lf 1153011673150603300) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8412490009117514285188) (lf 1135023667417153620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 16577151002) (lf 8523358271) (lf 8523358271)) (node (lf 7181459499) (lf 999876089399083020) (lf 7181459499) (lf 7181459499)) (node (lf 3293453) (lf 1062971565098647594) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205152082650513412) (lf 3260741) (lf 14898937936) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 1144031963566293078) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053962173398139018) (lf 1466448) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 140753663525040) (lf 8191048004439824875540) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 117108525703317) (lf 3506547) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568007182266614972436) (lf 9372081006510169096264) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711868629) (lf 84665214124040) (lf 16711868629) (lf 16711868629)) (node (lf 2056315) (lf 792718200034115610) (lf 2056315) (lf 2056315))) (node (node (lf 6375596047) (lf 954870334661230632) (lf 6375596047) (lf 6375596047)) (node (lf 855787295844221082) (lf 1112473779885522958) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 106993846205060452603936802) (lf 17180917768) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 8658083961) (lf 8191246171619522560036) (lf 8658083961) (lf 8658083961))) (node (node (lf 1384489) (lf 864776900563173400) (lf 1384489) (lf 1384489)) (node (lf 17114325151) (lf 12013830180) (lf 17114325151) (lf 17114325151)) (node (lf 13429734148749317144620) (lf 666610815545278478) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162395) (lf 8707746005082144538672) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p32992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2374489880b02e211940cf83a709461a046fe812f01d603a409984351c1638fc0b1902189a6151a429c46b0131211e1b78fc885ff2b8c0b891b5090a0bfc8109025030e3c646a384690c02236c48887ff234e3724242902108d6119c0a180cf1d761a06295816922c50bfe17f848520d90bfe17f8680901f23ac4074681a36a2b8c0b881871a0a11a409986808ffb20a41b6c911107904ce2038487091211ac23388db11ba2384488891311d61ffc405883f10ce05140a1819f05760af41d3836d06de033c06881e9068a0a4409987fd10711a063008d6285ff2b8c2448487236a11a417f860120e50bfe0c3817111ba238448988eb101620fc433840705760af40f48209040a067c1d183a7025e04b417283e105fe242c41c829106de3cb217fc853108e0c8434082fe95c7122472784870af212142408ae3204240a48dd9026a383234c485892695c712148368407090e46d42bc808f054e1204234852b238241f483d841d0c022374489883f057609cc05d801f004611fc2f4856d1fa231d43b6863907022b8c0ac836f1e65470624091b70ece41d28dfc36f044d46f66af8d651ace46ee29591b98ece15b28dbc52b0ad946d68d99025046a3eca8d9c24b04623f328d8c09101b2443a8d3c033234d46be15380c8a35b036429b81529593028456451ab8c7219ea8d4c033012d469e23490c2a34b1bac3738570a3471bac3738566a3430cbc35785c8a33f135437c8514a33b0bcc0f0519b806601fa8ccd185019e459a402c8eb1009465e26b854982d615228cac4ef0acd1d1639c87450d61464e14e8654a187430c04b519185e20bbc01750c3a18618028c7c7210c01463637b86b0a31722fc4215161807e45828c4c025002e02928c3c04f09c210fa8c2c08500760252894c1eb21491dce01d809b218617fa2b7c8bf11c515ae2b784750ad5190623b847d0ad118e6320863908fd0ec637383f922510dfe373877286230bb41d8831306220dfc02681c901b200ba8c1c2eb01fa0d64189517d85da45f23f1c07d0fc624443e54897912e11c28c0c87b113545fe3f0886d114145f61fb837ea2f7025c3ed807f2293240c3e74921a29224828bcc91311b944ae89582fca2ef024404783f1024e06328bac3f30f46107a1bbc2e506ed45ce19483250319248e4918920a2e3148c0c08142a2df0cd420f516d819e050a8b5d15f012d45a63f2887b922621ea8b3c14322cb43243eb5161a2c202528b1c4d70a8d458621a915f8fc221b4441515d9112240c3f3487590ea21dc48f515b9216211a42cc92310b11bd636e86f483e707cc2e55159866a04e2330c66b0cce198484651278dca449a89cc2e30d7644e28abc4ef0ad145561b18138a2a7132435851398dba0d2489c5151837e2e6a8a7c6e506ca449a8a6c3fd0c9d452e199832504351bf637283650df9451e37286fca1a7082c19090d3103921361fc91468f8b1f1442642fd85c60bf2452c919114944b6374912ca293248c482482391ea208a8a3c09105da1c641c351458ce2030a439c8731213242c484431785d60c5a8a1c64305414506048913185da44c289fc70d0ea944f641188f5121944ee1758355062544e637982fb226f2114483513587fe06320c9c4d7021d063e0c78335032544ce3e288748ffb242c3fe513187da0dfa46ac8b511ea2352897c6e50d9e0d6c37e48f785a6107a3e3c7c711ee1a62896c5810b9544ae438884592322112894c7190ee5213e3e3884f06412086439890b1041233e49188cea1b3436485d51278d921bf2892c6ad067d448e047808d0181448636c8314a23f11645964fab85da1b9c38c86b09b8f0bac188431585d60c526d8cdc71f56094c6d84dc7847208ec6e34f6787c2087c7a7c70506eb0b941ba4da39ece368c1208f4ea23b023c88dc08d018944664678923103922be49188ae85471c343b842a185420ccc1515117886a444c0775115835607f2889c87f222323ac3fd510f8a62054a886c2ed07021a9419f430f85d60c3a885c2ed0e260e12884c6a90b5916d6176837e8b5f1ba40fa85870b9110862d7869f0b69107621083250839441e36b85aa8823105c208833ea20b13bc228510391be4406481887ca1ff012c22050fd851e0c8487dc8391216214a229c42b08a543e636f83e90ec20a3c494c929107723d441d45cd85e2048485b421d83e6173210cc219064e087287bc1f90b021722112c08b044943d648888288f7b025c3ed87bd10fa10da879c4230b2610da418c4230b26011421b47c18f8220c2878c5e108fd43be0228423086e0714876c881103322fc40c50eb8a661ac2415c913105543a613e90dca1cf4374862d0c51055439629b847ea18300f48608097810a025a871c045040a116c870c05d00fd437e2ee827b0449437604380aaa1b70d7c20f50d98d3222c448c88f8910b244444250d78cba17fa86ac5d70bfd434e491884ea1a320a448887d6a19f018c05550cd8fae432e48887e2a19324443ff50c79002431648987e4a187238c45f87dea183070c85fc7db102f240c40b50bd8d7e1cb285dc4a909cd42e624e8652a16f1ba40f9833ea16b0fe438c838283a7128405d41c7838e074c01750b38dce1924858c1f90b9d42be31481ef051942b60f985c8a15713ec08f851aa15315ec2cc50a786860e2c20750a58af616f2377c6dd0ddd) (ReplayFast.packedGroup 6 0x324c8488c9102d2058c25e88091dc63cf482680cf08ca35c2068c0e9091a123c2458483054e12044718c852102322472d908d2376101c0b881871e7203446f186811bfa3b7c39088df0ffe24447eb88610462458a068c40708d6119c12488530fbe1f5c3ec88bf1222244c42187ff10160aec15e8143028a067c0f483e101a20dbc1a7832121f60a42471c0e9091a123c2458483090211a412591cf0c02236c470891111d61ffc43388e3011a474c5c78b8d1cae397429591bb080e05c43408dff11be0e8c706836902c6055c2a5802b01c21d0c8de51d3a3aa474a8ecc407011a35a415d82bd04e607fc10280bb1f12007c00a802103b602848878fd306de3cd28eac4690496180447088eb10ce2374489883f1016236c48887ff091a120c24091d523b246ec0b881870d02476e20383a3033e476c73e812f1a0d476e46f836f1d414766203848108d6119c15e8d6f040a3e3c02491d902e2061c79d855d02860e9c0cf8ee101960bcc0958169020d47668db879b0f3a29b656280a114d9238e234824b239e180447188bf0fbe03a4247848323b647644298d88a3b7122c24188531bbd4766074824b08d2473c30088e3117e1f7c8ec88db12221ffc241848108d6119c8dd8171030e214c6cd814506de36da8ecc48d0906214c6f251cf81d21234247848b0906120439091af23b2395c72e852b239d47668d7872101d247548e951d7891641fa8eac48d09060a9c240852b1bfa152c2a2816902c63b8479d80cf097a12342418d6f222f1194269904a88cb010c232812f08b6445a8e9c48b090641fa6fecdfd030e46ea8e3c36f1fa93b463b38ed0a0c70dbc7ec502991ba244c44d4ed18f621eb41b0841903160a6c2b6847d0ca1394613982ba9bfb023c8dd818b1bf903a607490228fef1f34041c9130fed020604180010101392e19a84188f9f1f3c4818840952f41b42498e4e901310a440485449167137c26787fa908f0ffc1bf480989be133c8de40f581ea1fe648187f88c771ffc251c91110f10e0648588b286db0bb41c040e981d21c848d784a320ce092c392906b0c761c841b691d102e2101c7948d5d0aba3944767455d825e237c2abc19f0ffe2444404436da3a2120483184931c96101c8e58c65011a3ca40bc836d017601a42ae80a10a9614b42ab84fb144515765498a970aba1e8c54c436d9e520a6c1b681691f8e16d41b78a1e8c7741ac29585450a96058c31d852b0902392c24a906923761d9c81485668c7714ac2a584070a8a12f431d81631e5205a476780cf1aba04bc01a80ef0ff2240c42091c68c7741ac295854b02c6120483491bb02e2062c31d44a3a35e46d424280e90e42128c837884702e2474c20384851da2237c3ff89111012067c0978d5e908f1214390884723a73cac8e8c1631c9b14c42a54847890a12247268721108e3b467688e5182d2474a408c86d1021211e2408d5f080e0234235846908ce033c0978035108e240c3fc80ed05e60e4c17b81471efe1ffc024891111b620f42ff82bb057a162c13981ff23a20782423c803108d128e8d78487091203a439084810a56128c7288e530e4a39548e7d1bb0ece152c2a2856702c640a6093818d07e2473a251c487235e03a439084a302e2062c0c385790c7714ac04682a7090218ec6fe841d18ea31dc799840720523b640b4854d12b2138c26891bd8ff611fa814c8df0ffe2444404819f025e359a6fec52b0ece15142b386eb096613fc26a87af08320c8c3fd847f085e1ac42da871e8ff717a42f386b086db09cc15d836d205118ee2958f31080e152c0b48ed711be1ffc4888809033e04bc6b244a381d21c848d791b50af214ac1538481094646ec20e8407011a12043fd816302a62564536801f08fe18ec05d47fb98ea02342408f330ff602ec011847f0bd23f441c2836f157e028453047fb84e60aec7e8883f105637f2251c481090e12148de852b011a101c2a5854502d2058c25e8ed71e6204bc067803501de1fe43fd890311d621043e882bb04e6128c05d805500f9474e26b854e908f11ac23380cf108e051a8e8c0210175473e27f87aea39b0c1419f51cba39241a42489062a393121c2429070a38f0aec13d8fc681d303a481151c5825e00d48e1c0cf01d944fe29591bb227e15b28dfc12b021146ce3b6856ca34f1d9c328516d8e260e0243ec47f05ff10bc35840e9a3660bfc074887d1c9609e47e3487d880e11a415d883f1226237443e516386de0e8a814c7ff1052237c6fe8e9e90c7244c431501f86be106271cc3a31c1720a448888609bfb11ac23491be9b0f0c140864ae3a1ea236a46fc46b08ce45b217fc0e9203e03a417f8ae302e2101c6c3846920ce180446e88df12263ca4405819f02c614c42a384d71d9e04bc6ae4ae3880e03a417f8d871aba023c240846920ce180446e88e115c6244c4758f29107e219c15d82bd074e0e8c13981ff040a0bcc1b480bb1efa007c00a802102a202840ed42ff81d20bfc80f48df88d6119c46d89110ffe237c0a24d878496419a571c8e111d6219c1d188df86de3f1a17fc0e91baa0bfc074846b08d202643ef88bf11c621f630090668fc323841d188eb10cd0bfe12582491bb504ce43687e081d311a424491b515c60bfc7288e390c02122447088eb11c622fc3ef88531b0e1214726852b080e219c46f890310fa)) (q (ReplayFast.packedGroup 6 0x21de24e91ba8f9321dc3e4485f90ee217a413c877104d2246485889090db242c45347c390da1f0a435c86d10d520ce4368832903721b440d47ed90da1fb2409c9131025004e4898012902b244c40a40d591820352033c8c100cd22de46088b69157230445548bf91ea232a41ac8f51069214e48c885290ab246442a41a9923206a23dcc9190f7122f648c891691772464464485b9232216a434c8bf10d12236481888c8f77240c3dd4889920622223f8c9110fe11ede48887b6912b2444473469992021a62449c8ff0d31224647d8698911f23f434c457f918a15fa446c8c30afd14a645e852890ab22ec2944471912611c2428c89108e1204e44784708fe7225423847f1911a11c2190c85506411fbe42883208353204c0d440d58fe203523e4c7f301a91ee63f780d480cf1f2403340138f72004a3e1c7c300251efe3df80128f771eec00947b78f6e004a867c48f010e433a0f9c6e903e50a8e37382a2a21f024488750f78dd243da10ec6e904390556048815482a302440a841578122055a0acc09102b111562158454889f10ac22741d3811e074a05dc08f01751dbe373876e870f0bb41c3438585da0e123b8c6e70ee1054e0488152897710b425d40a5811a029221fc429087d1dd6373877481c70bc4071431385d60c4a2e5c6e90b9542c637490b08b9f1ba42e745c78dd2171a856c6e92159172637485c888a310ac2284589885e162221ec429087911162148444888710a42214441885211020d7c2ef035d13ee37584faa30f10a48e746a78d4e46828b3c429230d43fe21490fe8137021406791670135474e43d87cca39f014426f85a90889472e24c847e908714bc42151bd885611848c35157892e455a8dac4750a8d4456149911491db22fc47651ad8852134c22251ab810a175c1208772836706cc076519f8532193a89fc04d03bd02ae0318087084a1f343f2888700fa01fc05480ab089604541f381e921f5446601f82530b261ef2768c0851da1445e2e98632a1f7466c03e834f21a542d639090858a3a1512831d1190415409688185fe9cbb116401f8e5d094d3b460198ed08fab21b43ea4ed19cba396a289c4e50256144a72ec89b0fb2025272dc45d094d2f563688754852310a42698051087d079602e919a81a30a4481580d1090619a481241dd83ca00640ee4ac983060cfa421c52d0d610a4614880d11086475c4219064958f001c561c00d00f529be8cf86b090af472c245848d2105210e24184850cd241ba400c7c1100d1986190887710ad191e489880088cb00a40864383924e2424377429181a246bc56182a7083a4214241848d0cc2191c203852b09020a44390838302e2061c32384650cce210a232cf3d08ca11aa1c1c52b236615b489f876b0d461b4c364854702c602841c18ac7157e1e4c2324291890629bc148878d211d19863309090958746bc29580d10cae0a9c2408ac30ece46ec7688e5d0ace05c40c387210e861bac3408ac90906191c72d8bd509d21fea72dc40708d619ec1b7855d1d412b2606891b5159219a47978d631daa101c2ae4ac3a35e034472d8483091a42341258483091a101c6b78481216a1c845618171030e3cec831846a958735bc29591b70ad21e7487d8a491526263c04e85430332283c2828ac3087e116c82550fb8a5615a405085471442066428089fea16b1234241852b0a8a152c25e816902c63b8479d80cf222d210e4218f3895933ca47e384071591421684290670cd641ea842c6670cd241aa72ec767237602d43284e5b9cb6419c24390789cb7197433490689ca31f343ecc9130fb1392e216847e9bfb10a402884409ae3103481a4c93812246b2648c2ed216920a638b837e8947128c4144c798ed20a6c3284b8f86be392c09c4b8d85da0fdc1c14ac986de11aa537cac90a9523e6176838291d71ac43fd842f08fd238e09582f302192386407819e8fff1ffc07789110fe9237620382ba91a7242c46946478496191a074c4b30d610346074848301a240aa429c8f90d31210e421846b88d6119c4294867808e056c06c810e8cf7341c1b78d2e88cb3cf41b78fda881300840ef40d181d2123c24182a708d2034420e91af0812396c72f824b080e1c9430088e111d6219c2458483091e395c295848d1cba2e345c7808d09020e8c1b4846511c63832232c483091e0dbc7124409a35e0a9c20e848b090612042348465210a420439284090496180446d88dd11c2244448988eb0ffe20fc433867b02e2122c246848321061204235846707460e9c1798c790a623cd446f81431db6032c0238169021e14f45374c7986d231ec63c808d1fa60dbc79a88e382c629bc4ac81570a8e11fc07086d30ff519ee1d183a705e64762232d1af054e1074241867b080e1194323c2311fad1196241848d211a14ac240846b08ce191c0b881871e721194390884310a70e8c0a290c910c1210e1b78fd688cb120c246908d1916321c04684810a9615144048169097a412476f80cf08ca35b2323c08d0ada210c3218647138a11fa33dc52b235e0a9c20e848108d2092c20382910c02236c46e88e11222244c47587ff101620fc433885302e2061c2418407011a0a9c2408a6d0cf6476c0b48a6f12b2151c23f86d30bd21d52429c2a71ca2210e2b6808d0176008c8d58a6c85230234246848309021c84392854b0a8a) (ReplayFast.packedGroup 6 0x1c842a25329a2fe025a8ddd3251b96408c6a58ebd007646ec02e93278fb6452493553259b9609047da5323a19620f2990c279219643d4874931f801a4be2251c045094643ca98ec53703294c6e2f08650a6331fb444b53178072123c22d910522d345a421b4c93830e324a8efc04b23bd4bfe36c92fea62b10dc440888310321f540e19313801a01fa988c171033d4ab613992aca233011c88c530f8e2623e2876d0ed03854c361f090fca49b1234926530b8b021ac2984c5350a664b52983c0450b2610e2982c5d70fe14c0e031848f01514c062798450a3bf036443391df01494bfe0eb8dc6a5fb175c40952fb84fa02b297cc5d7046a089297bc5d704494bd60ab927302a543a624a90e8a5e70d2437852f1850e433a977c52b09de4bac23f92ed8b0a1152975c4ef0b921152974c87f110644443ea92e5a5ca03ba973c54b0a8e1b4c38786b0a5cb002c03e52e38a5613bc22a86450acd4b862a392df897a10d296ec0cf25490fe638c83f90ee14b6e1fb8156a5b314ec29c92d4a5af162c0e252d58b3a168c35852d3a2f2435a968d1d7218a433a967c8ed0fd54b3602b9286a59700d402b926b0f9a1f2c32390cb250d4b260ba9104a58f134c230843ea3e30224212806302ea004c8f852c583ea161c0d750d78ba6435a961c52b0a8e152c26a84c910fb1cec92b887ca5831b442d652bf86b20c4a95ec3f506d94aee01480cb03c20bcc07652b989a2495a95bc18903160cfa95ac15f256703640ab52b188fe055c38d836ca55f1f648b044f789ee12ea956c17101754aae065800f021e0bcc0e252a984ba0322953c1cb005d4a960bc8523028506ce0d987b6a46f48dc9354d87826e361a951c5dd04494a86034806b067d2b260c28ac8a4ef036493b916ca53f1494293929d898a4a6e4558892a4ef055c0c29276a533166445f88a8a0c707ac83188e6a52f12a427384c5114a22c294ad1290b42461c421842909ae023c24f847f0a8a1c3c8d080db25014a4e09b8135067d4a462eb82410452434404c528f8cc222e2946d0c50159498e2159262a517203c3f4528980e20cfa941c49325054a1e0ba88df01514a1606780eea50705fc054528189d212ea93fc063091e05d4866c0a9219a025293ec5d30c5217fa93dc74d09c6153293cc5e121cb02448725277914e153293ac54d02ae49ce1fb88a6a4e3169c90a526f80ae01f2936d259012949ae097807ca4d315348f7c58b23dd499e3e087bea4cb099c02480a4a4c717848e55261a2221f7292fc245012d497624981810159496e08386db021149668af8436a4af179492ac5e30d61494e0b8910ea4a3113413985b70c9d475e2ee81a323ad044608881c0a49f210c35885e508fd49362ee8812a49710a423f52498c36187c3a3867ca48f13ac25d524583fe01fa918c493246137f62d38dfca46b0914102923503c944fe89f831282230bcc085c111002e042a921d1a91ca2466a91dc5a50b3e48ea21dc59d0b4610ec421854d2483182c23f523f8c3248f63a6873b1c97210c72586b0a477210c2a585470e76454a91cc3f5114d48ce9198094a46f394404a52158bc2097490a52359ca246a2903d207235148ce3ed914900f948c60c080a8a35b01442d391aca45f110421f847f0b3a168c25a85350d6148b63a3861892331f7c3eb87c121962462915c7b7244d48a687a92278fae025a912c0510b4e1112911d0cd012d48862c085c8a43f166445f888ea43b09e4867521b892a0a1c87d521988ee186a90bc5e1242b19c430d51db892a476a909c80508e148468e98434a41f195c30d520d8bca178c905c4cb09b21ac2904c7d70129481e01f845b03ca48160dd8436a407168c30f86d3088948063ec8094a3ff12f407751fd8c3e150c22251fb808e043a8fcc7670acd47de2b787bea3eb432c05451f3819e050a8f8c7e5015147be3908602a3db012c8d651d98b7a16448ec51eb83460892872c49d21c947a62e08441087e479e36b85aca3cb13bc22751e38bae068c3e18896a3c3474c21b51df82121b640eb83591b8d47761128833112d476e02b90e8a3b3214c46851d7850e08928eac49b00da473e13980baa39306ac01751bb8076025a8d9c04f088946862d085a90d6146660678146a2e316dc3ab862ea2db03640a9516180660252894c04f22331384222409b8a46026a882c057015143ee02b90dca1bf126c03680baa17715b4855c71907f20db2853c27d219d42960c088f5001602a2768c029020d396e2e9827d0c6531e602b87d72196437248cd0dd001a089248bc03321f5244e0429160922302248cc4773810a1dca3dec03f0f79242e37590aa813700ec04d490389063b42480c4831cb523fe211911891fb128463c48fb893a46ca47ac08922e1239e37091289197125c88242238116088a114c08b0451232637090a48b7f1b842df45bd8dc216f221ac423086908ae045822a844f022c11348c58116437a21cc423087110de211843689cf1b8c27348c38dc642ea378c6dd0de11bce36e86f28ebf1b7c3af47618dbe1d823adc6df0eb51d7636f875c829302240a44141811205020a3c089028d0516044814488931094224444d884a11320a1c089028502b604380ac85f70b8c17d40a9810e02a2225c425089523061ed90a6812b021404a4099810a0262453c2ed22d9215e42b84832391))) (q (q (ReplayFast.packedGroup 6 0x5166a2c8900a8c30d6418751e5892e4792a2fc4ef284105ee06780830c8e218c0768141032e0e7a02fc05f02f602a299ec6cf23052b9e99e807c91df1e145734409802a1022010c0210b5e114a419c631106623baa2ec5810b8d516e2448057094e51668dd807ea1fb0f7487e54578f8208a2a2ac30903b5514e13c90dca8a316942cf86b08fc70a1c3f1535789064d5a1f1c2e507c61982a27c17d22095136250806d0b82114a9d2c48f2749144e3ed91490fae221402e848d00fa144c225544b8b4a167c4215449890e129aa23c233012d51162e985db243d494603190cb110a494486e47f38112175c11f836f08e21fcc40287c1028e003c9c850f3808a43cc44087c10ade164c0d1823b0bae43bc9c8860305e60da439083d4a887101c15e4aad8c0e18345565441a05217faa1fc03908be10d2a1ec03f08694e9644290cb00c64e4c05484e5274950ee23e86090a9950e602e844ca86f1c842fe5435849a025aa19c7d50101232e2158461119550c68b28094a85f01b4a16c42b11954c363a486208d0f14ac99844c7a61a08a2261c4c70d0e130aa15c11911851d6e380875aa51301bc944517f807602548bf93b2a853058c9a75427a2aa509619c821aa847421c22c9072a84314ac24b8566a83f012c222541d80ba116c03e484f80b6213a232c04d08ca078a89ec20b0de744f4379541b89521312a0cc3f12829472e21591caa82f01b424d8450a82b0d7c20d54138866415aa08c4610879503e2438663094d503622b84a6a2b30d7c8ac841aa817067c0b881d2a8130b4420e540782ea0502a02c04d021a500e01481e0a803123c9c953ff830244129fec24f012d4fee3a68743213d4fe63a987510b554fde0b5810aa7eb1ae437853f382da02927fac6690cca3fd29f8d1a127df01442224a49948e29141c58a48a7cf09549f353ed84ba4dd29f5c057267a01fa9f4d3e91fca09547da53e9848208f4818419385d60bc40c953e7847a093c7ad53e58ab64a5a9f1cc8308b231b29f0c03923c24f7e22f803900f94f7601f8096a7b7122486e47e38912015c3f190dca7b32cf422f8c56a3f70bac17891faa7af00e401b8bf2a7ab1d2c2a753d39132129a852d0c92196124c85253d18fb24f3e44d84a6a79b19bc9ba53cb80ae018c65e526d807e49b29e4c5c108a94f1e40287dd012d4f1623e84750cab1ba43738654a78736ac2c98deca783122405653bf8912129a9ded181094d4eee0218434a77333d4763845f1db94bce35d92f2a76f1f1448f53b5807e45ae8b58434a767120c25353b188fa11d49d7c6e90dce192a9d6c05700fd4eae0378452a753013408347bd88461ef247ad0c711e902fe21588cb00da02fa9d3c5d3090e1fc28fac05723ea1f5a9d2c1710ad14bf604592fca747117c69053a18aea3e4a9cfc4ff08a14e763ed9101086a12f42a7539b80c611329ccc4ef23f14e5e3898b8ca72b43240a0539380c6112a9c8c5d704514e3e02e844aa71b460421a538b807e0252966c12f019e03bc3fa90cb21924b329c4c015003e14c40b18157221e02942a583f70772229a447c823111d4e1e89781da842f07c410b47118a6e0552387c70f0e2211fa9c2c0b503294e0e1f4875ca70309ec113537f8846117c3de43778e120dda31cc6390ee14df61e59182971b052c5c6537b88d2227425353798cd224029bbc489094e4cec86e53758bc2187298cc0870302148c98c80a8a0c71f6c3ec910121e6418c21b53738a56127423f53718e764b529b7c03d04a6025a9b6c6710942193a85cc76721714cb69968900a6d7096c052533f8a3a4cfa9b4c5470a9e147439093678fe2236c30048f38cda23cc9b2c8d307024d8e2de869309cd4d8623b935f8c82159c1ff8770a6bb069c0f78224a4ab49540ef506380ba1f34443807d00fe11341a79062a6b70d140de82fb041621264118848a5b74b6c8b653598af604c445dc20b117616629abc05d246e00e421187cd110e01f4225812d0aea025448987db252e44043618436a6ab49d40a953538a564c929a8c47d0c354d3e2988546a69b082c85488bb9176207a9a5c47d0a8d4d260238169014949ae01a926aa68f132426a9256a68b056c8b6534386d24d062988156a67f1c842a551f9893a47e299ed1f50f954cde3ec8241013149560d08012a457188430d870f24a947c60428239034648aa8efc7bb0fb544660d1801291c740ac23188e300964cdc88c84db0b16408c7f88d4b1f6a120c05e8e3b02d202948ef822d04b63c6c7b78175006e068c88291f10fca2054955533b8fda228299bc46311c6012c22b90231fe2352c75e8fb5084a017401a808b24d61f3499b8f6f0346004c0678f1b2673058c2989020a66f096c05e80a51c76058c9658f1aa66b033c8f8532782ea02a240dc81b11c946ee3ea88a08f731ee43f748e388c6115c4718031009e01446e58d4b20463af47da8f6f00ba08e4993809691c7118c22b91bb266a136c222858b2062372c8118d4b1f6a169c042842500ba00cc7b782390346025c3ef87d70fb620643db9149038a032c471807ca66b115c6e590231a963af4999c05d246f00cc91b53318e8e1512997c1a303854cb6444889ca64b127c2b451bb88c6115c81591bb09b611142c58dcb2046352c7da9325010a109424180330bae025c3ef87d70ade1fc485a8602a657) (ReplayFast.packedGroup 6 0x325441d821304222f6c0c281831639104e05a85cd015e325405b883b05c200fc58385a50b3e2f6c0c2818316160b7c2098b1d0676521c0b2884324ae1d4c591c4c90a992c761708b09067d2c2e17081ff0426084416b90ad03a22c34582833f0e9211545814b058dd6049c19f45cd8846021414c8bfd0bc2128414c8651107605c45a185cd05be100458280778b160b94171803f0846021404a91df24da1f7c3ee8869101e067c03b8b23163a08f41cf4b058c4207743ce8c048b9b178425082990ca20ffc057936d011e0b8417282e3042642dc2e681830b6a48540e889a3038d2b6e09c851a90772c2c41d8b0515b62c1c2c58c1d21be2b4256dc83b160a2c2c0578c9515b31d4c5ed8ad782ca3932568d52318f920ee5858423010a2ff45a185e109422c2c328936d0c460a9ca7b8319063a0c6c17282e308620ffc30d85810b621a7436886cb0db20db456c8ad115ae2b6c3c3828f107624325fed4f303a52d0e2f09486961b0f440a583d696170b94173827305322c146518b070b1630742ee822b105a2ff440b9524960f1d4c3104b05807e2d0a581cb03160e2c2c5828b0d189f197ca2c4c278e420b9417382e3007e09cc04a87df0f8221a41158c09184e102c1d04c05816a0b7c1aa948e968729aca86809729d21f7c602950317d529ae17282e7007e313c6048bef0bba08e4a844a679646544458e482198e201745a1478386320c7418d82e514ce29ac5198a6104161e0c410840eaa4b08e4a784bf797ee305411c95189677117c59d4c9585d20b9401f80950fae43240a092a502e202ec24f8c94a4531edc3e54c8d807e30548159229191931a60428e5d18d1460601f902b24523052654cc7d195246046344ca98cbe32a28c0c03f08b246049d9552385ce0b8c6348bfd08b208e487754f9a9ee2e42a74c03f012a1f7c43482e505c6093ca7c83a50b161c843105229aa2208f491454af86120772876c04521d947c601e91f0a633124c98c5335891e4cd2946c28725194f8622f93e0a49b022c92652eb892e4baa971c49725c5396e32e8e5aa95700d4a745393891e4e4a89bc349226d4e1635e94ae8f0f1e1ca5552cd806a4b321b2c2550131085e1b28216a6db0a649b6488d87f64e12213c427111915fe213857e81ab0ba406a47c985d21f220d4c2e703511dee1ef877aa737123c9cd549387ca524a9e4c49927910dde1f28376a50314cc9405025a04a10daa90c49f03160ff405d4105877a0412a51c3bf2945547e025843ea6fb1b549be551d8d961bf2a8dc4770c39546617282e72a2f17741145515a302129aa89c457281d44fe89f81dcaa231774a80550f8a62472aa86c23d049e2faaa85c5dd2a13025ca83d0d10451541639083a4a303460421b55038bba1f04a8054f9807e093ca7c8096aa030b94173823d045145969c59165028153fe390854c81eb00fc17482e301ea4e2aa7ec75329b153ee32e8630a9f31f7c40c94f0a9ef108c0438b3b00ae477aa71c24929c553d636c85aaa9e701548efc2e905ce00fc8ef938aa29b453432550ad8b0242b2a2ac04d28a953c617382e3007a071207ac0f50fb553be2118912a9db1224211808705d20b9c02b845f0072129c3e188a0a9d7012c05254e985d20b8ca73c12f01d946c60af91b0a9c70b9417194e2a9cb14bc96a54e3880e0e7aa70c05d27bd537e241845d287153763a994d90322536e2958544a9b314c40b2854ca9af162c90b45ef8bde1fc2a6ac49708fd514e22c8830a63f2264865889b105609e498f9452a9a7205c41654d181f200ba8e6d1c92399533e02b9282922b1f1c48a872ca68b11fc17fc42d05fd49d60b480d90a6249d49a254cd8856126c29584ef08fe19042b3854525c6062c15154cb84ce187aa64c15b19255106a208900a98f01ec0e1c00d0385531603688caa987121c32d84a6a98304bc4fc54a590f2220c88090cb0faa227486e807f055e129a876d0ed086d4e4e22d9392a473012c269843e8ca7011c05243b9877248e2326c65308ee193289bd4a5226e4bca8e4c42b00e24722a5fc4f10ad152f6382872ca9771af438285f50e5552e636282fca96f156ca1554b58db6040c95f54b383de18a446454b18d6e0d4437854af873a06fc17d54ad869a1bd2a55c6b50de152a60f4820aa94f1b0417e54a58d760beaa51c35529431b546e351f78bae068c8fb85fea93f094c1208f54a9130244a44477b8ef65276380875ea9370fd41c351f5891247d48b0475d92461d724c5c2c11315526687a90c9044e088c237800f028d4a3624a928d23ad42fe04b90bf0389525e39d9450a92b1d2c2a554938e121d7a9f6c67127d952462c5926ca91f0fc420d435b86b61b3c6e35251891e4942a46c3c90a99041636d81052275522e8148600a9130fd42da54878ea61872a42c241012d520e1e0841ca90302b499182baa8ff05b42a5547d85720d2c15d547b82da51a2a3cc163014951de0d188c4a4bf00f492f54658e865192a3ac7510d61213e02c884ea8e701b4017547189e6171419f546f8486510aa36d1db04fa51b2945c175080e04bc94553ff89264ffaa36d323057151a60249468a8d71ac43fd842f26e54a2e2ae819f25164412a34c26501494e062ee93808747033c041864710c603bc0a383a328cf12f485a54658e6e1ac2a2cc05d08ba5162a31c3390429)) (q (ReplayFast.packedGroup 6 0x2c7622f8782961b40ac18e907f1faa421c80590890bba101c32e827b09220aec3188895107909c631b827095d72c5c2a38751108518de31b80c904ca348231bc45f019209947c5427188ae01b422985c108a210c4047827101422c3422f86370b56441c368854e8c6f13ac2e0842b15d619fc31b91cb15db2c5c3a1884295d72bac25e84331faa40ac58b85470a623cdc885836f14c92bae815900b080e2c5c38786b10da61d0c364841d15da422c3c98aea962f152c2a784d510852c3603684571ad61e0e2ba8782961714c495a41d983b24a9a584c2eb05de078a583c213060a0772581c055248a102256ccd3125ba33fa56bcfd906de3cea56ac23d049e3d52568c18703a6007c0ac4ac188fa1872535c6e90dd601b422a4a678c4250ec30f4a1d807e0dbca854a0394063dc411e8f5c9407093c11c8fb690db0984583483b807e20de99484a689e3159428a412980d2062427880d7026a04a2412c261290d20860d192a28f0750b46b947758c3211f42a24759891a4e3a394c675093e0a642f091a68d2b34cc11e8d4a8d1333cc68392dd1ad1181e7c582391fa9119e24284658a461fc218fc30908ca077409581ff01010c7622b8d6b08b650bc832431b85b6077218cc12f24d6002c076430784262b42170c52302f20512147c2eb05da0f52107c2f105da055a0a3c4871ddd0486090811d275102fe22f804d03ba078c0ff80292752043c09584bd0102474ca1f406780ce53e203bc459094d019e05f806700ee08b401f8307012d03d622c93b280cf01dc116803f012e0b9c3ef88690f8202fca7b831d06360b9417185ed01ea088ca8c828f107220dc45e814700ce1c843a383a50af240d20a3c6910d120b94171902b074a0e7c205872880cf21b401f80970846021417382e90fae1edc34b831f06320c74344869505c6024c03384bd0a8a153c298816f01ca131207ac077045a00fc04b87df10d202fc17282e318123054a82807718120b84298851d08fa08b401f80970fbe20641078beb29e217b417182e70d2a1a2418e8319063e53dc211808505d21f5c3db80670866162c3ec889b21920b9430c865701ea129c3388487028e3c2a170c077045a00fc04b87df05c621a4172950500ee08b401f80970846021417382e90fae1edca7b831f06320c74344869505c617b403384bd0a89083e12e8c0680cf00fc04b87db22021f7c40c93b5287e10e422c8067104a233410781c10b3102fe233875300ee098411682e905ca00fc04b87d7219202fc170846f028e2b620a7c1650ea6393205fc22d007e025c3eb90c905d20b941718093182a2b5c5e3814f254a3064303845708b202fc6074607a73a0f1c1db83c103362b522e6c49f030e0b0405d446780ee098461943078fbe21a4a718c4681eb0ba4172803f0846021404a91df0fae1f6402a90c9113615d461880f5179a051c23384a71cba115ca168c2c81eb15d46188531030e46c407a84bd266215e461e42e185ca0b9c01f82332a0e511a07ac0f5173d01de03b81c6839711f430f41c78126032205cc457285901dea7c80770cae19c405c85cd0cea0b940e581c70b160b841839181090e31a486f83f7030a0ffc0c58bcf17d22f1c5eb823d0eb22b02183c423010a2f940c291df21be2082170c0770cea0b6c32b86710172181c2e687830c121cec6519181090e0b8486f8c6885c3121c0ee86d50812023c17080b70eea0c1c19d8e4a8eeb023c21781ad08fe077c298852b0a8201343ba81908f0701dc33880b90b9a0b6c32b8607081207743b880bb0c3e11f42f285e3194646042438307064e06ac0ef804d06261b6c2a2430785c2172463484550dd62c1418384eb0d61181e01f8a6b194654348c08097090e1f7c3ec87c11136299c22f84a68b9b0b2c03b4301803600b40ed414f85d20b948b240b980ee19d433882db05960b742e6858b0c0e184405c81cb17b6280c0e58bdb06f2053a0e5c423010a53cc64a414f8b16328c0a790df1951053e04780b7015e32545ed8183161a053c18081cb08fe2c740fe842b28b902e604780b9107610ac24d90df192a11fc5ed814f143917362e683370f0517362e6832b0f052b4618081dc8f0720ec64a8783143920ee211808529e5173641d85cd00d6325450ecbdb0ea6280e0b283d29077173419d806b0f0732541718bdb0f0620ec05d87710776297c0cd8a1c90772f6c3a98b0c8f070b841da83b30ee202ec0a7854d0c3e2c8c36d92568eeb01a464a80bb030604740c48be9162e2f5c5cb87750eb204bc501477188ee187a2e6c2e116120cfc03485cd192a05945ed45cd80d232545ed818301ba02ec23a815288271b646e343cb8d3a1aa42d840b995a2307203bc0770b1602e42e681c7991a2cec9364077817201dc21180850c421d1c30d84770ba2309ca7980ba817301dc2e681c7079630742c5803f0846021404a91df24da1f7c22b87c10172437c16f8821082a32a205cc05505ca0b9c13980b921ee08ac22985dd10410f2e0e3838900ee173441d81b1054e18840ee84130e7a1d241e583b5077e0a543b88782838f01dc2e6883b0846021416294f30826437c0ff808f05c200fc05d8c9508e611dc5ed81c70c3a038439e874916065142209c423010a477c02a9219017501de41d8171016a104c58582df080201dc31081dd0e8e3012585c0b5015e) (ReplayFast.packedGroup 6 0x21dc5e685df0b323fb47a688870d2f08c41b783a28d1714ac097803910162034041887b229250fc21b8081063212f42c581ff05e6151495d81e127f64a0401682ef1a1d177e43b935309de41ea2ccd38f29c213943e89353101e4c4213bc57528f6023c25380d100da424c110c42b2565082644d889d010621ec8a4820904423bb43409180844319ac01c84370b1650fc25e8049025e02040ff831905e607740f080a105de06b42a7854727f6210a104c039113621ec21b943f28f606c4211935d26ce3f9420384bd1142226444f918b011608c486c82bb041209dc77688670d024dec04586c30bbe08842cc88c7119a22ac262868b0d2e12b442787c2a6f7424c2338f44a6cf3afc3408575205d4d7601c889b10f610dc2c588a1102222748a4889f2316020c097926b010201540ff9031080e067c18c817105e6074c0ee8273045a0aea955c52b0a95000e0018d7b2176348294dc6811ae9352603684ef08a9343e3fd937288d34a6ca0d40039af611a4001940f1af92b662e986008007000c2438d7c800751ec44d91790cd2108c6878ad90006010c6a4824b2556180440987210a3a33a426b936c95b3226c43d9179113219a42118435097a2b646a4824b255634dc674860102d2219c390854d19fe147404493a695b3226c43d8435097a191c8bc86691a92092c95586010e422b642a252ab8ba634da85ac52b26553526a3d8d289a1f226c43d882b046a352425e93bb086a001c46293911a9a33e41b4836f1616343a6a4c6690bae226c8bc82350c021c8404584230be3421440944699af619a42348575094e51ec068806d0856023c9598d7288d335ec2f88d330cd211a444d9179046a1804242887b105651ec85a84bd086a001c9c892ab0a5614c46a4836f1a1142d639085450a5635ca2f8d0b50086001c001935d19d2001444f918b0cd2108ca3d93491a5208b4203944303fe135c9a4822d1136191c8bc85f110ce181467f872126da4a942958d30a6bb226c41584230bae08d49c888130a3a4aae3348235113645e42eb86010e424aac1b78d0b02c6152a955d47b1a9542d644f918b113621ec3348423086a10dc25e858b26ba4dec67492ab1a52092c203944303fe17c62c592ab1a52226c431804910ce05a467f8089216a17c41d382f326ce078285ac89b22f2180485a8812a6f7227c8c5889b10c6191c8bc84a10cd20124047947b1a52092c203944303fe2b642a287210c020e9c2e882f308fe00b40f04ad98a5614c456c536d82d21532955c04904ca4aaa9b3c029021d4d7644d808b0846175c409887b086a19a48bc823528ce180295ac27b04620aea959d2e326e54aae0b38309021e00a40f1415b82b64aca85dc66921751fbe2e9887b287e20ac8bc86690846022c11a827b2a324be41138b1d10261804a3e82bb26ba003438283db0dc212ac9ef8853025a1fba953c08908cd4a8e9358d92a4eb00e448094591136226444e820310f622148a48435086e50e49c7926b0d862324a0d88ab11ad09d601c82af04ea01fc3e687cb10f6221421a843728721b0c854d0a91192233c46352458cba4222251c4a321a947ae2c990eca3ab0e6489b51cd82c63c4c8078ff11f52148c3f9430f839a0d5c1e3830ea34f1d9c3d951818aea424a86cc231288515863fd865080cb1134224862f001201949d387070ac243628b2c5d308c9237612588dca20f1d2c8cb50d58bae08ec8f550bb906201142c9824722024dec81250b78ba64092856c65b20293ede331909c97af08c45eb4b1d8bba2c727b8c5650f5d3d7615d8e4d82e24752725c30927ed32a614d90de992b023c0af91b101b2043c0c18185239932361fe83ef0f5d09c613893e314d7126c5354c47848e15bc2eb8c4718d131c6067836f028131a611a90d4988f1f0440c932f055e47aa61ec4570f0530ce22c8dd884e309c463f8c2d88624f62474c81b0c05219601c86810a563b3c0978c2d1e52033c3f08f7d260e091c25e8c050a8a40ac390840705ee0e9c07687f910c91f863408ecf1e5214ac24f947b205603447e3824b080e175c1b787e1074641ac40588e9033e05c42b688770eae41a432e8c3184f618ca616c49f030e50a45e684bd260e3df2472c5d30cba4d9a3f0c24b0cce1c943f0860090d721ac4724bcd8a6e51ec85d8bcc984f191c40a92ab2549307609792dd100e200c40c8c19a292531a433c86702b614c49a4948d24e9305626b947b24e9303e00f8163015e443a5e3cbc70e6e1d0c8a9942898130a6c0c581d295c7091c2eb8ae2980f05949ea4c058a5605b42a34bfd8eae18ca571cae3172d2fae0b185310a992fa62e98bda95c72b8c8f547ff825e4b7406787fe97cb08c41b7938110020b825edc0890a46484c96e4bd7880e0dbc15d949910792f3e06c815d27512f360b1853102a92f1e0b18b1688cb02242324b978b26091c2ff4b43a5ce11fa59dc16502a92c7613d863084e309c424d8b0c84e309c4586ca3b1557419422d8d6a9477117c22c8d6084e309c45868de10362086421884211faa421c8058d6b0476164c1028aab014228ea586c06d161909c6138806d01922c3418e907f1f163f548438049163a51ec8154b1da016101c6b5843108464d2405293b902c63cdc0bc85230aba1fca586c457163918de20682bc84e308b422b806d08a616dc1388637161a)))) (q (q (q (ReplayFast.packedGroup 6 0x400a78bc52b23f213a437587670fde30d4779c7370e8651aa75bcf6b200e3adc2c9805d025e4f82638cc711d7f023c036822098e33a9c46180030af231c4241900298e31a0475990030a5651ec0978ebf094e53843e687cb0c8e21ec442943f271e12f4272942923f24d4c78b8faf1fea05c46384ebf825e22748a494e120053a9e0018d3e9a1f1c6c1c24a618d021292463c5bb26b1230e00190128fdf151427f87ac8be30dbc170446b81b206421e4c0db2501051e0b485468007051c65090bb1802000c0a38a6b194219a4a3d80d1094e0f2431185f0879319a4535947b01a2129c44d887b287e12f42118ebf18e6304c530902f17590ade01c889b10f610dca1f889d22922264442848328b253849c79439025a230c46a88e684eb0f8c45c4147828e000c13a866921760adc9bc940f0aea129c2bc83c91f2642ec036808f08d50f267bf80d11f0e05b41e44697a6924db42aec22d231d0ade0a38275113620ac44e91491142204415b855d000642ec7ac889b10f650fc25e9179217619a42118aed0e42536c3348e951a1e3e4a2aec00321764acc7ac44a58a56126c036842b011e13bca6692ef28424d4c2a28339064e1e6409c84f088d708847cc42b7800609d485d8147056e11ac7a98039113621ec21b943f0d8612f444e91491132221485d86690846120c75f938f29c2174c096929708ca3a1c4338ef688d70adc44e9149217604bca708f52856f226c43d943f097a45e485d866908462bb439082b7094a3a3c235852b26d9129601c889b10f610dc2c6943f0d8622748a4889f11da462c33484830fde3afa235c6691d1e343c7bf42b7846a226c4508811113a452441590bb025e49aca708081001a015446388c51f0909d60a3800304ea0adc2358575281e01b4047909304424272235c46b0aea12947ef446b9eb604bc9bd87cd10c621eca1f84bd0aea3f7c2958c052062101c17b824326560e9a15bc0391136227440a887b229250fc25e8fe11eb60814040807f02560034753934902d208b40884275811e4d9ca07857504ea01b415b909304421a0477942b788d650fc25e82b688d704bc44187d50ab90ade097806d0aea503c01c808f08d602043e68815056e1a5c0d1822f03820bdc81846979f3a08847ca42b78aea30148494275a6ce15d413a869711061f5493a84d7056d1a5e9b382750aea503c01c8423287e10dc25e86c3277219ac15b87cd0f96205444293a90d2e09b49a484a51dcd1a5e045816d0d2e068c11781c105e605b481b8047021e032c3db805d0d0241ba81bcc051dcd1a5e7ca8f9f07931d2c95542b7879214ac7ca90e320dd09d62ba940f0072108c097937b0f9a1f4c3e587d1102a21ec8c58885101e50fc21b84bd0d864ea49dc93e301a250a413a90371e96101c34b4275825e00e4818840704620adc0cf827302e2074c02a827503460bdc0e0427584ea3e0a9f1c4bd01164f8c0d1822f0382039c3db805d180a41ba9f1cc051f294ee62ba940f1d7e129c8378c0501a14ea610282031f0642a4241943887934dec095812f24ea4d240b4936d04da0f24085537ba9c202041028f82a6cf226c43d943f097a3f84776934904da4d240b6889d229211ac040812b02160f242a752759d2e438c76a4fe1913a4524097855d810211ae1028f96841319a41259442828f11ac1048669000651ec7f0940f0aea129c0688fe70cd249d4a3d855d028e4d763409094a62306b42c452758cd2058c29894290a9612f4390943f22062bb22aed0330aba3d1a7f0c46b041217c6001947b0be200e444d887b086e162ca1f84bd113a45240419179113219a4211931124ea3aa434085751fc14c46334926b00123f9c2e993a70a3a4ba411686010e4202842a652e9825e4aee04081ff03ba0bcc18c52758ba63a949a48169045a180486cc7210a9d17c6334889b22f22bb4390887b287e12f44508811113a4524415927525664364334917915da1c842eb808b10f650fc25e8423028e17c2959c12f24d6020400692f904e60ab498890dea4eb19a444d917915da1c842eb808b10f650fc25e842301a217c2235c20908d6000a7a6c03925d250fa687c485205d11aea3d86690092023c6878575094e03442bc842b00da46441108f4d0496101c84b8fdd24ea3cfc1b78bd70aba09cc77290df02d2135c0b8854f0e4211aa93ad50f0bce2f1a2aec40717ae39342ae4d0fa8f6226c43d943f097a298468792750aea3f7293ac89b22f219a45768721213243660b4854ea13315d4772502fa2f2022c2eb8aed10261c8428e936c9e9b12148164ebf8906017493a4d0f913621eca1f84bd22f219a429586810a8a1c847528aed8bae08d43004a6191362284408889d2292227c8c5882b0cd204bc9358081001a01544638fb5080e2374139940a918f4be413982ad2815082610488c7281e4272463cfb7000600e444d887b086e162ca1f84bd113a452444f918b0106231ca3d8575213240bc7ef88cd880e4ad2463d47b0092023c24f852b0d021514a1487c3101a3bcc75f8e831d4e213e13d8bd6901b04bc18c808105e607fc0f047c3805a06b423f870f0bd51a2e25e940484ef13a48fc4209800608242ba8277094a424a2efc4d715da151a2ccc36f14c112963408eec84ef15d4849947b04ee40c4203812f0cd612840248039011e1a2c0cf8171094a) (ReplayFast.packedGroup 6 0x4ee69b393be82531a2c094833ea05f00fc81753a9810a01744069237253d207e04284910fe2176c28f88530f8e207c45184c5025e48dc18c808100b60bd41054561910a1f5a182c305061a158419f538d92461d7a8a9c12f0632454c0cf468b860a04dc34545618eda0f242b0538186de4e440078140a6f731c48b0536da9864d9e957889aa0df1c9420583a698f300fc244906f18f2025a9acc45918d54ca6442938e9a73196c69c53138e4a2b62183c259060d44f61a8913ca60b10dc88192528fc3164c3f052e59afe116c83b52b390fe444407b47518e7e1d4442186b1099213ac8da84bb003e114294ecb3f167a0cfa93ad28909f21152929c5d30cb217f2573c05715cd00a6373864c803300a400c810ea0c700fc83151cd8cb2174c39290c295b3196456c5063891e418a8e1d1a91ca249ba81bd037235146fe12c94aea33b11647c0518f8dca1b9c3d9516b891220da8b4c24104a63d6286ec2411fa940de24a80570fae1f6c86591490152437481b807c8ed312643da87b10df61da4944845128e2114a8a9c0eb071601f40069290a227174c32d8600a1db174c32d85fea1c7125414389199232025a85bd38d094d17be04284890bde4efa837c057007e12249bb90fb0bee45a214bc2970ed2193281bc11307ce0a2448b4c71807e31c2817c48b20c540961b79499244d211e21591cb0ca24dcc2978846a0231514803c4d522a5401603684509feb00fc2a284bd22d53fce36f86e10c5d2f3e1848bce9fc3057c29892769f5f196c85b468b807e10dca1e858b0d153e7632d848727793dae32d8487106d044600681109ed30dbca4c4f5b8a6e2b427a6c15f0a9d3c5e0b5854e9927057c6494f1583fe0bcc0ee4f0f82d64f52449c8a90262208c105446b9db6239473e40d781ae11aa1d7c3ed075e229a06ac0d511253ade75b8edc9dff116c0f24d87809a361a75fc48b08c93ade83293331ad53ad629087c69d5b50c49524ea785d6043274cc5931f15176e2ed85210fe13a2629881589c97061c0b74d39890e20ea693d329276534561208d2698e3120c8314003838e000a5e6c355067d2e861198d34973f00fc9004ad7848a08cc7ad4a618906021472e4a01897a4c1a472c49108c9230e1b7938090171bac373856a8bb3022c98242718bb25112068d4b506261b542a7400384e2000c06880c88c7700e409782f70c7643ba403c12f05ee470a068c0d120151f8621b91030c0504260d0919c81a335ac84388c30fc235ac068886502121f343e8880f100d0dce32e92b481a74a94170837301a64a72403c03910f610d425e86472056101c0238169182a41fc79b817914024a92084cd6b01a2421c3f088652056092c023803909ae05a460a907f1e6e101c0bc8523101604ac085810905e6032c0a1880710d243641d347e19ad6034484387e1007241fc53087cd0c8e21ec21a84bd1dba4b744724a61a0fe298476e480b82f201f40cf800b1016191c9524a61a056101c01c812f07463cdca1484bd086a444c97247e18fc251ec7c54a01833e032c8df463b801e03b22abc0cb24a50e8e0bc855725b903466b590870fc2127c06883a31df2061c29b94c91d2204bc0b194290ad213f42808a00874735ac84380d100721a04530887f110644443ea863b1cfa04bc93583a325c918ee24f863a94c300e421a84bd11cb50a479b48c38fc23e2a068cd6b01a2421a432c16728d120362e9848d0fe112962e9848d102503463f0868101a2129474847e1807220c42c98247040a220c87687d52625129609784a511061f5404082051f1512964188f8a81a33b7409d8039025e033c068887f110644443ea80ef24d60e8e25e805d101a12943f040d1825e51ec8158407049604ec29580890072108c21a84bd0a8a1c8446184a510ca034402e926b0f9a1f441d1880f15ae067c09e88e4918704bca3d902b080e092c09d880d24d61f348e383a2901b023c02a805d04421f8231dc1871799133603e807f025607fca0243c9899a0f222aec4d71c950ade0268c94800709c40648003056e157424390148abb000c46182b70aba18ec46f47c3a77a20c231dc63b215a129a31dc52b18e2226c44e917910f64524418943f1ed212f432d85d30d2e3a2409794e114c23d822aec00311860adc31d855d0aea129c32d90108abb230c00182b718e200e431d80490846226c44c889d22f2020c43d9149287e10dc25e858b202a196c2e9855d0f8620322aec1630a6202942ae854c901b174c32d9179101a1a5c28e93a725fa022477f480d9d62119473a47c38ba6196ca3d92e924d608b40048601274e1c8428e91cd0a9918ee638947b00721a043e184a70cb63fcc75a812f1e9a12f45309429200a3c54a708fad019e1f3411f836f0c751f0e3408c710a56127c02480390846023c44d889d010621ec8a4943f086e12f42c585910b1a2984a1485450f86203475a8ead1d322e7c5d08e75253e4932638cd4318e215d469e4c71890e196c9e7865b0ba614ac69c8c711a2934e641880450b262204812856f04a217f469c872128fd31c643d917928f61a0469c8ceb277612f485a8601047e349a15bc003056e237e2ba900e8c77191c1d1819b02810ade75388c3000631c475f8579011e1a0475b887702e2061c15b84831ec23ab478788310c76237a15bc5510c463c5c32b84a7056e)) (q (ReplayFast.packedGroup 6 0x16c29bfc73b0e9a183c9a24fb59f6a3d6411e8f6ea6f71bac28a51bf8a82187a501c487230a49b43ec858b113646fc5014c7984c231e29b6c03f276a025c25e87db0aea15e488084370b161dd498ec747212d31e60b58c78a61b14ac3a98ff4a34f14ac8d352e38e8e1ec2317c89f11da18ba939c4d72661470e0678140a37f195c25351a78e8e3fd239fc73f28e92f7ea4f8bdea27306f489c51258d4a44928bfc53102dd31c60b58c70817f0c2405f414582820514007846f045145ee02b926aa2d74c740ab5153899212ea88ac52b22ad43f61098211067d438e26b8f0e9f6b08e41278fb49a2710dc21a858b097a299a56acad52055280e11692170c42280c3a391850fb2226c5839035047a093c7af4bcd979a08f41278d12a1bb524431044ed89da12ea831c7990acd40de40a81c0a05f068c50e4f1584c24c32753c47d0a9934e62438e649a2f00fc04b87db220210dc3eb888521964ed4625916a903f177440f4ca580d240c264ac49315cd31e63a9886d104a2b042f1927b0b6131c6211891324da12f42c58b02876b0ed40874c4b860a23225efcf8d04723f5a5e6cd17047234a25dbc2391a652c263a9861e960f197ca244b038ea6299a46ac17f260523269cd94012606433c0f788c911aa52da447c3f30ca121a61788ea6903f00fc87145ef9faa3f9c7528fcb0cb645fa18fc2eb05de076a182d0cf0c524e6a167d1b1161649cc7a64281822a4a5a112c2eb179904a6447820a80d304a46b58129054e00fc6408c7d11fe0b3c3de80970b161f6c3ee91490ff2203c2f78e591faa0a042eb9089044a0a640348eb71dba437c0979237063205c4040819f00b2016c1a290fc80d317bc72c82812112128414c803f11fe1ef42c58f8b012e1f6c8a48fd50bae08943eb90c90fbe1f049da84bd18fa320c6408c7f054e0c7c815881f1e6e21a486f81d320ca01540358069160640bc26682d5060a41fa434c0d9211223fc7c58c8318fe0a9c0c3907f205e361c8328b951591207e9c0836f07ce05cc9c8800d034e245a140c03f11fe1ef42c580970fb645243fc8fd518fa320415385d3044a0a14140881f1dba04bc91b8319010201641a290d2903f00fc47f87bd0b163e2c04b87db22921fe42f78e591faa174c11282730fae4ed425e858d0b220a9c211831f205621a479b91b118fa32040c3881f20fd21a604b87d721921f7c3e08c7d19024e049d4817121be419218fc259063d089604b87db22921f7c3e08f8b18fa32041538227044a00340d39237233601f476e81ff025a46fc48b836b205517ce78a80808bdf00fc04b87db22921f5c86587df10d24ed425e87bd0b1623fc7c58c7d19020a9c02b90372386418c91b92832336422409590651dba41fc0ff940509de46fc179902b20de422c3b39420859f4374094c129059e057401f809308463dac3de93b5012e35f425e87d70fb2226c2bc85751afe35cc3398767093a17bc66e82990ca211f42f988770a8e3fd40c3868b8e9605ba2f9c49d0ece19cc14c86510bce1934699803f012e1f5c86487df0f82162c59f8b3d0be6352c43b8fe102e24e0468545f3860e46fc10881f3256e437a2f7c5751ae612742bc8d7f0bde14748fc93a509de3582167c12911fe34820aec2411a6504a6153803f02ba34e49da80970fbe1f5c3ed87dd18e21f0486491490ff2203c2f98129172215e42ba8c79160e09643458171059e2edc5ef915316112f7e2509035204640b4339876700da4b8c3284bb7983e3fa47ee91150ce60b4437d91a6859f0a9c69c803f012e31c42bc85750be62c1c34587db22020b3c5db468ba1be41dc43b906c859f17cc0268259007e025c2ba87db22021f5c86487df0f820a9c69c8c71276a12f40b882cf27021a2c8368c99192e325479f468b82e24e040c38bdd17be084c34542cf84b2312481682cf18952ede7e58c1f21be4454167c2cf0d152c1e01f80970aea17cc3ed91490fae43243ef87c1054e34e463893b5097a4dfc2c58b0308ce074c0b88bb7160e3a9475e8b099dca4e040c38e80960f05c40268b07161244545ef902d20da32649c08b9515923cfa5efc171030e312c9c08bdf194a3cb2625d0231896329288acfcb184232947ee4bb7860e0c7c5db8bb91da63b94652cb95256d31e601f80970aea17cc3ed91490fae43243ef87c1054e34e463893b5097a4dfc2c58fe720ea425486f818702e23d1c9c0903304b20c7c2338eee972b01b410885c522292e4604980c0825305742f9803f012e1f6c88087df0f824dfc2c58d3911fe09cc63c8b9105260a6414a8fe7194a329c2eb82250aea003484a923722f63bbc0ff81289723025c3ed91490fbe1f041538e2917222e542eb8227044a00340d3923722f601f470081ff025a46fc48b836b1c7517ce01f8097054e34e463888ff1f323e042bc857509323e6c7c986730ece17cc328847d27314aee0cc91048be723fc139829918f2387a0aec241277a4efc116824108ce4ee471482a726da3a94311815d26f6437c7e54467807e04bc8c2926d0fb6162c8a487f92575057612093b91c5249b42f693e9061209046108c1f045a0214211858b0be60c1c8df80bf0422057495b91611e123f7423387d6a77309042f68057277248dc2fb93e91d4a4f3e2ae812b27c14efe1398c791c520a649b6d36d1fcd4ef612088ff1eb1) (ReplayFast.packedGroup 6 0x6c422d809b01ca12342128b5f12264e2c93687d70d862214a1c87590b724a64a0d4b5f9f5e40ac2ee808b091a10940478de316c22d7c6cd836f2426377c24f887d8a56135c1e494db0e9a21f27f0c4d71fc14ee601c845b012e1f649ab52138a46484c170446b886211aa9d4c5910b1a4a7a7d7c4d7059d11a62ee808b0072116c24684250cb63ebca6185910b1a226c44f889922f220ac43d84a511da22148899519287e3fcc3ac8703095611a29b6c45b00d237829afc5e5070d4cae02e8901237649aa20bc4170f694c9625e9428a61b11646aa43718346022c1b852d788ae48e2959c4bd2a3d4abe2358f74813702f404d45efa56610d204dc5ef013637828a9c0e122a503461ac80d082530d14094409b8bde026c6b54eb7830e02ea04dc5ef088e026c5558eb6813717bc04d8edd00ba411c8bf9236a54711dc274935e975f4ea43ed45ef8bde2ebc6618459091a01745b58d9316ce04bc93593e12292162c44e8b0700ee530c6f88657180e37b2290c52109cd0196442865b0ba612342128064a4fb14dc0c39324975f17bc22c8d8f175e021422c848d1cba49b459f8b3d0cae197c2c58c071afd21ae33a886aa3e319d460345ef813617bc6618dd31b26117402e926b22922274a618b071bda37c43a3825d0b4e19d43105197a30e0144222858b0b4217f4421932a8bdf026c2f78d55235a2ebc8bfc45705212ebe50193b311361f648c28cf49407196c6bd45ef888e188c22e933300663b1c5d784d3244a3bb412085ee8137026c501917f1d2234743918da8a2ff36ac6908d8f88b24abc9ab4a03813610c4235809b1406363c22c90859f3a37b26c7c4591986364c02e926b0f9a21eca1f85790aea12f46f886871bd11dd63a38774980f1d1c3ba93470c31280e04d8c0708b201a4042848d1af633d472e86570cbe280c6bf91a726d9280e22c926d0b1621b45014c07810a1164022842500ba4ccc9ab87d910f6025c903943f086e1f2c2ca81b7110a1edc3ac8575022f045c94b48ad8b161dd204dc09b115a3e2a598c58b286d22b66908dab08ba4ccc74a409b915a2cc404d845d006e0174603822d210a363c6f68d9324d6452444e8b071be2134c33a874715824cc26c7d08508ba017411d94c3113a45249358d8ea10b117411c93331d49301e22e805d175e301c5b58ded1b262d9c9359149113a2c1c6f8906f89a619d4644c74726621dd429694e4980f2ebc22e805d298622748a492a2975f11742468425010a025c99988371ed61f5c32f888529be18943f8851d1de23bb4269933090d71d1c310409b81363782256c2c5017506ce17b82510e4a21aa04dc8ad166212b48158edd09a606cc3a994d929b63cdc83f81790c0e026a0d9cbdf025e134c042803700ba109404b87df0fae1f6c2b791490ff249ac03d8457036610f4067858b210e3cdc60385d30c061dcc390865929b23cf2256c4d300ba3b7412791a90fb61fe43ef8819006e04bc17b84ad288a115c00792d708792cc64568d6b16622ebc3a984d329b632162ba8d72975f15e42698d7f0e8e4cc48bf854e96632cc46614b35a9b64a0439f4b31884a35ec269803d010a174c32d82532186025c39087d7210a4e9a456c8ad1a323dd474687c91b4922b66aa846b1ba611749998ec68f93117499947c788ba411a391c45b266512b68d48e5124d511ae05e80d486e3033c1b787bb105a50c20dac2370e45035606a90470afe35ac03381b51bc2098422d8c70836b01740228de301a70214246842517be3f5c04b85dd03461f7c3eb87c10f6e1fc4a18813f06d22c2c79c406781ca06d481580e51bc2017422d8045091a1094042806712264e2c93687d70fb616542c790c9110a4524a1c875900fa01fc37080d2836b40ac02e845b008a10946428c891bc64ff404287d70fb6244c93690c9110a45242ca858f0eb201f403f80d38952506c09681b5115a4a5c3db80d30f910356823857f1ad6116c02e87c701aa2cc46f085dd0ea6116c022842504724ccc9da8097097a1f5ca6c930d08d503565988de1205608dc0d1805d08b6109403391f1235228749368913266612b43ef87d70b2a163c5d787c1110a50c43ac8371022e0352598cdb708b64ccc75047c79bc648dc76f457fa08e15fc68e845b00d202f46d447278346174c2b788190f82180c0e2839328611c8e1b794308aff411c83780bd091a15fc22d8069106221e44428723287115fe2c9804501ca174c2128b35197e2cc40428253012e1f7c3eb856f101a180c28e87210afe465c8154723a77220c4440856f00d2164c93e93bc8aff094c0428593008a174c21280970fbe1f5c3ed81330ade20348808603260e1c8c39384ab098a228c3e385b9034b06942bf506fa08e41bc7c551d3801e08aa837c0bd088e51d4837845b00ba20c48e9926aa8eb3644679947188b601a2837ccbf155601a2435d06f10d61812a35c351041518ee418887f2222164c128863aa7fb00f49fe54678b0617ac34e85ac9067177441988209b67094c6d95447931206f44c95445808250ee17b80ec9b6708ec6d954318346545aa05c2f7038950161b789fca17f0bdc85f53f7a05243b29f1c23b265d46768ce8f8aa7ab08fc9c053bf900205025decbbd17760cfa7cecf9d10614ef62518db6a77308ec6db53a9a20210e2619cc331bc14e6630e86210bc6))) (q (q (ReplayFast.packedGroup 6 0x45e409492e90e0608b48894129a4d6016c0978081063252ac09440cd80ca079c0668053208e35ac6f080391d32108c036849b0856174c311808f010a01a422b831d0042114c76e8c7d19023e2c83f802f0b6e04bc8c282530922032c3ef87d70fb604cc3b988970ade176c3fc81a50cb2147c301846b01de130448a41e7a0722aac10e40cd9ad63784823806d0936174c211806908ae0c7480284531dba31fc83f84f3025e12445ed8f37019a40ac12c81651faa09044fd8139089a160418340cd80d20c7483f812f230a1f5c04285d3084612443f887dd101e1554200851f17b63cdc3ed87f90bb61f7c2b7806d0936115c22985b7200a13cc63f8c8118fa00cc12a91cd21161014201858f001e03340f3843301ee0e2c9488fd483cf4404036849b14d61dcc21c8603084e195c26087210d321ed433086fb03ce0a522c7c0ef01da10cc1cc86028aab15540cf448d819647fa235c033025e09542c99445001e42fa226c49b08ae401453589fb0a021d442a7436b89d6454a14acac9067e0a5405d421d9baa01a481c409b80663daa032c0bd013611ac226846b00ca026c047821d1986163c2468b3f167a35ec8d6836b17991236894848d167e2cf46bd91ad0b3a168c6908843007a49cc41b85b98cbe35fa2c7d4c30aff226c3ec815d82ba02622a4c65b0ba6459c27091290b1643b42fe82550e42152447145298cc214a2235c06501360874986857f0b1e32ec68c846b047234aa2c7d30d091a330c042846b00d235ec72e865718f22f322bfc21d00ca330c2358d55013608b4032857f0b1e352c0b5875306122e7c1eb889b082a2c1c6bf458f87121a522bfc085091a280c72e446b891a355401f88370af215d45018d7f234e35ca10ec0651ad5079610e945d0b5e077a032c0bd00c9019e2e9846a80cb026c033806503ca15fc02784e10066021422e805d091a109448191610cbe1f5c3ed88852292537c03e85750c4a04ac3f888690a3a0a1493990968aff1384019845d00ba240c8b0865b0cbe1f5c3ed909f110a45243ac807d0aea139409590930a2a127c295906329b5144e1298f6a83cb0194033809b03ca44a42d1859d16ce2dac4219273099b15e46f84285811e21f20f2c06500ce026c0f28ded1b76013c0b581932252162c2668dab16d60a120f2d1290b16111c8b384e1054e238c0f28dbd08ba174c32d94c308d6226c128917916ce2dac8cb8daa83cb37b42ee81e4899b177432d823b288111ae32d944083cb196c11f944080cb019c032809b088e118c6e984d700661174289916081a704b409f87b880cf3f54032809b054e023c06981e5255e37840338261190611a60b58753051e0daa033c0e520562b548d487df0f822fdc033844d88ae459a1b5c42902d61d4c8b384e1225210ec23a854c83cb411c06ac5a72251034e032809b01aa034c9578de117be421c01985dd0116123421294850fbe1f5c2b787f10a3a05ac27092692251034e6f0803301a652148248c8719160a12069c16b04b21f6c8a480d300660c24026805d03ca01f40ff812b1da25152142c16b09c244a42d08aea81ab019404d902b01aa4abc6f09087054e039411e91a90fbe1f045fb806708ae00cc0278f8b0e4e162c1b54067847a46a43ed91490fae22143ef87c10066022c02e848d084a019c3ac844d03ca01f40d1882128621b8c2dd8207025a1edc142836f09621ee206ac06501aa026a1b5c4db088503560d8902b054e378403380d388ae459c82340678bba01742468033047a46a43ef87d70fb61f0444291492a0250e403e86e10b7604b448b828506d6089a032c0bd0072116c0338b5300ca36ea05fd3c3086d019e01c845b086201742468425054e019c06a806912264e2c93687d70fb61b0c44291492872466c03e85bb0b7204c423588ba80cf019401c845b00ba123421282a70362019c2f68db712264e2c93687d70fb61b0c44291492872466c463807c80cf019422d8db700d23f5a032c0bd00ce1774045845b0136123421280d300ca098401c816b0ea6344c43c87f10a3a152a032c0bf0072116c1538b530bba022c22d848d084a019443c91010fe2227428e8b072986441c6f940658072116c072943f086e12f423480651b5a06ec6278f0f1be5019636185dd011600e422d848d084a08ec32d94c30b1a2d3c5a694591136227c44c889d102623b48a484ab00ca538426285bb112511a6a1f845b007210dc36185dd01160394246842508d236b45b68b7103462d842c78d9f253e49348ee88871136537c31484a6817f096402e816b017e162c9e740d38862026c03384cd01aa00e422d816b01a609843a98d13110604cc303809681ab03546d440d38072116c218805d013615fc03480d31f1915fe2bf8de2899b116c02e8de122c2457c1848039086e10d42c584bd099a39449c54067817a026c033803908b62d445a9d20126ad2d466e58b671fc2023c5a88b5310fb127c29591a310f92d4e2ee808b091a10946ce836f242637a25a8c0e51fc237b4045803908b61094a618b5f11362d445a98d9510f61294a1f93a9086d2d8664985751bd52d7e11f846880cf1774045803908b6017404d80e5091a10945af806723be244c9c5926d0fae1f6c36188850fe24524a1c8759095601f437085b9283604b44518eb5252d019e218809b1b5215fc0334b5fa6da) (ReplayFast.packedGroup 6 0x4bc4fb460782ea0bb43038b25220a1f943238a1f02d205040678ba28c0f08fc50f80a1152101ce0868073018112b611e881e863f0bbc17585a703c501ce61a810d04c601cc3178607063e2e0c256821d179112b6965934917390c7e0868c3504c601cc317860706460cc417682eb095a039409781390d164b2c0668b8506de27f45098a0d013a0bdc1cb8b81142a0b5c18f468b84c6181c0978039043a2df402b87e327c2535c5f344ad895a4d2410e8b98895b12b41968331027606349a4803905de0bb41758b7b091205d496480cd27d61f945d181ff10f60dbc0ed84371522454454d44ad865a0cc4176804700922dec5cd80cd174608dc10e818d173205d4256460796262c7c17682eb019a4d245928b150d16181c58d468ba6922c5402180cd164a0bbc175804924ca078c0b1858b163210dc0ba80cf06de4e5443c462f985a01ca303c2f7046e291455d816306de2c62256c36f152101ce256808d065e0cc49ec8429009601ca256c2630c0e2e24594848900ae12b488287e722924d249358ba6895b0bb4178817102ea05fc5e984ad18a901ce8c892c700e5181e197833100960234214919100e6176e02592c6832705a40c944678fb221ec3ea9206821b30d42ba862f08ce325ca62810d0b1e1174635410d8852023c35686a305d60bc42ed804f0d162ce430384db021a043c8b391290a5605aca6d93730a0a182c8fc87548d17176c214808f009e464402a8b67009e0bac178803309b6043409592328bb731ac345806500ba1a645b18b4b16ea49ac14c87cb2292221444e85db29be240433285b70cae42e45bc469980ca0bb49998bb317820a64269852b29b6151c568816f0e9615e45e1468b9672181c2bc8b4710ee134c2959021030e1a2ca6d44678c5e15d461a872708ce173434c87510eb22ce458780690e522d023a8cb590ea2319a3accd8f16cd1a662e68b2916aa2e9c9998c508b9b4d64594845d18a1119e215808f05de0bc4036802f00a64f6434c852b0f7210ac04782ef05e201b401780530ee6119c0348b6688cf0cc4191813905da2dbc5a08bbb08ce04bc12c85cd02de31345f0940518451a6659c8c5517662d8c34c846704ba326a393c62f0aea30d43938b2918aa2d5429591610fae22143ac8c5118aa14ac03687b98d5e0cbc2bc8c6109de47e4975475996520194241805d08ba112c62f84e50af247e463047278e4e2d9c3a88b391b1e319a3a8c7590ea2108c295872908be363c48984bd0af215143a38c748e53181c3948579168d1d66213911f00d11d466378d8f16811c9e1768b0b011e0cb41988b670e4e1d4414c90df032214ac9318c9e8ea301b43a8842b011e0bbc178806d005e01343ac845f05da2c2c19683310f72064464d8bfb17b2437c1608c1b18e2068c11c8a1d18891ee603686af065e4baa3acc08f00da1abc1978b39168214ac3ac47738a56023c03686af065e1d6693192ea8ea31abc19792eb19391c9e9ec80688d332ce42138b628c5f02f461a4607968a019459645db96b22dbc03294df16ea16dc2d6c29909421784338864e8b1f0cbc196832306624a7210ec163043916160b491fa8aab0d0c1c5912b118112b629b8158856f1b04a5e428f84d2029210ec531041d03360b6875304d20a3a05fc065019a087405f82b7095a37622a4d179216a17f2256c4ad0cb6121c15391670a56115c25390290a9112b6256842720790ade05f821d019a01946ec82b70aea357a256cd4f147601a215bc2b70cb6121c8b3845708d74d9c25342b7884e035e2ba903a817f02fc10e806d0936196c2e98487285a13bc22b84552842129c2db87570c5d02fe10e80cd0c46155406b8cc31bd211ac44c889b10f645e42e984d7017e0adc2268d96856f174c21188e51b3902fe5358b0b05da0adc2c284ad0bda117c01c80be8b0b444c3908f4c8aab188c06b8c85084e147e2ba904e895b36cc6d2446b8aea530c22f8dd0884f117c034421d80ca419410e8d6a81af013c036849b0856023c06b421380da126c53582110426109a226d0c911ca0044952421d843a3782213d2b709590a5616090de843b01b410e88cb052a50b210ec06d093610ac0668623011e087402780d789b6118422184530042488487b802f0666035c86f421d819a00cc10e8094852b115c0349046843b1f5c2e9821d1e6e41fc823842311c9087626b81e782be4d3a066c5d300ca033410e865b03ce109c6788cbd230a1f7c3ec856f113615d4a6182951abd109e0f38065019a08746ec865b0806174c2138bad175600cc26994db0e42430c8b082530fbe3a3c2b79196884f100c32d84870ba646143ef87d90ade226c253829588ae134c14a94da880715d4836431d8aea330218cc2cb21bd0c1e2c085ad0d96146a14acb3108790876032906503cf03342f68623025106962c285c8825301b424d92c709a61184028843d200a114c2c085ad09e64884365832715b5033603280cd0252069465d8cef1a9e461403687d9113615d4a6180b91aa506966b0806d198630f4034412982523b1c0948065207a04a4066865b090e374c24d91850fb2226c253857508ae413c27790048253033432d84870ba617b4153842308be00e40349085094e364c5b48dab11362274097887b229201f4a1f84370012130425f858b0b1a204c32d8487094e22748a4889b0106)) (q (ReplayFast.packedGroup 6 0x4ad47ac4a459f164aac51dc7470af23e6a517c52b0ea6152a512c4071ec92876906924a943312f4a6d4a1588ae11747c088cb23ca005403892210881284e05690c70281283e29591f90ece13a477987ee941b232c00a92c69413061c2b64a07811a547c459c8b30d5d280e2958f8b13f6129c2bc8f9b23f213bc4ffcf8113fb117469049fb93f6387c2448f8a93f727fc4fd806d13fa34845038dab017a280a503cf8b00da3e5c5038a038006280a503c06d084e280e4658f7693fb27f44fdc9fb1f0127f64fe89ff9f2612147c549fd9f16023c215848705563e624fdc4831f1524fe05e8002922f247c395491580663482489c16128d1161e0fa85870b95231e0ba9302876b05ac06c83b5161521a63d5914690431e2c8ea420d85f62124106481f8f261e043cb8af28b13178c2c447fd8a124e7a3a8c66520691abe214937286eb1c241ba46ad8e8e4f3225cc49d2371048e25c812301c51a8e024936a8d334cb4a6f432f80da126c22942efa18a208210dc32f0646086c177410b89ae042a177c2ef05d6012413381da8b9b4cec978458f88be503c99d91da879f08cc40f42f1898242a2176c08f05de0bc42159472855717849b9409d8ffa0ae2039c073013a46ba10ac0a7018906fe48d890925e502ce22c90ba816309e4571409d8d320aac0468073054e0cb419182ed018e027404f80a1016602c458c8b29000609a420c8b250f72163a058c07305561a6415380c7013a0284046809f016606fc1168323065e08541968205079e09a420c858f01622f4420386a28b1f0a9c19683230832302c20386ae879f01cc1558699054e031c04e80a1011a027c05981bf040a4f5c17582f10006316c3a8866923f6041ca2c850118a2142ca0b40b180e60aac34c82a7018e0274050808d013e02cc0df820527ae0c8c1978215065a0bbc1788419079e2514017806d016228bc51a8c43056251621e7c2ed041f0dbc51941bf854e0cb419182ed17e62f14001826908322fc43dc8bec81670bb41788151041e02bc23c9190813b01cc15380c70d32023417782f1013a06fc01780b3015e2ffc155869900e61ab404682ef05e206fc017805500da163c9eb85cd040a01fc3e687cb10f62214434822f079d21a66068c11090651649c784370aea195c272858b18364d442b443cf811a0bbc17881bf005e01b41558323065e01cc1538699042a17342318aa8837f0c8c1978073054e1a6410a832d06624a740df93f3079e2fb41188bf0879f090c1178c0a837f25e410293f3054e0cb4191841917e20336203898e813b01cc15380c70d5a1a640188047013a0f3c06682a716362c7c11781be879f0cb419182ed05d60f3c1ea8749083d06fe196832305da0bac20c8a49164903360398699054e0cb419182ed05d606fc1028bed019a10645f88231149106fe03982ab0d321d4422f8331064604e419782a7042a06fca608b9a837f0bac0df812f173a08bc51641bf940a282404081bf23c11d46198832302720cbc153821517e62ca45d3820529811ab6191832f00e60a9c34c821505560234177833105e2000c62d8bf3165219a41238205006e25e4a2c8c5100da00bc0238139174e04bc50246998556023403982a7065e0c8c17782eb00921ab43a89191018e02bc34c82a7065a0c8c20c82ed05e2099c0508003181a054461f8bd30f73101c2cc475180e61ab4155875104ce0a9c1968323083202840638003187e101c4ac475180920bbc03982a7065e0c8c17586988d5b012403982a7065e0c8c17782eb0ea10aae03982a7065e0c8c17782eb00961ab4155875184ca1a6610d81da8d17431486a42ab8d1601cc15386ad0ea209a434c88c706460cbc10a82ab00aa1ee458f8b151682087404581a3008219a458c80cf018e01b45968425090647dc3dd858b113a503487f47b980e60cc419186ad0d3204e413482a70d1621a401b82050f7204bc472c0a113f1231e0398b9b18062c6c334887d00da2fd4449c45d265521f615380c690d301b4063469982ce1a623dccbbb17561dce33494588ea31ab402593f2855701cc1168bff045e1ab4a7581670d160a9c1978323066208540638139163e2e7403680b1006a04bc1028c11140e0aaca2c472988ba49aa356cc4900e6101c35682a7065a0c8c20c868b018e02bc394824b0ea20284510869900e6101c191833102721d660cc89fe8ea30c8c1988a930b0a04e40cc8a0e8e53101c1768c2304621ca40508abf06de08745f0472985da0bc40a8859917c11c9e99188dc8d5b1ab460f46af97da090c153832f0646085458f82050d451ab603982a7065a0c8c20c8c4900e6101c356831f17fd1ab60398231063e0a9c197832d06460cc410a86a3040a4a72351caa7014228d218fc04b04ce0c7a34cc4db23f51616270858483270e4c9c8410da4ce4e42039cc35021a01cc0c98b928d170234214804b2321064e5c881928c5f068c303c0412815064e5b38193043a2f720c9c32d066204ec0c6832f06462d9c3038193177a2d0496592cd08ae117c25e951f18b5181e3038c1e8327011c0c9460782ea1abc35182ed05d6181c0b6947b04be53ac1e785b305ba286451285f7144d181e2eb81750912181c1b78b2500ae44143f391490c5e05a45d1812f25964f7c22b9239187d18be592805702ea0c8c198893f263231143408ba30272) (q (ReplayFast.packedGroup 6 0x5361f68359083228ac1b69125029a01ac35180c0829b07dc8a0835907da0db48928419145614ec2da814d0d3a0c4c08091c905d61a9487e871b0d5242aca0a8bd1179a07f445382d30ce6517489f48a788e619442e341f786b20fb41b691250d3a0c4c17584190d4a43f438d86a9114e2f448a082bf03ee0b2489f8bcd08522f7e30e85aa94ff17e48184a2b97ba460a29dcbdf07da14ec8b685b48a7711d423c853a9447288c2af855b14fd288e511855914552f7e1ac83ed06262f7634e836c97b32f64800865b1ff12f66334865d20952f4e282845309f52f460d5910c882707642094bcd820253421fdc1f1016a0fea1b1c36328c645521bac70910b2248c1ba827b27052f2622b92b28c87190c14f4bc58bd211fa5e1d3f729852f060bf8c94977b488c941414789c2051a312c62528712eee01c925923512ece2f081630a62098c338918925ea18723bec879219622141abd3030ab650020e6c1cd06ad1d86315877d07d21bc44908760975f1c543b74bad8bae515a5d5c687097a53ba56fc59315bd2e9e0f882a4974711640344b9d811e12848784b9b8e8e153a5ccc52b09de50b48ab942100df01bc89a4b93806e01ea5c4c64710564e02400c36f0be2068c4009390970b3efc1b78f20874b382c1d24b838d3a44223f0c0450fc12e060bf81751e7d2df60de801c8ca7059c329453b8b6a0db406c853b1671206e9f1881b18d1182639d86090e9a4d125bdc5e1093a492a5bcc4d710cd10ee23a843a96eb1fec3574b71a74a2dbe23e925096db08ec8eb4adf84a62aa243ac4d529b50a6e14d81d28ca709a4329478f8f1e0e3c2078875297520860de882086af0d5ca504aab83e22aaa397c72f0d061cca56ec2eb06ae0cfa54ecadf15ba158c54e4acd825e03ba545ca5d055e2a2a54ccdb11b452a565668a950ab22a62566c55b0abe2b325b4c4290b3a493a5b1c12f24dd2d8601b820521c12d7e102801c96b3164c00e42b787260ada5aac4251d7d2d4e334924496a319a47db4b4f8cd242b25a6c0912a1d1ffe01a87fe9697125472d4b47845e51da2c4c59f0b1121a61b0886887cb036496d437587ca0dd25a2c52d22a50dae29c836a968319d478a478786a21e1a446c11d111902ae24780aa96730244958443b885210ea598c49725dd2cb604591e2965311f49734b258e2a11fa58fc16f0a8d2c6e86588c6897314dc0c384b89193432c44288c8922311742458523012a24443eb855b26512036212880c963308cc6944b1588b2345a589c03f08b2349a587c037040a01fa2c4c1ad0b821622582c4a7237649ba579c0392292440490293ac95c7015c054819924dd1dce102877295b7099c30d4ad78c9645344144ad18b42482a564c49525f5238647087e8957f116c097921124dd2aee1268ad695734574a0043fb87f60a92555c3fb16092aa601f8baf012d2856270886694071f5c8659282803b00747c543b5876a53624ffc16304c653aa4fdc7470a95185ea0f94eb0c2e1532150c4d31911007600e93a080ab2b042a5401d93f630045ff801d1f2e01547b28a031c3e023c05e8f8b017e3e644ff87d911360a842bc84a71f36195c50749ff80aa3d945018e1f1a4202f48b08daa85430a847bb8f8b13fe115c00e88cb23ca348400a91e91429280e5018a91814e0302501cf8b0d023a545018457274648e47bb4a039a4200d4097801d1f2e3e2c4fd926f15ce45242bc8171113a3e6ca6188771f310a869d18f8a80ab182c6d582a7003a3e5c7ac82350542387c0018d211f163ddc5488669113622748bc808310564524634858b21fe44a4a0f84571d2a12f40978035250a49ac77e800d00aa061c97b849f239d0a8600e8f9714063e6432e8f592642236c5768721014e0a9c1508279046a14ac3058dab0cf22ae4050854a94073d6400e8f9713f64c7c7c5866914052a46153801d1f2e27ec6908f8b000619a47bb84a71406285248ac0030185182e15381c6803b24543ec889b0fb644047c5801d0bc23e643058f7727462c1c7cd8687097a2a4421a4a9b8b161882305c01d08fa30045ff8a9b241a10f430585449537115c00e8f590bc23e647c589150fb2226c3eb90cb08c23e049788e1f281e01947b249fd8cc6213a00ecf8b15363ddc4fe8f8108c227f47c0849718022ffc4658429002a007491749fd93fa24543ec889b0fae27ec5548e1f1556129a554c08f093e14ac9254a9b95522a6a555c657110a432c867939b060a09cc2db8f99093a193a554cbff0d020a145c88daa95373a5454d842b092e448c295847e9537010c7c589150fb2226c3ed910113f630045ff8f81233a2a6c03b8435086e387c32b84bd0b16023c24f852b0a8a4dfc30d4a9b9f163e043ec889b0fb644043eb8885219627ec021919d2776129c6258436949314dc048842b29a928ee862822a922b28ec524891515223ddc214822d0062001c0468a4504c60aac7c58f6f1eb23d947cc88c50cc643d441e88cc952300fc0218dab0d023a52524ca3b1492245648a8daa94934d2474a80351a4128ee04a8a3b1b55291613493f2947728ec517c16d145d28ee7c58f6f148a02840b181691dfa3a5451d85791f361a1c25e8a49080e3d9405e8e1f259a3482524c4bd1ede15e47cd86ad1f3230045ff84d509a613249cc8f7724ae195c33a861f1eca162c21c88812316) (ReplayFast.packedGroup 6 0x29c6297870f0a9929a631e87ae94cb2c5c57584c90e7d133e2678a5d90862d0a227c6eb0dd2113a52dc67126e9296642184cf0ff6492a52bc329064a06521dac04f09c20ed252ad30916f5294e23d826914a31d3c30e4a4d88c626423a0c7350e820bfa3a7c73d0e9e0bfa525c66909124c7c2534a4788be00e498a4833845e20ca521c16d1605290607e9460947f047c5e94a3d83d20ab41054a3984c60292516c53702a52466143823b25a1001e24e887916de25a2000c5d3091209041438919000e000434292f69287091c102894292c3117491a42ef850e4f6c4b082ee9457015c244803908be5292514c0b52285288e1e0841a943f23d49ff496988b24e9443c496781b601340b5830909a2043a4b1c47d24f64ae24b0c45f00ae2bcc3f393da92bf43fc568951e92bb01c42e2845292b72e74297852d25aa47b2419c27b106514fe250853e9297503c85494de928b162c916409d813a2d1a4a1c65d28d914fe29f8543101124ae2f086711049249e1b091468d1f1b041cc82fa8d071a0c34784c491a70d8c0d89136914f052c8be48a581fa0ef436792be912f0b34a4143bb87764c3a41dc6bf05fa212c3e288ab123e1314347872c8f8f49942d39225241a150ca65405584d205b43a980548ec312242438d8c8deb098c90c46f38ba6125444b46ed847e1ade0d185930bae20c43f090ef11020e4c5d6413fa5962f24966413d810e08ec0d18b2d027e1eec3f2882d015204f49c846a19c9602ea34fc45f28b51a1686293da8bef01cc63f45df806620da09fc82b03464bf4009813f2721089622f82248abf015c9f045058f121bd2261c71f05fd104e9cc842085930fbc164841e877f0b748ba42eb87e61e8420f41d19532091c0e8422589122c120fac0031ffd074611a8da0839b30cc6e9410395762a62035c06b077a0efc1ac854f020604e2068c45f107501ae1ac806b01a20ccc20c41ab8abe0faca4e414d92b6257401740d181a201ac06440d18d4207441f881ab145601ac0a694b506b203442a7854701ca4d24a50852d25fe0734a0481b124ca1ddc3d387a905d607d45198a39044a28fa0fac50503ea104c1a893f483eb241c45281f50985141652c8a7b14f229dc53a83510d6e1d82209ca8f14b62a2451f862b03d20abc87c8381814e031a112c6b904490bae2a88a2309f6437c06342258dde241448689231046524c52e8a41151607a4a3541fb8006031a0fac93f018d07461ac806b083106ae035835907de10620a8c23d204903e61f8819081c70d6407c80e280d70d640358dc70d361a7c17594a30d422c5a035c1fb00d60406215842908c501ae08094190f8e0fc451e8191029a03e43508151093e07ec047806b0a0a52d41ac81f50826287a080c2c7296a0a9c35081b103a207ec08087c700d60b5c11285050dda250c5e681c903560e045158a65144615ac6f4823d1fb901ae16b806b05a21022035c2c703f61414350810100d60ccc1f883f3144615ac16e80c121be44b432680afa0da019484a406ba96a0a9c35081b103a20d6497f8381029a1f1c0fd80f9020228f4057858b08ae01ac9f4926d244a291a035cdcb0bbe01ac2fb4225928a258411286b9114e44f40f58962870328b452686f3148508964a689450de625820e8c7c70d4207ec0a694b506b214142878a7d14f229a44958a2b151e15641c086850d861afc5418a8d25fe07445298a3f1296505411287770f521ba4a498a89150e249c31381eb11a616f24a5ca7d151e156453483f107de15ac52d821f1fb90e0635081fb0a1e141453e892b14562a3c2ac94b514f203941c083f11452046494b4381829a1a840fd850f14d224ac5158a8f0e12141453e855905ca52d453c84a90dc625a44b380f906b2505411287770dd2524c5438925124e214c1c0857b296e2a0c5148413015f02bc0a8492b829a1a840fd850f14d225a44b394b514f2141453e80f901ca0ccc0d59415179a1ddc035815114520464a5b855b116e24aca498a8f0f3a2a3435f92969287257c4b389430de6252a350c3590d41040635182d128c204040524a3d829a2c2c3e341f585d629ac03681f508a9287e8d98462901711e42a341f583ea10420fdd12303f51bce0f4946b06a21ae437945f79b16367450f8dba8bbf28ac11286eb1016308464c8b6b047a2a520fdc2dd03f5110e2b1942a861b0b449a441fb8bbe1b64a5a830d28c2040422180fd0daa053416b82d1003a188452585f71502293c0fd8a7f150917de2fb8a55149a29442fa94128bef06ec51e8a390bee504a525ca3714e206ec525430d8bbe0c343e3c35902711d4681887512055177ea5a918306b2177c1899167029a03e40808dc7236a4d2c3e381f7239228ac52b4bdd9986117c6f04a5788560b4416393490ca20304010806d17991f1e16882c72692298c5258a5727d21f1a2efc3590626460c6e394b505d609742ef93510a8d177e2cf85df282a0cdc91d45df8bbe1d1c5e8c6e50dce1eb23e3c21f1b7507de58681f70f8e40f250fc36f02ea287a523d01b1f7e374c5c2823d148d05461f8815094cb15ac511902c94571b9c1f98224914f0fbc37481f9044905460a8818c8d4303f409c453b9d1205ba071c3130d42038a0a8d16b02a107ee5428a65072a293a0fac1f503f505361ac83ed029a2f746e341fb83f62f320fbcb0d1aa9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6623d847307b101de3318076883f10ac83b43e788f6098452843d9a75e32b21e3c42920b5075624f808f0a6a2f120e4c1c903aa00ba1dec32922dd0ee6269941086fb0244298926281df169c1de859f27f22dac2d28b671086162c1e3901101de1cf42f28b6b16ce210c38f837d07b237a21bec765077103be39e8d9306d20df46ce83d91bd228640678dd3008610e443c887f219244440a0819901dd0f662ba8de0877b0ef46f0874709990ef61e3859f0b4a0ef46f08b6b16ce15d46f4849f108615141ec854a877b169c6e983c71b26010c2c58d8b077a10dc44187d516c6330a1ecc16f012249f413a818709663eac927802b0a750f1e5b58b671bc215d41d98de8877b2f746e943b99be215e46f043b389ae0f24a4b94da875707e4896864a873b005400b84eb097611d422843638a6a51421a1d00725010c8681a8249202d0c3e24d846285fb1e64893832505450bee1198bba85b3280c8c242cda2e6523a152c325064e02d452b82a50aa2188c3ad42c381d62a0a15fc35d05b245d213ac537093e2822137c3ad1719039615f80e5124d085e36081b905f6212454740e581ca285c539826f077a2b841a3821684df039450b819915420fc43d58afb0f4e2bfc137836108320b4456585f92062546c560902b0aea40b42b384ff0d0d09be0728a17071209d41688acb059a1e9c57f8395033229cc1378ae484eb0e240728a1706c210641f88199154104661de913a81cb039457088a514e5039607282c3156e0d1408c87a7042e2bfc3608777068a141c2868af715ea12a4262883b11460e4c53988af15ca52dc137411982320b0c55b834501ca0d84286841b0a0e2bd41c48af70d8e0bf442588ab283504661618ab7068a0fbc1f883ed15a62a8457281e90a1a141c08c8af515ee52dc371827485870b0c166c2bf124d0b0e072836105860b5c8a5841885871e9c57f82cd0d821ddc15f830f15f6141c2868af715ea12a426288ab123a1ccc15b85f905862b92072c50d057e0394171c7a7124d0396072836115fe0b8c1a28ab705ae509a187c7ab0df90b8e53980e505c60bdc0d8830f06c62adc19081b907822b2a190c8271fe10c3e16b82d1156e06e456542e3857e21a457d878d15ea1b1c18782fb0f8a247c19082b715ca17e41f683ad05c62b2a190c72f276e0bea187c389073a0e4c5658ae507da0b8e168901e859b0e241ce839315962b9416683ed203d052e0a5838685870eac56542bf8d9e2b843668af50d922bfc37b86f9057e0b8c57482c307120e4c57283ed08350b8e3678ae1057e285c1a386cd15ea03ac3648aff07321e4441d42bf86862a8415f819b15d10afe3668af50d9e2b841a18aa10d922bfc37b850715ee1acc08c93e514e652dc458885b108a22dc2ad856b0dc60b8c3658af9057e2b4c1f3830f270a0c8456581e9112e2ada187c34505ea2adc8168897061d0d0e37b86f90d962be43678ae10d9a2bd43648aff07660d0c57483f1083e0ee41a28a9487734e145658a2314e50d0e3668af5076604743648aff0d9e2b843658af906860e6434794b9037a03948aa8ab6876704742838af70df21acc42588ab2836039409c430f875a217c56542c38d9e2b843658af915fe1afc1b08a1701d60d1c17e884b0f8a22ac48f819915420fc4341883b0e621e342fd8afb11ee2b2a08cc1130232285c2838af6857f44bc1f78361124e1b2c15f8ab70586107a15fcaf907de2b840ff81bd003a077415f841e837f06fc15b426f914e2a8207ecafd15d20d341378ae10772243441183d907662b2c1e383890d762bfc1c78a7315ca03f48c1830f14821a7455b81b1147a4af456943c784de2b841ec86bb078d034624280d0878f0ecc5658afd04de2b8457487950f5e40d41e38a7287670f6457e826f15c20ee44879133120e22f4482885915d21e541a688210d762bfc3d786b5206a29cc1d98ae507b61c147a7840f046a1caa410c39b15fe1aee9be8a7287b32ba40ce8a1687732ba43ca94ac84df2bf4574879525e62ba4539890f22662bf40ce8a17122e1e541a6826f1042066c20788c115a62a841ec8ae5023a246a137cafd069a1aec48b8907108a0bf407282fb0362067450b82f30f2a0a9c4698ab7056a0ee40dc8afb15f22b2c30980a104dd246e0a580b50319245e1c48399071629cc57f8ae5272e066c55043bb82960fdc1dd43b7876e229a42fcf6715c9209e20e83610f56106457d83ef055e2b4a10bc4150eee0e243d587a715f62bfc360885f159617e44138ad314e60eb457287050e56246c8ad82fb036206e410b8ab690bf0f0453948278d820e242fc8a73075a2b947b3870510be245a410c3dd081d0ee65708afd07722bf489c8ae08773208457f81bd06a20e2c1cb8ae515960ee45698a3d104e243c3ca94b0952b0b5c55b4a8f855252a2546c4d30a9d2a2e9e8809895134a2422a4a878d9a249a542d2a10175083603c820c95070d1ca534a7f85ba1e8c53f8a8304d219fa541c2dd0191083636281bd04192a0616e836122e929fe3d1940887c7044c1f148eb808a42da0fcc64b03f219422c3c5870b9610bc01744d189a2138c4754a7d8e8e19d412e91f10c3a2b042d2925709924cc20e8c5b10ee1040e08181d11bd929ee32f8f3294f3178425093af05fe210c5ce4a77a85e2e624b1c9631d4d29d689489672341) (ReplayFast.packedGroup 6 0xd8416485fb0d761adc0dc84bd08661c344ce83f322ea0afc20d82d313020e244c98345042d06e610686bb068e0bcc22b85fb06c21adc016801b08561b343869175057e0b4c0f0897f037246721a3c927041b1aec1ad86b7019a10bc21689cb0f8a269436e878d138a17ec31e87a71382270c49b8347104210cc4df86cd1f561bf44da897b072607ac106482186b61b7423c86f913791b761ad86dd01991f161ad80cd225e1b723d3c5fb13821adc28689bf0866143c4de47338f1a27ba1d4c35507da0ea420d46bb819a1aec3ab868e8d77033435d87790f0227b235dc4790d761be628485448d7717ec37c86bb13b11be63bc80cc86b71be406684010d6e10ac0808b0d06b51be606686f90bf61cca37cc6f90d762764287819d12791e460f08b7c8d7744bc4f386b7005a006c21989df0d9a1bf40f086ba8e1b276c4f4843313c117ee2fd86130e191e2e214842b03ed1d3e217842b13a607cc4be473d93ca10cc4ee47338f221e5c4f64731885e10a4a7a470d885e10a42d5441f805a006c20f81e28df31e4406646dd8f12271a2d9c42f085216ca2d5c6cb0b5516ce36585b28d7f0fbc447463d885e10ac31e46bb930a279c5be89b0861710bc214802d003610842d5830b03b51ade21480cd0af2411a347c68f0efe1e244fa468f93e21de44f9463f885e10ac31f90b08373511c0dc81bb13551a0e1ff82a28bf754742fd463d8c7a171a30ac6e70e1a0bfa304cff71f7208cc6e745fb885e10a4016801b270e16c636585b08ad710a462b44bb8852316220fd51d03b50f1e313905886b726f44eb878b13b10b3616689ed0f2627c2166c78d0f1227aa0abc9d90f1a2752066c42920b6055c6f885f7078e405c21592e5059a0d6c23d8d7f1956427c066874f0c3e162c17d8fe8878f17dc1e382cd06b611ec217802708e632ac84f923d0c390f1e166841f213e2e44338806521410b3621584bb059a0f1c97280688a7705fc86644bb82ae0322259c64710564f5221cc36f02890336190901706b640d420e80cc87c706640ce897487b3198c41b4397a1962214182435b86b6055c1c6cb911be10d6e84582cd02ae032411680990fae221423d842908e610ac16a835b2086356c03294df20c216dc8cf435b81321f6c880842b007e4b9421b80690b1601cc1c693b916920d6a1c6c47b085e009c239842b18ee48fc83d435b88f610bc0138473247e360a166cdf102af422c214801b08560f6480b815704c602f416690431ab6392422e93491d9a4b2ca3c8f26859b0f6480b8157017a098c21592e506b63954671803900ba0b3444187d524d64d24702435b88564b94244835b1ace00e416688791106432c3ea8ae286b70f6480b815704c60d6c166803900864d2467d435b8aea11e42398879110625a486587d51af24c0c0cc94e0859b0f6480b815704c610ac97285ed08f610bc2148437086a162c36192170c360b6c16e84bb0b8e118c81a8991137a25f44e98405037607ac9a6415787b2405c214842b017a055c35182cd2086356c724845d02c605a479392cb1d990b361ec901702ae096c35180bd02c605a47368d7f091210ac972802d003600e4166858b03be07fc9f581751e910b3601c855f086e04bc43c8e8516363b620abc3d9202e006c0ab819784be4fca0abc4290036055c0cb80a5059a15d482a847908e642ac1acc8a70ad90b3681a82cd06b2094411b8fec86b33e7c11f8f5e859b10ac9728197085229320cbc157206a0f6480b847b085211cc215822d05aa0b0405090ab0ca225944a6896d0c5641f48308fa12146116435b8f9d1fdd055e81a83d9202e02f423c802b059a0d6c050815712aa25641c7838b12d62544a50917306b225040cb892c86b7006c052835b131a26d41cd8397137610e44d1435b8036029429d8a4106b606641f184b30ad60e341c789988ad7263c1ca89c88a7714ec4c78391134914ee1c6838b13110f8e4b7838d12e90d6e49b838d12610b3681a801b28120b1c16e82d7014a0b341ad816922b20f8c1c8896f033224c21f1c973033224d21adc01b014a40d429d835b131a26ec4dc85f91fda08dc7cf435ba06a0d6c1f1453ba94605a44b89159033224ca1f1c9991342087c7f682511ebd0d6e1ca8987132a25e44c4896f03d20d6c520899707c624c2166c01b28f20b321f1c6dd06a21e1c1f1890e896752840b1917288731b540b4831687b30a9c21484b307b212ec81a841d080e10e44c782311f890f66153867f07b112ce1ec82a7096619fa283c6e9066e0cec37391928967141c1ec82a70976107481a840700e611e401384730a7602840b4898f046212cc61486088967120c32b845908f6187c2c584b28a7711e400d80a50c2a152a283c4bb08560a9c20e9035080e2564050898f04623f4225dc01b148912cea8a8039008633ea1ecc01b07b212ec52284b289770a9c0fd83d9096612ec214842b2086417c24184a7113a452428394691ef62d846ad4507885202844ca82351f8912ee1ec8429085612cc25d904308ba356a25dc2a708561164001907b1caa05b4a348f8701623f42259c2a7206a107420389c487b310a4215866909660f6482f845920f50f6615380730cc60f64529841d206a101c4ac80a1131e08c47f444b38cd2427c33183d9054e01cc214842b14a640d420e840708c626f221cc0a112b1)) (q (ReplayFast.packedGroup 6 0x27444ea897d08f611cc2db857b03d622ec0dd89910582266c327840e820b02d44ec89d50bea039403589bd0f2e055c4e99013058a266ca598629119e23c433640e5816a17dc03589bd13aa1e5c06687b5231e11ec217842d054e0ad4158897d1336073c1fe861900062e9c3b1918c816b17dc03589bd13aa1e5c066879913ae463c217842d0c2a1d043a286d5134e09bc979890f22660e2c4609031205642ec89b406b80d602d407283f30f3a436c2fb86150da61b2428d40e580d6276c07287a9019a1dfc17189d681cb02d4035810501ca0c8c1968418820b006c1e140e580d6276c4ea8781019a02d4386874103f502d603582a705ba0b1c16b82d10bee27544cd897d132207a41d789b7043e0f8405a89db0f0218ac384938312520a3205ac79d0c2a0334364879313ad01ae4ec80e5016a1e8c3d089d513ae01ac16382d7054a25f442e89090f0d01ae03589d901ca02d4239842f085a008c2158105133642cc08f8767024e28fc4bb81991271047e4ec80e5016a1e8c03581051336047c4ea83f308f60a7c0f885870c3207e431e411f93b2039421583f3085a1064194832709f61d9c14f410580d6276407280b50f4627541f9847b08e609cc082841906ba047c4be89d30c9e0abc399411f885e10b42158329064e13ec3b385ce820b276407280b50f42275c35a87a313aa1ddc1c4810512720d4c08f8907132222f42fc872e820b01ac23c85010a8901ae4ec80e5016a1e844eb87a313aa0fcc373842f085601ac4e990b303fa04144be8787120a17dc42c82a50192031c80f8a5300050a964cd80e505a210544c8839504df42ac4db41fd93b203943d0851880d7276407280b50f421e8c1f9806b020a146208fc02d0036008c01583c0820b0b5c23d901f018e032400182690c3901ae4ec80e5016a1e842db89cf07e600b401181050aa2156c4bb851906be0474035888d03fa4492082c9d901ca02d43d0847308f204142b487650a3201ae4ec80e5016a1e844eb86b50eee1bbc48388bd023a01ac4ec802d0036008c015811f04de053208fc9a701ca1ddc15b89b6820b276407287a113ae1ad43bb86ef120e22f43738479085e325c288854b200e041437f8719134e1cb41c989b6816b2764072877708f211cc4ed8701023e25f41528567139e0d444e9838313ae1eb435a82dd0dde2414491862d07d6266c4bb80b5018d0e0e4e989db0ab211ec23987ab13aa192c313909486a30a944ec80e50706276c4e7855913b21c04072877713ae1eb41a8863f0a0a266c48283e927190a964ec89db0e0203943bb82a513a60e0c4eb87ad06a218fc282899b120a0fa4491875f02361544093897687071eac36042a593b2039423c82a50f561fba152c9d913b61c040728777005a006c011802b13ae1eb435a82dd0dde2414491862d0236266c4bb8c8d024e0a9420c8551292626dc1d6814c823f27644ed870101ca1ddc0ff82d706ba1cf44ea85f70f561d3c4eb86b50706047c48289230c5a046c4cd8aab12ed047e9798353134e24e408f806a8707275c35a80e50eee273c2ac83830e0203943bb862d07d61d6c4cd89770c460fea39ec9d901ca11ec23986570f5a055c0e7864b0c32161a1e0c3c102991cce31490148ac71e444d343eb87d6158ca4e470d93aa11ec23986e9275e329c31389d2878703241e283c301491bf6372937a8bdf07fc016801b05aa077c2f7801c8df30e2c460902b206221bc32d875c8d73150c97986f10d7226a236ec32b066e1062366c6c90c291b06217842b004e171a35dc23d1fe1161e185900b16a6421a185cb51169e404a0fcc3c108f61874185402788f6006c013802308e600ac21581f90b0e192a355c6630d1f000c5ec8ffe8c870ca4a124127885a10ac09384fa86a70d4c378462d8c5a4e0a31ec02b005a006c011814c8b630d6c216842b024e3dc427d435b86b603944e441cf88f610bc21485b10d96073c5ef440f8c5242721edc3db071e103a2fdc429085607dc231897c8bdf10a421581f708c627440dd89908b6310bc21485b08b6700d456643418a5a0d02169c04105a50cc623e9360859b0cc4166451388b64d5a287c0392839142611888c28a0709a452144c3859628a2252c31f0f8d06ae01f843682371de40d540e38236038a1cac3951ecd0fee16283fa85c71b24171441f89322572072c72101c902ae01980aa8837126442343e7a31e1da21dfc03518390dc611b8370875314b4591436184422cc21a3c0a717210d0635592a285d7010c2f742d3849e42fa166c32924e90b261209380858700d4a7342bf807a144a10bc23d205d083601b880683e708745e341b9884a12920abc42f085607ca072c20d019a039416682dd02ae083406680e5059a1a3c15f917506aa10741c48341064e0fcc32187891306265c4cf8217135d055e10680cd01ca1a3c53f82cc81cb083454380cd01ca06e40ab820d06c21aec39982eb0dca0fcc20d85f707ce00b416185b304b25474a2a841f0d9604643c6896485871adc066878d0e7906e62878509019a03940dc912f0f1a26b20dcc20d06c2033435d80e50e660fcc20d83890d821e344ee893b058603ac42588ab0a06506c4f140e5841a1aec23c81b915021be407241b9841a0d8422b81b9077e17ec2fb86e5041a1aec35b847b08f21c344d986cd0752130a0dcc457041a) (ReplayFast.packedGroup 6 0xcb62eb823706590606331818085d323d4918414984f20522003c45928a6001c37682e886a712241a9435b82c603849aa4359a5e24ceca6142238e8e405a0c0c27d26ed05261b78523030249743f286471056088c0a4400788b2120ca298593008a001c32b95148447003c1114353a14e4cec03b43518036256a1a6c71d07090d2e44f940e8693006c8c384a1011e110421f85a10a7e133a196c8e90c5d0c8e8ec84368623162c8f643018cca1c94a45890085ff281c81640a980ba14ac43b80a923f10ba63be902c815305c427280a922ba4e3a014c6e900510b9e443846711150b8e24e852b27490b5e54d8436858b001c96f94da856f40d415ac23702c10ac611b862e854b1d2c546429f8906117421289010d32545485b94591136226444e857b0b22239c97e88852292234446b84ab271e143c42988b7022a1482147d2b715090a362958a0f093a468a137c48308ba545485b80f50d3251642bd86c3113a07ac8a488bb069e143a112c52b23f1087e02e848308ba109448094592a2a226c0ff858b24a9080e8b384e102d244a421d861683fb068c11d85d7098e43520fcc203129507c621b839710f106ee00d921714b6023c14c84a10b5a2e7452a870f225a4b5419c8327066614e405a41938bae068c8bc88151056180c0c981c482c30a1c34291d682b74fdc25340e98a3603a428c409d84f60814117809c82af0b9c17487b6829b0ff432482a2823f0a1c9e0411b8e8e43741168ff524da11f44a2410783361d62074c6d701d103de0b49349011a14c400d80d9008e056c0a983e5032a295c08e812524b60c4408340f181ee001407841198a620364082d2f50a95040616787531e99039600d8829164a0dfa066c45d16c102d60c88a84805729a43da402796be403a011d4df0ac246a200dc1010376009c01186b70036032405a82db0bde17ea00dc5750bee008c35b842f0852006c82b8c59209e1d04a6d9007005613fc066401b8036008c23c84290f1604142a5816d01422644125901a803710a421581f7004e008c35b80e502361e6c00d40e5804e008c35b842905ba1eac7fd8c2b0055006e01380e50036047a082c02700461adc3cd87a9020900ae2fb847b08f210bc2398119029a055c2808161200e05b401583590e3d073e0b69494823f008c35b877713b627644eb89bd0d6a047a015c0230d6e009c3d1879f0f36159428d83e30056066c49b414d80461adc0a694da837f120c9d293d282af11e42a581611015053639b874305fd04662fb80230d6e10bc28880cd200d009e3c580270231052e13392a8804f27540a58023029a10a430a89db004e1b041e389d2829b046401187430d6d046608c84790a89046601186b70eee11ec214878b13aa046435986d30dee1b5c36d84dd13b2275c30c89d1134e0d2437885f5121a241c76488bf117a166c2cb82f70d1a1caa08cc14d02960bfc3c589d500461adc217842b09ae1cdc0ab81190a1a13fc2e38939139e03344e981bf13b61e840ce89bc837f008c21485590c4e414a08cc78b13b211e42a580230d6e1ddc217842d13ae1ed43d681191f56269c0df89b68377008c214904682c3008c35b86d30e6e0bfa0abc0230d6e1d8c013414d804612ea0a5c0230ad5049e01c8224823f0d3437889210ef503fe0398bf88047040401140cd88f211cc3b28566816b10a416a82db0cea1084398830080d70584147402da60e440c5cb4023804610ac586402b8b621404497402380d626f405a80ff01ca275c3ca80cd02361e6c00dc9d9137a275c1a68795005a006c011802b033605344bb83ff0a0a243c89983db136e1c640a5411b937a03944eb8795019a0d34016801b004600ac3d7819b033a05344bb893926fa0eec4d386b9136e21cc46040e5937a046c07289da823717dc08d40ff816a17dc035810501fe046e3cf86cd06b503fe03580b5020a26f44eb8795019a1e6c08f8127005a006c011802b033605344bb80ff023a45544be82ad0235049e4de819b12ee16c4288411f823e26f208dc4c3133504164de89db0f0a033407289d70f5e046c082811f833a24e2082c9db005a006c011802b023e04144e6411f869a1e14016801b004600ac9fa8905029a248c0cd8977077626dc1ba949313361544446411b93b603944eb834d0f0a11e421684730856046c08f89cd27ea2414457863d26fa269c1c589b7077615b44bb890b0886273a08fc02d0036008c0158104823700b400d80230056146c082c543029903963c280cd005a006c011802b0f4a2764072838907360e641c78991029a269c4db933d127206641db897681cb1e1406687a513b2039449288bd0e0242f44e6819d0a1a24e2072c77b023615442ac8977024e273a05ac06b137a11ec23989d5016a039415a82b112fa266c0ab864b07f6066c4bb40e580d626f44ea8797019a02d43d887b30d92276c1ef918f085e10b42fb87410e8a1ac437f8713136e1be44d3802d0036008c015819d029a4cf449c40b580d626f44ea8797019a11ec217842d016a27643da80e5020a17b430c81cf0d9625f47d5834b136e0e3c1ed8871117a1cba082c06b137a27543cb80cd016a1ed421784290b56039405a806b137a27543cb80cd0f6a2764217802d003610b421589d10bea1af4082897d0696404c08f89d32166266c1ee878f136e3eac3678562823f))) (q (q (ReplayFast.packedGroup 6 0x231c02f9401095e139c45a88b1117220d442a86910e061c2c3308601045a095c9a484051d0e0bd41d0427f88b2018c2ba808709061094651801d008a164c059945308e6220443c910103de20643e090cb110a068c11d85d708f24cbc463805f273650043db81c527221f84428828304fe1b8425883450e0a14a21f5c06308b249ac09787cd0f964f8443d88c927750bae22c85ed05d63e741f58519199d0fae22c94c3113a452444c8885113621ec7ce865b0bda120c02e803929be4e3c93594e100fe50fca8a85bb026212a42c884c51152208c1058397854e07ea175c5ed003a514c23985751102199440c82eb072e17b4175859319f235dc6c2852b039e34dc6a6823b0c5d0e5ea2988830faa21e444288810f8202cc022845900ba537c93594e100fe1b84098812d040210ba175c681127e39920ccc2eb056e066484e801d1af6018c241845d006e0e5c77692cb24d604bc3e68ae7010605c47a28163074e2f04298902120a10e9e0b1852b285212340a94397a69208b40b08fe483330bac84e819907d507c615a8fe4833306640f8804508b215d46ba852b0d0233dc2bc8d83039e40c417b83fb072e1fd44308879086a12f4a1494db1a1a1c840679335288a06dc0ce83a687f7116424188eb01ea12f444c94292196231c686419983e2165422c80630aea0a0407a83970f9621e493594e1287e04b40cc840e87d715d47ca86811d2e348c137c04306a61164031926b07d609ba1eec459090623ac07a8505119222621b8c45900c60fec9358a2b0f962324a1f42b785d601cc15b801d06e235f41ee84fb1aaa35fc91c89ff08ae342c583933b118d0f766be8d3f214e0f743f24371803a01cc2ba837109f611ec0318d731a6628bc15a8d4a83e3011422c81f10a0911ee2bc8d8486e300741b8835300c615d47d4900f056a28bc7f84371803a15e42ba804526ba3f9c8508eef212a068c3a393352556058c7a342b785d6018c241842500e6117400e82b7070213ec1b8826326920a9c01b806308f6012c91c89ff148a238c15a8ea5098f04fc784447b88ba018c23d8ecd1d3a1734583447ba4d604bc8a487e3113a2c1c7e2437184c64d241b88263269227fc777813f1e8d0dc601b80871d963f0c965926b025e068c79287cd15ce004c0b18556856f018c2ba828101ea15e41fd86570b16146c23d84c706e23f8c43682b688f7195c22e8681098628bc1ed86f508f5146e3a38bd1180d1466032800285d70bac00e8e691af602f484e830b1fca0274809451188b2017493587cd010621ec2ba943f1cc612f4602942920620834709450d927e39a2282c48308b20114a8a44ff8cc60814a3743e987d2405c2058ff0899f0234295849f072511fe307896285d70074175847f190a01cc27d84cf0aea403c25d8fdc89f71d1c1318675158218745e884dda68e1512267c575212911fe267847f09ba02f4670447f84c64d2422e805d08fe0194700926b229222745838e6c89bb019466e44cf85d6131c264c5790aea35e2263c3710af215d480b84bb1fc50dc62bc857521350bae03982eb0986132413184c70e8e1a1c33a83710c41131e26184c68993130c517852b011a01cc26787470d0e27ec25e84c909a6058c26e8fbf203641647fe89fd1e4113762418459008a23ac21a865722022f4444e92570726127c71980771cd5133e2618073098f0f6c24f8cdc89871d3443a43db8a5602348d183930682495a175c3db04c60bac3a386870cea188426a837189a6104a175c03700ba28bc340842505d611fc0328e4313fe38a471d8e0106e2384223fc0bd1cd50bae01b805d08ba10942bc903508fe01947168e0505ee04bc1b882eb264a385a23fc0bd1ce10f6e039847f07b63efc7fe90590977198c04e43db8a5602348f684d329b60f6c24f80c688ff017422e8a2f0a561a042a8808d0502240432b857908f61d1c3438bd1097a132426a8c07287e495c2c5888307264f843ea849f025e03346fc447b806e405c81a8663040a2c3c1218fef1dea1f340d182f7206d00c63a98269148a05b40188d1288f31a2c867442b885624020f7c65b09061164a29857510f2432c4429303219e017c9cd940102fa07bc8579365107111ce24184590f850e0e46381750705119e00786068893022c0ab81fc8887328c0fe8fe680530a64014443b8dc21b8c224442f977e07f4754442d893a4ec48d1442b88ba018c2ba8037010e120c2128899113a432c44281572292433c02f944f29be4e3c9d686e103de081c33088d91172139c34984af101a16f2214c12f17811066853827d0e4d105613d92f8881f4c0c94b87e711124e4a1fec49d075e0f8a1fdd3170332157a140c03900ba1164241889b1132227443d8885229250fc21b938f29c249ac2ca828087d70e5c3e543e9880e35c21f1c49d275e43ac1c943dfa58a00ba1eec82b03932d1c6994117822e1eda00dc01b0391075600d81d487b7006c92043c7803629c21e1c01b14b90f0600d8b9c8777006c93c42ab80360aaa0ecc01b03b10ede00d924e875f006c38743ad80364dca1cdc01b0c710e6600d8b3886c3006c1b04395803643921c9c01b08fd00be00d802e86972c74476834a871f19a441b438397121f921bfc75306eb0dd41168b13276a49b432b84bd11590dd65cf889b01ea195c86e435d846e475a135c26b0c35) (ReplayFast.packedGroup 6 0x15d4086866901ea226c44c91792196231c5e58f0b1e0e0eb424e847b0a561744059410d9fd604347ef451182d2499402fc093088e017a286c66b1b09059e12f816729d5141666980031a75131666880031a5511ee24e847a897714d41c9437386e6332a215c49f1d6d103e02e8035025e11cc394437399ca33a40cc8cec84ff33544498dfa84eb000ca3d848304fe19a49bc85751aa634ac6a28d590bae09ec20392b517ae20f4681889517fa09d213fc00328f63f048188d57081e12ec13d805d0d5621045eb91491e461ca460a8eec80cf227c8c5827f0006404c3478d3f202a224c033427f800651ec25d866904fe101c262842b06e63b2c4498d58898b3054262808901163c0213fcfb1203a1344045827e897740c420384ba89a33ae44498d44898b1a0413f857520a512ee0018fc12062103c35592b4896339cc4498cfe891b000c6fb429f80720a7a23dc5350bd20e4a23cc00320ad11ce3fb9284885f342c4498e80885b34fc4498eb2885734ac4498e9c881f000c82e43fb913e462c46643839b26224c6614359867a0cdc0c691a484af017c136848306b217b400e8cc308ba095c6e283831b1610ac2ba86651bd202a46f843838706374c5b5807305320e941eec4a1011e134c29594db0d5e40842f392c12252111400b8015166a1a820c9c23b03250e962ba8de8870701cc1ac85790aea37c46f4801d08e6448c32b828c86b301cc6f685790aea37c46f4876710ee19bc112828d22ee4b8a186c08f05550b161ac8dba84db017c548805f003a362c6f78cc300ca36ec25d8dc480bf001c02f4203811a080a0adc5d102d24d2427091291d4e08b48f741458c8e20ac0a2410d893a14ac8d1808d075a17a40b484d1269502ce268869680ff1784916400780e6056c00380b3003a01fc08681630a62408428f410d814e120c0c78b8126061f9c86591491132147c91c84570aea129c6b98669006e45ec937900f1dca06741868169144101fe03185ed011a109429583ad093a1a048d185e70bd2401c60294db28524b04a0f8ec7008201fa059c15b000e01cc00e80b3190a043412b8383009648e4269826d058a4fca136c25711c650a42ba805d1e7e09b477243839c8602f47fe42eb8a6202342508393165634ac2f385e915da401ca7f426d8e521fdc106410d89ae4d24433810d24723214116825704da238c162c25f11bd09b646f80bd1c2238a44008e60821b135c08681ef8aea354a086c8672692095c086825f0aea3fea086c22d0bda09b405e8e411c4238dc4008e08816717b4046852b075a127434091a30ba2179c2f49007180a536ca1487212582507c7638fbf20362e140d1823b05ee0e94114407f9d8e3c847df901b170a022406781a304760432003c483084a116403f8087003a02cca29847303de440411d85d7000e21443f0816d267d066611f838280ff11643118073033200742398575058a35cc0598459008a15d4a2988830faa21e444288810f82120c02e938f29be538403f87290dc604540f58131176207f475142c58cae17b4046852b075a12748d1828d0ba2179c2f49007180a536c3a8872104a21f820ccc5ed0d0224fc1d3415b80e606640ad82c505d63bb400e83dd09a635ec09f94291e890f7603183dd20a223543f391490e5235ea1eecc5d008202341d685e70bd23f0480381a328524cd479142eb811a178415582eb1ae623543f28647070219c44128bb319ea4b7468542eb811a0aac0398575209e3b9464c804b09a611142ce813f0b46210c79f81630c2d0b16311808d00e615d417583fb008a15e41ee86572126116404683ad085a0b1414685e70bd24fec8038c050ea90fee22c85751f2a14ac24e93a5113203d42bc8657051a3e7a175c575011a0aac1758d7287d7401c99842eb855615d431183eb1dc906660cc82eb07f635ea202c0bd19b90fee0398cdd167e0d446aa42eb85d60fec05e8e6887f7023415580bd074f15d473042eb80ba117400e819909060bac8098b0f0f9622149c784e520ae012c2698445170646041d0c52b180a536c8fc8bd485d701cc063808d05560baa1a2cc270f990bae2ba8c9906a2413a0ccc01d00e6056c0cc82810a190a0e0018e68850302340dcc2ab190906662bc8575019a06e449f81988373023415580bd09f6399a066c575050203d432b857900ba116404681b905560a0c3e6926b019a3ac2141c045010621eca1f8437097a162ca1485030eea40b4775820d1e8506e600181998a22380a0adc4d702d21a042bc85750a9e4c74849405f8332017c0ad81b9003a196c21589191a6509fe26b8282837300746be80630906117401b85750372134c84a94290d023d1c9658eee8373414c3408eef24d64b2c09787cd1e4a2b9c0418171074d056e13f801d0372056c66e80651a7d0a0e9a4822d02d2174c32d8483084a4da20adc27f003a196c24182470506012c91c84d3088a115c2c5815a850709fc00e8d550373196c24182571202224c44d806700ca38048bc85d3084a135c43386970a3a06e497e80891c0d019e759865b1202226c8bc85d309ae4d244338697045a147403381b90b1602248948f0c84ff007473580bd202a35f412bc0370ee5017e0cc848308b20bac04380630aea09fc32d85d306b20d4ca618f9d26ee226c44f889905160a248bc8863037223b486588851fe6)) (q (ReplayFast.packedGroup 6 0x103c01a865b0f9a1f2c0ab801301062214161938f29be0be437184a903da15f42de88d10352214c29387f283eb08240fa8404841301dc08482090166350c32d842c8413017c03b81090aea07d403985ed164234f42829187074107d6039810900ee02cc0498447014e231c0ba85750fca432c323889904ae530ca3d8373019e050417281f51afa51ec2238d33033235144718b2705fd07d60ba88c70fca191c8f985250a4e1f9c444939b0dc2432c44c94c310f6010c21b93350b1a07b419141778bce401a0b9c5e714c90426049844704ae04240b980bd235a0bc473492cb1af505ce08484470126095c03b83db2025042608480bd02e639a40b980bd00e615e427d8e6c82e7111c049825728f6231c0ba87e50c8e05cc81882f1019e4b2c0a0836f1a6905ce46387e50c8e05d4223809304ae51ec08680cf259605046a5836f1a65043603980b30af213ec778410980ee042406d807701663acc69f840f11be15e425e8687202d042603b84470126095ca3d8ff10166231c3f2864702ea3acc067814106de3ea206dc1f51c6901de03b8669021a224c68580770cd204340848483094e227c8c5889b10c620ac8bc84470126095ca3d86691126352c223809304ae19a4449804b080e08240ff80db1a6504360598e810212120c03b8669094e227c8c5889b10c620ac8bc84470166024c12b947b1d7a111c0498257009619a4203820903fe036c29f4109890601dc33484a71132432c44f918b1136218c415917900be0424449810d00ee19a40848893054e02cc0b9410da8f6012433485ed054e02cc463810d080e08240ff80db091a3a7206dc24b01b5042602f848300ee19a425388992196227c8c5889b10c620ac8bc810882e7144473c4109a8f619a42f682a7016604246818d0100062374666827909610426a3d8669054e02cc4638109021b17b4268800304fd042602486690bda0a9c2038209049607fc26280db98d20dbc2c5939102120e7a03bc2a701b601dc02f947b07b640c4203805d09060bc409787290f961f44442880f271e067c272857502e23d14849813f26a639a203bc05f28f606c406d80b300ee40c40b9810d1d063c8c709826f06e105ce06d805f00ee0a9c23c410d811206c402e8425021a033c01a812f081e1ca494587cd0f9645247228e2b0026221444e93e10982069c4a5410d836202cc7648e03021a14fa03bd47b00920a9c059848304ce14240b98f471e363c24790866307f601da0b9c08902e63af480d9033019e00d4331821e82e7022402e8483084a101c29080cf006a04bc20787290f9a1f2c3e88083002622140ab880f01da4e3ca6f819f05ea1b8c0f6817702e64a3ca5b45219dde27f47524509818e099c932807307821ab40c0852d0a5e51442bc8caa81b7036c68544a5811a0aac2ba8f3e81b7036c02f82a707b635ea1d0d1ed011a22cc23d8b7509d20e821edd47b0096499491285a704ce12942a191fd0dca1b9c36e86210bc21ebc33e41818bc246fc1e040db80be0a9c06d8479050251ec6be8d3313fa352a06dc0db0302017c7348e43054e099ca3d80730906010c714852101ea545485b889b0b1612f4323882b25ba156428484c30d0e0f6c23b92488a133994284902c8ab302341558e608a43198c3358e6b04ce1ab47364181816633d206dc447011a024c24180a700c6231c0ba87e50fce432c323888911325004272855b019e4b748f982570a3a51ec0c084a70cd6156403188c70fca191c0c092dd019e20ac29080db20624074155902c8ab315847e085591fbe47e47f64561811a3f741558fe68ab7111c46387e51056191c03180b3011a024c12b947b0ab6148429f455ba06215d40c0902d05563b02290c2310a4115667f580db1cdd155e117804128860bdc1b7817b107d11be03182e90f7e11bca2b454f862e2a8a29fc0b31d4914e636c941e8a6b010488c4529817a3842288c5ed0166000c73a8df5149639ca1e1c8cf115e4d8a178c0b31dd90ba6067808903460dbc3dd8803233107be03182e883af02cc759415b8166380206dc04306a6018c0438425243a1f943f3887b002622249dd84370346069c178939a816702cc22b845908ba459c34081ee81672de40b48093088e036c059857502b61a04788415b8aea02cc0eb815b00be21947f88483084a1a047fd8fa70fe614740a341d782d2024c22380db02b601cc059851118763ffc894805f230e1684421814682b714440b48093088e07ec06dc6a304ad02ce5bc9349045a05a40ad80db0cd24de444d917901661384894858b21b21812059c15b01b619a49bc889b22f2120c2128535016615d43408fbc821f391c72482251c81036e05982a70a224d240b48047011a01cc02f88652062101c29484e12252461c2d081d7021e036c2a791b50786442c6128be30dba1662294c5750d0241420adc0b3090614a433484a7113645e433482a709061094063815b0a6b175c97e851d09ae1a5a0adcd2b0aea056c2678d308a5314442ba929a8a4305d421c4519888e095a08cc0a710f9043601c8a2b243a50fc21b87e721961b0c8a48889113207e49d640b382d2017c43281190a2205a424184250166043428c866901ea226c8bc92fd267e2bb228cc93f0aea1a04731410d8a2215d45258681212502ce288893f016615d43408e26816701cc288808d06a6) (q (ReplayFast.packedGroup 6 0xe9206cc52b0782362a00dc5e1012214c40af91b101b20e4c1e083e5032a049408e8121179e006c0ec92f50ee108263328df083f3023c1558de880ff19bc03f41f580be001c8d68dec83db111c0e641d783ae001c6c583531ba5075e0038dc48393005ca0141bb8bca12ea0dcc5e3262106de2ee8c308353090c0e04199a5aa10f208bc877044a05c42728ab9260503d63f2888706ad017e223805f04ad034e24e8b7080ef116424187d70fb622148a4910128723bfca70943d035607ac1a7857b0d8622ea02fc01d00ee116401f80850906109402f805d27720b9c28987c908961f6443d8575287a06ac9038595036e045c3e5405f80ee034c02f807708b22e445d187db0fb2440444d81ab01ea162c2bc865700ca35ec6be807f1afd034e5db93dc80ef01dc00e40b38066017422e808509061f5c3ed87d9110a452444d9439271e01f48cd84a70aea045409881eb0af2082c479881d016622bc25784e68153082c1e1881c80ef0d1c02f80d300ee01cc22381990f9202a4116824f047238a404780650352128433885e1275e06ea0d4d0331dde329c23440a980ba117426985ed00e600f41538483012e490c41b87d70fb608042bc85750cae22148a49439271e01f4095812d0dfa23cc150862300ca02a20ccccdd011e01940dc8d7c81a7017c03b8073000e034c6508e6900ca427414c83dd2301034e02f8077007a0214241842504a64dbc3ef87d70fb61f0444291490332068c2eb90d527221fc413982e507c206a422e805d0f92008c921938f00fa1edc37081eb040e12bc06941a980e6017c0038cdd167e01946be83dd190906669b787db22921f7c3e0825300be01dc2698073007a0a9c0038d3308ba0174011924300fa0afc2ba86e103d6081c095812d0dfa110c7148fdd05320f7203bc4470906390c047806503ee416403b90570556147a03bc03d04a620dc2bc85750cae416c03b904e815339b432f8e6a80bf001c054805f1b8902ce21280b280bf017c00e410388b20dfa02fc1030152017c22c83750e8e15e480b410380be116447f80a90862001c06d8103162902a622380a904ad056e06781ee821b001c6f640cda7ba1f6444d87db22921f5c4428459276a1ef43618483007e004c0fc8efe81530074054848300be116401f8013000e091441b8b150f7a195c335858b05060dd408d87532142178413540a98906017c22c803f07b2091400e405f800e02a46e280a900be405400e8575019a02a461a84d31872403c69f94db08ba1f2415f8eb3202644a41e493708213154c3f840cd81523ff2059c7f1110a1892054c519003a497c3ef87c112c2072428c801d12c2017c6be40a5800e37ba02fc51900be00747fe89611aa901de0478c570519017e28c805f003a00f403b8c35187238cc69f808f014a404c15583c1201e14c4297852d1e264b5489489111d65029602e845d186e00f43118483084a4dbc12987df0fae1f6c01192430f8222148a481eb040e4e3c03e811508923ea203bc48312c2497c66e8b3f167a1f5c04790c900ee35ec15583c11ae614c4297852d1a164b5489492dd19e901de92f87df09a600f40098457087a162c6238d3280cf120c22e80330025017e0038214802709341c74007888e001c033805f0092096ca3c81f70025019e003804b00be096ca3c92d70025001e003845908ba4b5c6aa40078026058c03392650bda001c0544067800e019c059830b0859001e03383810026058c29880b3000e01dc2f692650782386466980cd1c5d01de003806703f63ff2003c01300ce031c0038531011a12841c985e928f6087429884d306b630e49f84067814a01dc009816300be4994063806704e902960098163014a4994a3d94eb045a01dc0598483061647b42c58109206242746bd8fe51dda233402e87cf24d50426253889b22f231a48768fe6814b01dc223809304d901de009816300be0124052822d24ca51ec03b8531011a031c2508003072617442f38109002614c404680c709420e4c2f385e902c6017c932800300ee08740868c5d200e151a086c013018e058c02f9265000601dc10e84830cd2129c449889b22f20baa084c013016633bc5d48eb91d920c040f98ecc80ef004c0b18077002614c40468483018e12841c985e9000e0424298808d09420e4c2e8816329d608b433484a7113645e418885fe821351ec10e853109a60d6c65093f0800f111c00340a9888e0ada03bc53109a6185a009c0b3011a004c08680a900e601dc05e8df516fe333444986570cb619942ba8e151c2e283c70740a9821a004c05980a91e8e196c21740a980c6043402f8575021251ec00980b3011a120c0548035025e1ca457387cb02e22214a0084e51e7e19041d640a9890639fc73b8e730152175c11f83011d09043600980770a52017c0d880770212004c0868035025e056c7a28f47235a09bc3f18f0082b7004c2528f44821b02cc0868e828213004c685407780ee3c4c009c08d021201cc0fa81a900be06c4a3d80bd0332056c2ba88930026195c32d8665205a38f45c381ec82b702f40ad4199821207d402f947b00e602cc0468483118e4b2c2ba90cb113215e448094c30cae08240cc81d6841340b47608ba503db283c81a41d79d523a8c0548eaa835307d4084807700be06c4a3d8ff103ae004e02e80890906109406788930e52) (ReplayFast.packedGroup 6 0x26e04d85310782031a08bc3170db61d342a6409b800e402c00e81c700ee001c223809b02da2914025821900fa07dc2318a368137001c0e38077018e0f04297844720560e1408b8205013605a410c8f37041e3f5208bc3c10a5e0e148158b371666341c697835106de086403e81f708c62ac208ac0cb2685043e2bb8fda821317c47dd410384d2521a07ac47b07c5036601e927e807700ec5de40d38a7641fa066d1290bc212749d783ab0ed60f2496a40ab80c6001c94188c71e6902a633884a1053217849d785ad011e2954052805f80be44b419c83270169019e321914b00cd029604892d90725026e0038425003a402c6b58fd51dba3cdc102804100ba022c0d1812f019e48a45c9407d80fa35aa04cc23104863d5203ecb5f201501de0038de080cf2b740f1405f866644b48a640239c623894118902a800f029400380ab013201dc0528007019a17dc22e805f0046034c04d8ca71cd615d494a90948047017c0528007019a019c019805d08ba06c4241862301a646a492180230fae1f6c0f58575110a45249c7807d069e045405440d380be01dc04c91290b42111c8b3918701a6029400380cd00ce17dc11682550482238c184896702d615740fa8137026a0844610821481a7026403b80a5000e033403385f700be30e4719929511bd026612780a5000e017422e9237000e120c052845d019a034c04c8033106e090475240d3814a001c06685f708ba0214241842522c2240c7528bb91c021f5c32b86650bae023c44287f11de24e3c2a98a0f1dc9033600380a5019a02ae0559160819b034c066807700be01cc7348ca1252a4602069c109019b0294003807700be1f248d68eec8133196c777400780ee001c8bf805e800f001c066810301b1001e052809902ba001c04c857f0149001e9d98657000e1f5c3ec80d301ea35ca04cc05f00ee026493880070aea15e46ba81171b05042603b80d500bd001e05280cd000e042467094c311364cdc6684109800e042206cd4c31af9001e66e8077019a17dc02f8007021e226c9d98665167e023c2ba8d73024a35fc06c8d72821f026414c805f019a0a9c03b80a5088e1f642fb8051230a0d940878b2711c60d22087c4a1011e065499b8ce8821302640328d7c8207226c3ec80a502ba0332059c5751ae9026604c87d911364ecc05980cd9af6017c8d68076816719a469f40998166029424181ed1a2a0262059c0a5230a026403b80a500be02cc5d08d408167169c894821e80ef073403b80a50166033401994851f7d033605281cd0166019c019805d08ba021402f81b1090610943eb87db0fb222148a4889b271e50e48cd807d29860d3c0f581150416207446788af0b7a1a4c2ea810909cd02ce0e680b3019a02ae052803300ba1174042805f0362120c21287d70fb61f64865888502ae452444d90cf0876466c25382af015502ce03b9057014a073422e8483019a1f6444d87d7110a4e3c272807700be06c405985750af2503c0879059011e0aac82740db8bca401a066c1cd22c2029203bc0a500ee2e8c0eb4077814a0d1c0e68077019a073405282230fb2040c9ee80db039a117405282230fb24f741ba82330e8e0c84335865f037d088e28980a48207033405287d927ba040c06dd0310492036a081c1cd08ba029443d81ab0b161f649ee822d0bc2483c11940cd819a073403bc2a700ed03360528103039a017c0d880db044603320e6cd55014a0d1c05284590906073411c824580d235ea11cc03f048a08e20e6c459014a040c1ba8747039a095c34a8b130b7235f212bc459014a0dd43a6873b00e6017c33892150b3e29e466e41cd84d6095c0e68d4284af116405283750e8e00fc241825716260f642864257814a040c12b426b88b202941ba874704d6334c80b808f055615cc69e426b88b202941ba87470206095c589866b1afd095e1248b18849f029c5c880a480ef029402f81b100ee4e2a122c0130a0908e60018cde8467029422c848308d5088e052938b0fb64524530845900be06c402e919b056601da10fcceb046633a210ac73f0d620cfc1bd83d48413138416741f589c200620f6c669049a2a2a0ebc5ed00062e420e6c0a508b229841ba86630cbe088a00cc25900310316062852b093a0d641d941bf8d763eb2077c575212d03162f083950035029605280ef0ba6196c062800719860e941c189012252138444d858b0a9103be0fa80c5818a03bc052800703da0b1208ec3430d6103be08e80071bda001c039805f16d603bc8f884cc823b029406280a703ad03160038d8b018a001c08e80651bdd047600380c8814b0314052410d89c64ae2062c007074a043402f917f000e031408b84cc818b001c0628ded1b160e94039805f000e2dac086808f230e2dd409280d91be2259c3328382821b04740038447039a03140868117042a001c104849d037e043210ac0070af237ca086c007088e073408680071b16001c04782150cae1994039828d1be1085624184a71132221421d8623000e2d946e98dbb053e330a086c0c5021906fe29581be803351540b58309003107666608cb70be232ca0cad12909c205ac4b383c723424f142a34125a30e14ac04788b316ea0f242748b45163d048627083c714e9036624e852b044a1d2c3758808818b017c00380d9014e03bc90a80c481b3001c06c811d800e))))) (q (q (q (ReplayFast.packedGroup 6 0x30e0028025021e030c00d85e10b3e1694308812501ea0344047805e824b0094002840320c9043e0398c6281a3178404680f481870344186801b0bc2043ca65914501861882087c10f0ce2006c068849d0bc2451404683930a0e0492087c01b26ea099c061c25d0185034600d814b0d5a034207ec6e70e2e1ac425b84b50a2d03460028025003646b4087813708c603f42f081570c32195c30f822d20ca37646b0906d01a240f207ec02500360014a3d926504ce107406381350dca1b9c07e8c7682af006c01291ad026e043c00280c30b4a167c2c583c110862d745978c53185e0bec60941498af2419209bc4571bfa07da07ec0fd0efe23ba087d3ed003500962fb80250036162424c85e1026e043c88e923c821f006c01285e1021e532c064410f803604dc2c485a51086043a012c01b093217843389215275e009209bc3370932178419d8a6b275e1954338829c804b006c2d28589093217849f685f70e7648f44219451200e009492341258a660d8a08ec039008600fc65841098932107c2278108821f17848e583c122350396072908a82134a24980833e8207048c01740e5a0b6117c6bf40d9830a0a6a013c0271a9500ee2778570805715d4816402788be406a00dc01b004e00ea00dc01b011a498c29785e1169a00ac329826902da1d4c58480d381520e1c055c0a9064a0fb489083d681530f541e983552241028e2c282028057006c05480c7004e40ac00d80a900fa08642f08b4d011a498c1a6802b1ec63d5477c809906de0314552402b8036009c81580a900fa086401586ad0146026405540a387d21074553402b804e31fc00d808d0bc22d3403680d30056115c20f944d282e06bc091809f005d00ae00d85e1169a028401380a900fa08640518027003602a403e8219005629ac0368747162e2e6c27e93c8814701b4046841f289a505c51b81af0246028c01740d3803605a401380a900fa086426b8b9b005502a62fb80a8819b480c2a740c5814228ca055c2371f49009e00d8005004e02341558402804f009c00e407f84620522013c01b0502006c01385e104d22c242c581030cae4fcc025807301520234155851f08be237c10280372a2a291c242822f1fb9009e00d85db004e006c04692630bc22d341a6807301520aac03f8205015615d48168f3f212e3f74772866b0aad02ae20e81690aea40b479f87b91fb901fe80b8573201d009e00d808d0556147c356822d00fe162c03980a9011a0aac01340a9811a498c24c82ab0bc219c41318a5b275e1ab491e85c115ad026e38e836c80ef1184a0b402b883a0fa451a4027948e15d4013401b80360014832801b1bc203242fb802a8037007403b809b003501de2ba80a90136030c495867106fa01cc6f48d9d1b9636ec1558077046e0dbca44898a815307e404dc57501360014836830d1721026e0648073005700ac5c840778556009424c85e1275e4c6c327876b0b82130c08e402b8932178433893af011e16b414c83c10b82437c29683b7247a48fc20d86cb0c3a0b44015405f9722376201dc00520c9008e0118f611eda08c47a9402380463ecc1178ff0804708dc1218fa280373764002c5e1000e008c33885f7000a023405e8263242e296c368803b0092167c0cb83fd26921ab45d9902b0036336472b8dff1cbe3834097840b074500ee011800504c602f40468671000e10942f0882526920eb45d9902b0036387466c8e571c4a37fc706803700ba00ea00dc007088e018c05587e50fce191c8a48689003649ac22b923903ed00ee29182e880373b6c73e85f11d4100160038023000a006c12e85e10d5a379c89183ad0aee377a00dc0230ce21784412801b000e008c00285f70ce248549f6859f0b4a1cec53c8e588037008c33885e1003612749d780a7000a17dc90a83bb018a05bc91d401b80c6001c8158023000a49c402f801b00ee41147dd8ec5047a00ea03bc063091e001c01f80d280bf001c05587e50fb2191c9c58f1f02124112002c0230ce2178441280071bc2001404885e10a620f041d6800715aa3964003805f0fae025c8d4803d1a39017e031800721964a0c83f40418a62110421e80170a864bd2002c0071e6e001402080770bc20eb404780230ce2001c2fb844715aa0334003805f0fae2c6c72c405fa7ba025c01e8f748083178400283ad011e14ac24e80072056008c338804115aa05bc08b8947129e0b04168931b12ae21341c58952808302242128da91b2236dc6c48041019e0dbc0d1823708dd001603b8447004617dc003902b0ce2178456a800501b20a6425085ad078202a49d7931b1922026c2a0805f0c31036670e8e571c4a00f49e385f0800b001c00280d91f1102a6338829909424c6c1e0808f0bc202a403f861901ca14f41ff8445002a074a04dd02b08c607dc8e38a62800b07bc8528005244d008e00385e1013604940468267009251e41d686ad00463cd42bb8f3c8047026c092821b0092099c9f986ad083a001c1f493490bc202341d69479004640ac375833d06560cdc34d86a50dce31ec0c8831311f205e454e8a9307222a7a011c09b024a4994024826727e61ab420e800707d240ac9a485e1011a0eb4a3c810f004604d61e0944b0301008e72b818f004605e4549410f800e043c804815b1d5d043e053818f000e05d45498231021e3f4a092c1c700ed) (ReplayFast.packedGroup 6 0x15c17741ed893601b404684cf09de517c1b084550e2a170c2f5401b83da006c7fe41ed83e2006c0f641f1803603220dac1630d45069615281a4827b08dc946401b8036355400d813d0501000665e800119ad059e0da93fc827b006c23092c7002a1e0a094c7c12192071a06bccaf04fe331a00dc5f7003604a409e8167000e035c05e8e3e81af314c0f88f1d01ae07d604683ad08f6179c803942883e312242ba82af2075059e00281f502ce001c0f8416782ce012c0cb923909a6238ca14826e84eb1b445c1875484df015c003848904de3a7c12b8e7a84df001c13a4167800e059c0f8c0bd1c9d059e00381670912015c8b38a1511c615d43408f2b04ae3f2209ec129000a006c2ed90570036176c05e85f71c860ad42448057027a012412d947b28f209ba09ec057091207c4763801d05563efc11d8f2104de033c09e825f02da2522137cfbf04de406a15ac6810a3d09be12b8f20822b08ec08a426d80ae095e0ba932709661f92094c01b017a04a20b0c31709be14e2094c01b04de04a40b080071c7d0586003904102c240fc12b8ec303ee04bc01a800709124b2c3f18bc115ce3c740b8816304d90586003904100ae12242ba903b055e3c740b186a31ee605847dc42af8d023b0c097817525924b3406787e50fd212f40418647101e30141618141033e0e2c80c41298bee012c91c819711c647b42c58007055e393c99c8007025241e46398f31014604fc769412980ae4ce40258129000e0ace13a8ed2825305a43518a3902510abe003923908ae134c1578e531716174c32d94c31786226c1289179232e386a157c0072472115c2698575055e41c43408ed7285204fc79842af8912001c02582af29862f0c44c889d045a432c8a49479259245ec73d42afa2ce44a49a484570b1608b45e1426f803617dc2ed826f0557147c152c1630a620dac24b84ef14924e248d192ed165109be28f81a5811a125c277852b06b24454a2f839322e60ffc544818d0672069212bc04702d2065c51c86a3206241741378e4483e300dc01a8e8c825307c400e401b8252001c00d903d0a3e13bc112825685430f249498a6e803717dc09480c10542001400d80070805006e14c84a1011e14ac35790212346179c152801b02de061c7ad88fb0135006e047847b0a5612848d186af0bce408426994db05321cfc3a58b35078a0f34274801b002e007c2b3844518120e6c96090fd05bd0a9626994db22524a5496042a185420014230944d09a60ee4148853125821512150c29921be1184a0b84f3298a064419284a100da114c00284d3077246f41488139060d0856270853102be0ed493b4207a19243d49ea41298bee04a41038007207a416400382150542147c14fc49b053d0a8605f9056853f023c29581bb0726178c27790070d0e0cc2103c1291ba6390c003903d23ea05c40bf9115209d06d686881b4825303040948207000e17dc2bc8c6d20de41da103c00720ea001c05f90728253030404785f7093629ac10391bd0251081e96384610772134c1ce85a316d107ae23081ea83fb081c0fe429d8eca1ec214dc12f0fc50a5e270810083cf13840f3426b9b7637bc1358d8a851b43fc285941e8333179490681988507001c6b24001800234b2140c0071ac109fe05f8cc484f300146bd409b86da1c6c04d4275827e3cb2139d0350ae640b2038c461119643fc8f28071244109be7bc8057056a3f02136c263231228b47de426b80ae0a1c9ed41618476058212bc57920b5093e30f87490471092632e8418843f17643eb94848393121410f40e381c6072211cc67f000a19f2119c00720e9040e3319074804311440108102844711f413b87fa843f122469c421b8cc641620f6c00700964b1c80140fd83da03f42ba900a81e7003c07941f38bce07ca10aca6b18a503f607e857503d903f607e81fb208d084601c869e841f000c66e420b800e393a101ccfd22ca3492016c5d3005907e617982c28187108c06191da83eb001c83940fd83da15d407e4147800e3762095c12f074503f607e908681d329ac17680e881fb032402592c7025503a624d806d282e0cbc3fe85010b0203f4074412b819207b46b5906500ba320c63f804b247247b426984570b1604ac8c3947b0b4240ac4218407028e07d2095d4291e6e35ac03e801d0256091c01b8b0f02d20d120fad08b190635ac76e81f3025e0e8c79b412b9ad63b7400e8f37048e0efa08ac82b0346055c08a9390822304ac08841eda01e424c83f81ed209e35cc001845f1cc2292c7ee41efa1fe547c197858123cd07b6064804b20fe001c963906c83d70ee487b832e83c7119ca2240fd875e1eb438a80fd0725075e0b682a481871fb406141cd9f0a409c17b8ed68157098c9a48753104a21b4a3d816d015202ac9af41c7847a10e20dfc495259106e62bb857920fd06be01c845f2a2906563a98261104a2b0426e418582c614c48c480c7221e061405b839883032ebc3b787170725057640f815d0f2a1e14580415d903e2bc43bf8aee8137026c2da80910725055e0458534829714b41ad41498d8a4d6a09ac4972329049624b82cc821f19cc14b401b8a66006a07ac59f0371034626b8f168187021c37940258476200200dc0df09ed00162f08025000a19bc00d80c301a1009600d80c3242900160028025029241da068cadb0191)) (q (ReplayFast.packedGroup 6 0x17a07dc5f70036006402a8027017a001c089810b1a0a335c6b28d4702ea03ec69641139a96342c05e81c9031e108c0898d371aee148c3f985771b0213ec6c241138392108c09484c909f6044c0ba80fb023504a6023816926921a8c51c82d5058204a40ba8a1b144e0a1c32d8d348253334466f8cdb004a333a089cccb19be2fa466d410b8bee015401380bd034903ee1b7810a804f009c060404d82ea042a013c0550032006c0268113000a10c4094802701f504a60028423025232cc0ec8cb7198233140448523100a175c242847082534e2c3eb90c91a1634cc2f88d72822700140038113024f32f46b18b0d00d1044e14c800500da437c0b880b901f6330c9c580690fbe1f5c68681291a6903ee6528cb8809b023c00380550032006c2fb8c85093e01340b780fb165e4b0c08940fb990a035e0538007024e035c6bd8069017e03ea093ca6b053e321208dc5751a61013600380550032006c2fb804d050a044a026c0a7009a035c6bd806908ae29da089c283017e358a085c5dd050e047c3f28647105604168e9814081f7115ca178d6481df332453e8cb481c733742568d3280ab34fc00cc019003601540fd405f87e21ec202ac01911be0064063805f099e17942f180190a56001400385f700aa30bc06dc3eb00b503460b4847f269101d6295945f222a49cc26b81e880bf00640644055800a17dc026401980aa02f400c405b8a56133c24f805a80b319d43a3886b0c3a2b045e885450b06036a00cc055003617dc00c805900ea017c2bc80ee80bf19d402f407580b20e9202fc45f02350166002808f08be14ac24f839300b22eac02dc4c30682468c92b4059828e014e002804d94d60a7a00cc01b003246042ba84271bd1006600d8007003241cc00384271bb1006602a801b00b2006403a845f09de445493e817124da4e2c3eb87db0fba43248a487f9101e3bb47a29237025e470c067805b0102067c161838b0291006602c80550bee014c1098a6b093e006c6498075009a352426b945f09de445400c83ff20624e2c3ef87d70f82034414c8b950b82017a068cfeb047a06d2026cc93009a01b424f808f0072117c31184d728be44546a485af003200bc936938b0b16078407180fb09e20bf49ce40759bda016602a801b084e02fc6f7945f0ece1332029c00700aa006c22f80d100a6016476a8ddb1f0648dc8c2812f00161f6c93691490ff20412029c01b086203440298055093e023c03680751bda042c6a492c5005e427414c90df030e048c1128579213d042e036849f011e117c3118d490b5e00bc065926d27161f6c8a487f9003a3bb40978105820a0b0a03ac01b00aa0344036843100a6127c053808f084e02fc03a829921be35240c392c5005e048c11284cc820b06f404040d1800e015400d80d120e6016600380a70072117c2118427017e369c5ad8b5700b236d2068c055093e006c2fb8a6b00da04140b5811301a2042c84e40d18c46517c88a90e30d060342089c5f700360154082816b00da29ac24f80a7084e02fc03a810b853230246a485c5051e0c0c949810a80eb00e422f84231b7e2ddc6d78b7300b308ec0d1883100b247ac4408879025a04c403a82010f821122082c06d14d6324c24f8105206237b49f393dd0fbe1f5c3e08127022606d68648feb1e963da472681c6824f3f9400e82171e8904160368a6b093e117c21380bf020a044e14c8c091a9217042e2828f28be13bc3b582a0820b36fc6e686ed1b5d017e3b582a1051d015608983a70226017c00d85f7036a098c9a4857500aa2ed40f88a7d0af23baa02ac45f0aea098c09792cb024e157c32b85790b16015443581051e8507c60028e931dd207c475141b58226017c00d8575212606d412d826e836b117c2ba9349036a0124a3c909925963cfa0dac45f0aea00e40da917b25961f3443d8435097a50a47a082371df506d62ba8ee7046e3a4a082c53102c651e400b81048227044c2fb805f0a5602340da800703fa468c10881f500de082a108c1a51ca507f624e84971ca506d631181a50415044e2fb801b00be117c0038113000a098c9a481b5034a3b5c96582111e6106d61319349000a10c40d28211036a19d43a381fd17a229f2108ca2f0a56058c8c492f5255507f626186750e8e104c43541b5800e117c0da812f259629ec09341b5800e15e476c4113800e17dc00d805f0a56023422f81130422097c34081b5093a468c0fa81fc8423006c02f8113000e17dc295808d08be4d240da849d08f60eb48d185e703ea401c60281fd80de08440fe8ed48423001c02b848904223a7c73d82571d750846003845f25963cb2037c52b22ae0884037945e836b001c22f81a520f23b5c11b92cb1f0a06d47984113800e17dc01c845f0c46044c0d286811daa0a6c7e641fda5963cba02fcb91074a2e4402f8d8a83d31a0ca6d405f8422006c0f4800700be122401c845f1bda44540b891050fca432c43d8899086a2c1c25e8687071907a66f680051bdd016622f8593106208ec25193e11102291c0f480590f8207f2108c00704d6006c2138def00be517c3b385790719044e2e9865b090e117ca61889f11da3fcc44c90cb1f3a015c108812729da4ddc8828113069e0a2c14490d284d7006c213845f29862264865862304d509be00e82378912117c2c988310abe21e486592ba83e3) (ReplayFast.packedGroup 6 0x83a017c2a71229002600480071ac200c4002802e806300c40048075148a05b4a3d801700e60134887934102e20da46998cdd003a1774143811f034628ea026c03100ea01cc026807310f901360b682690ea6002402a80ab05ba34cc68583d306d2013466e407380ea053c0188075017a0154039849b14d651ec0b68653090e02340048423011617740448cfd19ce2f6c9618d1e80eb009c15380c7093629ac01382a70062023403980750a6206141c9860f0bc617948038bea80eb15d453580270cc601cc002807504f6023c5eb80c0811f29ac0048073000a0a7c684408b8aea01d2044c663090e20cc5a385b70f820cbc44f951280eb29ac0048073000a0a7c698405f8b6e0d2a02dc0bd00a900c68d78052805f35f4004c00508be00640038009005e016c02f865328f600c476b8f85110604bc102943280bf016c017800900320a9c0638007000a409c639808d00e63f3c02f848110ae14ac26781bb0bc6036a02fc23100be001c01c845f000a06bc253858b1136227c8c5944303fe08147c2804924ca099c0ee947902d20bcc7988ed706de05ea02fc005000e040a02dc02f0012006415380c7090e198c0d7858b08be00e485b84bd0a06503c44f88ed23161b0c44d80070bda108c02f81b100924994133947902d201d4044805b18823aec0458fb280b7001c2438663035e162c22f8039216e12f4281940f113e462c2f6805f04ce0124a3c807524ca05a40398005119a101c74f812b1f921a1c02d402f8012006405980070072117c00284231bba121c331940f216e227c44c84bd231600bc6e4875329fa36646da85dd254e536c6eb408b84f6042a03acf19119a3c0a02fc45f281e227c476918b1136121c01c8663216e06bc00382a70846008c0718fb309fe3d4a017c005000e377433188cd1b690026077800914d601cc0028575053e4252004c0ef0032198c24381af0b16117c01c90b7097a002428191ae801301b424d808f08be0064a07889f11da226c4158663090e06bc01c90b70d862264211811301a20124932826728f205a40048075011608c413d85dd036e2c7402f88130b6e15ec255870708aa048c01781a104560b94448885d06ee3524232902c80eb00240689265036217b43318487035e117ca07889d2292227c476889b010600e485b86c3084601d425f812f24d652ac07d407582d201cc53580050aea0a7c751400981a249940b481b10bda198c24381af08be503c4508811113a452444f88ed2316226c0418039216e1b0c21180d7097e04bc93594ab001203ac04082ad00e903ae7ae819e81af108c2f6845f281e227c47684870cc606bc01c90b71136038c75240d18bda0a9c3318487035e117ca07889f11da00e485b86c31136108c068822d2692061406b808b046209ec1178bef02163a2a06bca6b113a452444d864708be01cc00280d71d0e3bdc96e829f1ead035e1028243010204bc74d40d18bda198c24381af14d6117ca07889d2292227c476918b1136205401c90b70846038c06880eb01ae3d42075c205161e020400681c101d651bc74d40d1884617b422f940f113e23b42438663035e00e485b889b01c622748a48815097a01cc0b480d1099e04442ba8f568223081458781110101044e036849b08be0064a07889f11da226c3318039090e42dc25e81af0b1602cc2118113045a046c04582310bba2c7440985b70a3a115499884ef04e5046e5358073000a0a7c6dc85731b821d1c0e59330822700643318487035e117ca07889f11da226c01c90b7016617b421180e31b75042e25f807481f7002404082a900e903be43e801881c720ac5a386c30116177407184ab1025038e415808b04f6546403a40d796be510a060c29f205902ce04991af003101d602f8271102618cc31887070af6487a02fc6df0dc218d2029c019190a009c02a8019003617dc02980c100da02e40594053a8be1b9c295800500be1d4c029819500ea29dc2a28657023a115c25e8b910ec242da059c245198500ae68d90f31a59009e02a8019003610c400380270056058c35180d71a8e346c6968faf00de33c46b185930165035e0158027003217dc1528c84816702cc19688190e4222045008bea80df058c351853104c646240a992f526820fdc1b6809b0d3a1aa40e8402b800e015400c801b0056001403781268167164c158406f8056009c02a80190036030403682990856330c0368005187a01a4059402b800e00646b0806f005617dc00d801900aa009c03780d701c6337418e8d7d095a046a071cd7d017e35ea06bc0d701c62c446638cb7195e33040bf811f0fca20ac1ae857901dd038e07185751aed035e24d853101220e4c2f285e314d615e480393311afd01be01380550032006c2fb80d700be3374244945f222a1d5c0b88b91198e32dc6628287023e196c967911680bf29242f184970122517c1b584c30dce0eda013c0550032006c01380fb00be352c68580bd00de122413c8d3306de08fc2eb810a80df00142118cdf19b6121429187f319a1017e07d85f70032015401380bd011a001c02f806f1a8d017e04680bd000e044c682805f0af23442089c08d075a174400280bd000e044c66b8d631a5a122411f836f0215044e046806e821705d40a287e5264e003400593bf0451017e295849d06b2089443b86730ece13e427a818d1de6))) (q (q (ReplayFast.packedGroup 6 0x41c4fb819d14410406298809107260434080414b8a620e4c2f3821102961fea10bc9670e7d05f611d80c080c319742e9827d092a101c125824911ba520441f883d02fe05f48bc90cb112a180498990d721d2085c5a5858d00c252748e085be8437188c2c340ada18e02b2101c2030039085e2e994fa80df27fc03741f5843a07d2109c6531f5d049619a81248423137c52c41fd892a07f2009d3fd24c2004a01ec03d2875083e0b1928d041608b41b49479002e4d02105c4950bba0a1c0d18a3b0159080e5a380b8837b03bc02981bd04da0132100c137098e033209fc1c1032a04fc07d41fd850e439c5b641e3867217249d540f384a2078a016c65d0059026612882f701e6071200cc0190ad10006000809880fb000403e41fb800219ea0f9c001211907c6000908883db000481541e9800237920f0c0011bc507760008cbe83b300046cd41d1800236da0e6c0011db9072e0008c8e8393000484341c1800235b20dec0011f1906de0009066836b00047eb41af800242020cdc001211d06560008ede831f000480641818002377a0bdc0011ad105be0008d50828f00048244145800241320a0c001208d04de0008ea0826b00047704131800233ca096c0011b2104ae0008ee28253000475741278002412a090c0012105047e0008d6e823b0004848411b80023cda089c001182d04460008f1e8217000473e410380023c1207dc0011e7103c60008f3a81df000477c40ed80023cf2075c0011a0d03a60008f2881cb000480540e3800235aa06dc00120fd035e000908a81a3000464140cd800234ba061c0011f8d03060008fba817300047ea40b380023f6a058c0011fb102ae000906881470004767408f80023572045c0011ef90226000906480ff00046ea407580023192039c00120d5017e0008f7480b700047c4405580023e42029c0011a3901360008f54807f00047484031800236a2015c0011f1d009e0008dc2804700046f040218002396200dc03923b61f9443d80c30a3a4b8200cc6830acd004e17b803f01e203b4219800f05a500260b58120800f0d74a6982b08003001c00080191aa9001e000801b0c16002400380191ac10026009846114d6006400485ed00422cf466181ef00960d22010c0190042330a00cc0190002001c013903d004e001c6358c6d0046023401591870aea15e4836907704460eb2015c02723da162c000801b000e00243348b5f003a00dc015402f8a6609da015c81b1f95009e00980010bb601b4011808d0442147a011c0230002001c81e8023005e51ec01380090002006c8f6858b000e408c125802a805f009c8f6858b0002006c004801d048e00ae91c84571785009e11980238002006c15380c7001217b4000801b054e00840f680fd0ae6413a010c0010036002415385ed093601b433c808d00965314230843f088246f407e81ef065e1ff426c80e921ee4884010818121be0c9c489948f02b9002600380091ac2001c00490730002006c0038009054e00140158023208231cc02583db014629147c28161204e07341028243020647b410c8aaf155a184c06640238056000400d800700120a9c331802723da012c1ed8a4516be0864011946d155a00bc0038663099e00c404e85751efd00c600385751f91009e000801b0cc6001c0138f730092099ca3d947920323c744278fb8804f198c003802680570014003800920ea00ac0188dfd08ae000400d800700123764331848708d500c60028007001241d4000801b001200743318007013a3f2a017ce1b013a388a015c0090002006c0038dcf00563dcc0029041090e198c15381370c12177a015c005000e41043318027813a3ee2004c0090bb6006600091af003500260048013800221f400d40098012000482b40098002001482c80010a3e0024000801b090e004c036849b1a9202e402f4013800a086a004cfbf00030024009802f004e001c0008d63161a292c6964001804e00bc0098019009a19a4000947b1a6602c400e40018002013400c802f004e004c2188b3f167a34cc6a58a4b08ae00ac6b9807f0ae6342c07281f3169900ae0fa8a7680330064013c02f014e004c02a8027009a00c45868007005500c6026802700aa004c004843100a6097ca3d816d16b21084699801d0476293a015cb91197a097ca3d816d0055000600980011af900be00480130062015401780bd00263372017c007002601540298009024d0066004802e800300241cb80270002015412f804d28f6006429881cf0cb6004c311800908621084699801d16b219dc11d8ace803300640098c848033009c0008007002614ac00c81cf0af2359a00cc0010032009c02a825f27e6005405c4019804e0004a3d804d0cb6006400385f70026121c311842328923e7444c82031a36069468f404d8012004c6bd401980b60002009c009072e0062000c04d0012001c00082a70006004c65e8cc5195e01cc56487eb11da2d2c2ba875728be3302039c17102fe445466040138012000415380030cc6001c02684870846021401f8073049a174c009943508ae1f7c3eb918b11da432c9d3851d00ea09f4564819b057501d62438cd70aea336c09a917123c901ce0048001054e000c0268cdf079e34d2000c007009a002402a80531ac602fc000404d8012117c00c858f281e0a9c44d80030fb245846c54031854e) (ReplayFast.packedGroup 6 0x23a021c007024e09f402b80a8805b08d405c401b824e009400380a901e6029c00d804703da51ec60284bd005a022c07f81a48037001c09380a9004a1a04024845b0036058c0b680428093049c024804703d9012600380a9024e0094a3d8c05097a00b40294047800e01840544025808e00940bd4047800e012413e80a9004a011c81680578cba1c9c8ed4049804a06f2023c02501e60484a3d8007004a02a44a1805a800f001c01280da800f039454881270d02001c024825b28f251ec021c09903d9001e0548007018e011c0218a910b26015c2958145010e049c03188db15b1018e09380a921ea2db406040578152164c0be4043800e031c02b8a910d0200fc029805f0086116c55f92cb097a50a40774047800e031c02b852b15221a0409380a9008e00fc02a805300be010c043845b2609011e00380c700ae018c54881270152011c0f6816d180a4aac25e872103fa030422380a90ba64c1c44088790ade432c44292530bfa4b941824047800e2a4434081270152073402380d6818f2a4405485ed0096134c222819704ea536a003c52b15221a0409381cf03da001c024825b28f202660e680e30132046a003c01d018e14ac54881cf0d02001c0e640c7952202a42c591ed0339001e0f68127000e02e204cc0cf025e06fc04c87e50106191c161838b02ad02660ba88e1037d021e39087250a9605b40f6405781122a4407980a70bee0692023c6590365009608c83470046039402b84d710ce011c0cb81ed02d21a8c2498551015217b401240578152031c2118a91039a124c079838100ae047c2e9817f17b603ac0b186a300a603cc08f820f0199015e0e680c7152202a40798057010e533c3f2864725ba03c40b186a30056039c05840878152174c02b81cd018e108c5488493010e04bca678bdb0fca020c40a88130a3a02640f6947b039e15dc02a80e7016502660e680c7008610c454880a90236058ca1486a3097a067404c801c818f029c0638a910aa203a40b7804b258e4ce408a40e9839a00d402b8a91015210a4a6784570fca48e432380e925ba04440b186a300be07f406040ad85ee297c0508abc81532a4405680f5070203cc0f882632692073424a8105015205b40b181ed02620a1c1ae90fb105e03ac0fd880502ad02a624a80a903da01bc0988287031e04f2054c263036212549a480a906d2053c09882870416063e87d817501d504c606692c9020504163f2882b0c8e020c0d8810503da0d740984147867a0cac09c86fc826301bc0f680cd041a040a082c263269205b4054836902ae053c08d40a98ea60f4c05482dd10d903d607980ad03e606d40d182870bba04143f2882b168e475c1ae822b031e08b40f683692692065c0b68195002e00540259341028e03d407d4105838203cc0ee81f281eb070406792cb143e115ca11942d035d02b600e80f5068e0784a3d81ed01e607cc24a8049036a0a1c082934928f2065407d836f02ea02b40ab410581e6007407a81f3036a0d1c0f0947b03da096c0c781d10fd6462c10d88cc81eb2a44133804928f651e40f680f5023603cc0f8849502ea4b243f28647105602e41b782870bba041207ad47b03da099c0249479269204c407580cf02ea03cc08f849501d603340fd82871425037e06f84ec80cf03d40d6859f03ca170c03381de844f0fe438842218bba06d2100ce39044d07d641582028077125c01d41dda43606d20e8c0f303e6476c0e0412781e607c2074c0e9024d070e00281f0837b03cc84a41b783da06d412a81d0832707cc03281b6830307a4032807e82ef197404e415b8e6a08e209fc05d1725042e10280372292205c0e18b0e81ef1184044408f8566023a079c3470bee0014079849d01d214ac26994db2346008c0468221180a507c23d85e717aa1b4401786b081e70d1c00280e9014e03cc8de817700464d2407b80c704be096c0f68025837a072408d80db004a02e2079c0e901e6118491c802281e703a400280a701e648e499c8457018e03a408a804b032e2e040bb800501d244143f39149021604fc0f6805702ee03a412b8200821745ec0854115811e03ac0bd815b026103ce269812d00fe4f2c0ee818103c200d40978425299e10a43f2845701062054148843d0062162c08a80f303d903a61a380e882ef029c2478a96824b00140e440e982820494011868101d10496002802301c60e04074819303da07d406d94cf0fca191c092817683eb029c07b4193808e065a0bbc0fb0be206d2092d4cf0fca124c023803909ae05a49a4822d04b606f42c98193184e040a074c141039a0d1c0bb80e301d2029c011849d0a56468c277822103ea0492074c1f7093a015c11b90cb219214ac11d91a300fe4a1c0fa80e8847707dc17142378f9645ea119c58b045f175c12091ab0f1a180a0bbc1cd02ee038c02b822e82ef038c0e682330046036c06885f70112533c24c87e50c8e4b740bb811a8467036c22d8039085105de08694290bd205da117c2d901b505ce086816502e5055e067940681cf068c11d85930086108c40a887b02ae07140739306822b060432392dd03b2059408a81d08453107c339841128ca0f9a112c7390539088e687834d0725088604683ac843b199c07e419d96b205020c6c5d70482430a092c52b093a468ca1085690eda1914092818c821b02442988392820f)) (q (ReplayFast.packedGroup 6 0x35c2bb80208027001c009800500b6050414c90df0121004e003804101c600cc02d8055003e07b40a0803b03ee02340348025012a49b43918013025e48dc3ed858b0116002c8a487f904ba17cc161403b80aa011c02c805f007606e202fc00700be016600d80d68083001c02a85f7007201cc02c804109360402039c0072362017e0c381b880b7007c02d820900be015404d802280b7001c02f853100aa007c0f6801b01c617b400291ad052e0164043802508163ed409791a90fba203c0cf857702e2134c2a280af00b6127c8db405fa246001c2988055003e006c2fb91bd00e6017c06b922501c60734011800703da04bc20580051f6a46a43ee880f033e05c40f590de80e7001c891849b003e01cc00d810d0bd217dc535853107722f5440440738a6201ca00fc007017a007c011403b800e0a5418c90df0936006c29b8d49007643dc31040878302001a00fc007003e0014043809f042a025a04fc087003e001404dc0e30066006c06b8089039202e40e6805d0142521491b81410fbe115c269856f046610f204bc141012307dc047c0690391021e003801f14d612842fb8172803f007c0374073800e448c24d92c70772492c0289466803f001c00f803902ca17dc3a994fd0752135492b80b70219007e003801f08ee126c037826129fa2c24269858b028207dc936406f8126011a00fc093000e14c459d837902ca443c00f80390bee037405d8293067e0b1c165801b00de0ec40a7804102ba0d9c083406f800e006c24f8187044e46da02dc0070a6e061c1fc806f054500ee003849f1a9200ec0a690de80b3001c00d805902390106003801b0082047201cc039000d01660328072808302fc0cd4031800e12843b185e90ca1006e02a80590282134c0f381470046001c02c814100621d0c39b85f7003611841b583b926160cba00dc00700360244003912301c600cc2988059028200c43a1874b003617dc250867300d6492c04d80870ba21fec5a280e109ca056404b87df0fae15bc44280890e4204ec02d848b271e072422b86030b16010202dc021000d016601180590052016a046c007011a02fc05080aa80b7001c218801b0bee0724023806909420a6422b81f7013e51341b5822880b3006c02c4031803600c402cc673008f023c00340318046006c2988047028200c402d81c9000e01b42fb80bf00d207c422b80d9021100c6298804700620502023c4d30a8900c6023801b01c6008c01881950142028a023c4d71e9900c639180888037001c29882a70bee04ec071814f003619d402c93310a3627ec0f6822d04ba12f4269858b0c1a0504554810d008e00c424d8012814351c4071409f800e0ca419a81831509023e04781c8813b07dc034406b800e0ccc47e806b021d0266003806501110246046808f817e07c2014c007004e019401481ca811b064c003408783da08f40db407f889a482203ac6670c6d01c60c494be80df056400f952080d7179c2e540678b961932031ca6b0b3a43dc0f185c90d4e437c19980a5032100e601380650395005e00d80170171006e00380bd01c9005e00d811b002e101c11882a706de00e400080070282006c00b8389011a086403e8063018a088c898849b061e2c345594063954a44c45534039802e0dbc000814101c600e42038231000a099c0f885dd04f6213c5f28f690402195c43c872100ae0b5a02ac0bd000d006e00b838900de084c00b838902c649942988117030a08b400d91d10e8e06e41f4841d025602b402a401b800e303c2988163093e061c215809f02aa0fd400d406180c204a202fc49b14d62872000c0e3000e02f4072805f2252162c06a916708ae001400b8001003a042c416820303e1017e071805f014207340028007009602f40688063063e169c912806709961364906920b2456056c30f4063800e02f400b838902c2086403e801d05ee2a8c12180e480bf001c05e8017071249940b0821900fa073409789f914622e3c17b8a251469005e003808d002e02f402581ed04d2194c0358063283e017c2f285e301a217dc905406381c6070c072811b0bee169c03e807f00e2018c03a81cd097a04bc21f845701021f3432392dd01b501fe26581cd087e04bc22b808103ea1f3203ac063039a1ffc06d407181a24b52031c49f0375005e00b85e503da09a4a3d83cb1611018601f8137013a04d200bc007011a07b4134865327e651ec0b68753002e018c23a84770ee20184069406383da09a49f98015000e05b4a3d8653029e07b43a9806314ce01c41ea83d30db60d5418a4071a9360e1c1fb80ba80c707b43a980d280c30e4c05b815280bf093c30d403d812200f202dc6fb082d011620680d6807b08442f3810c804f29ac03a4013825e004c31d802727fa48dc3ed800b0ff200f2013c12f05ee011403f81e10a1e00143e681e9010620540329445004e003c10281a88027116c009807e80af115c5868007285e036a029c5ed04390046008846d0285012602e8425006602543ed87f922921f7c2b78085025e033c117807b0f760b0c0d38148808f04b40af81d88087054495681c68043036c0c3811a800f001c0104025832a028c00280650269006e035809a800f2a44021801b024e00942958007015207b40b6947b2042017c4a1816e8087010c00d8127004a1a0400380a901e605bc03893390492) (q (ReplayFast.packedGroup 6 0x11142d4947b002a07b420383a30082046a007c0e3097a1ffc01e811a801700d420382bd107e21040419149010201ec22b800b2a3e12f42d9400d91ca2812003c003028200cc01380e3006a17dc068811b141a00bc4af808927e2115c02e84bd08e649aa000c0e3004602e4000800901c60054016800d000e07c2006c1f101c607fc00181410092012c00a865d001a115c008926b0f9a1f4c041882b23161054466800f034207b413281f903b50046071805d01ed003600a865d000605043bb804b0882547c2c585a10086006c06885f7001a20fc02788cd080207b4112920a801b4b4c00a400784f6197415c883f108220ac8a48ac708290006071802d0006050401c800d006e0044003807b0102017422b80010185001e00880b10f9a20ac003401181c600b401c800d002a05dc0f8400d81c60054026802b007e197413d8035057220fc420882b22922b0c20a40098006050402580e3002a00b402280d7003200c40048b5f01c600543338047006a01d441f88411056452403d8081001a115c220858b00220134462802a8013008400c801501ae199c02280e3003e2d7c0098a0b156a00a400483f10075006606b802d008a00c400f80188063038c011c12f0091006600a8667004600641328ac5142200c41af813880330054333801914d901160228014805b07240168014809f197413d82350575004610280108083008402040478046011a004c333001100f6010803c800f080c00a40018002001a002c0050029012601181cc807f00fc011c0490046013c00086810372010a027c1410006005e00b80248093024c0124011848e004415e4005800a014a023c00500c1010e00280fc8083448c0a5400783de001a01dcca9000d00e6002807c806707540034031800a0ef2014c00521b5009e25c80068007001c0028002804b001406440218942001a00fc0050471006e00286788033001420e4015800a0392009c0050431004601b883f1082205460c400987de0fcc02086be800b004c08d8009000a00640f840098392007c0048021003a001c891803b01c600cc04a87d7219200541708ead001e032c0bc801125ba148c00d8141009e0094036846107be0cba012c0e3007600cc044848b043e02e2010c03b01c600cc04a87d72192007c00a92dd0399005600a80da8013007c00a80db003e038c01d8033012a1f5c86492dd004205040288009026e175c5aa92c7014500260039123003e00840a080e3007600cc0bc80950fae43243ef87c1094217dc01285d727aa2d540f680270011009600380e3007600cc75680cb0042050426d8d8700a2005414c84a10bee004c0898577016619cc01892c72252461c9f8806b0b42210c06f80248043038c01d8033012a1f5c86492dd039a001c01d806908ae0284013843101c600cc04a87d721920b841b481790fbe1f0400a82990bee004c023805b21be505ca2681ed09e60c2412c80f9042e0f4200dc03b00d2038c01980950fba203c3ef8819054e094c2c98adf038a43043638079033e15dc2aa4019800e00ec04980130c4602fc04c80190042006c07d4021800e1184197807709d6531424d80390bee066403183b88037001c01d80990032531404980bf01c600cc01081ae8033001c01d8093017e038c2fb80330026006400d81af01f60086110807e803717dc00c80210036036a010c03b22c2038a00dc1410c4600e42fb80190132004c3eb801b0206448c00384910076108c24d85f7010a004c2ee87f10a3a0e4c2f185e5200e4cc40dc80ec803700ec071803300fe177405c4019800e00ec00d8141004250bc22b80690392001c00a942f08ae13bc036803b093e038c01980130052162c04a87df0fae1f04864811b0172010c0f68261168218849a88018805300ec0718033009210da010c0070076050400a80e30126023404480650e460a1409a401b8042001c01d8141002a15440098057003653bc25e811b03e200740328089063206240c580b902ce53740f6401b807615440a08057009206ac00d805504ba162c18d830905e6038c01487db0ff247140e64049910604cc014d38b0075006e003849f0b1600ec00981ed01c600cc04a87df0fae1f0486480b902360b6c00d4021802a007e037803a8037001c071803b0066010c16a8408802b001c891849f0a56468c00a86570bee00142a8803b0392006c39088090282015c034401b81c600ec00281c90066063405c4015800e005402c85e70bd211f401485f70532001424f8013039202e408d801b200e15b406b801f02e2008200ac00700b217a401485f70bce017c90594c5002a4fc402883c9087e115c01d80e301124ccc0e64015802a01642f480290bee179c02f920b000a4b04a6d4015800e01642f48029054e17dc2f3805f241653143b382990076038c8d9844527de00540e98171024a45a48d480d70fbe1f5c3e090c900aa02e40e680890592012202fc00700b21914002849f1a92011c0e4405b8076004c08d82c901710166003803b000a0164a62942f0282115c0474059800a072489186af008d0156009811a808f00ec04e81408083179c033403b800e02f40114025816a001a010c1ed08161c9411f9163040e218200fc0070a56151ca6d849f00e2004c59a83c5079a05ac09182df229e455428a401ba246283a009c0550046006c09d8013000e) (ReplayFast.packedGroup 2 0x5c01281c90172002401680310092000400280e3002600545af803500060504006828d141a162c071801516be007462380890fa604fa002c00302820054071800516be002c0eb81ec8003000c0a0800900020124018804b000e17dc06880db001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32992 : (runProg 6 (evenMask 217) (s32992,get4 s32992 0) p32992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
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
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h38 h48 h52 h68 h72 h80 h85 h102 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32992 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3443,Z7650,(R u1 Z3 1)⟩,⟨Z992,(R Z4911 u14 14),Z992,Z992⟩,⟨Z1606,(R (R Z6388 u52 52) u116 116),Z1606,Z1606⟩,⟨(R Z2777 u38 38),(R (R Z7049 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z166 u8 8),Z3639,(R Z7809 u104 104),(R Z166 u8 8)⟩,⟨Z1161,(R Z5179 u14 14),Z1161,Z1161⟩,⟨Z1958,(R (R (R Z6615 u52 52) u104 104) u116 116),Z1958,Z1958⟩,⟨(R u57 Z2914 57),(R (R Z7184 u52 52) u116 116),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z499,Z3841,Z499,Z499⟩,⟨Z1344,Z5870,Z1344,Z1344⟩,⟨(R u108 Z2253 108),(R Z6768 u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3106 57),(R Z7322 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z739,Z4292,Z739,Z739⟩,⟨(R Z1495 u85 85),Z6114,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2516 121),(R Z6881 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u48 Z3272 48),(R (R Z7535 u52 52) u116 116),(R u48 Z3272 48),(R u48 Z3272 48)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3510,Z7700,(R u65 Z26 65)⟩,⟨Z1055,(R Z5062 u14 14),Z1055,Z1055⟩,⟨(R Z1658 u80 80),(R (R (R Z6436 u52 52) u85 85) u116 116),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2805 u102 102),(R Z7097 u85 85),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u72 Z287 72),Z3696,(R (R Z7851 u52 52) u116 116),(R u72 Z287 72)⟩,⟨(R Z1197 u85 85),Z5276,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2000 101),(R (R Z6692 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2933 121),(R (R Z7219 u85 85) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z550 91),Z3880,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),(R Z5984 u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2290 37),(R (R (R Z6802 u52 52) u68 68) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3158,(R (R Z7358 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z830,Z4416,Z830,Z830⟩,⟨(R Z1523 u14 14),Z6187,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2577,(R Z6946 u85 85),Z2577,Z2577⟩,⟨Z3297,Z7566,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,Z7739,(R u1 Z43 1)⟩,⟨Z1105,(R Z5087 u14 14),Z1105,Z1105⟩,⟨(R Z1761 u102 102),Z6497,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2840,Z7132,Z2840,Z2840⟩⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z3763,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R u72 Z1230 72),Z5453,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2137,(R Z6726 u68 68),Z2137,Z2137⟩,⟨(R u57 Z2953 57),Z7246,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z639 u14 14),(R Z4124 u14 14),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1394,(R Z6018 u68 68),Z1394,Z1394⟩,⟨(R u110 Z2365 110),(R Z6826 u68 68),(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3195,Z7389,Z3195,Z3195⟩⟩,⟨⟨Z904,Z4532,Z904,Z904⟩,⟨Z1540,Z6226,Z1540,Z1540⟩,⟨Z2632,(R Z6970 u85 85),Z2632,Z2632⟩,⟨Z3326,(R Z7594 u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3598,Z7768,(R u1 Z100 1)⟩,⟨Z1136,(R Z5127 u14 14),Z1136,Z1136⟩,⟨(R u108 Z1846 108),Z6566,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2868,(R (R Z7163 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z450 65),Z3814,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1254,Z5616,Z1254,Z1254⟩,⟨(R u110 Z2161 110),(R Z6746 u68 68),(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7270 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z705,(R Z4156 u14 14),Z705,Z705⟩,⟨(R u91 Z1427 91),(R Z6072 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2394,(R (R (R Z6852 u52 52) u68 68) u116 116),Z2394,Z2394⟩,⟨Z3236,Z7503,Z3236,Z3236⟩⟩,⟨⟨Z933,Z4620,Z933,Z933⟩,⟨(R u27 Z1564 27),Z6282,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2729 101),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3380,(R Z7625 u85 85),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3469,(R Z7662 u104 104),(R u1 Z8 1)⟩,⟨Z1006,Z4939,Z1006,Z1006⟩,⟨Z1621,(R Z6405 u85 85),Z1621,Z1621⟩,⟨Z2781,Z7058,Z2781,Z2781⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3645,(R (R (R Z7813 u52 52) u104 104) u116 116),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1167,(R Z5187 u14 14),Z1167,Z1167⟩,⟨(R u37 Z1962 37),(R Z6619 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2918 57),Z7203,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z507,Z3860,Z507,Z507⟩,⟨Z1350,(R (R Z5938 u52 52) u116 116),Z1350,Z1350⟩,⟨(R u108 Z2263 108),(R Z6774 u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3118 57),(R (R (R Z7328 u52 52) u85 85) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z768,Z4320,Z768,Z768⟩,⟨Z1500,Z6130,Z1500,Z1500⟩,⟨Z2537,(R Z6893 u104 104),Z2537,Z2537⟩,⟨(R u48 Z3276 48),(R Z7541 u104 104),(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,Z7704,(R u65 Z31 65)⟩,⟨Z1067,(R Z5070 u14 14),Z1067,Z1067⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6448 u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2813,(R (R (R Z7103 u52 52) u85 85) u116 116),Z2813,Z2813⟩⟩,⟨⟨(R Z322 u8 8),Z3712,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1202,Z5317,Z1202,Z1202⟩,⟨(R u57 Z2067 57),(R (R Z6697 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2939 121),(R Z7225 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z560,Z3884,Z560,Z560⟩,⟨(R u91 Z1381 91),(R Z5990 u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2299 u46 46),(R (R Z6807 u68 68) u85 85),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R Z3179 u46 46),(R Z7362 u104 104),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z852,Z4436,Z852,Z852⟩,⟨Z1527,Z6196,Z1527,Z1527⟩,⟨Z2587,(R Z6951 u104 104),Z2587,Z2587⟩,⟨Z3305,(R (R (R Z7574 u52 52) u85 85) u116 116),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,(R Z7745 u104 104),(R u65 Z67 65)⟩,⟨Z1109,(R Z5091 u14 14),Z1109,Z1109⟩,⟨Z1786,(R (R Z6518 u52 52) u116 116),Z1786,Z1786⟩,⟨Z2850,Z7136,Z2850,Z2850⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z3776,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨Z1236,Z5462,Z1236,Z1236⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z6730 u68 68),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u121 Z2973 121),Z7254,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z644,(R Z4131 u14 14),Z644,Z644⟩,⟨(R u27 Z1398 27),(R Z6028 u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R u110 Z2378 110) u112 112),(R Z6834 u68 68),(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,⟨Z3199,(R (R Z7394 u52 52) u116 116),Z3199,Z3199⟩⟩,⟨⟨Z914,Z4548,Z914,Z914⟩,⟨Z1544,(R Z6242 u85 85),Z1544,Z1544⟩,⟨(R Z2642 u116 116),Z6983,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3347,(R Z7600 u85 85),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3603,(R Z7774 u104 104),(R u65 Z125 65)⟩,⟨Z1141,(R Z5135 u14 14),Z1141,Z1141⟩,⟨(R u37 Z1880 37),(R (R Z6585 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2875,(R (R Z7167 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨Z473,Z3820,Z473,Z473⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5716,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2197 108),(R (R Z6751 u68 68) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7285,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4180 u14 14),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1447,(R (R Z6087 u52 52) u116 116),Z1447,Z1447⟩,⟨(R Z2430 u112 112),(R (R Z6858 u68 68) u104 104),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3246,Z7510,Z3246,Z3246⟩⟩,⟨⟨(R u27 Z941 27),Z4692,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1571 27),Z6289,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2740 101),(R (R Z7027 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3386,(R (R (R Z7629 u52 52) u85 85) u116 116),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3475,Z7680,(R u1 Z16 1)⟩,⟨Z1016,Z4962,Z1016,Z1016⟩,⟨Z1641,(R Z6414 u85 85),Z1641,Z1641⟩,⟨Z2790,(R (R Z7064 u52 52) u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3665,(R Z7817 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1174,Z5210,Z1174,Z1174⟩,⟨(R u37 Z1972 37),(R Z6626 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2925 57),(R Z7207 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z511,Z3866,Z511,Z511⟩,⟨Z1355,(R Z5956 u68 68),Z1355,Z1355⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z6778 u68 68),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u121 Z3137 121),Z7338,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4332,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1505,(R (R Z6153 u52 52) u116 116),Z1505,Z1505⟩,⟨Z2558,(R Z6909 u104 104),Z2558,Z2558⟩,⟨(R u48 Z3280 48),(R Z7545 u104 104),(R u48 Z3280 48),(R u48 Z3280 48)⟩⟩⟩,⟨⟨⟨Z35,Z3524,(R (R Z7727 u52 52) u116 116),Z35⟩,⟨Z1097,(R Z5075 u14 14),Z1097,Z1097⟩,⟨Z1712,Z6473,Z1712,Z1712⟩,⟨Z2829,(R Z7110 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u72 Z332 72),Z3718,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1210,Z5353,Z1210,Z1210⟩,⟨(R u57 Z2080 57),(R Z6714 u68 68),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2945 121),Z7233,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4064,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1385 91),(R (R Z5997 u68 68) u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R (R Z6813 u68 68) u85 85),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R Z3183 u46 46),Z7368,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z883,Z4464,Z883,Z883⟩,⟨Z1531,Z6213,Z1531,Z1531⟩,⟨(R Z2591 u116 116),(R Z6959 u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨(R Z3314 u112 112),(R Z7578 u85 85),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,Z7760,(R u65 Z71 65)⟩,⟨Z1113,(R Z5098 u14 14),Z1113,Z1113⟩,⟨Z1813,Z6534,Z1813,Z1813⟩,⟨Z2856,Z7142,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z417 1),Z3786,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u72 Z1241 72),Z5509,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u110 Z2150 110),(R (R Z6735 u68 68) u85 85),(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u121 Z2977 121),Z7260,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z665,(R Z4140 u14 14),Z665,Z665⟩,⟨(R u27 Z1403 27),Z6057,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2382,(R (R Z6840 u68 68) u104 104),Z2382,Z2382⟩,⟨(R u110 Z3203 110),(R Z7490 u85 85),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z924,Z4568,Z924,Z924⟩,⟨Z1548,Z6250,Z1548,Z1548⟩,⟨Z2700,Z6996,Z2700,Z2700⟩,⟨Z3355,(R Z7604 u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,Z7789,(R u65 Z130 65)⟩,⟨(R Z1145 u85 85),(R Z5151 u14 14),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6593,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2889,Z7172,Z2889,Z2889⟩⟩,⟨⟨(R Z482 u14 14),Z3826,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5749,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2203 108),(R Z6755 u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3074 u52 52),(R (R Z7289 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z724,Z4204,Z724,Z724⟩,⟨Z1456,Z6091,Z1456,Z1456⟩,⟨Z2434,(R (R Z6862 u68 68) u104 104),Z2434,Z2434⟩,⟨Z3259,Z7520,Z3259,Z3259⟩⟩,⟨⟨(R u91 Z967 91),Z4724,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1585 91),Z6358,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2758,(R (R Z7033 u52 52) u116 116),Z2758,Z2758⟩,⟨Z3408,(R (R Z7639 u52 52) u116 116),Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z7688,(R u65 Z22 65)⟩,⟨(R (R Z1038 u68 68) u116 116),(R Z5058 u14 14),(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R Z1653 u80 80),(R Z6429 u85 85),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2800 u102 102),Z7083,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3689,Z7846,(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1184,Z5221,Z1184,Z1184⟩,⟨(R u101 Z1996 101),(R (R Z6676 u52 52) u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2929 57),(R Z7215 u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z531 27),Z3875,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1362 27),(R Z5966 u68 68),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z6796 u68 68),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u121 Z3144 121),Z7344,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z4364,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1513,Z6170,Z1513,Z1513⟩,⟨(R Z2563 u52 52),Z6923,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3291,(R (R Z7562 u52 52) u116 116),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3539,(R Z7733 u104 104),(R u1 Z39 1)⟩,⟨Z1101,(R Z5079 u14 14),Z1101,Z1101⟩,⟨(R Z1737 u38 38),(R (R Z6480 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2834,Z7119,Z2834,Z2834⟩⟩,⟨⟨(R u72 Z336 72),Z3724,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R Z1224 u8 8),Z5427,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u121 Z2106 121),(R Z6720 u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2949 57),Z7238,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4084,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u91 Z1390 91),(R Z6010 u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),(R Z6818 u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3188,(R Z7374 u104 104),Z3188,Z3188⟩⟩,⟨⟨Z894,Z4500,Z894,Z894⟩,⟨Z1535,(R (R Z6220 u52 52) u116 116),Z1535,Z1535⟩,⟨Z2606,(R Z6966 u85 85),Z2606,Z2606⟩,⟨Z3319,(R Z7588 u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R (R Z7764 u52 52) u116 116),(R u1 Z90 1)⟩,⟨Z1132,(R Z5106 u14 14),Z1132,Z1132⟩,⟨Z1819,(R (R Z6556 u52 52) u116 116),Z1819,Z1819⟩,⟨Z2861,(R (R (R Z7148 u52 52) u104 104) u116 116),Z2861,Z2861⟩⟩,⟨⟨(R u65 Z437 65),Z3792,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1245,Z5595,Z1245,Z1245⟩,⟨(R u108 Z2157 108),(R (R Z6740 u68 68) u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2981 121),Z7264,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z670,(R Z4148 u14 14),Z670,Z670⟩,⟨(R u91 Z1423 91),Z6066,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u48 Z2388 48),(R Z6846 u68 68),(R u48 Z2388 48),(R u48 Z2388 48)⟩,⟨Z3219,(R (R (R Z7497 u52 52) u85 85) u116 116),Z3219,Z3219⟩⟩,⟨⟨Z929,Z4584,Z929,Z929⟩,⟨Z1553,Z6274,Z1553,Z1553⟩,⟨(R u37 Z2712 37),(R (R Z7005 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3373,(R (R Z7610 u85 85) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z161,Z3632,Z7794,Z161⟩,⟨Z1151,(R Z5162 u14 14),Z1151,Z1151⟩,⟨(R u101 Z1898 101),(R Z6610 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7178,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z488,Z3835,Z488,Z488⟩,⟨Z1326,Z5778,Z1326,Z1326⟩,⟨Z2214,(R Z6762 u68 68),Z2214,Z2214⟩,⟨(R u108 Z3094 108),(R Z7312 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z728 16),Z4256,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1476,Z6098,Z1476,Z1476⟩,⟨(R u48 (R u16 Z2455 16) 48),(R Z6877 u68 68),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨(R u48 Z3267 48),Z7528,(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩,⟨⟨(R u91 Z980 91),(R Z4905 u14 14),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1592 91),(R Z6370 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2768,Z7041,Z2768,Z2768⟩,⟨Z3415,(R Z7644 u104 104),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3445,(R (R Z7656 u52 52) u116 116),(R u1 Z4 1)⟩,⟨Z995,(R Z4920 u14 14),Z995,Z995⟩,⟨(R u16 Z1609 16),Z6390,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R Z2778 u38 38),Z7050,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z167 u8 8),Z3641,(R Z7810 u104 104),(R Z167 u8 8)⟩,⟨Z1162,(R Z5180 u14 14),Z1162,Z1162⟩,⟨(R u37 Z1959 37),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2915 57),Z7185,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z501,Z3854,Z501,Z501⟩,⟨Z1345,(R Z5874 u68 68),Z1345,Z1345⟩,⟨(R u108 Z2257 108),(R Z6769 u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3111 57),(R Z7323 u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z761,Z4304,Z761,Z761⟩,⟨Z1496,(R Z6118 u85 85),Z1496,Z1496⟩,⟨(R u121 Z2519 121),(R Z6882 u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3273,Z7536,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3512,(R (R Z7701 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z1063,(R Z5065 u14 14),Z1063,Z1063⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6438 u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2806,(R Z7098 u85 85),Z2806,Z2806⟩⟩,⟨⟨Z290,Z3707,Z7852,Z290⟩,⟨(R Z1198 u85 85),Z5314,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2016 48),(R (R Z6693 u52 52) u116 116),(R u48 Z2016 48),(R u48 Z2016 48)⟩,⟨(R u121 Z2934 121),(R Z7222 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z554 91),Z3881,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),(R Z5985 u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2291 37),(R Z6803 u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3167,Z7359,Z3167,Z3167⟩⟩,⟨⟨(R u1 Z836 1),Z4424,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1524 u14 14),Z6190,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2584,Z6947,Z2584,Z2584⟩,⟨Z3299,(R Z7569 u85 85),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,Z7740,(R u1 Z44 1)⟩,⟨Z1106,(R Z5088 u14 14),Z1106,Z1106⟩,⟨Z1762,Z6498,Z1762,Z1762⟩,⟨Z2841,(R (R Z7133 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z3769,(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨Z1232,Z5454,Z1232,Z1232⟩,⟨(R (R Z2139 u44 44) u46 46),(R (R (R Z6727 u52 52) u68 68) u116 116),(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u57 Z2954 57),Z7248,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z640 u14 14),(R Z4126 u14 14),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u27 Z1395 27),(R Z6021 u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2374 110),(R Z6827 u68 68),(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R u110 Z3196 110),Z7391,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z906,Z4536,Z906,Z906⟩,⟨Z1541,Z6230,Z1541,Z1541⟩,⟨Z2636,(R Z6974 u104 104),Z2636,Z2636⟩,⟨Z3327,(R Z7595 u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3599,(R Z7771 u104 104),(R u1 Z101 1)⟩,⟨Z1137,(R Z5128 u14 14),Z1137,Z1137⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6570 u104 104),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2869,Z7164,Z2869,Z2869⟩⟩,⟨⟨Z455,Z3816,Z455,Z455⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5659,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u110 Z2162 110),(R Z6747 u68 68),(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7271 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4172 u14 14),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u91 Z1428 91),Z6082,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,(R Z6853 u68 68),Z2401,Z2401⟩,⟨Z3239,(R Z7504 u104 104),Z3239,Z3239⟩⟩,⟨⟨Z934,Z4636,Z934,Z934⟩,⟨(R u27 Z1565 27),Z6284,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2732 101),(R Z7013 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3382,(R Z7626 u85 85),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3470,(R (R (R Z7663 u52 52) u104 104) u116 116),(R u1 Z9 1)⟩,⟨(R Z1011 u52 52),Z4948,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u16 Z1622 16),(R Z6406 u85 85),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2784,Z7059,Z2784,Z2784⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3651,(R (R (R Z7814 u52 52) u104 104) u116 116),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1168,(R Z5189 u14 14),Z1168,Z1168⟩,⟨(R u37 Z1969 37),(R Z6620 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2921 57),Z7204,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z508,Z3861,Z508,Z508⟩,⟨Z1351,Z5946,Z1351,Z1351⟩,⟨(R u108 Z2264 108),(R (R (R Z6775 u52 52) u68 68) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3124 57),(R Z7330 u85 85),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z770,Z4322,Z770,Z770⟩,⟨Z1501,Z6136,Z1501,Z1501⟩,⟨Z2541,(R (R Z6897 u52 52) u116 116),Z2541,Z2541⟩,⟨Z3277,(R (R (R Z7542 u52 52) u104 104) u116 116),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R (R (R Z7708 u52 52) u104 104) u116 116),(R u65 Z32 65)⟩,⟨Z1068,(R Z5072 u14 14),Z1068,Z1068⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6456,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2815,(R Z7104 u85 85),Z2815,Z2815⟩⟩,⟨⟨(R Z323 u8 8),Z3713,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1205,Z5321,Z1205,Z1205⟩,⟨(R u57 Z2070 57),(R (R Z6700 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2940 121),(R Z7226 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z565,Z3885,Z565,Z565⟩,⟨(R u91 Z1382 91),(R Z5992 u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R (R Z6808 u68 68) u85 85),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3180,Z7365,Z3180,Z3180⟩⟩,⟨⟨(R u65 Z859 65),Z4448,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1528,Z6198,Z1528,Z1528⟩,⟨(R Z2588 u116 116),(R (R Z6955 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3308,(R Z7575 u85 85),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,(R Z7746 u104 104),(R u65 Z68 65)⟩,⟨Z1110,(R Z5092 u14 14),Z1110,Z1110⟩,⟨Z1787,(R (R Z6520 u52 52) u116 116),Z1787,Z1787⟩,⟨Z2853,(R Z7137 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z406,Z3780,Z406,Z406⟩,⟨(R u72 Z1237 72),Z5472,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u108 Z2145 108),(R Z6731 u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2974 121),Z7255,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z647,(R Z4134 u14 14),Z647,Z647⟩,⟨(R u27 Z1399 27),Z6034,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R u110 (R Z2379 u102 102) 110) u112 112),(R (R (R Z6835 u52 52) u68 68) u116 116),(R (R u110 (R Z2379 u102 102) 110) u112 112),(R (R u110 (R Z2379 u102 102) 110) u112 112)⟩,⟨(R u110 Z3200 110),Z7395,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z918,Z4552,Z918,Z918⟩,⟨Z1545,(R Z6244 u85 85),Z1545,Z1545⟩,⟨(R Z2644 u116 116),(R (R Z6988 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3351,(R (R (R Z7601 u52 52) u85 85) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3604,(R Z7775 u104 104),(R u65 Z126 65)⟩,⟨(R Z1142 u85 85),(R Z5137 u14 14),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1881 37),(R (R Z6586 u52 52) u116 116),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2879,(R (R Z7168 u52 52) u116 116),Z2879,Z2879⟩⟩,⟨⟨Z475,Z3823,Z475,Z475⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5721,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2198 108),(R Z6752 u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7286,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4184 u14 14),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1449,(R (R Z6088 u52 52) u116 116),Z1449,Z1449⟩,⟨(R Z2431 u112 112),(R (R (R (R Z6859 u52 52) u68 68) u104 104) u116 116),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3251,Z7511,Z3251,Z3251⟩⟩,⟨⟨(R u27 Z945 27),Z4712,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1572 27),(R Z6349 u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2748 u85 85),Z7028,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3388,(R Z7630 u85 85),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3479,(R (R Z7682 u52 52) u116 116),(R u1 Z18 1)⟩,⟨Z1026,Z4979,Z1026,Z1026⟩,⟨Z1643,(R Z6416 u85 85),Z1643,Z1643⟩,⟨Z2792,Z7065,Z2792,Z2792⟩⟩,⟨⟨Z247,Z3666,(R (R Z7843 u52 52) u116 116),Z247⟩,⟨Z1180,Z5211,Z1180,Z1180⟩,⟨(R u37 Z1973 37),(R Z6628 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2926 57),Z7210,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u27 Z518 27),Z3868,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1356,(R Z5958 u68 68),Z1356,Z1356⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z6793 u68 68) u85 85),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u121 Z3138 121),(R (R Z7339 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4348,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1507,(R (R Z6154 u52 52) u116 116),Z1507,Z1507⟩,⟨Z2560,(R (R Z6913 u52 52) u116 116),Z2560,Z2560⟩,⟨(R u48 Z3281 48),(R (R Z7557 u52 52) u116 116),(R u48 Z3281 48),(R u48 Z3281 48)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R (R Z7728 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z1098,(R Z5076 u14 14),Z1098,Z1098⟩,⟨Z1726,(R (R Z6477 u52 52) u116 116),Z1726,Z1726⟩,⟨Z2830,(R (R Z7114 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u72 Z333 72),Z3719,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1214,Z5363,Z1214,Z1214⟩,⟨(R u121 Z2093 121),(R Z6715 u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2946,(R (R Z7234 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R Z589 u44 44),Z4072,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1387 91),(R (R Z5998 u68 68) u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),(R (R (R (R Z6814 u52 52) u68 68) u85 85) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3184 u46 46),Z7369,(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z885,Z4468,Z885,Z885⟩,⟨Z1532,Z6214,Z1532,Z1532⟩,⟨Z2592,(R Z6961 u85 85),Z2592,Z2592⟩,⟨(R Z3315 u112 112),(R Z7579 u85 85),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3575,Z7761,(R Z87 u68 68)⟩,⟨Z1114,(R Z5099 u14 14),Z1114,Z1114⟩,⟨Z1814,Z6536,Z1814,Z1814⟩,⟨Z2857,Z7143,Z2857,Z2857⟩⟩,⟨⟨(R u1 Z424 1),Z3787,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1242,Z5550,Z1242,Z1242⟩,⟨(R u110 (R u108 Z2154 108) 110),(R Z6736 u68 68),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u121 Z2978 121),(R (R Z7261 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z666,(R Z4142 u14 14),Z666,Z666⟩,⟨(R u27 Z1404 27),Z6059,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u48 Z2383 48),(R Z6843 u68 68),(R u48 Z2383 48),(R u48 Z2383 48)⟩,⟨(R u110 Z3204 110),(R Z7492 u85 85),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z925,Z4572,Z925,Z925⟩,⟨Z1550,Z6254,Z1550,Z1550⟩,⟨(R u37 Z2703 37),(R (R Z6997 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3357,(R (R Z7607 u85 85) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3616,(R (R Z7791 u52 52) u116 116),(R Z139 u68 68)⟩,⟨Z1148,(R Z5156 u14 14),Z1148,Z1148⟩,⟨(R u101 Z1894 101),Z6596,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2894,(R Z7175 u85 85),Z2894,Z2894⟩⟩,⟨⟨Z483,Z3828,Z483,Z483⟩,⟨Z1307,Z5751,Z1307,Z1307⟩,⟨(R u108 Z2205 108),(R (R Z6756 u68 68) u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7290,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z725 16),Z4208,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1457,Z6093,Z1457,Z1457⟩,⟨(R u48 Z2443 48),(R (R (R Z6874 u52 52) u68 68) u116 116),(R u48 Z2443 48),(R u48 Z2443 48)⟩,⟨Z3260,Z7522,Z3260,Z3260⟩⟩,⟨⟨(R u91 Z971 91),Z4728,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1586 91),Z6362,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2760,Z7035,Z2760,Z2760⟩,⟨Z3410,Z7641,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R (R Z7693 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R (R Z1040 u68 68) u116 116),(R Z5059 u14 14),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R Z1655 u80 80),(R Z6430 u85 85),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2802 u102 102),Z7086,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3690,Z7848,(R (R Z272 u14 14) u38 38)⟩,⟨Z1194,Z5235,Z1194,Z1194⟩,⟨(R u101 Z1997 101),Z6678,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2930 121),(R Z7216 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z541 91),Z3876,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1367 27),(R Z5974 u68 68),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z6797 u68 68),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u121 Z3149 121),(R (R Z7349 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z4384,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1515,Z6178,Z1515,Z1515⟩,⟨(R Z2567 u52 52),(R Z6924 u104 104),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3292,(R (R Z7563 u52 52) u116 116),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,Z7736,(R u1 Z40 1)⟩,⟨Z1102,(R Z5082 u14 14),Z1102,Z1102⟩,⟨Z1752,Z6484,Z1752,Z1752⟩,⟨Z2836,(R (R Z7124 u52 52) u116 116),Z2836,Z2836⟩⟩,⟨⟨Z352,Z3735,Z352,Z352⟩,⟨(R Z1225 u8 8),Z5431,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2112,(R Z6721 u68 68),Z2112,Z2112⟩,⟨(R u57 Z2950 57),Z7239,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,⟨(R u91 Z1391 91),(R (R (R Z6013 u52 52) u68 68) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2322 101),(R Z6819 u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u110 Z3192 110),(R Z7375 u104 104),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z896,Z4508,Z896,Z896⟩,⟨Z1536,Z6222,Z1536,Z1536⟩,⟨Z2613,(R (R (R Z6967 u52 52) u85 85) u116 116),Z2613,Z2613⟩,⟨Z3321,(R (R Z7589 u85 85) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R (R Z7765 u52 52) u116 116),(R u1 Z91 1)⟩,⟨Z1133,(R Z5112 u14 14),Z1133,Z1133⟩,⟨Z1822,Z6558,Z1822,Z1822⟩,⟨Z2862,(R Z7149 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z441 65),Z3810,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u72 Z1246 72),Z5596,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2158 108),(R Z6743 u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2982 121),(R Z7267 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z702,(R Z4150 u14 14),Z702,Z702⟩,⟨(R u91 Z1424 91),Z6067,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u48 Z2389 48),(R Z6847 u68 68),(R u48 Z2389 48),(R u48 Z2389 48)⟩,⟨Z3232,(R Z7498 u85 85),Z3232,Z3232⟩⟩,⟨⟨Z930,Z4588,Z930,Z930⟩,⟨(R u27 Z1554 27),(R (R Z6277 u52 52) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2714 37),Z7006,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3375,(R (R Z7611 u85 85) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3633,Z7795,(R Z162 u8 8)⟩,⟨Z1152,(R Z5164 u14 14),Z1152,Z1152⟩,⟨(R u101 Z1899 101),(R Z6612 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2909 u104 104),Z7179,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z491,Z3837,Z491,Z491⟩,⟨Z1329,Z5785,Z1329,Z1329⟩,⟨Z2222,(R Z6763 u68 68),Z2222,Z2222⟩,⟨(R u108 Z3097 108),Z7315,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z729 16),Z4272,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1477,Z6102,Z1477,Z1477⟩,⟨(R u57 Z2490 57),(R (R (R Z6878 u52 52) u68 68) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3268,Z7530,Z3268,Z3268⟩⟩,⟨⟨(R u91 Z982 91),(R Z4906 u14 14),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1596 91),Z6382,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2771,Z7042,Z2771,Z2771⟩,⟨Z3417,Z7647,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,Z7658,(R u1 Z5 1)⟩,⟨Z1001,Z4937,Z1001,Z1001⟩,⟨(R u16 Z1618 16),Z6393,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R Z2779 u38 38),Z7052,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3642,(R Z7811 u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1163,(R Z5181 u14 14),Z1163,Z1163⟩,⟨(R u37 Z1960 37),(R Z6617 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2916 57),Z7187,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z504,Z3858,Z504,Z504⟩,⟨Z1347,Z5918,Z1347,Z1347⟩,⟨(R u108 Z2258 108),(R Z6770 u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3112 57),(R (R Z7324 u85 85) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z764,Z4308,Z764,Z764⟩,⟨(R Z1498 u85 85),Z6126,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2525 121),(R Z6883 u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u48 Z3274 48),Z7537,(R u48 Z3274 48),(R u48 Z3274 48)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3514,Z7702,(R u65 Z28 65)⟩,⟨Z1065,(R Z5067 u14 14),Z1065,Z1065⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6440 u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2807,(R (R Z7099 u85 85) u104 104),Z2807,Z2807⟩⟩,⟨⟨(R Z298 u102 102),Z3708,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1199,Z5315,Z1199,Z1199⟩,⟨(R u48 Z2019 48),(R (R Z6694 u52 52) u116 116),(R u48 Z2019 48),(R u48 Z2019 48)⟩,⟨(R u121 Z2935 121),(R (R (R Z7223 u52 52) u85 85) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z555 91),Z3882,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),(R Z5986 u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2294 37),(R Z6804 u68 68),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3173,Z7360,Z3173,Z3173⟩⟩,⟨⟨(R u1 Z840 1),Z4428,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1525 u14 14),Z6192,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2585,Z6949,Z2585,Z2585⟩,⟨Z3301,(R (R Z7570 u85 85) u104 104),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R Z7743 u104 104),(R u1 Z45 1)⟩,⟨Z1107,(R Z5089 u14 14),Z1107,Z1107⟩,⟨(R Z1763 u102 102),Z6514,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2843,Z7134,Z2843,Z2843⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3774,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u72 Z1233 72),Z5460,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R (R Z2140 u44 44) u46 46),(R Z6728 u68 68),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z2955 57),(R Z7249 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z642 u14 14),(R Z4128 u14 14),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u27 Z1396 27),(R Z6022 u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R u110 (R Z2376 u102 102) 110) u112 112),(R Z6829 u68 68),(R (R u110 (R Z2376 u102 102) 110) u112 112),(R (R u110 (R Z2376 u102 102) 110) u112 112)⟩,⟨Z3197,(R (R Z7392 u52 52) u116 116),Z3197,Z3197⟩⟩,⟨⟨Z908,Z4540,Z908,Z908⟩,⟨Z1542,Z6238,Z1542,Z1542⟩,⟨Z2639,(R (R Z6978 u52 52) u116 116),Z2639,Z2639⟩,⟨Z3339,(R Z7596 u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3601,(R (R (R Z7772 u52 52) u104 104) u116 116),(R u1 Z103 1)⟩,⟨Z1138,(R Z5132 u14 14),Z1138,Z1138⟩,⟨(R u37 Z1878 37),(R Z6572 u104 104),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2873,Z7165,Z2873,Z2873⟩⟩,⟨⟨Z459,Z3817,Z459,Z459⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5671,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,(R Z6748 u68 68),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7283 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4176 u14 14),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u91 Z1429 91),(R (R Z6085 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,(R Z6854 u68 68),Z2427,Z2427⟩,⟨Z3240,(R (R Z7508 u52 52) u116 116),Z3240,Z3240⟩⟩,⟨⟨Z935,Z4680,Z935,Z935⟩,⟨(R u27 Z1566 27),Z6285,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2734 101),(R Z7014 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3384,(R (R (R Z7627 u52 52) u85 85) u116 116),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3471,(R Z7664 u104 104),(R u1 Z10 1)⟩,⟨(R Z1013 u52 52),Z4954,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u16 Z1626 16),(R Z6410 u85 85),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2786,(R Z7060 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3661,(R Z7815 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1170,(R Z5190 u14 14),Z1170,Z1170⟩,⟨(R u37 Z1970 37),(R Z6621 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2923 57),Z7205,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z509,Z3862,Z509,Z509⟩,⟨Z1353,Z5950,Z1353,Z1353⟩,⟨(R u108 Z2265 108),(R Z6776 u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3132 121),Z7333,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4324,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1502,(R Z6138 u104 104),Z1502,Z1502⟩,⟨Z2547,Z6899,Z2547,Z2547⟩,⟨(R u48 Z3278 48),(R Z7543 u104 104),(R u48 Z3278 48),(R u48 Z3278 48)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3521,(R (R Z7723 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z1095,(R Z5073 u14 14),Z1095,Z1095⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6457,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2824,(R Z7106 u85 85),Z2824,Z2824⟩⟩,⟨⟨(R Z324 u8 8),Z3715,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1206,Z5323,Z1206,Z1206⟩,⟨(R u57 Z2074 57),Z6712,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2941 121),Z7229,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4052 u14 14),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1383 91),(R Z5994 u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R (R Z6809 u68 68) u85 85),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R Z3181 u46 46),(R (R Z7366 u52 52) u116 116),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R u65 Z866 65),Z4456,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1529,Z6200,Z1529,Z1529⟩,⟨(R Z2589 u116 116),Z6956,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨(R Z3311 u112 112),(R Z7576 u85 85),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,(R Z7747 u104 104),(R u65 Z69 65)⟩,⟨Z1111,(R Z5093 u14 14),Z1111,Z1111⟩,⟨Z1788,Z6522,Z1788,Z1788⟩,⟨Z2854,Z7140,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z408 1),Z3782,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1238,Z5487,Z1238,Z1238⟩,⟨(R u108 Z2147 108),(R Z6732 u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2975 121),Z7256,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z656,(R Z4136 u14 14),Z656,Z656⟩,⟨(R u27 Z1401 27),Z6045,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 (R Z2380 u102 102) 110),(R Z6837 u68 68),(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,⟨(R u110 Z3201 110),Z7396,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z920,Z4556,Z920,Z920⟩,⟨Z1546,Z6245,Z1546,Z1546⟩,⟨(R Z2645 u116 116),Z6990,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3352,(R Z7602 u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R (R Z7787 u52 52) u116 116),(R u65 Z127 65)⟩,⟨(R Z1143 u85 85),(R Z5144 u14 14),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1882 37),(R (R Z6588 u52 52) u116 116),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2881 u52 52),(R (R Z7169 u52 52) u116 116),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R Z480 u14 14),Z3824,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5722,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2200 108),(R Z6753 u68 68),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3052,(R (R Z7287 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u110 Z717 110),(R Z4188 u14 14),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1450,Z6089,Z1450,Z1450⟩,⟨(R Z2432 u112 112),(R (R Z6860 u68 68) u104 104),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3257,Z7513,Z3257,Z3257⟩⟩,⟨⟨(R u27 Z951 27),Z4716,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u91 Z1580 91),(R Z6350 u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2753,(R (R Z7031 u52 52) u116 116),Z2753,Z2753⟩,⟨Z3390,(R Z7631 u85 85),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R (R Z7683 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R Z1036 u68 68),Z4991,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1647,(R (R Z6417 u85 85) u104 104),Z1647,Z1647⟩,⟨Z2794,Z7066,Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3668,(R (R Z7844 u52 52) u116 116),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1182,Z5214,Z1182,Z1182⟩,⟨(R u37 Z1974 37),(R (R Z6673 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2927 57),(R (R Z7211 u52 52) u116 116),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u27 Z522 27),Z3873,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1357,(R Z5962 u68 68),Z1357,Z1357⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z6794 u68 68),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u121 Z3142 121),Z7341,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4356,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1509,(R (R Z6155 u52 52) u116 116),Z1509,Z1509⟩,⟨Z2561,Z6921,Z2561,Z2561⟩,⟨(R u48 Z3283 48),Z7558,(R u48 Z3283 48),(R u48 Z3283 48)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,(R (R Z7729 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z1099,(R Z5077 u14 14),Z1099,Z1099⟩,⟨(R Z1734 u38 38),(R (R Z6478 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2831,Z7115,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z334 72),Z3721,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1219,Z5369,Z1219,Z1219⟩,⟨(R u121 Z2096 121),(R Z6717 u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2947 57),Z7236,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4076,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1388 91),(R (R Z5999 u68 68) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),(R (R Z6815 u68 68) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3186,(R Z7372 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z887,Z4472,Z887,Z887⟩,⟨Z1533,Z6216,Z1533,Z1533⟩,⟨(R Z2593 u116 116),(R Z6962 u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨(R Z3316 u112 112),(R (R (R Z7584 u52 52) u85 85) u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨Z88,Z3578,Z7762,Z88⟩,⟨Z1115,(R Z5100 u14 14),Z1115,Z1115⟩,⟨Z1817,Z6550,Z1817,Z1817⟩,⟨Z2858,Z7144,Z2858,Z2858⟩⟩,⟨⟨Z429,Z3789,Z429,Z429⟩,⟨(R u72 Z1243 72),Z5587,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u110 (R u108 Z2155 108) 110),(R Z6737 u68 68),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u121 Z2979 121),Z7262,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z668,(R Z4144 u14 14),Z668,Z668⟩,⟨(R u91 Z1421 91),Z6062,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u48 Z2386 48),(R (R (R Z6844 u52 52) u68 68) u116 116),(R u48 Z2386 48),(R u48 Z2386 48)⟩,⟨Z3206,(R (R Z7493 u85 85) u104 104),Z3206,Z3206⟩⟩,⟨⟨Z926,Z4576,Z926,Z926⟩,⟨Z1551,(R Z6262 u104 104),Z1551,Z1551⟩,⟨(R u37 Z2706 37),(R Z7001 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3359,(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z149,Z3619,(R (R Z7792 u52 52) u116 116),Z149⟩,⟨Z1149,(R Z5159 u14 14),Z1149,Z1149⟩,⟨(R u101 Z1895 101),Z6598,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2900,Z7176,Z2900,Z2900⟩⟩,⟨⟨(R Z484 u14 14),Z3830,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1319,Z5760,Z1319,Z1319⟩,⟨Z2207,(R (R (R Z6760 u52 52) u68 68) u116 116),Z2207,Z2207⟩,⟨(R (R Z3077 u44 44) u52 52),Z7292,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z726 16),Z4212,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1469,Z6094,Z1469,Z1469⟩,⟨(R u48 (R u16 Z2444 16) 48),(R Z6875 u68 68),(R u48 (R u16 Z2444 16) 48),(R u48 (R u16 Z2444 16) 48)⟩,⟨Z3262,(R Z7523 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u91 Z977 91),Z4732,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1590 91),Z6366,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2764,Z7037,Z2764,Z2764⟩,⟨Z3412,Z7642,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3508,Z7695,(R u65 Z24 65)⟩,⟨(R (R Z1041 u68 68) u116 116),(R Z5060 u14 14),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R Z1656 u80 80),(R (R (R Z6433 u52 52) u85 85) u116 116),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2803 u102 102),(R Z7087 u104 104),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u72 Z284 72),Z3691,(R (R Z7849 u52 52) u116 116),(R u72 Z284 72)⟩,⟨(R Z1195 u85 85),Z5236,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1998 101),Z6682,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2931 121),(R Z7217 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z544 91),Z3878,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1368 27),(R (R Z5977 u68 68) u85 85),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2276,(R (R Z6798 u68 68) u104 104),Z2276,Z2276⟩,⟨(R u121 Z3150 121),Z7353,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),Z4400,(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1518,(R Z6182 u85 85),Z1518,Z1518⟩,⟨Z2573,(R (R Z6928 u52 52) u116 116),Z2573,Z2573⟩,⟨Z3294,Z7564,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R (R Z7737 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z1103,(R Z5084 u14 14),Z1103,Z1103⟩,⟨(R Z1759 u102 102),Z6489,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2837,Z7126,Z2837,Z2837⟩⟩,⟨⟨(R u72 Z382 72),Z3741,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1227 u8 8),Z5432,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2117,(R Z6722 u68 68),Z2117,Z2117⟩,⟨(R u57 Z2951 57),(R (R Z7244 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z634,Z4116,Z634,Z634⟩,⟨(R u91 Z1392 91),(R (R (R Z6014 u52 52) u68 68) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 Z2361 110),(R Z6824 u68 68),(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨Z3193,(R Z7376 u104 104),Z3193,Z3193⟩⟩,⟨⟨Z898,Z4516,Z898,Z898⟩,⟨Z1538,Z6224,Z1538,Z1538⟩,⟨(R Z2616 u52 52),(R Z6968 u85 85),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3322,(R Z7592 u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,Z7766,(R u1 Z92 1)⟩,⟨Z1134,(R Z5114 u14 14),Z1134,Z1134⟩,⟨Z1825,Z6560,Z1825,Z1825⟩,⟨Z2863,(R Z7150 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z443 65),Z3811,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u72 Z1247 72),Z5600,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2159 108),(R (R (R Z6744 u52 52) u68 68) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z703,(R Z4152 u14 14),Z703,Z703⟩,⟨(R u91 Z1425 91),Z6068,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u48 Z2390 48),(R (R Z6848 u68 68) u104 104),(R u48 Z2390 48),(R u48 Z2390 48)⟩,⟨Z3233,(R Z7499 u85 85),Z3233,Z3233⟩⟩,⟨⟨Z931,Z4608,Z931,Z931⟩,⟨(R u27 Z1558 27),(R (R Z6278 u52 52) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2716 37),Z7007,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3376,(R (R (R Z7623 u52 52) u85 85) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3635,Z7796,(R Z163 u8 8)⟩,⟨Z1158,(R Z5169 u14 14),Z1158,Z1158⟩,⟨(R u101 Z1901 101),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7180 u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z497,Z3839,Z497,Z497⟩,⟨Z1330,Z5787,Z1330,Z1330⟩,⟨(R u108 Z2251 108),(R Z6765 u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3100 u116 116),(R (R Z7316 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 Z732 16),Z4276,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1483,Z6106,Z1483,Z1483⟩,⟨(R u57 Z2503 57),(R (R (R Z6879 u52 52) u68 68) u116 116),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3269,(R Z7531 u104 104),Z3269,Z3269⟩⟩,⟨⟨Z985,(R Z4909 u14 14),Z985,Z985⟩,⟨(R u91 Z1597 91),(R (R Z6385 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2774 u38 38),Z7044,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3434,(R (R Z7648 u52 52) u116 116),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3447,Z7659,(R u1 Z6 1)⟩,⟨Z1003,Z4938,Z1003,Z1003⟩,⟨(R u16 Z1620 16),(R Z6401 u85 85),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2780,(R Z7055 u85 85),Z2780,Z2780⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3644,(R (R (R Z7812 u52 52) u104 104) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1164,(R Z5184 u14 14),Z1164,Z1164⟩,⟨(R u37 Z1961 37),(R Z6618 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2917 57),(R Z7202 u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z506,Z3859,Z506,Z506⟩,⟨Z1348,(R Z5922 u104 104),Z1348,Z1348⟩,⟨(R u108 Z2259 108),(R (R Z6771 u68 68) u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3117 57),(R Z7327 u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z765,Z4316,Z765,Z765⟩,⟨(R Z1499 u85 85),Z6128,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2529 121),Z6892,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3275,Z7538,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3515,Z7703,(R u65 Z30 65)⟩,⟨Z1066,(R Z5069 u14 14),Z1066,Z1066⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6445 u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2811,(R Z7102 u85 85),Z2811,Z2811⟩⟩,⟨⟨Z300,Z3710,Z300,Z300⟩,⟨Z1201,Z5316,Z1201,Z1201⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6696 u52 52) u116 116),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2938 121),(R Z7224 u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z557 91),Z3883,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),(R Z5988 u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2296 37),(R (R Z6806 u68 68) u85 85),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3176,Z7361,Z3176,Z3176⟩⟩,⟨⟨(R u1 Z842 1),Z4432,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R Z1526 u14 14),Z6194,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2586,Z6950,Z2586,Z2586⟩,⟨Z3303,(R Z7573 u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R (R (R Z7744 u52 52) u104 104) u116 116),(R u65 Z66 65)⟩,⟨Z1108,(R Z5090 u14 14),Z1108,Z1108⟩,⟨Z1765,(R (R Z6517 u52 52) u116 116),Z1765,Z1765⟩,⟨Z2847,Z7135,Z2847,Z2847⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z3775,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨(R u72 Z1235 72),Z5461,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R Z2143 u44 44) u46 46),(R Z6729 u68 68),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u57 Z2956 57),(R (R Z7253 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z643 u14 14),(R Z4130 u14 14),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u27 Z1397 27),(R Z6026 u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R u110 (R Z2377 u102 102) 110) u112 112),(R Z6830 u68 68),(R (R u110 (R Z2377 u102 102) 110) u112 112),(R (R u110 (R Z2377 u102 102) 110) u112 112)⟩,⟨(R u110 Z3198 110),(R (R Z7393 u52 52) u116 116),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z913,Z4544,Z913,Z913⟩,⟨Z1543,(R Z6241 u85 85),Z1543,Z1543⟩,⟨(R Z2641 u116 116),Z6979,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3341,(R (R Z7597 u85 85) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z113,Z3602,(R Z7773 u104 104),Z113⟩,⟨Z1140,(R Z5134 u14 14),Z1140,Z1140⟩,⟨(R u37 Z1879 37),Z6582,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2874,Z7166,Z2874,Z2874⟩⟩,⟨⟨Z469,Z3818,Z469,Z469⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5714,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2193 u44 44),(R Z6750 u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7284,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z714,(R Z4178 u14 14),Z714,Z714⟩,⟨(R u91 Z1430 91),(R (R Z6086 u52 52) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2429 u112 112),(R Z6855 u68 68),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3245,Z7509,Z3245,Z3245⟩⟩,⟨⟨Z936,Z4688,Z936,Z936⟩,⟨(R u27 Z1570 27),Z6286,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2738 101),(R Z7015 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3385,(R (R (R Z7628 u52 52) u85 85) u116 116),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R (R Z7678 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R Z1014 u52 52),Z4955,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1628,(R Z6413 u85 85),Z1628,Z1628⟩,⟨Z2788,Z7063,Z2788,Z2788⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3663,(R Z7816 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1173,(R Z5191 u14 14),Z1173,Z1173⟩,⟨(R u37 Z1971 37),(R Z6624 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2924 57),Z7206,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z510,Z3864,Z510,Z510⟩,⟨Z1354,(R Z5954 u68 68),Z1354,Z1354⟩,⟨(R u108 Z2269 108),(R Z6777 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3136 121),Z7334,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4328,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1504,(R Z6140 u104 104),Z1504,Z1504⟩,⟨Z2551,(R Z6904 u85 85),Z2551,Z2551⟩,⟨Z3279,(R Z7544 u104 104),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,Z7724,(R u65 Z34 65)⟩,⟨Z1096,(R Z5074 u14 14),Z1096,Z1096⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6460,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2827,Z7108,Z2827,Z2827⟩⟩,⟨⟨(R u72 Z331 72),Z3716,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1208,Z5348,Z1208,Z1208⟩,⟨(R u57 Z2076 57),(R Z6713 u68 68),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2943 121),(R Z7230 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4056,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1384 91),(R Z5996 u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R (R (R Z6810 u68 68) u85 85) u104 104),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R Z3182 u46 46),Z7367,(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨(R Z878 u85 85),Z4460,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1530,(R Z6203 u104 104),Z1530,Z1530⟩,⟨(R Z2590 u116 116),Z6957,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨(R Z3313 u112 112),(R Z7577 u85 85),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R (R Z7759 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z1112,(R Z5096 u14 14),Z1112,Z1112⟩,⟨Z1812,Z6525,Z1812,Z1812⟩,⟨Z2855,(R (R Z7141 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z411 1),Z3784,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u72 Z1239 72),Z5495,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u110 Z2148 110),(R Z6734 u68 68),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u121 Z2976 121),(R Z7257 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z660,(R Z4138 u14 14),Z660,Z660⟩,⟨(R u27 Z1402 27),Z6047,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u110 (R Z2381 u102 102) 110) u112 112),(R Z6839 u68 68),(R (R u110 (R Z2381 u102 102) 110) u112 112),(R (R u110 (R Z2381 u102 102) 110) u112 112)⟩,⟨Z3202,(R Z7489 u85 85),Z3202,Z3202⟩⟩,⟨⟨Z922,Z4560,Z922,Z922⟩,⟨Z1547,Z6249,Z1547,Z1547⟩,⟨Z2646,Z6992,Z2646,Z2646⟩,⟨Z3353,(R Z7603 u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,Z7788,(R u65 Z129 65)⟩,⟨(R Z1144 u85 85),(R Z5146 u14 14),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1885 37),Z6590,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2887,Z7170,Z2887,Z2887⟩⟩,⟨⟨(R Z481 u14 14),Z3825,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5747,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2201 108),(R Z6754 u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7288 u52 52) u116 116),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z718 u80 80),Z4196,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1455,Z6090,Z1455,Z1455⟩,⟨(R Z2433 u112 112),(R (R Z6861 u68 68) u104 104),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3258,(R (R Z7518 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u27 Z954 27),Z4720,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1584 91),Z6357,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2754,(R (R Z7032 u52 52) u116 116),Z2754,Z2754⟩,⟨Z3403,(R Z7632 u85 85),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R (R Z7684 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R Z1037 u116 116),Z5020,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1650,(R (R Z6420 u85 85) u104 104),Z1650,Z1650⟩,⟨Z2797,Z7067,Z2797,Z2797⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3670,(R (R Z7845 u52 52) u116 116),(R (R Z270 u8 8) u38 38)⟩,⟨Z1183,Z5218,Z1183,Z1183⟩,⟨(R u101 Z1995 101),(R (R Z6674 u52 52) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2928 57),Z7212,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u27 Z528 27),Z3874,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1358,(R Z5965 u68 68),Z1358,Z1358⟩,⟨(R u108 Z2273 108),(R Z6795 u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3143 121),Z7342,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4360,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1511,Z6169,Z1511,Z1511⟩,⟨(R Z2562 u52 52),Z6922,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨(R u48 Z3284 48),(R (R Z7561 u52 52) u116 116),(R u48 Z3284 48),(R u48 Z3284 48)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3538,Z7730,(R u1 Z38 1)⟩,⟨Z1100,(R Z5078 u14 14),Z1100,Z1100⟩,⟨(R Z1735 u38 38),(R (R Z6479 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2833,Z7118,Z2833,Z2833⟩⟩,⟨⟨(R u72 Z335 72),Z3722,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1222 u8 8),Z5381,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2102 121),(R (R Z6718 u68 68) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2948 57),Z7237,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4080,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1389 91),(R (R Z6000 u68 68) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2317 101),(R (R Z6816 u68 68) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u110 Z3187 110),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨Z890,Z4476,Z890,Z890⟩,⟨Z1534,(R (R Z6218 u52 52) u116 116),Z1534,Z1534⟩,⟨Z2594,(R (R Z6963 u85 85) u104 104),Z2594,Z2594⟩,⟨Z3317,(R Z7586 u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R (R Z7763 u52 52) u116 116),(R u1 Z89 1)⟩,⟨Z1116,(R Z5105 u14 14),Z1116,Z1116⟩,⟨Z1818,(R (R Z6554 u52 52) u116 116),Z1818,Z1818⟩,⟨Z2859,(R Z7147 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3791,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u72 Z1244 72),Z5594,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z6739 u68 68),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 Z2980 121),Z7263,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z669,(R Z4146 u14 14),Z669,Z669⟩,⟨(R u91 Z1422 91),Z6065,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u48 Z2387 48),(R Z6845 u68 68),(R u48 Z2387 48),(R u48 Z2387 48)⟩,⟨Z3211,(R Z7496 u85 85),Z3211,Z3211⟩⟩,⟨⟨Z927,Z4580,Z927,Z927⟩,⟨Z1552,Z6273,Z1552,Z1552⟩,⟨(R u37 Z2710 37),Z7004,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3372,(R (R Z7609 u85 85) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z150,Z3620,(R (R Z7793 u52 52) u116 116),Z150⟩,⟨Z1150,(R Z5161 u14 14),Z1150,Z1150⟩,⟨(R u101 Z1896 101),Z6600,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7177,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z485 u14 14),Z3833,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1324,Z5767,Z1324,Z1324⟩,⟨Z2209,(R Z6761 u68 68),Z2209,Z2209⟩,⟨(R u108 Z3090 108),(R Z7307 u85 85),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 Z727 16),Z4216,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1470,Z6095,Z1470,Z1470⟩,⟨(R u48 (R u16 Z2445 16) 48),(R Z6876 u68 68),(R u48 (R u16 Z2445 16) 48),(R u48 (R u16 Z2445 16) 48)⟩,⟨Z3264,(R (R Z7527 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u91 Z979 91),(R Z4904 u14 14),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1591 91),(R Z6369 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2766,(R Z7040 u85 85),Z2766,Z2766⟩,⟨Z3413,Z7643,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3509,(R Z7697 u104 104),(R u65 Z25 65)⟩,⟨Z1044,(R Z5061 u14 14),Z1044,Z1044⟩,⟨(R Z1657 u80 80),(R (R (R Z6434 u52 52) u85 85) u116 116),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2804 u102 102),(R (R Z7091 u52 52) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u72 Z285 72),Z3694,(R (R Z7850 u52 52) u116 116),(R u72 Z285 72)⟩,⟨(R Z1196 u85 85),Z5247,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1999 101),(R (R Z6690 u52 52) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2932 121),(R Z7218 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z548 91),Z3879,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1369 27),(R (R Z5978 u68 68) u85 85),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u37 Z2287 37),(R Z6801 u68 68),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3155,(R Z7354 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4412,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R Z1521 u14 14),Z6185,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2574,Z6929,Z2574,Z2574⟩,⟨Z3295,Z7565,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,Z7738,(R u1 Z42 1)⟩,⟨Z1104,(R Z5085 u14 14),Z1104,Z1104⟩,⟨(R Z1760 u102 102),Z6494,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2839,Z7128,Z2839,Z2839⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z3756,(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1229,Z5443,Z1229,Z1229⟩,⟨Z2126,(R (R Z6723 u68 68) u104 104),Z2126,Z2126⟩,⟨(R u57 Z2952 57),Z7245,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z637,(R Z4123 u14 14),Z637,Z637⟩,⟨(R u91 Z1393 91),(R (R (R Z6016 u52 52) u68 68) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 Z2362 110),(R (R (R Z6825 u52 52) u68 68) u116 116),(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨(R u110 Z3194 110),(R (R Z7388 u52 52) u116 116),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z901,Z4520,Z901,Z901⟩,⟨Z1539,Z6225,Z1539,Z1539⟩,⟨(R Z2618 u52 52),(R Z6969 u85 85),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3325,(R (R (R Z7593 u52 52) u85 85) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,Z7767,(R u1 Z99 1)⟩,⟨Z1135,(R Z5116 u14 14),Z1135,Z1135⟩,⟨Z1831,Z6562,Z1831,Z1831⟩,⟨Z2867,(R Z7151 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z447 65),Z3813,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1249,Z5607,Z1249,Z1249⟩,⟨(R u110 Z2160 110),(R Z6745 u68 68),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7269 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4154 u14 14),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u91 Z1426 91),(R Z6070 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u48 Z2392 48),(R Z6851 u68 68),(R u48 Z2392 48),(R u48 Z2392 48)⟩,⟨Z3234,(R Z7500 u85 85),Z3234,Z3234⟩⟩,⟨⟨Z932,Z4616,Z932,Z932⟩,⟨(R u27 Z1560 27),(R (R Z6280 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2719 37),(R Z7011 u104 104),(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3378,(R Z7624 u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3637,(R (R (R Z7808 u52 52) u104 104) u116 116),(R Z164 u8 8)⟩,⟨Z1160,(R Z5171 u14 14),Z1160,Z1160⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R (R Z6614 u52 52) u104 104) u116 116),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7183,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z498,Z3840,Z498,Z498⟩,⟨Z1331,Z5788,Z1331,Z1331⟩,⟨(R u108 Z2252 108),(R (R Z6766 u68 68) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3105,(R Z7320 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z733 16),Z4280,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R Z1494 u85 85),Z6108,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2511,(R (R (R Z6880 u52 52) u68 68) u116 116),Z2511,Z2511⟩,⟨(R u48 Z3270 48),Z7534,(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩,⟨⟨Z989,(R Z4910 u14 14),Z989,Z989⟩,⟨(R u91 Z1598 91),(R (R Z6386 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2776 u38 38),(R Z7045 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3441,Z7649,Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32992 ok32992)
