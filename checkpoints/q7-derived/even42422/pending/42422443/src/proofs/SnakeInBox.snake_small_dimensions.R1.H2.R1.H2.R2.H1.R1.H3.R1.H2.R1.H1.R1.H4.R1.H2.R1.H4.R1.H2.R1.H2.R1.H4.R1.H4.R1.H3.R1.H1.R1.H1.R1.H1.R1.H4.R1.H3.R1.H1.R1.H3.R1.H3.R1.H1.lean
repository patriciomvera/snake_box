import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s27346 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008905281906409524) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 999897533902471194) (lf 92919941079177) (lf 92919941079177)) (node (lf 128657491869834) (lf 17180917774) (lf 128657491869834) (lf 128657491869834)) (lf 16980549861)) (node (node (lf 25840603750407) (lf 837765198671986734) (lf 25840603750407) (lf 25840603750407)) (node (lf 130853696299174) (lf 8190984947447971807240) (lf 130853696299174) (lf 130853696299174)) (node (lf 12691900407449786155032) (lf 738678305187987488) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 2089087)) (node (node (lf 101715094446217) (lf 9297996777246626889772) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361316282518) (lf 140746616209416) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010313297) (lf 11811815472) (lf 70925010313297) (lf 70925010313297)) (lf 3293455)) (node (node (lf 999887088878043286) (lf 846751500763291656) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12953575583) (lf 130851279847436) (lf 12953575583) (lf 12953575583)) (node (lf 1080994218402152620) (lf 130856782774366) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3277149))) (node (node (node (lf 1204359) (lf 711654513232298008) (lf 1204359) (lf 1204359)) (node (lf 1342130966965354530) (lf 98417297195044) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6510223439) (lf 8707655917696434176020) (lf 6510223439) (lf 6510223439)) (lf 1153058410315284664)) (node (node (lf 10403094675) (lf 1080981568782991446) (lf 10403094675) (lf 10403094675)) (node (lf 11879702701) (lf 5903624711100845686792) (lf 11879702701) (lf 11879702701)) (node (lf 68725987057749) (lf 10738073632) (lf 68725987057749) (lf 68725987057749)) (lf 70927023841393)) (node (node (lf 102815008776339) (lf 8855301942174068244526) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 6493947545257412608012) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 8707755018878469062716) (lf 6913040483) (lf 6913040483)) (lf 3277089)) (node (node (lf 15100813469) (lf 806234502648332300) (lf 15100813469) (lf 15100813469)) (node (lf 96718788228421268288241696) (lf 792721498568917006) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9372026984762366017710) (lf 3309935))) (node (node (node (lf 1122437) (lf 6641611576436974796824) (lf 1122437) (lf 1122437)) (node (lf 33538393350157) (lf 990900781685899334) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916693) (lf 87971265249306) (lf 14295916693) (lf 14295916693)) (lf 9372081034554964132026)) (node (node (lf 117108525670547) (lf 7084387480700872769566) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466531) (lf 720650712538939400) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 7305757420083579682852) (lf 1826911) (lf 1826911)) (lf 70926621089857)) (node (node (lf 88521223348365) (lf 9298239979323086733370) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860085) (lf 8707601870102859120652) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008066820260004) (lf 8707854103567829532742) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3309873)) (node (node (lf 88255274414894044026257412) (lf 1153019920293822476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9445602263833815416992) (lf 96762392346638) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 13577380161132323242032) (lf 3383707))) (node (node (node (lf 13355901063) (lf 864778000343236638) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884109) (lf 999920075568562268) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167513) (lf 8117459189826991996954) (lf 5839167513) (lf 5839167513)) (lf 141304224719085)) (node (node (lf 14429642899) (lf 9150548923247225389096) (lf 14429642899) (lf 14429642899)) (node (lf 516135) (lf 891787498379329544) (lf 516135) (lf 516135)) (node (lf 9371954918370892693662) (lf 8707854084876131860516) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293443)) (node (node (lf 1302559) (lf 9298240000213807661152) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 8707754992490189996044) (lf 139100905971885) (lf 139100905971885)) (node (lf 16846282987) (lf 1071978764487606352) (lf 16846282987) (lf 16846282987)) (lf 3162443)) (node (node (lf 8412526037914533249156) (lf 129754385448974) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575865442438) (lf 120952453726222) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 2023651) (lf 774706006654812190)))) (node (node (node (node (lf 155655) (lf 1135012668542779456) (lf 155655) (lf 155655)) (node (lf 6789194545579406164104) (lf 806234503990509600) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449747535) (lf 720657309608706068) (lf 7449747535) (lf 7449747535)) (lf 16443547829)) (node (node (lf 1216014783430770703) (lf 837768497206870068) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1450033) (lf 666607512983814152) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 7305703374689027883040) (lf 6376087579) (lf 6376087579)) (lf 141304358985967)) (node (node (lf 828750302635278484) (lf 9150539918246993887276) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639541) (lf 846753699786244108) (lf 8120639541) (lf 8120639541)) (node (lf 6510223393) (lf 8707854091473201627184) (lf 6510223393) (lf 6510223393)) (lf 3227925)) (node (node (lf 999903581552459926) (lf 74774777298952) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325179) (lf 792714901499052046) (lf 17114325179) (lf 17114325179)) (node (lf 1957999) (lf 140753327095916) (lf 1957999) (lf 1957999)) (lf 3211615))) (node (node (node (lf 1335443) (lf 864776900563173400) (lf 1335443) (lf 1335443)) (node (lf 4094042157) (lf 1062947929356861476) (lf 4094042157) (lf 4094042157)) (node (lf 102157552558725185994768402) (lf 108861583835156) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8523849851)) (node (node (lf 7748434236364146507923) (lf 1135030261869674592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 8191020976244990836744) (lf 16174686381) (lf 16174686381)) (node (lf 1567320846287716436) (lf 8781641058972081029152) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 70927023808609)) (node (node (lf 8043618171440365453450) (lf 7084387492795500675124) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001528627387) (lf 84671790792716) (lf 138001528627387) (lf 138001528627387)) (node (lf 15504007331) (lf 8781641074365243818044) (lf 15504007331) (lf 15504007331)) (lf 3227941)) (node (node (lf 8265006124671624773784) (lf 891789696731340812) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744801) (lf 999887084514967566) (lf 141300197744801) (lf 141300197744801)) (lf 9372022478413690945710) (lf 3424627))) (node (node (node (lf 11074183301) (lf 8264952076524132401176) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723173) (lf 1062958375723958342) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443416725) (lf 8191093043734633545754) (lf 16443416725) (lf 16443416725)) (lf 70926889492541)) (node (node (lf 117110136316053) (lf 8264916056523206393896) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 6936714436824497684488) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 105784551419033653416149022) (lf 8117459195324550135844) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002305)) (node (node (lf 121506840682637) (lf 9298167925027583557696) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311917) (lf 8117360102938608271372) (lf 68723839311917) (lf 68723839311917)) (node (lf 131407143297191) (lf 8781650087062056714310) (lf 131407143297191) (lf 131407143297191)) (lf 3424565)) (node (node (lf 99517413499043) (lf 98417296834574) (lf 99517413499043) (lf 99517413499043)) (node (lf 1867988) (lf 1062946276330831886) (lf 1867988) (lf 1867988)) (lf 141303419347121) (lf 711652313336627224))) (node (node (node (lf 10268778631) (lf 837761900137103400) (lf 10268778631) (lf 10268778631)) (node (lf 1062952877965025420) (lf 1062971569863491678) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 991319) (lf 999883785980477466) (lf 991319) (lf 991319)) (lf 141304224653501)) (node (node (lf 7895918115861830975622) (lf 9371954888128416448552) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515687) (lf 9127460872) (lf 1515687) (lf 1515687)) (node (lf 53332690051153) (lf 130852890460196) (lf 53332690051153) (lf 53332690051153)) (lf 3211529)) (node (node (lf 34636831121423) (lf 9372081019704308629600) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298023808194401632412) (lf 999876089399083020) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 68727060930605) (lf 17180917840) (lf 68727060930605) (lf 68727060930605)) (lf 3342667)) (node (node (lf 6912548903) (lf 846775146168942612) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 130849266335758) (lf 745551) (lf 745551)) (lf 2056403) (lf 837756396606275614)))) (node (node (node (node (lf 548883) (lf 1135030260728823904) (lf 548883) (lf 548883)) (node (lf 828759099802157192) (lf 98417028759584) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5302181903) (lf 7305649324896429572116) (lf 5302181903) (lf 5302181903)) (lf 974951)) (node (node (lf 11879587977) (lf 864793393506025530) (lf 11879587977) (lf 11879587977)) (node (lf 62125695688745) (lf 846751500762988552) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832853147) (lf 96767761055776) (lf 14832853147) (lf 14832853147)) (lf 140203773386943)) (node (node (lf 1269787) (lf 9371954890327439704108) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 999876089398542348) (lf 12953526453) (lf 12953526453)) (node (lf 123710025212065) (lf 8781650074967428808752) (lf 123710025212065) (lf 123710025212065)) (lf 3244315)) (node (node (lf 1297089473536073758) (lf 12013600776) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 9371810785588751483038) (lf 999880487445102606) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 110621361578709332567834702) (lf 3457383))) (node (node (node (lf 1409359877) (lf 6420241640352802766872) (lf 1409359877) (lf 1409359877)) (node (lf 3020201997) (lf 96765009854512) (lf 3020201997) (lf 3020201997)) (node (lf 14698602707) (lf 990873288056635412) (lf 14698602707) (lf 14698602707)) (lf 16980599019)) (node (node (lf 10182836929063844724740) (lf 1144050655263965304) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8855301943827497320616) (lf 6051225685288554807304) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 123709890928797) (lf 130852622024736) (lf 123709890928797) (lf 123709890928797)) (lf 70927023611969)) (node (node (lf 103914654638235) (lf 8265006135112823734324) (lf 103914654638235) (lf 103914654638235)) (node (lf 9224227824150620029082) (lf 8191075021639542636556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930162520101) (lf 140750105870396) (lf 59930162520101) (lf 59930162520101)) (lf 3162411)) (node (node (lf 15235063971) (lf 1112510063635562508) (lf 15235063971) (lf 15235063971)) (node (lf 141300197728433) (lf 891802890870751246) (lf 141300197728433) (lf 141300197728433)) (lf 62129856946225) (lf 3473785))) (node (node (node (lf 1006706695) (lf 9150548914451132366872) (lf 1006706695) (lf 1006706695)) (node (lf 97318390243469) (lf 122057803939920) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631495) (lf 792718202181648410) (lf 122609976631495) (lf 122609976631495)) (lf 114852675792889672658419772)) (node (node (lf 7822230220957885309074) (lf 8264952085320225423400) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 8707601867903835865096) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025097375) (lf 8781541981979301953572) (lf 123710025097375) (lf 123710025097375)) (lf 9482770506747171700928)) (node (node (lf 121508719730837) (lf 9372026958916594040896) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472891) (lf 8781442889593360089100) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449976939) (lf 8781713137456840015942) (lf 7449976939) (lf 7449976939)) (lf 3473719)) (node (node (lf 125906229469349) (lf 5369126926) (lf 125906229469349) (lf 125906229469349)) (node (lf 15302557828) (lf 12616957966) (lf 15302557828) (lf 15302557828)) (lf 140753663525040) (lf 94568469520428))) (node (node (node (lf 1269899) (lf 810742501396086828) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 16577822828) (lf 7449485359) (lf 7449485359)) (node (lf 6510256153) (lf 1153006175592775706) (lf 6510256153) (lf 6510256153)) (lf 139104664395965)) (node (node (lf 2214797333) (lf 7084333445201925619756) (lf 2214797333) (lf 2214797333)) (node (lf 1466535) (lf 8191345235418162102280) (lf 1466535) (lf 1466535)) (node (lf 8657838175) (lf 891809488611885104) (lf 8657838175) (lf 8657838175)) (lf 3244301)) (node (node (lf 86441664369572614550765582) (lf 9372081032898448162936) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592303) (lf 1152998479011381260) (lf 4362592303) (lf 4362592303)) (node (lf 13429788191944845590572) (lf 8781650099156684619868) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260753)) (node (node (lf 15503532199) (lf 1062947928283119636) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 1062970465587003406) (lf 876635) (lf 876635)) (lf 1728691) (lf 783718703467708456)))) (node (node (node (node (lf 1138821) (lf 1135039056821846128) (lf 1138821) (lf 1138821)) (node (lf 7181131823) (lf 806241101328810020) (lf 7181131823) (lf 7181131823)) (node (lf 14966972615) (lf 7305703368091958116372) (lf 14966972615) (lf 14966972615)) (lf 2023639)) (node (node (lf 11812470920) (lf 1008911880117026880) (lf 11812470920) (lf 11812470920)) (node (lf 62126769446953) (lf 9126920200) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698569883) (lf 891800692518862880) (lf 14698569883) (lf 14698569883)) (lf 9445881518900173848766)) (node (node (lf 1270064576834265106) (lf 9372062976718496792620) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12953526425) (lf 6493920523659648335884) (lf 12953526425) (lf 12953526425)) (node (lf 123709958095008) (lf 8781713125362212110384) (lf 123709958095008) (lf 123709958095008)) (lf 3440927)) (node (node (lf 12953329823) (lf 1071955126732570632) (lf 12953329823) (lf 12953329823)) (node (lf 70922862567473) (lf 891797393312530446) (lf 70922862567473) (lf 70922862567473)) (lf 140203907735783) (lf 3309933))) (node (node (node (lf 2483200005) (lf 8264916047727113371672) (lf 2483200005) (lf 2483200005)) (node (lf 7315234829) (lf 12617932860) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 1071938082557263892) (lf 1744981) (lf 1744981)) (lf 17114816731)) (node (node (lf 10182981059645284720644) (lf 8264916051025648255006) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 417827) (lf 84671522357256) (lf 417827) (lf 417827)) (node (lf 1008927827197329564) (lf 8117360116132747804708) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70926889525345)) (node (node (lf 121506572230805) (lf 9298167918430513791028) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026805) (lf 6936714439023520940044) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443613413) (lf 1062958370958999622) (lf 16443613413) (lf 16443613413)) (lf 3309867)) (node (node (lf 29140078370853) (lf 9396215820) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197630113) (lf 11006148622) (lf 141300197630113) (lf 141300197630113)) (lf 70926084186193) (lf 3416479))) (node (node (node (lf 4764852231) (lf 774706007795662878) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577741) (lf 2023504) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108003719927611542) (lf 8781442897289941483546) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304224768189)) (node (node (lf 10268893331) (lf 7896161319033439420456) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759956) (lf 8117414143935113560072) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9371954918371161194702) (lf 11006509092) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9482761497348356702400)) (node (node (lf 8117414157133615939732) (lf 9372026969911710318676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472885) (lf 8781496932788888633356) (lf 139101174472885) (lf 139101174472885)) (node (lf 16040960235) (lf 1071977664975962192) (lf 16040960235) (lf 16040960235)) (lf 3375425)) (node (node (lf 125906229436549) (lf 120958292295694) (lf 125906229436549) (lf 125906229436549)) (node (lf 126458200178887) (lf 13288128526) (lf 126458200178887) (lf 126458200178887)) (lf 2007267) (lf 105563586388032))) (node (node (node (lf 17985536013) (lf 1008900885000749100) (lf 17985536013) (lf 17985536013)) (node (lf 61026049777679) (lf 6051162634893771505672) (lf 61026049777679) (lf 61026049777679)) (node (lf 991329) (lf 8707863086577828479002) (lf 991329) (lf 991329)) (lf 9445872513900345000124)) (node (node (lf 84122774184073) (lf 8264952087519248678956) (lf 84122774184073) (lf 84122774184073)) (node (lf 2023615) (lf 8707863076682223829000) (lf 2023615) (lf 2023615)) (node (lf 70925010329633) (lf 8707755012281399296048) (lf 70925010329633) (lf 70925010329633)) (lf 3162383)) (node (node (lf 122606352326807) (lf 806225706286743560) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341871) (lf 8781641047976964751372) (lf 8523341871) (lf 8523341871)) (node (lf 139104396091621) (lf 140752253354076) (lf 139104396091621) (lf 139104396091621)) (lf 3227993)) (node (node (lf 1384489) (lf 891811142845382682) (lf 1384489) (lf 1384489)) (node (lf 1695883) (lf 1062971565098647566) (lf 1695883) (lf 1695883)) (lf 16980582645) (lf 810742500255236140))))) (node (node (node (node (node (lf 155653) (lf 1008911878976176192) (lf 155653) (lf 155653)) (node (lf 97318121808009) (lf 12013748250) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 1071986461069115406) (lf 1695823) (lf 1695823)) (lf 16980549845)) (node (node (lf 1215997190170861574) (lf 864786796436258862) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 130854635831471) (lf 76974940848136) (lf 130854635831471) (lf 130854635831471)) (node (lf 1794139) (lf 8117306070738196004896) (lf 1794139) (lf 1794139)) (lf 70927023726687)) (node (node (lf 101715631349897) (lf 8265006130714777223212) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 693631310173945868) (lf 4362543157) (lf 4362543157)) (node (lf 53332555735073) (lf 1062946276331094064) (lf 53332555735073) (lf 53332555735073)) (lf 3326223)) (node (node (lf 8191210140627843104918) (lf 846775145363636232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 140746884644876) (lf 17114341567) (lf 17114341567)) (node (lf 1135039063399415980) (lf 140752387571806) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3293533))) (node (node (node (lf 1335431) (lf 774704908015599640) (lf 1335431) (lf 1335431)) (node (lf 1342130966965370914) (lf 990890335318802468) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 7583965263) (lf 7305757411287486660628) (lf 7583965263) (lf 7583965263)) (lf 136905708437688)) (node (node (lf 14161191059) (lf 1026943870812586080) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 6051198663690790535176) (lf 12953460911) (lf 12953460911)) (node (lf 12839492374438441861204) (lf 1153009474127659040) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023841377)) (node (node (lf 6862900449933387776138) (lf 8855401021365870575662) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094124059) (lf 6936669403027247153164) (lf 4094124059) (lf 4094124059)) (node (lf 15504023779) (lf 8781541995173441486908) (lf 15504023779) (lf 15504023779)) (lf 3326241)) (node (node (lf 12953329817) (lf 1112485874379390988) (lf 12953329817) (lf 12953329817)) (node (lf 96718788228421268019740704) (lf 891800691847462926) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 8855513644349823500462) (lf 3342703))) (node (node (node (lf 10000375941) (lf 8855220865286147522584) (lf 10000375941) (lf 10000375941)) (node (lf 59927477755949) (lf 999907980940656710) (lf 59927477755949) (lf 59927477755949)) (node (lf 16443482325) (lf 7305649328194964455450) (lf 16443482325) (lf 16443482325)) (lf 2072701)) (node (node (lf 117110136283283) (lf 8855446048566051340318) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466515) (lf 8191075019440519381000) (lf 1466515) (lf 1466515)) (node (lf 53332690001951) (lf 103365099356196) (lf 53332690001951) (lf 53332690001951)) (lf 70926620958785)) (node (node (lf 103914654638229) (lf 8412724209487914467392) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860077) (lf 9445471633052583362572) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 8781641079862801956934) (lf 1892455) (lf 1892455)) (lf 3326257)) (node (node (lf 88255274414894044227608580) (lf 98416222961678) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 581699) (lf 990888681219162126) (lf 581699) (lf 581699)) (lf 141303419363565) (lf 3408255))) (node (node (node (lf 13356032135) (lf 1008893188419354654) (lf 13356032135) (lf 13356032135)) (node (lf 846773498580074636) (lf 14765416540) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 794711) (lf 108861986488346) (lf 794711) (lf 794711)) (lf 141304224719069)) (node (node (lf 10671546503) (lf 8855446054063609479208) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123072213014) (lf 108860778528776) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9371950412022486253726) (lf 8781641061171104284708) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3318163)) (node (node (lf 18144022454287) (lf 9372026976508780085344) (lf 18144022454287) (lf 18144022454287)) (node (lf 7084401006900703232156) (lf 8781541968785162420236) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1941613) (lf 1153043558988234832) (lf 1941613) (lf 1941613)) (lf 3195211)) (node (node (lf 8412526040113556504708) (lf 806229005626982420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 663623) (lf 122052099571726) (lf 663623) (lf 663623)) (lf 2023635) (lf 783713205909569566)))) (node (node (node (node (lf 286727) (lf 1080987065200279648) (lf 286727) (lf 286727)) (node (lf 828759099802173604) (lf 806241101060374560) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436465167) (lf 87970862596116) (lf 5436465167) (lf 5436465167)) (lf 16443416757)) (node (node (lf 10805682313) (lf 864790094971142196) (lf 10805682313) (lf 10805682313)) (node (lf 26941189365801) (lf 693629111150690312) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967087323) (lf 792721500716531744) (lf 14967087323) (lf 14967087323)) (lf 141304358887647)) (node (node (lf 828746454143238280) (lf 8855446056262632734764) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543145) (lf 891789696731037708) (lf 4362543145) (lf 4362543145)) (node (lf 8657838113) (lf 8781641067768174051376) (lf 8657838113) (lf 8657838113)) (lf 3277077)) (node (node (lf 1318945) (lf 135798813491208) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 846758097832804366) (lf 12819226783) (lf 12819226783)) (node (lf 62129856929839) (lf 140753461313646) (lf 62129856929839) (lf 62129856929839)) (lf 3277151))) (node (node (node (lf 729663413244969092) (lf 1080949682677350424) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3288702989) (lf 891811144321777712) (lf 3288702989) (lf 3288702989)) (node (lf 14430150867) (lf 8707754996888236507156) (lf 14430150867) (lf 14430150867)) (lf 8389615675)) (node (node (lf 1220629) (lf 1144037461124431968) (lf 1220629) (lf 1220629)) (node (lf 12953460905) (lf 81372987424776) (lf 12953460905) (lf 12953460905)) (node (lf 1567320846489067604) (lf 122056528871456) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 70927023808577)) (node (node (lf 8043618172539877081226) (lf 8855274923874838855732) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138001394393243) (lf 6051252709085342334988) (lf 138001394393243) (lf 138001394393243)) (node (lf 15772442787) (lf 122058407919676) (lf 15772442787) (lf 15772442787)) (lf 3309861)) (node (node (lf 1335331) (lf 891811141905858572) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 10737680398) (lf 106115557171377) (lf 106115557171377)) (lf 1974385) (lf 3252619))) (node (node (node (lf 1220741) (lf 9297969744653746339864) (lf 1220741) (lf 1220741)) (node (lf 59926403915789) (lf 1112519963132674118) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269653364884) (lf 90170288537626) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 70926889361469)) (node (node (lf 117110136348821) (lf 6641611585233067819048) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337364) (lf 738665111048454152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 105785658228184424664121374) (lf 8191246171619522560036) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224751857)) (node (node (lf 121508719763613) (lf 9371954901322555981888) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810925) (lf 8191147079233580695564) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108016365720846502) (lf 129755660517446) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3522869)) (node (node (lf 125905692565667) (lf 135801497583630) (lf 125905692565667) (lf 125905692565667)) (node (lf 1736836) (lf 1071953475719790606) (lf 1736836) (lf 1736836)) (lf 132507124990128) (lf 774702708119928856))) (node (node (node (lf 11342520455) (lf 864783497901375528) (lf 11342520455) (lf 11342520455)) (node (lf 8707709976289488437388) (lf 15838576691) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 712729) (lf 10335420442) (lf 712729) (lf 712729)) (lf 141304224522429)) (node (node (lf 1253401) (lf 9150666016837537234984) (lf 1253401) (lf 1253401)) (node (lf 1515671) (lf 1062924286098538504) (lf 1515671) (lf 1515671)) (node (lf 70925010329693) (lf 140748495257636) (lf 70925010329693) (lf 70925010329693)) (lf 3227913)) (node (node (lf 52229017165839) (lf 9298276037806919712880) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298010295745849426076) (lf 9395896332) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13429788193594314408036) (lf 1071986461069115472) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178833)) (node (node (lf 11342766243) (lf 98416223453204) (lf 11342766243) (lf 11342766243)) (node (lf 876623) (lf 140746078945294) (lf 876623) (lf 876623)) (lf 2056371) (lf 954849991749959710)))) (node (node (node (node (lf 548899) (lf 1135030259721961539) (lf 548899) (lf 548899)) (node (lf 3959808045) (lf 135800424103968) (lf 3959808045) (lf 3959808045)) (node (lf 7449862223) (lf 738671708118220820) (lf 7449862223) (lf 7449862223)) (lf 2040055)) (node (node (lf 10738565256) (lf 954865386053599290) (lf 10738565256) (lf 10738565256)) (node (lf 62126769446959) (lf 74772159512584) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967070931) (lf 8781442900588476366880) (lf 14967070931) (lf 14967070931)) (lf 9445881521099734106334)) (node (node (lf 1270046982769172498) (lf 9150666019036560490540) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 12416622761) (lf 9395355660) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490593) (lf 129754184122416) (lf 141302345490593) (lf 141302345490593)) (lf 3277083)) (node (node (lf 1297089473536073752) (lf 16577003528) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1581121) (lf 9932275726) (lf 1581121) (lf 1581121)) (lf 110620845065368920025317422) (lf 3178861))) (node (node (node (lf 2483101701) (lf 6641602569237720039448) (lf 2483101701) (lf 2483101701)) (node (lf 7315234853) (lf 1112510066051481648) (lf 7315234853) (lf 7315234853)) (node (lf 14430134419) (lf 999880487445594132) (lf 14430134419) (lf 14430134419)) (lf 16980599003)) (node (node (lf 10182981044251920580612) (lf 6420241643651337650206) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466419) (lf 6936669400828223897608) (lf 1466419) (lf 1466419)) (node (lf 139103322218653) (lf 140748226822176) (lf 139103322218653) (lf 139103322218653)) (lf 70926889590897)) (node (node (lf 121506840682651) (lf 9298023803242437673012) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126003273486450842) (lf 87970325725196) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15906676963) (lf 990900775847329862) (lf 15906676963) (lf 15906676963)) (lf 3195179)) (node (node (lf 15235080355) (lf 999897532962947084) (lf 15235080355) (lf 15235080355)) (node (lf 141300197728417) (lf 90165322481678) (lf 141300197728417) (lf 141300197728417)) (lf 70926084202577) (lf 3187075))) (node (node (node (lf 4764803079) (lf 8855446045267516456984) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577765) (lf 135804584968272) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976533143) (lf 8117360110635189665818) (lf 122609976533143) (lf 122609976533143)) (lf 114852675792889672658288700)) (node (node (lf 7822230218758660702340) (lf 8264979106917989695528) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 8781388844198808289288) (lf 103915996881045) (lf 103915996881045)) (node (lf 140202833862815) (lf 9445624768634053771300) (lf 140202833862815) (lf 140202833862815)) (lf 9482770506747171569856)) (node (node (lf 121508719730829) (lf 9298276011418640646208) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399665325) (lf 7305757406889440149516) (lf 103916399665325) (lf 103916399665325)) (node (lf 8255283307) (lf 999920069864292432) (lf 8255283307) (lf 8255283307)) (lf 3359035)) (node (node (lf 125905424130181) (lf 12013142030) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 108857020432398) (lf 1630279) (lf 1630279)) (lf 111830139851395718072385586) (lf 95667981738030))) (node (node (node (lf 1155085) (lf 837764099160358956) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 16577839214) (lf 61026184060943) (lf 61026184060943)) (node (lf 991317) (lf 120956614574106) (lf 991317) (lf 991317)) (lf 139104127525053)) (node (node (lf 1677893641) (lf 8264925065921484406828) (lf 1677893641) (lf 1677893641)) (node (lf 1466519) (lf 120955406614536) (lf 1466519) (lf 1466519)) (node (lf 6510338081) (lf 8117459201921619902512) (lf 6510338081) (lf 6510338081)) (lf 3260685)) (node (node (lf 88521357615255) (lf 806221308240166920) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592287) (lf 8191345237617185357836) (lf 4362592287) (lf 4362592287)) (node (lf 13429788193594314358828) (lf 9445732885811436437596) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3293521)) (node (node (lf 15503515811) (lf 1112518860265586708) (lf 15503515811) (lf 15503515811)) (node (lf 1486246157188972610) (lf 1071977664975962126) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 9224480056518695862450) (lf 783718698635870248)))) (node (node (node (node (lf 1204357) (lf 1144046256076603504) (lf 1204357) (lf 1204357)) (node (lf 1342104577880981538) (lf 846775147242684452) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16040714439) (lf 792714903646765076) (lf 16040714439) (lf 16040714439)) (lf 13872528070710259515448)) (node (node (lf 1204243) (lf 1080969474155085888) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681343016) (lf 1062924286097997832) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16846119067) (lf 108862389141536) (lf 16846119067) (lf 16846119067)) (lf 9408965512754617893054)) (node (node (lf 10404369013426501148690) (lf 7084360467899201519662) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16711688377) (lf 7305577262904345001996) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564941984) (lf 891816085681651772) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178785)) (node (node (lf 15100813471) (lf 98415686041612) (lf 15100813471) (lf 15100813471)) (node (lf 70922862567457) (lf 84667764260878) (lf 70922862567457) (lf 70922862567457)) (lf 132507192058031) (lf 3342701))) (node (node (node (lf 9463472261) (lf 9150359763266782461976) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350181) (lf 108857020432435) (lf 33538393350181) (lf 33538393350181)) (node (lf 6241820693) (lf 120956211920916) (lf 6241820693) (lf 6241820693)) (lf 17114816699)) (node (node (lf 99516071190675) (lf 8855211861385427648542) (lf 99516071190675) (lf 99516071190675)) (node (lf 417811) (lf 8707556831907562078216) (lf 417811) (lf 417811)) (node (lf 1135030266232520860) (lf 8191147092427720228900) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70926889525313)) (node (node (lf 103914386186381) (lf 9298239976024551850036) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026797) (lf 7305649320498383061004) (lf 35738222026797) (lf 35738222026797)) (node (lf 134706081079461) (lf 1071965570347958342) (lf 134706081079461) (lf 134706081079461)) (lf 3326251)) (node (node (lf 55528894308389) (lf 16577036300) (lf 55528894308389) (lf 55528894308389)) (node (lf 7121298999747529801888) (lf 1062939679260966926) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 70926084186161) (lf 3441021))) (node (node (node (lf 10134560903) (lf 783713207050420254) (lf 10134560903) (lf 10134560903)) (node (lf 103915460010125) (lf 129754385449040) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553853078) (lf 7305757414586021543962) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139105067180253)) (node (node (lf 10671562903) (lf 8265096200508301541416) (lf 10671562903) (lf 10671562903)) (node (lf 9002839869819446395028) (lf 8191201120230085984264) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8265145767599913156766) (lf 1062939679261327396) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162371)) (node (node (lf 8117414157133615939724) (lf 8855446079352376918102) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472877) (lf 891789697402585100) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906726115) (lf 1153042459476590672) (lf 15906726115) (lf 15906726115)) (lf 3408193)) (node (node (lf 6641602578041397330052) (lf 122057803939854) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117661570228358) (lf 1062958370958917646) (lf 117661570228358) (lf 117661570228358)) (lf 2007251) (lf 123155772432480))) (node (node (node (lf 147337511018500) (lf 1080958479038808108) (lf 147337511018500) (lf 147337511018500)) (node (lf 131403519221927) (lf 6936606350433440595976) (lf 131403519221927) (lf 131403519221927)) (node (lf 794649) (lf 129752707727386) (lf 794649) (lf 794649)) (lf 9445872513899808129212)) (node (node (lf 88520954929289) (lf 9297969755648862617644) (lf 88520954929289) (lf 88520954929289)) (node (lf 1368215) (lf 8781650052977196253192) (lf 1368215) (lf 1368215)) (node (lf 6510321745) (lf 8781541988576371720240) (lf 6510321745) (lf 6510321745)) (lf 3211535)) (node (node (lf 122608365609119) (lf 806229004821676040) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341855) (lf 9445723834631716569100) (lf 8523341855) (lf 8523341855)) (node (lf 132507057823917) (lf 8781713149551467921500) (lf 132507057823917) (lf 132507057823917)) (lf 3178845)) (node (node (lf 26940786647049) (lf 98416626106394) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925339) (lf 1071978764487606286) (lf 1925339) (lf 1925339)) (lf 16712114405) (lf 1008900883859898412))))) (node (node (node (node (node (lf 286725) (lf 1080969473014235200) (lf 286725) (lf 286725)) (node (lf 101716168319113) (lf 1062947928685772826) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465223) (lf 7305604288900155785236) (lf 5436465223) (lf 5436465223)) (lf 16980549813)) (node (node (lf 1216014782356905990) (lf 954858788983832622) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1071961176731410598) (lf 8707493781512778776584) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376104027) (lf 90170691190816) (lf 6376104027) (lf 6376104027)) (lf 115457138711704186634747966)) (node (node (lf 6789122479188201341064) (lf 8855301941074556616748) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825639465) (lf 720652908340822028) (lf 3825639465) (lf 3825639465)) (node (lf 70925010313249) (lf 8191345257408394657840) (lf 70925010313249) (lf 70925010313249)) (lf 3178773)) (node (node (lf 999903581619609754) (lf 74772159815688) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12819325103) (lf 9445795892225754628108) (lf 12819325103) (lf 12819325103)) (node (lf 1135037413930598572) (lf 8781713150650979549278) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342685))) (node (node (node (lf 1204363) (lf 783712107270357016) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 12013830180) (lf 1417261) (lf 1417261)) (node (lf 7584096337) (lf 103364025614356) (lf 7584096337) (lf 7584096337)) (lf 140754200477880)) (node (node (lf 10403111059) (lf 1080987066341130336) (lf 10403111059) (lf 10403111059)) (node (lf 11879686313) (lf 6936642379230459625480) (lf 11879686313) (lf 11879686313)) (node (lf 1567305453124927572) (lf 8191345248612301635616) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 70927023841345)) (node (node (lf 8043492070650799079562) (lf 8855446057362144362542) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 94905178124558541550665754) (lf 7305604284502109274124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772459235) (lf 12617121852) (lf 15772459235) (lf 15772459235)) (lf 3178789)) (node (node (lf 15100813465) (lf 846775145632071692) (lf 15100813465) (lf 15100813465)) (node (lf 106115691421857) (lf 87966299193358) (lf 106115691421857) (lf 106115691421857)) (lf 9372026984762365821102) (lf 3441009))) (node (node (node (lf 11074117765) (lf 6862999526919656341528) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 13289021510) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832803989) (lf 738675006653104154) (lf 14832803989) (lf 14832803989)) (lf 68727732019293)) (node (node (lf 117108525703317) (lf 9298167906335885885470) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 87970057289736) (lf 1482805) (lf 1482805)) (node (lf 69825364451359) (lf 8707709969688055742500) (lf 69825364451359) (lf 69825364451359)) (lf 70926084087873)) (node (node (lf 121506840682645) (lf 8855446067257749012544) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221977645) (lf 7305703363693911605260) (lf 35738221977645) (lf 35738221977645)) (node (lf 13208400238163494748198) (lf 122059079008326) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375413)) (node (node (lf 99517145063587) (lf 98416625664014) (lf 99517145063587) (lf 99517145063587)) (node (lf 680003) (lf 999895880608120846) (lf 680003) (lf 680003)) (lf 132507192107185) (lf 3441023))) (node (node (node (lf 1122313) (lf 1080950782457413662) (lf 1122313) (lf 1122313)) (node (lf 1062952877965025444) (lf 1112518865097424988) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8120967255) (lf 8707755000186771390490) (lf 8120967255) (lf 8120967255)) (lf 141304224719037)) (node (node (lf 14429708439) (lf 9150593959243499175976) (lf 14429708439) (lf 14429708439)) (node (lf 1515699) (lf 990866690986868744) (lf 1515699) (lf 1515699)) (node (lf 1843297) (lf 122056797306916) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 52229017165851) (lf 9298276029010826690656) (lf 52229017165851) (lf 52229017165851)) (node (lf 9298023808194401697964) (lf 9445624755439914237964) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 68727060930667) (lf 15838576720) (lf 68727060930667) (lf 68727060930667)) (lf 3260747)) (node (node (lf 8412526040113757855876) (lf 806232304161914900) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 581641) (lf 655374) (lf 581641) (lf 581641)) (lf 2023603) (lf 810734803673841694)))) (node (node (node (node (lf 548871) (lf 1080987063388209219) (lf 548871) (lf 548871)) (node (lf 792726454291169416) (lf 1112485875721568288) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989319) (lf 8707583860102396117012) (lf 6375989319) (lf 6375989319)) (lf 991351)) (node (node (lf 11879424137) (lf 1008905283047260212) (lf 11879424137) (lf 11879424137)) (node (lf 62125695688749) (lf 720650709317566472) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832853203) (lf 8117360113933724549152) (lf 14832853203) (lf 14832853203)) (lf 141304358756543)) (node (node (lf 828750302635278472) (lf 9150593961442522431532) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120705081) (lf 76971182768140) (lf 8120705081) (lf 8120705081)) (node (lf 70925010214945) (lf 122057602613296) (lf 70925010214945) (lf 70925010214945)) (lf 3162395)) (node (node (lf 1297071879269629976) (lf 990866690986631176) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 17114325167) (lf 891794094777597966) (lf 17114325167) (lf 17114325167)) (lf 69826572574767) (lf 3318163))) (node (node (node (lf 1089541) (lf 1134992878205894680) (lf 1089541) (lf 1089541)) (node (lf 7315267629) (lf 1112497971423395888) (lf 7315267629) (lf 7315267629)) (node (lf 14698586323) (lf 8781541973183208931348) (lf 14698586323) (lf 14698586323)) (lf 8523833435)) (node (node (lf 29138736029715) (lf 1117024659453182064) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686377) (lf 8707529810309797806088) (lf 16174686377) (lf 16174686377)) (node (lf 123709890978005) (lf 9445732852826087604256) (lf 123709890978005) (lf 123709890978005)) (lf 70927023743073)) (node (node (lf 88521223397525) (lf 9297996781644673400884) (lf 88521223397525) (lf 88521223397525)) (node (lf 855787295844221082) (lf 720652911562194956) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1053968771944571042) (lf 129754989428796) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3424553)) (node (node (lf 303139) (lf 1112497969007476748) (lf 303139) (lf 303139)) (node (lf 106115557171361) (lf 1062937480237678606) (lf 106115557171361) (lf 106115557171361)) (lf 70926084202605) (lf 3424633))) (node (node (node (lf 1351813) (lf 9298023787849274884120) (lf 1351813) (lf 1351813)) (node (lf 59927477723149) (lf 120958292295760) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761367) (lf 8707601877799440515098) (lf 1761367) (lf 1761367)) (lf 68727329366109)) (node (node (lf 6641530511650192507012) (lf 6862972514117985091624) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447589) (lf 8117306057544056471560) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202833862871) (lf 108862657576996) (lf 140202833862871) (lf 140202833862871)) (lf 141304224751809)) (node (node (lf 103914386137229) (lf 9150666030031676768320) (lf 103914386137229) (lf 103914386137229)) (node (lf 11658630518499585720364) (lf 96766418878476) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1108012517094375590) (lf 130855172161606) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359031)) (node (node (lf 125906229436579) (lf 108863664209934) (lf 125906229436579) (lf 125906229436579)) (node (lf 1867908) (lf 891816085010481166) (lf 1867908) (lf 1867908)) (lf 1153054011731837104) (lf 86871888715806))) (node (node (node (lf 756688309476966532) (lf 1008898685977493544) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433647) (lf 15839158380) (lf 1433647) (lf 1433647)) (node (lf 794709) (lf 1062934181703188506) (lf 794709) (lf 794709)) (lf 139104664527069)) (node (node (lf 1677910037) (lf 9298239969427482083368) (lf 1677910037) (lf 1677910037)) (node (lf 2023609) (lf 1071931485487497224) (lf 2023609) (lf 2023609)) (node (lf 53332690051105) (lf 103365904662576) (lf 53332690051105) (lf 53332690051105)) (lf 3178765)) (node (node (lf 52228882915343) (lf 9372063014101892137072) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808193998979228) (lf 1062926485121794060) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13429734148749317144620) (lf 1153052355081388112) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3211601)) (node (node (lf 11745435815) (lf 990890334245060628) (lf 11745435815) (lf 11745435815)) (node (lf 745539) (lf 999920069864292366) (lf 745539) (lf 745539)) (lf 1859795) (lf 1008893187278503966)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144037459983581280) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7181033517) (lf 12013797408) (lf 7181033517) (lf 7181033517)) (node (lf 6375989263) (lf 90169885884436) (lf 6375989263) (lf 6375989263)) (lf 2089207)) (node (node (lf 11812307080) (lf 1080966175620202554) (lf 11812307080) (lf 11812307080)) (node (lf 62125695672361) (lf 990866690986328072) (lf 62125695672361) (lf 62125695672361)) (node (lf 16846151899) (lf 103364830920736) (lf 16846151899) (lf 16846151899)) (lf 9445881521099734106302)) (node (node (lf 1270064574955216914) (lf 9298239971626505338924) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 12416622745) (lf 1062926485121253388) (lf 12416622745) (lf 12416622745)) (node (lf 141302345474209) (lf 130853695766576) (lf 141302345474209) (lf 141302345474209)) (lf 3293467)) (node (node (lf 10805829789) (lf 1062947927477813256) (lf 10805829789) (lf 10805829789)) (node (lf 35738222010401) (lf 1062930883167813646) (lf 35738222010401) (lf 35738222010401)) (lf 110621361578709332567638062) (lf 3195245))) (node (node (node (lf 1409392645) (lf 6862963498122637312024) (lf 1409392645) (lf 1409392645)) (node (lf 4094009357) (lf 12013928496) (lf 4094009357) (lf 4094009357)) (node (lf 14698569875) (lf 9932767252) (lf 14698569875) (lf 14698569875)) (lf 16980598971)) (node (node (lf 10182981059645284720658) (lf 6862963501421172195358) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 434227) (lf 693629114774667272) (lf 434227) (lf 434227)) (node (lf 139103053717661) (lf 7305703376888051138596) (lf 139103053717661) (lf 139103053717661)) (lf 70926889590881)) (node (node (lf 86322065875085) (lf 9371810779537410097204) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998078618) (lf 8707583855704349605900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307497681061) (lf 999907975236288582) (lf 130307497681061) (lf 130307497681061)) (lf 3244331)) (node (node (lf 1017911383462019235) (lf 9395658764) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197695665) (lf 990882084149297166) (lf 141300197695665) (lf 141300197695665)) (lf 70926084202545) (lf 3219847))) (node (node (node (lf 1543626759) (lf 9150593950447406153752) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511117) (lf 1466448) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108007568553951430) (lf 8191147086930162090010) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224768237)) (node (node (lf 7822230220957683957892) (lf 8265006128515753967656) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859460773) (lf 792708306576998408) (lf 134702859460773) (lf 134702859460773)) (node (lf 140202699612375) (lf 990882084149657636) (lf 140202699612375) (lf 140202699612375)) (lf 9482770506746634698944)) (node (node (lf 6936696433977169445004) (lf 9372062987713613070400) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021045) (lf 8117414146134136815628) (lf 139100906021045) (lf 139100906021045)) (node (lf 893035) (lf 14764703824) (lf 893035) (lf 893035)) (lf 3309885)) (node (node (lf 99517413499013) (lf 7986610190) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 990900775847247886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023669) (lf 98966516621364))) (node (node (node (lf 17985282052) (lf 864785696924631084) (lf 17985282052) (lf 17985282052)) (node (lf 3154436111) (lf 630578715562180616) (lf 3154436111) (lf 3154436111)) (node (lf 696345) (lf 8707854079378573721626) (lf 696345) (lf 696345)) (lf 9445872513900345131228)) (node (node (lf 2214797321) (lf 6862999537914772619308) (lf 2214797321) (lf 2214797321)) (node (lf 1564839) (lf 8781641045777941495816) (lf 1564839) (lf 1564839)) (node (lf 70925010329681) (lf 8191246178216592326704) (lf 70925010329681) (lf 70925010329681)) (lf 3293453)) (node (node (lf 105014166282395) (lf 1112466082901360648) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523358271) (lf 120955675049996) (lf 8523358271) (lf 8523358271)) (node (lf 139104396091627) (lf 129757136912476) (lf 139104396091627) (lf 139104396091627)) (lf 3342673)) (node (node (lf 15503581351) (lf 806232304564568090) (lf 15503581351) (lf 15503581351)) (node (lf 1794255) (lf 1153042459476590606) (lf 1794255) (lf 1794255)) (lf 8121131061) (lf 1080956278874701864)))) (node (node (node (node (lf 1335429) (lf 1135043454868357240) (lf 1335429) (lf 1335429)) (node (lf 1342130966160048162) (lf 891811143516471332) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 16040845519) (lf 8191147083631627206676) (lf 16040845519) (lf 16040845519)) (lf 140754200477940)) (node (node (lf 1812111379) (lf 1135012669683630144) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126824) (lf 1071931485486956552) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9224371956933029675162) (lf 990879885126402080) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105473)) (node (node (lf 87421711769747) (lf 8265006131814288850990) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622825) (lf 666609716033650700) (lf 16711622825) (lf 16711622825)) (node (lf 140752589668512) (lf 8117459208518689669180) (lf 140752589668512) (lf 140752589668512)) (lf 3211553)) (node (node (lf 10805813401) (lf 806225706555179020) (lf 10805813401) (lf 10805813401)) (node (lf 70922862469153) (lf 10334978062) (lf 70922862469153) (lf 70922862469153)) (lf 140203773452463) (lf 3162479))) (node (node (node (lf 10000343173) (lf 9297933715856727310360) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 108859637760070) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804051) (lf 129752305074196) (lf 14832804051) (lf 14832804051)) (lf 16846250171)) (node (node (lf 117108257235091) (lf 8264925058224903012382) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482931) (lf 6493974564656153624584) (lf 1482931) (lf 1482931)) (node (lf 1135028616763703452) (lf 96768029491236) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926889394241)) (node (node (lf 121506572230797) (lf 9298023806540972556346) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 738667310071709708) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676901) (lf 1153030364848586822) (lf 15906676901) (lf 15906676901)) (lf 3178801)) (node (node (lf 88253503491431971867082756) (lf 1062947927746248716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602264933595545776) (lf 1071946878649925646) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 62129722499121) (lf 3539325))) (node (node (node (lf 11208302727) (lf 810734804814692382) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884133) (lf 135805524607056) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510272597) (lf 103364428267546) (lf 6510272597) (lf 6510272597)) (lf 139105067180221)) (node (node (lf 10268893319) (lf 9150539916047970631720) (lf 10268893319) (lf 10268893319)) (node (lf 9002857884217955877012) (lf 103363220307976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9371954918371161194654) (lf 1071946878650286116) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3195139)) (node (node (lf 8117414155484147122316) (lf 9150593984532266614870) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 8117459182130410602508) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846266603) (lf 14898937936) (lf 16846266603) (lf 16846266603)) (lf 3440961)) (node (node (lf 8412526040113757855906) (lf 1466382) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126457663250566) (lf 1071965570347876366) (lf 126457663250566) (lf 126457663250566)) (lf 2007219) (lf 131951865454704))) (node (node (node (lf 11611119757) (lf 1135001674567352364) (lf 11611119757) (lf 11611119757)) (node (lf 131404458762415) (lf 630578719991365640) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120967193) (lf 130852219371546) (lf 8120967193) (lf 8120967193)) (lf 9335178535360133824700)) (node (node (lf 88520954912905) (lf 7084387488397454164012) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023591) (lf 129751499767816) (lf 2023591) (lf 2023591)) (node (lf 8657838173) (lf 990888681219424304) (lf 8657838173) (lf 8657838173)) (lf 3244303)) (node (node (lf 122608365592731) (lf 1112477078017802248) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575611) (lf 122055186694156) (lf 12953575611) (lf 12953575611)) (node (lf 139104127590573) (lf 9445795936206219739228) (lf 139104127590573) (lf 139104127590573)) (lf 3195229)) (node (node (lf 10920724719606218145800) (lf 84670381948954) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1794187) (lf 15838576654) (lf 1794187) (lf 1794187)) (lf 16712114389) (lf 1080958477897957420))))) (node (node (node (node (node (lf 548869) (lf 1116998270033264704) (lf 548869) (lf 548869)) (node (lf 101716705222793) (lf 1071955127940530202) (lf 101716705222793) (lf 101716705222793)) (node (lf 6376005711) (lf 693635711844433940) (lf 6376005711) (lf 6376005711)) (lf 16443547861)) (node (node (lf 1216014783430647814) (lf 1080959578550435886) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 130854635823270) (lf 8781280757807751200776) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241869851) (lf 8707601881097975398432) (lf 6241869851) (lf 6241869851)) (lf 115457138711704186634616894)) (node (node (lf 720660063086346376) (lf 9298023798844391161900) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3825639449) (lf 792710503452491788) (lf 3825639449) (lf 3825639449)) (node (lf 8657838161) (lf 120958090969136) (lf 8657838161) (lf 8657838161)) (lf 3195157)) (node (node (lf 999903581619609750) (lf 98415418146824) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819325087) (lf 738671705165299726) (lf 12819325087) (lf 12819325087)) (node (lf 1135039063399366828) (lf 130857722298476) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3162463))) (node (node (node (lf 1335435) (lf 810733705034629144) (lf 1335435) (lf 1335435)) (node (lf 3288703013) (lf 16577232932) (lf 3288703013) (lf 3288703013)) (node (lf 1513271053890756686) (lf 891794095449096212) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2056315)) (node (node (lf 14161240211) (lf 1117015863360159840) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 666607517010395144) (lf 12953460909) (lf 12953460909)) (node (lf 1567320846489067610) (lf 120957017227296) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 70927023808625)) (node (node (lf 8043618172539944263818) (lf 9298239972726016966702) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105016045559963) (lf 693631313797922828) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789603) (lf 120958896275516) (lf 15369789603) (lf 15369789603)) (lf 3195173)) (node (node (lf 15101075617) (lf 1112492471449255948) (lf 15101075617) (lf 15101075617)) (node (lf 141300197744817) (lf 990879885126008846) (lf 141300197744817) (lf 141300197744817)) (lf 9372026984762097385646) (lf 3482023))) (node (node (node (lf 1155205) (lf 7084360455804573614104) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 16577511494) (lf 33538124849165) (lf 33538124849165)) (node (lf 134705007206549) (lf 8117306067439661121562) (lf 134705007206549) (lf 134705007206549)) (lf 70926889492573)) (node (node (lf 117108257235077) (lf 6862963506918730334248) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538661720085) (lf 8707583853505326350344) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825364418591) (lf 891802891542118436) (lf 69825364418591) (lf 69825364418591)) (lf 116061638501487749844697152)) (node (node (lf 103914654638221) (lf 9150593972437638709312) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 792710505600253964) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407143526599) (lf 8707863110767084290118) (lf 131407143526599) (lf 131407143526599)) (lf 3391797)) (node (node (lf 125905424130211) (lf 98417028366350) (lf 125905424130211) (lf 125905424130211)) (node (lf 15369674885) (lf 11811553294) (lf 15369674885) (lf 15369674885)) (lf 141303419363505) (lf 3211649))) (node (node (node (lf 9740061028098481635332) (lf 783718704608559144) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062946280693858444) (lf 14899634270) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510272537) (lf 990876586591518746) (lf 6510272537) (lf 6510272537)) (lf 141304224653533)) (node (node (lf 14429642887) (lf 9298167911833444024360) (lf 14429642887) (lf 14429642887)) (node (lf 1564857) (lf 999873890375827464) (lf 1564857) (lf 1564857)) (node (lf 6510338141) (lf 129753378816036) (lf 6510338141) (lf 6510338141)) (lf 3178761)) (node (node (lf 18144022421519) (lf 9372063005305799114848) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298023808194401697948) (lf 990868890010124300) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 68727060930661) (lf 15972810832) (lf 68727060930661) (lf 68727060930661)) (lf 3293515)) (node (node (lf 3154452519) (lf 806234503185203220) (lf 3154452519) (lf 3154452519)) (node (lf 663561) (lf 129749620490254) (lf 663561) (lf 663561)) (lf 2056419) (lf 837756401438113822)))) (node (node (node (node (lf 286739) (lf 1117015862219309152) (lf 286739) (lf 286739)) (node (lf 828759099802173576) (lf 891811143248035872) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449731143) (lf 6493992585651732906004) (lf 7449731143) (lf 7449731143)) (lf 1040503)) (node (node (lf 11879587981) (lf 1080962877085319220) (lf 11879587981) (lf 11879587981)) (node (lf 35737416622121) (lf 738665108095483912) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846135515) (lf 8191147090228696973344) (lf 16846135515) (lf 16846135515)) (lf 140204578824415)) (node (node (lf 828750302635262088) (lf 9298167914032467279916) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8120639529) (lf 990868890009583628) (lf 8120639529) (lf 8120639529)) (node (lf 141302345490653) (lf 8707863098672456384560) (lf 141302345490653) (lf 141302345490653)) (lf 3195163)) (node (node (lf 1297089471455674392) (lf 990890333439754248) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 17114325151) (lf 81369229328398) (lf 17114325151) (lf 17114325151)) (lf 69826438324271) (lf 3342687))) (node (node (node (lf 872488965) (lf 6420223625954293252120) (lf 872488965) (lf 872488965)) (node (lf 4094009381) (lf 96762392371248) (lf 4094009381) (lf 4094009381)) (node (lf 14295916691) (lf 9445624759837960749076) (lf 14295916691) (lf 14295916691)) (lf 17114833147)) (node (node (lf 46732801155093) (lf 1135039057962696816) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174817457) (lf 8781316786604770230280) (lf 16174817457) (lf 16174817457)) (node (lf 139103322218709) (lf 129753110380576) (lf 139103322218709) (lf 139103322218709)) (lf 70927023743041)) (node (node (lf 88521223397517) (lf 7896071253637961613364) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004373065261234) (lf 8117288045344570212364) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1876069) (lf 130854501072956) (lf 1876069) (lf 1876069)) (lf 3457321)) (node (node (lf 11208532131) (lf 990890333708189708) (lf 11208532131) (lf 11208532131)) (node (lf 106115557105825) (lf 792723697592205326) (lf 106115557105825) (lf 106115557105825)) (lf 62129856946257) (lf 3449251))) (node (node (node (lf 1105927) (lf 8265105198911463276568) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 135804450734160) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376054855) (lf 7305703371390492999706) (lf 6376054855) (lf 6376054855)) (lf 68726792364093)) (node (node (lf 7822122132367603810436) (lf 8264925063722461151272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 90169080578056) (lf 103916265447573) (lf 103916265447573)) (node (lf 123710025162911) (lf 8707755005684329529380) (lf 123710025162911) (lf 123710025162911)) (lf 9482770506747171700960)) (node (node (lf 121506572181645) (lf 9298239982621621616704) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187757) (lf 8707655913298387664908) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925227) (lf 140750776959046) (lf 1925227) (lf 1925227)) (lf 3424567)) (node (node (lf 125905692598437) (lf 135802974158862) (lf 125905692598437) (lf 125905692598437)) (node (lf 15302557828) (lf 990895278289027086) (lf 15302557828) (lf 15302557828)) (lf 140753663541424) (lf 94568470110252))) (node (node (node (lf 1155211) (lf 783720903631814700) (lf 1155211) (lf 1155211)) (node (lf 3288719375) (lf 15838666860) (lf 3288719375) (lf 3288719375)) (node (lf 8120967253) (lf 1071941381092147226) (lf 8120967253) (lf 8120967253)) (lf 139104664527037)) (node (node (lf 18143619751945) (lf 6641611587432091074604) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564851) (lf 1152996279988125704) (lf 1564851) (lf 1564851)) (node (lf 6510338129) (lf 8707709976285125509168) (lf 6510338129) (lf 6510338129)) (lf 3195149)) (node (node (lf 52228882882575) (lf 9372081028500401651824) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592315) (lf 1071933684510752780) (lf 4362592315) (lf 4362592315)) (node (lf 13429788193594314407980) (lf 122060555403356) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244369)) (node (node (lf 11342766215) (lf 12013699092) (lf 11342766215) (lf 11342766215)) (node (lf 876611) (lf 14764703758) (lf 876611) (lf 876611)) (lf 1859763) (lf 774711504212951080)))) (node (node (node (node (lf 1106053) (lf 1117024658312331376) (lf 1106053) (lf 1106053)) (node (lf 7181131821) (lf 1062947929088426016) (lf 7181131821) (lf 7181131821)) (node (lf 7449731087) (lf 8781388850795878055956) (lf 7449731087) (lf 7449731087)) (lf 2023655)) (node (node (lf 11812470924) (lf 1135009371148746810) (lf 11812470924) (lf 11812470924)) (node (lf 62126769446957) (lf 999873890375286792) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967070875) (lf 8781496943784004911136) (lf 14967070875) (lf 14967070875)) (lf 9445881521099733975230)) (node (node (lf 1270064576834289691) (lf 9372026947921477763116) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16711622837) (lf 1152998479010840588) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668572) (lf 140749300564016) (lf 140752589668572) (lf 140752589668572)) (lf 3326235)) (node (node (lf 10805829785) (lf 1112518859460280328) (lf 10805829785) (lf 10805829785)) (node (lf 35738221944865) (lf 792718200033984526) (lf 35738221944865) (lf 35738221944865)) (lf 132507192090855) (lf 3260781))) (node (node (node (lf 2483134469) (lf 7822194189957278826520) (lf 2483134469) (lf 2483134469)) (node (lf 7315365933) (lf 1112518862144634928) (lf 7315365933) (lf 7315365933)) (node (lf 981902380739747986) (lf 1062930883168305172) (lf 981902380739747986) (lf 981902380739747986)) (lf 17114816747)) (node (node (lf 10182981059645083369476) (lf 7084324430306089467934) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 483379) (lf 8191047997842755108872) (lf 483379) (lf 483379)) (node (lf 1135030266232520916) (lf 792723699739787300) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70926889590849)) (node (node (lf 103914386186389) (lf 8855446060660679245876) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 6493992581253686394892) (lf 1548349) (lf 1548349)) (node (lf 15369789605) (lf 13288210502) (lf 15369789605) (lf 15369789605)) (lf 3260715)) (node (node (lf 1351717) (lf 12013633548) (lf 1351717) (lf 1351717)) (node (lf 141300197695649) (lf 999889283538255886) (lf 141300197695649) (lf 141300197695649)) (lf 62129856716849) (lf 3375485))) (node (node (node (lf 2617368583) (lf 9372026936926361485336) (lf 2617368583) (lf 2617368583)) (node (lf 130304812916909) (lf 974928) (lf 130304812916909) (lf 130304812916909)) (node (lf 1108007568553951382) (lf 96767358402586) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224768221)) (node (node (lf 7822230220957885309060) (lf 8855301938875533361192) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 96766150443016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202699579551) (lf 999889283538616356) (lf 140202699579551) (lf 140202699579551)) (lf 9482770504547611443392)) (node (node (lf 8117288054694580748428) (lf 9372081002112122585152) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557138605) (lf 103363488743436) (lf 106115557138605) (lf 106115557138605)) (node (lf 909419) (lf 1062970465587003472) (lf 909419) (lf 909419)) (lf 3350935)) (node (node (lf 125906229502117) (lf 16576544782) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044231) (lf 999907975236206606) (lf 127008023044231) (lf 127008023044231)) (lf 2056437) (lf 102265051504698))) (node (node (node (lf 147337511018500) (lf 954857689472204844) (lf 147337511018500) (lf 147337511018500)) (node (lf 7449468943) (lf 5682227753418909384712) (lf 7449468943) (lf 7449468943)) (node (lf 8120868889) (lf 122056126218266) (lf 8120868889) (lf 8120868889)) (lf 9445872513900345131196)) (node (node (lf 88520954929301) (lf 7084360466799689891884) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564823) (lf 122054918258696) (lf 1564823) (lf 1564823)) (node (lf 53332689952801) (lf 108863462883376) (lf 53332689952801) (lf 53332689952801)) (lf 3326221)) (node (node (lf 122606352326811) (lf 98415417606152) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341791) (lf 8707854071681992327180) (lf 4228341791) (lf 4228341791)) (node (lf 139104127639781) (lf 130856648556636) (lf 139104127639781) (lf 139104127639781)) (lf 3277139)) (node (node (lf 15503515783) (lf 806234503587856410) (lf 15503515783) (lf 15503515783)) (node (lf 1925327) (lf 14898937870) (lf 1925327) (lf 1925327)) (lf 8389566517) (lf 783720902490964012)))) (node (node (node (node (lf 1138823) (lf 1144050654123114616) (lf 1138823) (lf 1138823)) (node (lf 1342130966965370924) (lf 1112497970618089508) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 130856783569094) (lf 96766955749396) (lf 130856783569094) (lf 130856783569094)) (lf 1153058410315284664)) (node (node (lf 10134659219) (lf 1080980469271363668) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 5682263782215928414216) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1810525) (lf 999887084515360800) (lf 1810525) (lf 1810525)) (lf 70927023841401)) (node (node (lf 102814874558611) (lf 8412580084404233699374) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622809) (lf 81373255860236) (lf 16711622809) (lf 16711622809)) (node (lf 140752589652128) (lf 108864268189756) (lf 140752589652128) (lf 140752589652128)) (lf 3244321)) (node (node (lf 12953329821) (lf 806229005090111500) (lf 12953329821) (lf 12953329821)) (node (lf 96718788228421268288241712) (lf 1153006175592333326) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 9372026984762366017742) (lf 3285391))) (node (node (node (lf 11074084997) (lf 9371720692151699734552) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 135802974240838) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330785941) (lf 130851816718356) (lf 121510330785941) (lf 121510330785941)) (lf 16846119099)) (node (node (lf 99516339626131) (lf 7084360459103108497438) (lf 99516339626131) (lf 99516339626131)) (node (lf 1532083) (lf 6936696422425988169736) (lf 1532083) (lf 1532083)) (node (lf 1135030266232471708) (lf 8707655926492527198244) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70926621089889)) (node (node (lf 121508719730843) (lf 8855446063959214129210) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504365) (lf 90169349013516) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443547813) (lf 120959567364166) (lf 16443547813) (lf 16443547813)) (lf 3211569)) (node (node (lf 88255274378863047984037892) (lf 1071955127001006092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602264933595480224) (lf 891809487940616206) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 70926083956785) (lf 3359103))) (node (node (node (lf 13355786375) (lf 837756402578964510) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 135805658841168) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120885333) (lf 891797393983979546) (lf 8120885333) (lf 8120885333)) (lf 139105067049149)) (node (node (lf 14429659287) (lf 8265105207707556298792) (lf 14429659287) (lf 14429659287)) (node (lf 466983) (lf 8781496930589865377800) (lf 466983) (lf 466983)) (node (lf 9371954918371161129118) (lf 120957285662756) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227907)) (node (node (lf 8117414157133615890572) (lf 9150666047623862812768) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103915996946589) (lf 108861046964236) (lf 103915996946589) (lf 103915996946589)) (node (lf 16040943843) (lf 1062971565098647632) (lf 16040943843) (lf 16040943843)) (lf 3162439)) (node (node (lf 8412490009117514285188) (lf 2023438) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126458200121478) (lf 1153030364848504846) (lf 126458200121478) (lf 126458200121478)) (lf 2056439) (lf 136349911965816))) (node (node (node (lf 774704907278172292) (lf 810743600907714606) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 104465417232550) (lf 8117197971152999383048) (lf 104465417232550) (lf 104465417232550)) (node (lf 991257) (lf 140747824168986) (lf 991257) (lf 991257)) (lf 9445872510601273245884)) (node (node (lf 101715631349909) (lf 8855274919476792344620) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023575) (lf 130851011411976) (lf 2023575) (lf 2023575)) (node (lf 6510321697) (lf 999895880608383024) (lf 6510321697) (lf 6510321697)) (lf 3260687)) (node (node (lf 855771900802187414) (lf 806241099449761800) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12953575599) (lf 129751768203276) (lf 12953575599) (lf 12953575599)) (node (lf 1135039063399416036) (lf 129757271130206) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3244381)) (node (node (lf 10920724719606218129416) (lf 990890334647713818) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1925259) (lf 15972810766) (lf 1925259) (lf 1925259)) (lf 16712114357) (lf 1080959577409585198))))))
set_option maxRecDepth 524288 in
private def p27346 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be623986f9048634e237cc3eb08e634e42b787930f661cc437c8bd30f0239a40458ae100a22f4c20a8d3500de0fac7368e35043e020c62f832102c204bc24b81269c83144c7204e718d22137a3c0c4730f0139be34585a49cd718d41974e69845211cc7348e6b04de2f62736c26f17a539ae1cb83eb053e1cfc3da87950ade34e2734c4731931399618c83ba9ca713ac2534e3587d6394a5d1c3e91c291e061f58d391c6a2d6a363c7570ded11ce1f5840b0d8e11cc5ed8bcd0ade1e4c3d9870d08161e047328ba29ccf144424583b49ccb102c2038bd702ee2e640b083e90646045a3c0c3970f2a1ed438e81610f01398e31e84008e431e7c3904e618e621ecc39e4e5f8f6a1df23c0c509032111ce20584090d8e101c20183eb07d211cc5ee8bdb17ae2f7c3e3856f17aa1e5c3cf87811cbb13ec25344598c32116272bc5dd0cf9394e191821e8f8f122c34587c69a43122c3e3c50f09bd1b1e114822d1a4111ce1f58e530ade1e5c3cf87810f2a1ed43e3869d080e1024205840307d2395c5ee8bd7179a0e6472e8ba31cb62f5428084a308e61b1a72dc5111cb539763ca87b50f8e1c7428686c708fe064a72dc1490916137c25c84bb0d1e396630186769caf0fac729856f0f321e3437a840b00f22c2a72ac07101423782729c40b17b5394603e89069c9f00bc03b4e4d87d638ba725c6190c2a138a724c6190c2a1362723c20500d93916714809d1c211c4e3cf87129c87171c2d24e418d16137a71fc04100d9196632c86650be538f613f85a89c5f38bc03b4e3b895238e62978439079d38de327824d1c6b15bc719cd9b00f11e0e40e878287530ea41db83009c630b0c160802a9c5f366c2b74d7389f6142465247418f1a1d026b1ce2f1ac613bc27d8d729ac738bc6ad84e71ac538be278850709fa354a716c025003601fa715c04b088a0f2a714c03500e9389e02083cc9bd300d403d8d9b0ad920763c6879889c301341e744dd89c20fd426e481781c2115a34bc615071237a2196c6150d2d0b5e15f835305b20b5c19680490392201e050802a8fcf01c415f87e6900b2014403881d0d76205a70dc4410be536660d68d988c47184c31142838df21ecc37341859c360614141880e83130bac17381889c4b144425d4e238a5e0f423b4c76907e5388637b87570ee91f9e1c3832c8dd71eac37547e38fc61f8410987e69c3f1bec3adc7b50f290b2e3ad82ca864b03141e542b7856e0c92312c6130c491f0603887bf85d60b9c0bf47598eb21f043df4e1d8eb60e7a702c18b1c09386e0c288068c3f184c18e861e9c3312240b681149c2f067c1df4e15813a0452709c4cd07b5384608a8e0f9b421bb2706c0e51c1710ac22c4e098df6381e3da86ef00e9381603780969c071e1c3d9876a9c03104402c80791bff369c04247498f5e1d223a9c7c10ea507b60f6827f05ce082a6fec6130c3d37ee2df85bb0b6a35aa310c6130c41207e40b881f0d5a203a6dac6131b6937d62f4867890370e342d14815902a1afc354881a8e970e246fa46e58dca1d2a165c2b5059537e630a862f0d2537de258815690130af41ac83110c0a0b62402c8090d6e1acc402480990321b044044df580e20afc31d83348f5b1d743d787ac9be7180433c481590161a9c40a42dd857a0b726f5c0710f630afc6f547a78c5e19da397c72f0f4e1ec26f8c2bd06220b620c2c18510221adc40141858d6a1b0c404418183020bdc0c24def831e1bbc6f6c7b50e3937ae1be832c8f231e9c3c847b98c2617fc18b861e8a9b148c2a6475b8eb61d1e3dc87469bd318ec34b472d8f5e1cb26f3c62f0be5379630482da81d303a4180483b857e20ea6f1c2bf0c2a18ec2f94d95857a0b5a16dc2bd05b532fe1188233169d20ee31d8d94906f32fc11c8b3685071af440e428185020bd4141446f907611bc41b470b8f3e1c2a6f0c491024919fe0ba817302520afc19785df060119ee33f85d70cf5377e30c80df0856115a6eec6130bf623726edc6010cfa179c2a04dd7857e0cb23a6c6131bad0e8e301867c86e30dc41d182e30e9a1d62232c61308c90f0630b81f30a52152a087c5d70bd2112a083c10f05d6041a1dfc3c105ce0efa6ecc6670db212dc6ebc31d0bfa188a6eac94b12c61b044b34dd3929a25ac352896c876b051422284b8874f0ed41d383009ba30bd41de4dcf86361892470c0470799237e309831d0c49084610882f70d31084630a84570bd21a4a106c20d05d2084246ec31d0c45236e1fe802a91b30c7c3124465863e188a22fc45f11c2239422e88dc88bf119446f845f11b51196232846f11b137360fa85230a95372e2fd861c9b9300dc11e80771b8f0a7437787b50e7d37163d987309b871bcc39cc79f0f011b8e37187389b8303f4066472b8f1a1caa6dfc4930be51cce3da87329b7b09cc04347259b4a1c926ddc0871b3b36743994db9892e10026ccc0371b3201da6dbc55704e208726dac31d0c4317e4310475f8f661d7a6d9c5b10ad936c62aa856c8e8b0b8c3a2874d8f821d326d7c7310f661bb26d6c059010d36ae0438da987d608726d3c6ed1b4b1ecc37c4da381f60c026d0c7b30e19367e3878d9d8f6a1bea6cdc7990f1a1bd26ccc1bf1b2f1bc4394c7ab0e5136561c4833483a7071c0e9802a9b27017c1ee4d9183e2152a6c7c0df08ad36361818339073d) (q (ReplayFast.packedGroup 6 0x9bc0d68daa9ed7097c022807e9ed31564759470b8e161bca7b3c23d00ed3d960b687869ec710540b68088838b01c405080cd038a00aa7b0c0cd0c16033a198c63506613d7e28a84ba9ebb15747adc55b0be53d6606680cf1eaf182c6ca4f558c120b727a9c09d1c313d461188eed8aae06b47764f4f80960f32141cef10506019a7a3c4151e8d3d36051843681af00a40ef40d181ae006c0684f4b893217ca7a4c66d15c21002793c55904a63c9a7a3c16d01091e7e3cf86ec9e8b0f341e584010a6614e421684950be53d0e377807a9e83199c2bf47a98dea1bb43718da50f513cfe00580869e7b14f47134f3b806e06b403d8daf1b6d3ce63ce8e879d0e1bea79bc6db1e6b1bb403d4f33809a14f41e84f318db21b5c317869a9e5f0e2431d869a9e5b148c2a54ec9882e3b223c8c3f70b010b8e3c882e29e4b01347924f2b8856115a794c5591e4f17142c04ef1882e3bc2792c53d07993c8e24284a49b47040c6d14f0b890a3c2a790c6c700e93c7e30186789e3b161425a83d09e37002c0414f198086035278bc68b09b13c5638986ff01093c4e37d80849e23190c2b84f0f8c8e16ec2b94f0d835a0872785c4e709493c2620e8db89e0f0f2c782c6070a81070e01c81c31c7202da781c05f00553c0632385bb0add3bfe116826f1dfa1bec0434efd8e66155413787610026087277dc0cf0c12075c18a8d949df309bc6dd8e6a9cb7107472d4ef781d602ca77ac52f11c11da63b4821c9de71dec25247698e761da2778c0511b793bbe0968ec49ddb09dc10e4eeb8b521374774c543089a0f52773c1af00553b9624381169dc700d403d4ee18a8e14b276fc3f1094d3aee0968eba9dbb14dc29f85f29db7125c3bc4ed9833a38fa76bc68b0da93b5621d84a485a301241684ecf9b42121c76781149da71b743e24ed19b42121c08c8ecf80221d3a766c43b09553b2e2438bd69d930144763c277010d3b1605081249d8700bc03a4ec189121e1a07fc051010903de07b80ff06013afe20d83da9d7b01440434ebb8142033a75cc48d091e14dc2f94e7180ee00040434e6b8aaa09bc10f4e418c760e241974e1184e636b26c6c16d1c321f1e00480848f6b154413985948f671444245841d09bd1ebe2a183dc8f5701443768da5010d1ea6043800b04391e7e6d2879d84de36b23c6c26f010d19fe038867e8f0310743c04787806a38423bcc41d1c811dde20e8e708c37089c65f42118c2a08422a2c6110a891836306861a8d0f183c34346858c1e1a121eac3c307a90b2615a82c886df0dbc6c646f9857e39aa207c40f080a1be23abc41d0f8d174e3d785d28dbb1ebc36e473b8eae1cea38bc7570e2d1c0e3ab87028ec31ed43b040158f6a0052393c7b50e4d1d563c6875488531e7c21446df8f561b7a3b3c7ab0ef11d3e3d9874e8db71ecc36d47658f661e723b1c7b30f0d174e3d485d288531ddc21443f38eca0fca3b0c76307e51d463b383f28e9f1d841f942e38ea20b8a36ec74f05c5005636e80148dc31b8400a46df8dbe005236dc6db002936b62088dac902f10cc40b454d8c2e15326f0c0711bc1236630988d89b97184c6e54dcf8c26373a46ec61311b9373630b8dcc824f01c4093412380e2048a094c071025104ae038812a8d2718543494335857e0cd2199c2bf06651a6e30a869a8d2b185434a412580e2049203fc06f00fd1876309861c8d33185434c40a9858602a216cc2bd05b1364630b8d908a97185c2a541b5858206d26c7c6191b1d115630c845488af186422b445b8c32116a3c5c79f0f15384604e8e1100f50b4618080ff05a2033275bc04d08863ad629f83d09d67106c2004ae1891e2b82758c17306013abe21c83ca9d5b0fd425c47a18f1a1e8202dc05b00ba0c02755c41d0916144426d4ea98c0219da0f2c64f094d07760f2801d03b93a9e1dd8311063203326f6c42d09392b8624685f2881f2b84206840f1ac11e0e3c185708f331b8c38a470f8f6a1c3a3becded0ef91bde37a86f70f1a1d5c02087990f0a38ec2b84ea58a5e389a377c7b50ddd3a8e23884a89d4318e41964e9f8c9e15ba74ec26912293a6e29781e09d2b0e0474a818686630afc1c383309d330c8c47f4e97857e0cc274ac2eb07753a4e1cb829e88e711cc202841117c9396e3e38e5a8e871d5c3a14e91885617ca728ce5111393a3e021813501420352746c32315693a2e2528e899cbe1db2239c4731a3d1e563ca87b50ed93a1e3da86ef00f11c1e3da87069d0b0bdc1dd4e83888610f473d4e81888a39da73cc04d079939de02583d09cd310f473e4e0d8c323832712c0f10165346e23d818c8e131eac3844bd7813a0462197c2bf065d11ce239864317ae34e473c86491a3639a269ec18d0e1b1c343d9871a9a3734f4245850f096e143c2458a3f08062f4c20b8d3b0f8e1a2c68d4bd788e6102c5eb8e7697bf122c7124bd78816101c5ef8bd69cff064c3ba87238eae1c8a73ece7b0801382e30c8e0a9cf715842af85f29cf334e43278d329cef2f6c3278bd49ceb0e5c0c84e73828a111425f4e6d9a9239a669a841517a53526205840717ad2f7e2058bdb0816102424584730c86100c32489cf17ba2f7c28787c70d1612dc68dce0d09b12b8637c8d3b082634d237cc409080e3522239c4730df2346a3d3c22d0add1e0624587c70f4e137a398c0710801) (ReplayFast.packedGroup 6 0xa72866c503084d39fe0778e7ea197096c03f503b8aae40ea864c0f1031d391e01f8e46a18f0c8c2ab8ed0a18b3a2425350c380aa059c04250c180460f041ee47a38b261e3e39d87a28e071e3c3818084a17f121c0b18116a17b09cc1f7cdc700f10fb61f6801107de42e4191871521771b8c11050b986460462041c16303221c7438d870f1b4a022404183e90012045285bc0a502e6049285ac2d303b542ce0a183b306d942c610081af03b542be04f80f901a542b66e180788a7714ec29a85f2a1570b3c71450a989d2429e2038426a14b0ecc1d785ce8a8b0c54064810a8a4307a42908544a14710242d78426a14306847b5509f845601da3e2c7c50d0d0b560ef81dd03620b542f9509d8aaa08dc19183f30ea21c4c3718119001e411a84dc48702294266276848503c9425e11685bd0aaa109c84ac7950ad93f5e24287631b4a13b47bc816b009e3f5a849c24500ed42161ce9084a12314cc29c8ae1096d423e1f5824b0ad942362538f210f09422e301844aa1130eac1584ffd8916143c7fe505ba0b601e27bec0611ef9407e09e901e90e30b1c11d8870a10f011c1e850858a16064a841c2c7104d42061ed84190a3941fe284818ea0fb0a9c1df507b8052078283cc04107a141de0b680fea0df091c03d44d389a636361c7869890eb054c03f40c788b23fc422b40bd818e02f401544e19dba1382439c87310e20ce443a4907847208d46964469813a00d4234811891f70afc15e8d8c91ef052c1b448f591ea241c47d8339120123d647a88fd068223da47ac33d068e23d21b8c0c906e1037606e80d900553d0e20580869e330af41618f18897f052c33584be9b1b052c1d9866b06cd25763b5842690ab36846d284151b1921462e1902e909f3d8c83786fb00063d0a3dec0e1005511e62a383e088d31c4c379807a88c70fec1fa86170c2a16a21b8c60b05b50a3e1478371109e11e4428437188fe11ec4ae428f88c611a4235885483cf0a3c0f383708f6f102c04443098bea0c22372c6e50f791d4e3a987b6a0eb0fec1fa90738c2e18542cf507180920332837cf6320db367c70c4e23903a10e4711506b88764172834c55108121d3a833c5bd084d37fe0288dfe9c47388c2b64e438d16390a832c7a900f1418e1f38acea0c309142d8856ea0bf1f1c08a505d9c52416e6e184a4a0b312142038760a0af1bbc82ac23900ed3c6e116826f053e1cfc39e87331b4a3c6c7e85053848a01e2828ce19000601d2827c77b094d413624b817709b538562438e14a09710ec785504984ee33a2167ce21084d040608082cf0199411e2aa82209f7303bc04e80b30e0a36946d08fb8a08b3a2421350438d321a4c17385d71bf9410624b81268c6718c43198400a07f065c0c3468586f21a1281ec0170046078a81dc271043d40e60a484b8a06f37743a683cea06b1b5c36a85f911b940ce3148684a06332bc6598647194d0e863528375074140be2ac85829ca71214729502d891640ae20e8400a05300dc1258076a04f000403a47bb84a201fa0fec1fd0f754096190821e870f0e1c76250239ee20492810c133203f124425c501d8a1e3c5a80dc043029e01fa80cc4491c35405e24b9015826a3b12809c49102513c5e20e8f16a023121c252500f8dde403611c8078a0171ce42515009825a05dc7624f5b8b0e16043188f5a9e6f08c40d68f36a00f12dc802c55d0ab6110c21e85f2a00703cc05950018e061dd2789c09d1e253ffe0b180849b3308c46cc4ffd8cce12da0dfc1ad037d3fee6d2873c9ff3149c291802b07be0f7420c88169c8f04047234ff78a1e12ea7fac00b1fa13fce20c8dde9fe310641ee4fef892e061a7f6c1d701a13fae11684111df13fa62ac85a49df7011c77d4e639cc60cba7f3c5230be53f9624a84931f7d3f8e2aa822d0ada20743a84fe1892a10027efc5550e9d3f7602c841101093bee0508e8f1df601fa7d9c0f51f653f6e2aa87609fb3148c0f981cb03693f5e264844d07b53f5620d8e7c9fa709cc0444fd18aaa08b410e4fcf84de3f362aa821c9f9704a47b781249b7b105c6de4fc98c8e1414255430986121832396c2771b5907f639681fc9f8f12ec25c86030c6217ca7cdc09d1f350e1e1c381289f8b10ac2254fc382d613b47c24fc1893612647dfc5330a7217ca7dece5f1f493eee7d28f790e061e127dcc05117453ede0b180fe9f6b3e040444fb380a23e1a789c3c300b2058c00a8f128a5307cc29481b49f6300f42228e81019e035430481011b293ebe241874e9b6715446d94fad9b423bca7d5c6010a81104e209874e9f530c5416c42c58052026c0f082c501611186230818e9f4f10cc22c4fa589da3c8a7d1c1391f4302840944f9f880204a431e832e886f028c2288436839b07340154f9d82ca12247224f9b82ca122408a4f998aae08727cbc04d0936126476e83d09f2b3d742004f93890e058c08a8f918e1a063a7c7c48702c63c5408a4f8d813602ca7c5c43b1c493e266ce80889f0f05ac2798f859ef23e0e0c78f818e421bfa7bfc03f00da080c04b4f7d80c60c027bcc4151ef12e8e0b18ba301093dee04e80b29ef305ac0424f7780b210440b18e099c120212223c66d088e12f27bac5591e1301c47844f73883210027b8c4bd02523dbe1c386f89e9b3d342f94f278a7a3c9a7b6c53d1d0113ae27584a29b57))) (q (q (ReplayFast.packedGroup 6 0xc022d6c5510b5a15aa2d0c6150b4147e624284a2803b00a400e80d4a3ef0fc42514adb890a2b6a168c0a105a147d63248e2ea3e7184c30a86d6a2f7093c8bd51f18c8647be34086d4a3db15442d7856e9e7f15442d7856c8f5309dc308c7a900ed0d3603b86f50dda1b8c6d28f3f1f99079e0f3834c8c1f183c3088590a3d7124409f84baa31f0b4c8c751938272464a857c4af06cd118622a85db0856469c85781431b29117622e8460a24713b489151e984da468a8f3c133231547961d981310351478e3238e2e9d8330d46ae8ec118d547862d88d66a30f1bd43d09186a3bf06c401551dd857a034a8a7c5bb229d0b361668300a3b712440954dc79b8e424a8e8c40923a1476611e8ccea3af101c6c251d58a22122c3bb51d3864640ea8e8c5510b25473e30c861509b94736121864f0ae51da61388557035a1da28e5c399194547263279102a38f10ac6c780cc9a7b059469e8f9aa38b03c40c951c387061a628e0c63d06650f862a483e086c30d8406851bf836214b23d3c5550f4d46de1cb91b6a37b0c8c4484ac389d22b0a7fbc48b1fed46ee3478640a373053c25e51b784e208a414f4fa1826a3e828dac485226146ce2439068a36320742b94fd18f2600146e28fd08e5f1a2c28786d68c1b1cbc30651af857a0b040f051ad8a0634128d5c003213546a62ab8592a34f00f407c809f019d46961028201060104a609b81289d27090c74951a38aaa08cc78651a1890e42728cfc5af1a2946762db8d869ae713dc6b951878aae461a8ccc23f103a15548cc8db0a337090c74f4db1845a36c28ccc6e30e5606fc1488f0ca207064c3be84aa9ee33a3c09a84912036440c7b85197801e02da052c0db014a37828cac13d2327124425e51918eb61cfa8c7c0a1026e41c28c6c13d23171244093515d892e45728c4cfc70801461e1388592a30b0e041dd5095a12a429a8c1c4ed21321df473a51818eca1cf27d1c4911f45141628281d9873606420e6c1d90399035e00d80d6a2ff057c8ae815aa2fb121c253517b85a6050c8bcc3af06d945de1fd8582995b13a42808caca2eb185c1f0517384ae43d27ccc1ad1f3145c62bf83fb096d45be11a8adca2db2a9c55a8f9b15cd104e2428557082545ae15e82bf06d545a616182bf0251459e21c905aa2cb028409b804905a603527a5c49b1e95429e27b90a6a2c70fec2c251618eda42a28afc2cf00e94576050812aa2b718246ca511386ca04c419a510d8a3a12ea874c61901ca0c022c5c67302962f7a185c3eb0b15079e18581e69ff317847fc4f37806e3cda789c4111e253be61168ef89dfb08b477e46e7844e1b9a85ccdf9222539c62058e709f1309dc7c4503f845243a27b2c4891ec93bee77d90869fd701647f54f3b84563cea3dac5b10f691a3624390b887db144c346401380260fb27dcc0311f7110a61268078820300f4080438b871640fa1e2c3c5085139ae1168e6aa15f00f485750b1807e42c2314c3750c5111e620d8478897f145425f4edb82ee3b6a1acc3592219456602383ca86e30c541b8481781be382a30fc619102d17ee2fd861ea2af0fdc2c151558aae08828a9c4911d65454624881330975453e1ce829ea29b19cc89d4e03890a13222c7c161025516362c684ca8b171214274858b0b1e42a470184caa2971b7c37e41c5807a028407e812d012201b40668313038a082a8a4c03d01fa3aea40dc81b0b3d451e2918d90a28b122c28884b8a16b012485a51438a02109a38fc7090e3d450628184a4a27f011c03f4e558272395289ec48f1f7d44ee248813f097944e6098832702ea048a89bc177092e04c40925135890a4172899c0090e3a1c1c059513189e6113c20684c8a25f09cc6e4512d848a44ae86691299c4201e2893c50921913fd63b58da50eda1ccc1378ff50f1944963948734a24712142534f71829e02842488f712029448612f8584a23f17f430e4e7d87e215b2256c43d095a39f288ec3c3090a10343a75009892e402288dc4850951446602083ca8e0705ac20a84ed090a1c0a6d5c41501091ba6021807e8dcf1b9c6d286e90e6636aa6d4c26f1b521e327c2c42b08a9169e0b58f848b43169c1fb85a0a22f02840914ee780c63b9a88ac0df0211444e34c869707060da2329c62b0ca537de038806f1bed44466d78fcca21f01c46eb833305ce175c311510d862218146ca46cd8d9a0c6c31050f984662cd26ffc14b103d2e162fc861c968701c487c4687970a08cc5a1438d871a1a62314c6a50c521a1a1c2c3850b491f0e2058dff1d851d1e3e1874705913e2620b8f891dd9365e6cb81c09c1f121c08a8e0f00f1207e33584ba902b205440f51058bfe4412880d1010229442e02a80570db94426004878ca20f06540d084dea20b0c5c311510386c212f2880c3e9010943fe2e486690b0543f63ca856ea1f70aa42d250f9870a375a87bc1630f9943d63398582a1e7139421350f1801a021a79cc22b1e7143be2fe8464a1db07d4142468d8d1a05ec26f50eb85ee115a381c703099143a6243832321721e6481d50e789de109a872c0891ff60a7a871c7330435438601f82cd040a076a86fc29d06160a7a86ec1532195436e09e807ea1b3090403c50d7835a36da7b3c0371ecd19c633885f2a0ef105483b50d584de434e3c68ffb0539432e02290caa1a339ec81650cf84de) (ReplayFast.packedGroup 6 0xb0c021814f019a02340864105820a054c3f4c255227d041604681048fcb06b410ac0391e2504160b1840b042a0c8c4c180ff0dfe1c84082814f224e27a2082c98302c60b9417987e513d2041407788208fcb0b9417982bd05864a1210ac163057e08544c180ff0df61c3c42f814f022602744f44215846e217c03e88b4815f0bbc179811102fe058c4de80af042917963b590a2842f3f6c37d40af815e0bbc179811102fe058c3e68093042e1fa415482a7133a21942f2842510c5085e91f885904662682057c2ef05e604440bf8163015e085c04940af82a2267417282f3057a1f9428487ed1bee1fac08480af0f91085e0a8899d02c61fa491f82171342143427b82331f1227044d98757137d1fa612789a1035a00e478989ab00be495a10bc163247e268411988b9096244620abca1512fe0bbc17982bf057a4a344cf811102fe276c4cd840b02c6024c0ab821504ae19cc1b28393076227042868083032209b438d87e31b4a25ca10ac111057e2694191885f1c5605520abd2911342058c2058111057e26bc2818215042e0c8c4d282570fc221640ab8f1907c626aa10bc8b510be095c0ad4215890e058c15f923b042e42fc3f487130dfe0fcc10a8088842f08942438163057e0af410b82131d9e020c3bd83932406129a4edc9dd13b60bbc179811102fe102c0b1809313de089412b80790dda36946d080850012044c1918a3893df48fc0b1840b02220afc15e89ef0dda1bcc6d28da10e420224042826d009e00243f1811304262164718803d02aa49441c982af0322109445d49ef9c5201d403c8037046a279c50d815122d5276e4ee840b13de276a531cda51b421f1a4f7c001000600b401b8f8f1446094c94749db881601d43768da51b421f1c531499fa51a25fc50a89ef252645a44cf89db1405298621c911893b738a4377876d0de61ce40b080ab057e0b0c7f7812b02be125c12b8a6113b2276c891929921512986241840b02d6298428192672532129a4cfc161057e0b0c4cd899f02d604ac24b89b2a2d327bc8b4899b133e102c038929b12e54a6632185ab22ed25ce07f808512e64a5e0279256a2d34a644f74fef85de0bcc15f82c302463fbc8b4529392fe285494689ef05de0bcc15f82c3140601c4248812b02c2061c949929713364a6671492990de54a5e2059297137e09dc044929b8dfe4a663909126a52f102c71487c30dda36940448085009e495c13b8998a5271244038902b8ab240aa948c253247d27be4ee89ef251226dc948925700e2280a948c40b00be4a443768da525264a561f189f8a527013c15f80851ef205848ae8a66a52301e403a8225006e48fc1f18a1ca51f0b0415e853d03c54a364bf928b811a4a2617882ef05ca0bcc1f391faa47f080c91f516b8ce645aa943c5030e361dec0c78475094925ee1f3897aa34f012c0154f0385820b0c78150af827a49fa78cc2c1058600f4781436f829e3c62165c33905960dba515c4970255227644e83411121179617882ef05ca179415f82bd02a242bc8d34a0ba2b2025a4bfca0b1c0a28ac1f3897e9457495c02f83e31455194e2fb8652a50b010c08680cca507098403f5281813a3e3a93fc49122d149f66d0868c9b37033c18a80d495b7092c8148d9b1e7d2b6656d8ad8956346cc558527b801a41a2788c52f1e2212da93cc71b031d49de050832b025149d629f8464a4e70b9c79852719b8612aa937cf5d0b0549b629e8f4ea4d70f94553526988724562933c503215549962d78afca27b123489e4f37813a3cda931c5c90a3d498628685b3084d45561179154a4bf02840945155864645522d6c6470b59497632784aaa4b71ccc0028fcc9d373a6c7e64ed3872a3b4a92ccee32097412c3795257808238c292ac23100ed41be01b906e8f331e645eb525387c63592928c36506c619cc0ab524f87c62daa926c50d084d492e767877aa4930f8c5af4f9987c633323d1c5570f463e62923c43920f145560d69154a48b14248555243858e07026cbc2c71b2e01ea920c7951e7d482e11981be93e708dc90549f193e627c4180504b8e72412a91fc03f241d48f61178b52a47708bc4d252398a0613a4598523781b63d6291ac231046a330a6fac5db1be93a6e0d58e9aa46708c451451eb8ce647aa338c65f0ce1485e11c9216a4630b3c03b4cc58472331218cc319021110fe21f80a3019d045e0898117001e48be1f8822086bf0d7c0694cc5846a33123e3c1630f8e426a916cd2f0b6634c2915c2fb05d2042290ac2351a493d3611a9214850f0ba417382868cff19fc0924447888e12f432d8f4c823304640078220a34f00f48d380d505860c02914c2570b0e19bc7ad52278c96394a912c1651735488e4e689cf0be548861fd84bca43f10245fd521d84da3c3290dc0a1243304b40664cc5846233121aac35501a9485e1188cce990f08c4643521584622b22909c6730b09235647188e90d5e2352906c3830b4909ee13d920ca3bb0b0c8ee5211826e3b12907c2bd0582076a906c27d0601464e0b1920a9edf39547d18f6f2325035e127813f01ae3782905c323208e003c089520987620ac246ec4b50cf91a6e798903511ba175c34d5207893a1002902c48302550b4609682d0a407190c1b25201882a1d3a8d8d1b10de93ea63048fa8a3ff1ce425451fd80be0f7a8fdc9931322)) (q (ReplayFast.packedGroup 6 0x33ac86688510b6e33a24f4ccd9008601fc09a8c4b13d232f4046906293d33364281899f13ca2ee24f3d269094927960b18e750e3a1c6c4f1c70f1b4a1f1a4f0c741053d276e2a885b1233527362838426939301c46dc49c78a263b5a4e2c493092a0fec20e868b0b8621442c0859f0cc23f9a4e1c06f22b22706741902c937f38ac60a49bd9dea425a4d9c2610cd221424cfcbb9081633624cec22d04de3c048c8914e9337389c7829118932b08ac65e498f8b6e102421349838276432a4bfc1631fb9224603c86f50de6207439c8edf0ae10d560a880a106aa3e8a3b4c2270ed11186230845a911717f47e2488985d2152a439c8731122222419d888a91230d1419f88908d8b25fc36289470d5e259a362c6ad0d8a25524bfc6c10d7e1a9c4a5404980920b4c0f1497b8ab614b24bcc5b91a6125ce7df8e269257122c78b8e0d0ead247e33388509237050404c48ef848201ea219c43301c202a23ddc0450f751cee0288daa8e2f17f46fe41198e2e1cec08c48dda51222d60488014822b1c3c08a48b3807a0af416180fd243122760a38f6a910700146db4865807a3702095c497057e0b0c095485f883a39ba42dc13324fd21662ac902c90633abc3f147d394da1f4c94442c185e20b9494782c104a6083a3e9c7d31e4a28923e9c015011626dc0488a3505e20b940db820b13ba20c400a82ef1ece1bb46d2879d148a3c0c02f827f04de3b643e942c185820af429e81e0825705dc095483187ce01043b047e5845608c450c47e389d244d23e1c76d0ed61bbc6d28e7085373fec14d408180a21e3200ac081002a17c61448096815b013412e928e80d714f4131401581020a2417882e505820af405780470f86005412d81db00d6083a00ac08105121f0c02380af05e20bbc17980150fc609fc418817f0be202b450489c913ee09bc0b1807d10b517c615e82c3029a01a406640ad8f861f8c418810d002a098405685f105e20bbc17282f313e229244f087e5140920c609d8fee8be30204057810d009e0f8c4e6840b04de1e3410acd9d234502b63f1810d0f86005413080811dea279450b8a0f138e00e43ce91990e01005642f80810512216404c87c3227e053409d804710ea020414480af009e0bc417782f3021a01a40bf827f22b210e40d680ad002a27fc4f68a41042a2762056c1ad141e271c4fa89e507861e7404e803922950056281801513c6270c0b1826f116500560d682bd007217c44e289f904de0f0c3ce883111de1bec05680148be317bc2f585dd0be2121c04e84a50ef636946d086db17460f0c911485f8102089411388598f8644fc0a6813b008e21d40578a09144627dc4f38503090e3b54027877b1b4a36845d189c88f8728e43e187e381021f2e14480988f87020450a83970f960a2417782e507760bc413f87c313c208a413787e3104301f444147c3821a02043e585bd08e60204057810d009e17bc2f585dd0be2238429788210f1a1f0a410c5bd0df61fb63ad8db08fc70bbc17283bb0bd6177415f82bd227e23d446e8a0a8fc33fec74947cb8102285414482ef05ca0eec51c8081072e020414482f105de09fc77a82290f9609bc4ee47cb857e0af4478891f123601f42be889c867b0d1c19e892a8f93011c12f928e82af0fc4254408192fe28540ab808113b91f0e1f19222821b01bc42c40af80de011c7184081815e02040868225247e1f0c11c8a288f87092c9194081815e020403c810d0816058c3768da5010a013c17782f3022205fc03c86f30e4214240c780eb24ae38fc15287e0821b02bc082c073012502061f1808112f602040578fef020a1bb46d2810d0ec30bc417782e505e647ea086c2bf058601443e18f7902c204ac24b8a66820b38a4761807912f2265409b824d1305020605780810dda0414038807500f200b401b82251e0648fc50e4105940a40a44fb923f044a01e2040c0af08160b941798da51b8a04143b0805f010202147bc81610fc61fb402092571c56278c08480f100da08e415287ca810302bc005810d02c205ac04087e304723f32086c10d0fda017c17282f324ae38ac08489e301e21f223f6c2bf0586476a086c05f05de0bcc086817e8ec304146d2840b057e0b0c4fc8071092204ac0b09297010904166d2840b057e0b0c3b080851ef205840828a0300be04323f1c2bf058628145158a688ec3013c3b087e3021a28123f1c04f00163714057840b05de0bcc15f925707f201c41ff83db02fe27fc11c8fcd04ee140c7eb826d0102281c3f68a010fc6133487d4761809e27e4086c07124ad04164fc8a2b148502be08289b7015e04343b08fef12f51d863b0897a821b04144db80af021a3fbc3b0c1350bba17c422591588e2706b41f9c03924850436037803b1e064a52082c9b7015e42bc046897a815f102c0b180af020a26bc2438a63250d04160b1840b020a043404e88210a06121c7c7909b001a1c4c6d0877107e61dec3b090cc90b300ec78148218fd602344c7410d820a023408647618aca129a086c76113da04344bc476182c6102c02183e7131e140c2438a630e361dec0c784a501d610e48ee410d8816058c07f8da50ed61bec72f80510a06121c7c790cd094e00442b28760820b02341f38994815f0bbc179811102fe0bc417280af020a04344f887eb011a26523f5d2691f71043617282f3057a) (ReplayFast.packedGroup 6 0x5e66c8bb907ce2b3c1a6899f167e446421c8cdf002e33945058c850122282465e4a0b9f4a3eec3c280011e4128261f38acf22320d344cf8b3f0872005c6728cdf090a13bc115905a933f0f9c567911908720d3466f801719ca267c0468cbd1772022c1498c84940f126c93b49bf9c4e017c7fc899a869b005c672834d189612244df8e2b182a28146428bb900a205b45678e4501162cfa4dfc01719ca0d34625899f177205b404286ff0e42281c4df444795c2111a503c01719ca0d346258489224e39141f38c85167e022c5674a0582ca449c3868f9a869b418c1a6849100e2005c672899f144e28940208bb9140a2cfc045813d011a01fc6428cbd044a05ac1f18ccd00be4464713843d08863fe47ea899b19d227dc1398cc3072e4392502c355182a0d3400b8ce509de267c85549ed9bde38a21aac041014204e42228fb106aa44ea1a6c49100e20d3467385af19d20f9c56783e3199a3acc2af899a869b0d348314995827a096489f434d89220d346428133012232f42df8ceb0ee3199c7af434d8ee22cfc2488071002e33945dc816b069a26523b8c49100e228144f68ce8852705ac2748485094a1dec3c287391b4a1c8c3b8808903220a4c8544a058b6e023465e4a03a4fa1dea4ffc52f210d27e6843913f0afa12f24f7d1770975005e66c801707ce0f8c5678ccd1c4e10644cd89e580be148c1ee4851805e3af482b86fa8aef010471383cb0c0e14942a0434d8df61bbc71489be8253389c29786f5103a36c2016c24504de0d3200bc0170ab233a41fd8cd9005a1bbc3b6899f144e28940948cdf200a3ff41e48ceb0aee16cc87984b6901f15741fb805f223225cc21583da8253214466c401799b20f8c666841907ce2b3c88c801710a2337a00bc439144a289c00b8129189600b43788709091638ac2008c1500de027459f8035016603ac078847b08fe38fc642874d0a22203a428c129189600b43798739090e13ec1f38acf223210e42524017802e007c7a241298252214464241298252337c4f28bb9092e01c40c589ef205633a24f7c02d0dda369437a86e3133e155c13b80870016000410e89ef246a2cfa094ccd9177204a460a802d0de21c243768da5133e214464289f919d209dc04389e9800200247c54851977204a460a802d0dda36944cf89e9167e00d44288091197a1e74137822b199a18442a7822290a32ee401686ed1b4a2b3c764885093f3125c03889ed9ed23e624f2c02d0dde1db44cf867323d604fc5ef850f190a33646758f7524c233a24e4d17f208121467ba8ce88253125c038802d0dda36940949211177205844ca4129892e01c401686ed1b4a2ee44ca8161202a2cfc42883f7025126564cf80891fba09dc6668f6919d1214691a8bb9005a1bd4371915d064227242a785592092087a111c49700e23dca094c49700e2100420c8f9919b100b64f28005000200b459f8e2900f230544288c4b092e3dd46748bb9246a02844cf92110252058419082770aae02146ce822290a327e466f89e510a232140018001133e280a428c9e5005a2cfc0178acf00f202444ca402d93da2794016807f10a23214045814113fd21464f289f919be000c000899f10a2312c501cf8f177121464f2802d13da01fc4fc8cdf026a04ec60a8cc3006233644288ace93db27e466f89e500060004002899f044a01e459f8259197a27b46428bb91f1e09bc3c68c4b0df61ccc6db821d19d2153c78449ff959e00c460a49ed93f2337c1128079167e096465e8261198627940018001133e27a45dc89ed189527e64f289f913fe0894000800500de096442c8cbd19d236dc37187011b7a2ee24fcc9e513f227fe59f8035137d27e64ff8c85005a01bc4fb901b00fe216466c8cc3182a04f467489f90062312c567808d177232f41398a018a12020a4ffc48b005a14441da8c15006a2cfc0a4807e93cb33644f28cdf00ea2cfc03789ef011e05240458bdf177232f456786670ce633ac66188590b7e0e6467482731de21c043a0829f044a44fa4fcca27144a0e6c1cb8ceb197a3ff433385c9088610f493749f784c221d24f7c9ef13e3054c4f849ef99b232140378cc313de01f409e814f189630544fc89ff19d63ff421c89f7072e32f40468bb91f722b3a4fbcc4b0a1210e404e89f70e3a1c1c71249ff933e14341cd89f70e421dc421392610b5640bc67449f9933e199c67588590a1a0e6c67492610eea1c8c4fbc19102c62ee24f7ccc3190a01bc66c899f13ee199c67589ef10b214341cd901b00fe33a460a803b24c239fc56749f79fee44fc4f7ccc3190a33ac1cd806f19b2096483e8cbd0b7e21642e7889a93cb279403a8b3e93cb279464289ef13eb051c4f8c261227d27be4f48c4b01162b3c5dc8051011e32f44cf8cc313de3054021814100fe0894137878d064627b437d800f21c527be6618c4b00a2267c04e89ed8f1a367c34649e981162b3c5dc8051011e32f44cf849702ee04bc09290411c5a0c847ba822519d21e346ce903a93cb33644f4826104b2330c65e8503133e2ee44f2826f1896125c4f68c15202a05847da8e7493db267c2818bb9072e471438e871b0e0e36948848f8a93d33364281913f13d204ec0a68c4b182a02745dc80f11f2527a666c8cc313d2305483188518a06267c0468cbd072e03c421d91c522061c84321864b0ee2)))) (q (q (ReplayFast.packedGroup 6 0x112a7dcd00b0f2d3ec613985bd0f261e6c40e83750eca1d0c3b987b5053e1ac485147618dea20743b04fa781ba042274fc555046e3a7a737c3b10da1220e2ac85c522e512b622184ac8f7b08ac441909e8e8f012c1e884371ce10126799853d089211040248f5d0362161432e85f28e8b156428c851f06e710742e18e6e856b0ad41b9874505c117fe18d8dfc87070e0c75042e18bee0d1c16442df85be0b842fb83470d4a1d1c81941eb808207ac71f44d9892a136218bc5ff062e0b6a073c0e70f793e5621580c6823f10bc060811f01513e4e7578df90b053c6632791ec9c3f08a481d4a6d9ed614f47999005096a448250dc43913fd27be13081530ce627ba50ac3b9138d277604e8f92934309dc4abc0370462184245ac8b514a9219624284e921191f1604e8f188bdf00bc50d454192a628544ab42c1858228d42a08fa7045a29b2160cfa70582150452d87c5251617ba3e2c2c114b615043e2823913411f162a0823314b517be1198a2085830b0452d8541009a17bc11c89b685831504112923f05811eae3d58e4e87e714bc1f947619d4a36ca316c273082e434a1bac4090aa21e4c3b2860f0f361d0c6d282730f6a36f4044829f21be0dd493d84c5221618b43e245dd857a0b0c43245419f4e29b47d885dd008e15042f7c251055a483a2eecfb91f6216ac17882e5041e28d44c88a5513ba014420585dd0ec243522eecf950a5e36c470f878c8a8317bc2ee854111c13ee67dc8fb09f4f158c7d34fb98116005452a4fb193ba23744db8a5504de1f4c2058555005a0014000821d1f5b36747a14fa78fa6295246eca3511ba29527d1cea50ad93e7e1378db123220a727cdc73f1f331ccc786476197721d827cac045235d3e4613789d28f2b1e548334f2b8a0e345a10ac26f042a1e72738c5391ce1323e6478f2b1919227e24b925e8943227c45284a1115d178e2f1844a835f00fc0d7499d8aaa2672146c22d051932e6116823319711c2e01a870a990f08e46434b2ba1f22caa7b8c03b10e93d7e115828c835f08040d7470b9c521c2c05c4f539a5a08a45a74f2b89da13a464540bb862a02ec79543e180c6106c1f041af835e077a7a2c4170aa2286a4bccd2d12f234921e0d1fd07b6106c1e04f3f8c2618543674f2b85b2176c0544f218b5e35da43ec24d0c9e224243bc37d065d07be43c887d094221da0f5c1ef03d53c66018843b200538662438e1909d23eb278bc16310aa49e2789c56108013bee7de858d82d6121420585030df61db43c480890b1a4332779c7850e46063a2b2c56522453a8e2438ea322f93bae27e864722f93b7e132913e9db3428c3b6875b1dea3cfa4fcc48b00de053c740844513f212e48dc850f0c663aa276bc16b1f0e44cc5044da79b4e3de276ac61d1b9617e42bf4ecf88163fd48334e2d8ab204f424882590b8a38b47e585829d7b05ac51241eb83d600aa757c6370d253a0e90e85a483c73b7427085f30c16078a73fc03300cd31de00b8d0703f62bca2fac449210d149e29381b48bdb17b42f3849c8a5706d42f685e70a56481a186c16b02c631da165c30d0bea0b2a1ebc61f00560f5c073845a98ff34c41918c7e8dd3053437441bf806606fa738cfe51f29398e08c878482fb125c80a8fa102fa260c7314e4382f205ec8d24cc3882a330a6e9c38719d1367e0258fbf0799179683485e4997f00dc92a49359ea6367c83b492f858e34c2494c52f117f4904851483784663bb23fbc16b14111fd60788f7a8dd3098437447539bbe187c315c1d31c190ade31586510ea60ada3f8c2bd06260c023d6c6af12d1131e49a892f098e22fa1fbc34b068624a2184c3f507ee190214ac39f0f5a0c22146ccbf106d0a2e3fb828b0fe20a343fa428b852a0a2c3ff47f78ffa1fbc14887f6925b0cec1a4834512593316362896f92a6374c4b78950967334b46628233167138c621e8fd4937f01044df4e259ed6052404c4e239ef240048534e0d808237de02f806c9bdf2b745dcc1fb002d299e0b28bb8941f08d453349538d02254a329c6ab141d0b0602682c086830d043294dd98b7a47826e0c5bd233936e62de919e9b5701c48a94d73831635ca656c503195936a609a8efa8f6b105c3da4c858a223212677c22721ad0e1e0508386886f124c21b44cf82f647521c5c0db0715039607284ce81c303847d34a11802a284252dc7d314b533ae20e8eea99d301c47cf4ce7a3e6376216ad1af05a90b1600d82c499cb0fec7e347258c6e10020dfc79d0e4a06fa66fc4ff20b5336621c8ef2999b13ec76a4cc39fae1c0c3769026997b181c2254c85891640e2625c5b72179305620a8da50e9e00347bc4bb99f3613dc0778f90974716bc8e84acf883a390a534d05b1c461bd2533c239045633ba531c001000a36a24f1c76d13c61daa524c16310c529162a3897a837f07ec1138ef5037d290e2bd88e09037206c13f4a418b3e206c7504a39873a34c2515c55120c128a62f685d90895289e6e5911f1ced289620b8fd29447012c1e54a1b84721ea22bcc5791f55133e2678f2a943309148ec4a17806e01da50ac96f1ba625c64b7897092a7254c6e9896f1429254e35386af0d42254a4b8c6bb12e125be36086ab12dd2856353869f129d25be35b896e941f1a7c3548948853709bc14d878c941313cc864499f888a3dc21a6d04b1c51) (q (ReplayFast.packedGroup 6 0x3c661248f189ba704d40508dd2a0eb10e48084e1b883a41d472447e19c2209cc3f045f5a10e17d470d525f883a18cc6df525587ca2a0a929c2c7087603c405a47f580721fd251cc3971471494656e864b160136fe20e90731b7e1002921c5b90a0e462232ec5c50cb94906020820324810c261958308a483094c799853d087a40142c2865b03bd48fe12792088cbb095c32e902ea4773f345634ceb82c209b4675523792560f2a836c68b0a313e6e11f8f9aa04708bc7764f47a0da3d1a7b1c26f02353c5609e80a72045046e191848902da3d8c37d870f0e663c5408d523594520f42919ce5f199948c61148db78eda1dac3998da51b6e002c6de51a78486389c29792189e2b003c10d4ee59e2a3b928d0c63f0665326e1f18c9aa32f004c8d051178e6633ba82ec77f203b1c2405a45a18c2e1682800c25510e91c4e11787129f5b122c80e4fa1a03611140a78fed1d013e3e29e85869e0f09dc7d68eec8db7176c24e41df83be07740d8860b0be5153605091a6857704b488b42b985720aec36d42db8c160c4c16d41f183e21532750c709232d3a467838e269be305b420a8e0899d3182c6f8435f80e2126c7ea42d78c0e3a420c3c14f203601bc24880da81c742ac1f4905c81b702840218fa1024a0e1c0c3835f01b6038c7b082d7019902e669984e71a6902d605c800301691c9602c84111f1e000c7bb41f7a0023af209cc139092202847e583871caa010c67484bb09a2066c1af9237030d074618981d122b507ce0f981f700550cb6750872506593a1e743897ea4472ee46864651868e194290ec3b30db13f5e1248fd6a43315447d8856ca41f00bc8ec520d889e1c0e02c87029d0b0bac74243bd85da0be41de507d86b641f2372c7d3144119462fb82e10dca1942903c13b25053fae1918feaa4070c8c62843bb85da0be41dd51f5a3ea34046ec8d64a3eb37046dc8d12a3a709c413b8bc09b2f00e46cb50ff849a47d26ffc22923a5207e0a5881e942b171c50a4a6d84ae43fa4b8c50f1bfd1f263e48a6c8783017c1e043f786920fda06cc6af12e102ee06c80ba8a93106c2a4461b80de186a8c9c23723254436246910c9b2f091c6cb51f5806a47d28f1c03523c525c62d589709257143c49551fb82da31028f0c1a50a3d47761bf920ca3b7155c01a87a89ba30ba46e842e186060b828ecc16b1c114756208802ca3a31c3c39989f2a39f0c8c08b51bf859e01e214ac303052938f630b82f905fa185471e421d8a060872789c9e3219932f632d8582861f003c0de41ff861e07fa48cc5b71b151a56007800b1b42369448c41d5892a3c4a0e4c1c903aa00aa31dc76b1b4a0e2613b87b686eb01042498e27197a0f2a161c339068e225a07dc0fd01f614448df40fb858603f407d804123a2106420e8e27079646fc070852f085e022c054813302ee479c5ef91cf09ba18ec32183890d2a3b747df80910d3a37fc00b91d506ea46c66808a1787c633da1bac08b0476285c4da8b6b16262e041ba8b7e942f476450b8dd9236147669298d4aa3ab34b46768b5717a23ff469751d18586009407e80fb0082389c1e591bf088610bc245840101523924292813321f146fe0208e270796181c217844a85e70bcc172810aa37301c42488f68999b121c66651af82ee4102858c40d00b205ac0428f819f0239d248cc1632201245e17482d92161244e22b822308b12446243908c91ff36742a6859e91fb23f447f89110d4e243247fc6ad0d7e246247ec913122e1aa4485429991fe231c14c88fca33f42f41e64f01882a121477f4dc78b62091431682730002371a6d3cda71c5124263ad8e5f0a02191c8fb8f0086eb16c41ba91ec88fb18d433e446f88de11c423e89088c1b08e461b41ff8c1a07fa8ced15914523c127cdc5551f3546461748f2c86af0c441ab83ba8bf717ec2c35185891612ea873c40721cd0066012801901991c5e18d871683eb185c0fa83009ebf1efc8c24d9d8b3e07d42d24b418a7a160210ec40b13c6109a016c24504de00b42aa8005000208746ce878c8c370a347af861b16811e5628087951e1d42ce33482d304ba42ca75cc25d0b0d0ed674083b51d6e3ae2024c25d009146262059230a30f101c27a85bf084d45fe4af89610d6e251240fc515103d45ae0d481890c4545a62579118a2a70b3c7b3514ba23210f42218e2700be01041fa83fd091e43cc7818ff90be544f620384f5226544d66e5911f07a144ce8498e2120cd44861d989c6a21336942a8874f001a36f287dc26f1b9143e65709188a1e7186430b83d8a1c744f48b150d792ce25a435b894aa193171481750bf8a8e46fa734cae11cd10d7e17582e7030d033e1af80cea17b3f94815509b829a432a834c48b0a1e24ac25b42338aaa08cc2b6506387e215aa275c4850c8e13aa7cdcf9b0539418630282d88f47089c3d1504b808604d4824d03301311fa609d87e89cb318cc72c420f85ea0b9c107503b84623e2281cc33506cd37fe2458dfea067096403f5027892e049280ac06f137d3f362a8840b047209dc308800500023eb47e64ffd848a36cc3c9879b1b4a1b1c6de800121253fee27490aa9feb132c13686810b493f9e0508fca9faf08fc6764b2b990e2caa7e9c10f210d3f1e7459066822b045437d454980c615241ee47a384e21e8a7e2d187213d3ef63018fbb885a) (ReplayFast.packedGroup 6 0x22c0998771167a2dc422784f1035a089c3ce8f9904de1bec37f83f10e661e2c264821b02c20c848f341bf8f1a02642ac843f0f1a4954037902d07c6357421f878d24aa0f8c0df89f51a4906fe1f181bf045211520dfc1bf044e3d8a0dfc3e3037d1e3621f83e3249e022c01d89f71a4a1e342238fdd0dfe1e2c11484551f3209bc1f8811b226231023c6c3e3087e493c01d89f71a4a1564037902d0116335c6348c9f04764a9c0b1811688ab3d8c622444782d647ea21fcf2507c606f65f281bd002e00dc3c64145808203f40a2843f088a3a0422a844691ff0f8c94f479f864611a23c6c79f213d1d563aa8e768eef05ec3bb47558c66406215cc1d51b7d086627990b0837f06fc55a41e7828e34920b7c16f07c635520b7c78d07c60f4c94e805911ba05bc0f3821924da0ae468085c50eaa23fc01b92a891ff2b2c6228cd7005e37c215cd26d1e9e23741f182b914b2005c5748fc11dde05847ee86fb0dde08c472742b99eea49b402c841107c60ae401b8d5d23b2328215ccacb1902483c66b421983ce1e3494e83e3037a0ae4635872504310ae63c6929d03ce06f4793805908220f8c7ba80171aba00dc8ec8219812232820f3c16f0f1a237494e805908220f8c1e9821903ce171415c875516d631ac6ae86e902da34941918ee48eab3d3c299804b0ab2107483988ff0d1e4a5215cc3e316d6023c825421987c6079c0468b6a83cf1e340dec3e31a0105be94e80590f1a0f8c1e190bd25563c9c951816f24d6005c79b8c6a82df4a8c3c6929d217a4aac793805908220f8c1e18f751b4e062c95680351c52382437a86ed0de61cac3aa8da505721ce46d68a57002e35740b7911d037a156412b8a6d2192394c6b441bd9a4a091c1639227035a08640f381bc9ca7190c72952ad87c649aa6d3c05908220f8c9568ca11b4e3572951c78d253a42f495580910f1a4a7485e92ab1e4e016420883e307864abc95192b125661c9463552b39e6e3102958c3e318121c9460352af8f1a4a7485e92ab1e4e016420883e31eea4ab41a68d5ca55b304c6048c33006e4762955c41107c60f0c60d8e290dda36946d692ad25563142956cda1090e3b2c10c874ea5573dd41a68cfea17b1e3446e929d00b20f8c6808a59186a2dac037808d04b2023c5748f29194203bc85e8fc31ab94a8e9518c12a55331ac6f88d5ca54f01641f18f7912fe31a2950c91b1ed51e361f18d55253a3ce49278f25002e0f8c2088059008e4a8469281bf0f1a2ba2952c68d01314a8e640928118891e3611d878d04de06b437d86ff0e661c8410d832318d63dd40458d5d194205ac2768e74a5431ba43469207186a32849408c6a93c327843c6529f87ca2ba221ac49d0a5610d401540a38146028424e480780e2201a0e1c7070e4e070a40dc81b0b451b6e31986db0cf14a761f18be4a53701c47e084009bdf37bc67651cba3963492947d28f15d1472e51c91cb19153ef67de9086a533421c2bf86030c6619e27decfbd0afd4a3e5dc8d00a3bf16bc61f51c59f9a2bfa2b5c07101420a2446e804d049e0b4c2b591df0a6e40f20a8c53d02a13dbe2228f6ea2cb10a43798739049a459200ec445003943fe2dc90fea2cb140c94750b585a6050c838490987f6242275cc6ef0e661ef200ec24f003915ae503901922c905e607e8178865703f48c741e38ad60d248e241518ce63ae206bc491009a093c09f80d71bc2049c29b8029014e0cac0f1401da16a0544169801ca52f1a7428e5295a0320f2a93ec5c324f9202e283880aa3f313a48fc5293890e079283dc43d1e65401e00d907a9fc315747f042338eda1d6c11946cf8cce14548bb8f3f200e160a1dbc43d1f7e1a2436786d5076e188a8f5c51523d5111e29c8533088d045608a8fdc81d3368c07448658c862192947c64f24ba4a1c448528d9c5630fa8b0cc010b662ffa22cc491103d05e67d68757028a10fc0bc8458a0b341648b0528b9f9a2f0a944c50322bd055e32781571c6d4936305844aa3d31d6c72f864f02ae466a330c6610afd217e8f4885ea28716e49264ee98b7e450a755c41d00b236943af80871fba09b40b085a31dd23aaa902c321013648121b9c55906e533ae11e80370b7e14048c4490980b236943af808719d63f723cac50120ce1db43ca8909250f14bc92349e18e0209bc4f050c5890a13a486290a8a507013c38850bb82c227ca78ec9c119090eee86e80471ed63ccc29e825f0f9212c425a8f1d0c2618541dd85870ab21b4c2e746e180b21c4437083f121752f5e01c87108e2b051c865430f8a06326a0e1c03904760b1c187823b058e070a346c147250518263049086852306b401c809d06461a3416387150e561b8c0de829104351c4604e81ad06461b7c3888bd69e8f01647a341178646045c37d528582c6473a12ac255029a44fa824c04320910b4685b82d09cbb121c3278e5ca3ef193c8fb919a83ab10740ea483980fe12c441c526f887649ba831d06314364972831c64f20c6079293fc2ff05f205fc7254f999f321e7208bc70f0e66045a93ec5591e8124a64948e269faf089443a8fd6a4f7142445f4a399472345c1cd8ceca1fb16e432390fd219949de2818555046e1e0a7ccc22704de3e6437d526f8eda1dd472f87070e4612ac05a834703251e0e327804722b20f3421c852f0f064972930c7e90131))) (q (q (ReplayFast.packedGroup 6 0xe2c0388c9b0ac61f4c0228a4716be33dc7b3826f0dda3694020919f0f6e05ac6a2438b8076481a1aac04519ed04de0228d37008a2f6402280b9026e006464d8cf71a3e318c1cb826f140105960b28cb5045233020b2c22f044e33b209bc017008a156409b8f091a92006405c8bd919361564784804502ca04e46d484391a7e33dc1498d4482cb15647848c9b008a05bc0b2813d19ee347c6148d45058e03c4137816b10ba21fc1c5882682cb326c0228d3f19ee30a46a2843b052504de00c8c9b0172011413184c7002e2d7c2ac80411e12132448f842281730064022808d017204dc441825702ca331c5ad8c5f193234cc01b84ff090e423432190c882cb326c5af8017046200dc03b8bd906aa34fa09bc0b9011a006402284c7026e331c5e98b5b1a4a317c64c803700f61bd437686e31b424a1209bc045011a02e400c8c9b02ca131c5af845d006e2ec409b807888bb01dc5ec813786aa38ac09b435588161bb46d08da50f8e318a09bc6ed1b421bd43718c61250a347205cc08d0032011405c888304ae0d5409b845d198e2d6c64c8d33046213fc43c8f750a31117664d8257110601142ac8f090a3211745af8231002d11766b9887886ab02e44418071011a0064022801706aa2d6c6138c991a6608c427f906b24b2120c8158d3486ab220c04680450ab201047848b5f08d634fa05cc08d003201142ac8165098e136c6638bd316b6326401b807b0dda1bcc3b187210e720d547848d33017234d40b584151e16117470144c7898e2cec11a8cc089b7005c00c8c9b008a00f42ac83551e1213265af803700ee1bcc39c83cb087234fc7d28d4482cb010400b8045011a30a401c8b5f1c4e0f2c297843902ca347a263c231247911562058b86886b10d424e843107c100660458018876f3574635816d1d8105161188cb504823302077c40b09ea21544ae4019803203bc02f841b2232364c8a58ebf0a9243cc8dc843d1ed20244189858b099e098c0a2827f12e60b941608a3504160a2a0a2c65b0ab2098c81785990c821f9c6eb87b321d503be00c8045012234dc5238b5f0ac61f4c02083b701de162c211801681df01042b187d3076e03bc5af816f002e08c421188590a22098c3fd87f90a0e0512211c037046201dc377876d1a9e35148c38cf6876f49f42e185150cce14e41db83ca828b24bc61740198122051402f91191c4e3afc2a485390856112c00c80fd05ca082c70644218a920c4e6ef8e0d04160bac22b41f189d2121474590a883db2c1c5a58b211632027470c40199c4e446402f8ebf0a66106c87982d708561524020810f01fa383410582eb0626115c8cf8fe50d1e441c00c4145828a011469b4145808a34fc022809108aa005c523804116be33dc1e584391c4e14cc2b187d30ab2467c00f81ed098e05140f8840b084610840718b8c83e33d9c377876d1dd2353a0f6c41d008203f480c806d0d1e07c40f644c79eea33dc11e85630fa605748cf82630f9d07b60f685a888ab024422a8017008a010467b83cb1ece10e437987391a8a13a4791446b879630a421c87e31a8911560228b5e887f42a43b9874107ab089c8674183813a060a17fc64323f108662ac841d138a1002103d11322f1076610381d11eae0f420c1ca03199905be16e860b0a7241e20b2c2c720de365c75086f0828b170c334912081df399c0a240539b5e0c8c9178468808b15641f181650512171446e818300de023412c8f2921921804029808f008a14d40b7900124be406c48f8e2d1a4a07645498be3174a2e3c5f58b9b01de0e6c69e405382ca060c12c808d00de17141f183c30ab205bc0479173203640b47168d2503b22ecc5498be3171e2e6c019805305fd07661f181d904321bec38783e522d90bfe2448710843331045608c9f126a30220c1c1651e4e05942ac85c5030645cc0b741d99fba111c1f192a7193d060e0b78183249d06fe27c81d88307060c0388559205a0f8c0df921517ca0f8c10c86ed00f6393c01b821b06aa2b2a10cc05907c636946508f791ab906fe0b283e307ca0244574418382de0f8c6928219164e3114123803702ca17142ac8183188201ec37686f30e422e6c3af8da507c6104402c92a71fba36b420e848b02c209b43ab85a318e2150c1cd83d5089a136c272846b0325060e1f18d2504322c9c6228247006e05942e2855903062e6c0df8f34843305bc7158559030640b4245841d07c634940b285c5087e485417f815504321f3c3ea82a1054e3fa43ec874b06721f5a21fc3c3167a2c745868039013a0c8c0d6822f0dc10bfe1f19215043601ec37681bf17c9086e01b8035182506fe2088eaa83070f8c6358e2b07c634940df83e31a4a0f0c02c818300b20f8c1e192150436335c79b8c3284373d1c42a80031e6906fe5869215161a2f8c5c784890f3d060e59e8b69163a12245eb416587c615640df821b00de3dac12f804502de436c43a8149205a247c692816518a231a46208c7109f242c45cd4165837e086c7b5816f0292011412f8875123e0efc1f191cb20361564037902d21b61f24692861905fe0bb417c85d50bbe18545098a5303060b6474b8165098e22dc19f88c0843710fc92741bf837e05ba10cc2dd0c1619b425e41bfa53a0f8c680843f037e23fc7ba83e31aba086c927803b07c6481c69282191941086e248841107c6) (ReplayFast.packedGroup 6 0x67404c43dd883615241ee8ebf0a560f5a266c8d311d2239c472869f18fd018e00f80630ab201bc7b48fbd086b14e47dd915880c7106c2ac90730032014c00f820d00de3da426385ed0ac61f4c2668539083641cc02385ed00de10d40319159203218e4319863f0b4a09fc173837f0c461b4428b8d63198a345c0fd8c7f11a510d620d84350c72167c29483d71d7d10d620d843488d72ee463b92231bde11ac68b452d8b0237cc8bb44c78032014c296801f148611e689f812f0131028e2bd90871ac6145c225860b00fa21b445181bb1119008e0378f690836156409a8da90e22112471e857b1e96028c2a3802312f5028e02384990936125c2fa80a308f2363c26389128e23010c09a807e8a5b007c2b187d300a606ca264c2fb08ae0f820d9c41b0ab241cc0378f6925364a64264841b0a8e14b40d9881a8dc3140c5614053803e01bc7b485630fa6106c2ac85c520e609648bb86330b02180433c821900a6198624e8535885a4562029c55920e6158c3e9929a803f005c0298045003e34da278c69d0a2d007e029801f16d50dce7158b1c803f0dcc00c801f1106025217fc2250fca438a00fc03706e6014c00c8d25048e007c947820d05fe045c03d86ed17ca21546ae4117a37231aa00fc01906e6106c2ac85c520e60a2446e801f00a6349412391b915d22f946358d5d02da045c83b437380320dcc04a44cd8eaa15fa1b9c05316d6014c00c8ae900a60dca264d29b0cc23d2a1b9c2311aaa00dc20d85590b8a41cc14488dd00ee1bc437987090e722f94028837318d6121c6f88d5d0f8a30d402583cd233e0f2c2998fe508724064254868f0cba190c27885a486e735542ac85c520e60a2446e929b1eea15fc1e48d5d0c8610e488d4053802e00641f3804515c600641f3805315050bfe42c82630fdd007e44185c50ab2007a029c019012a00dc17f91b907ce006444180531e9a01dc26486ec80a7220c2e291b90ac61f4c00c8373156e34ac7a68e2b20de06b40298aa889932a6442a8ab886e7106c2ac9073003f216424584c9099a007c5a185390a660dcc32d91ba899b132442c801f0916106c2ac90731fd2168c347854706e619b430384b7099a3afa264c859004e007c20d855920e615fc336865b148a0dce2f984511d7d0bfe00b801905fe0f9c579431d863a0dca17fc3e70992076420d801905fe2a64370848509d200dc2b187d30ab22b5c4c98f67047a1bb48c485ab0a6a05b455c929b10ca15fa370c4fb15ae1b8411e848720b641ac21c8a2315550bfe1f384c903b2106c00c8a990e22121427485590b8a41cc01b85630fa608c403b86ed0de614d439c816d15724a6c1e4857f08720bfa388c01907ce132401b871109f600dc57b86e1090e42343218a152192095c928471180322a642058ac500ea1bb46d28da10f8e1b862ac8af71e122ae2264c3e7099114d62058da50ec63fd43db44c980322a0a235c64b21890dce12b908883b30064022815b87ce2b8a0aac035182102e61c991ee803302e40ad837302b6006429a80b902b613248dc805f003238ac2358ebf02aa0b9488a81d888d711ac0ad44c982b6006426485359106025a264c0b902b646e402f8019223238ac21e8ebf02aa363c0ec437380de452c7b4430d82c6292403e88b882b702e40ad810d0619056e1b9815b0172106c2ac801714aa29646aa8b6b0992446422e8d25087231ac123848719bd07660ad8d250172106c879805f1d7e389c299911900820064706809703b20a9415588b5219221cc31a82d6894b0b1c21d80f10e150dce00c815b193a32045088a130172106c02f85592232389c186845d087214cc75f8b2d0992310416b8d2520de121c3798739094a12a427e864309ce328c64f83730d16075424a84f196861902210c71d0e361c3c6d2905e82b7056c2b187d301720c36037803b061a106c879919e861b15640378eb3011a017c88c842d08423afa0adc30d0172056c8dc85630fa600645d58b9d1c5611ac5c98a0517ed0c360ad85630fa60c34235c0b9083646e400c848b24fe44647138443087a14cc27885f2861b11ac05c815b2372158c3e9801903020c3429a45a98012382229ac0b92372006471584c9229605543e68f6889f308f48c444f1812e196c34785c521920a847f4446b82b6158c3e9801908d6005c7138e2b099206b42978c0b1b2e3252235c0191665109601e880682b7158c3e984c9084a02e400c846b0ac61f4c284815a89b700f426d415b8836017c2ac80412232389c11185331d7e43cc0ad82d7233e1f6c04b851f0e8a195415090c8884b158c3e98425099302e420d805f0032446471385331d7e43cc16b865d012d10962648019194e006405c8017166600dc2b187d3083615640209119044610e4879919f188201d424386f3012e1ce42e284a509ca109226dc529100d132623580b90ac61f4c20d805f2232389c2998ebf0a9243cc21582d70cba0c4a263c2eb1eb111ae05c80190a32106c02f80412232364c75f85490a520f5c6ef842b1c1a10941568312884b158c3e9841b0ab241cc22e815b0fba10943ed445da536389a211c4ff06ab03c44ee4137881633cc7898c4e8173011469b8017008a2f642118019193604dc05c804506aa318c0b1826f0f6e1bec37f86ef0e423d9c8938b5f0dd230a2211c019026e02e400b804517b2)) (q (ReplayFast.packedGroup 6 0x325a2f3c51d13dd17661df8a39128916962ab85a519dd17164b191c31289170e140888689f300dc27c41ed83da2d222dac69d0ce645cc0a58257075e45e475787b900a516963c785948abb37e44b1454d8032014c40280950d323abc34982f505ce15fc2f486391e5a082c200841f1c1a363c8fe452d8a5a153468041c784ae0ebc2c38f930b0614e4029855d1bfa1ee417381c68b3f3ccc5a086311e3d0cfe43d8895067e223a2acc6c500c6156436186b112d9156603186c512a21aa44a6454d8b6a359a093c131024d1506176826120c240f2030c0610d7e1ab4458453582923daa08bc117113514b62df85b31a2914ae46d802b1bd61902218c4310e62375a286d11f1e65027e04f90b48587470416144d5a5224902266c48d1e290dd65dc8afe8697122c1ba42bd8d3a0d2a06cc6bb057902b630a80d8809302b402442d78c320b5a263cf9111b90a6e2b0829a880b10146a4449d80e2153215ac22d1f3d0a362b1828c83d70c0c15a405d80ba07aa0bec07102f90be617e82f888d734cc92c8c2685f30be413f85a088bf009c0f044478bb2179c33c44358966146a216d007018649321fbccf1177e04dc6444229845233b41158b52845308a411a8b4487bb067c0d384ba85730ae440143d7a3ba06ca1c2c447244a2e921bfc41b00be09842a48da300d90cb64af832d12c10d2e2868cad09ea329219ecc8f09ee46b2103c96312c21a944a241c7875e081a073c41b00be098401f806d1d7e071c07391a4866b1b6483686d0865b1a7c4b1401f8a92007a188c43300550bbe5318076858739041c28dd6857f45fc15f89650d82252215fc6bb0d721acc4a342bd8d421ae44a540458522011215cc8010ca2204214dc49523750a4686b865312ca1a944a342618c3245d2022c0451a610066792801883b30e644a241c381fa37da0d9cd9d04fe169208bc33d12760ce44a040d98c06379a057cf4b0249028e34585130dad018e3628dd512be1aac4a24061914e1a9c4554023804623d41fb8933067e24f2029c9530a8225bc06c86b312a90116022805312720d144a4405386960d24498404591f2243c1a3890280470e4c49688f4803f43a47be8ebe8033014c0228d37003e008c0378f69091e15646d580190dd209840a986732426018419a806105ce0df46f2836c80c30dac1b483111bc900660118559003e018400c806f1ed236ac8d080531a4a0264029801f0046018400c928f041a05244348323022d018614488dd098d008e029801f003201844c38023008e11ac19692a48047014c00c806115262b94565801f00de3da4692804700c608349478ad50476008c55a80a3154e070c39f829107a9028e69280d323423a340d9402380a60064031928f041a01840118aca80c3007c0ec806100320f72030c05303b2028c65b8019251e083400f806f1ed202bc6228d25234208a41918060836701f443440af80a6028c00f806f1ed2125c66b8bb3082a01440ec8cb70ac61b946928019251e08a413790d30b5606ca051c29b003e011c051803300a6349400c81d9251e08340378f690906106c2ac8e3d057215248cf82ef11ba3e4405789fb13d609fc3f992828573007c0378f6901460a6c21a8fd31bda421a14dc01f008e014c0ec841b00de156471e829b14aa467a14dc01f00de3da4051801903b2034c8d0804700a63494947820d083615642a4915911c214ac303842d0afa15ec24e881b0c720f5c2d283db04fe0084173837f22b6188c03e80cd0da2412443581a51ac60b0c46840a380a600640ec928f041a008e00f801908f208940378f69092e014c6928023057a0afc17782f111ba3e4405789d314a209fc02784150536233419c88ca8047007c00c847900de3da424c84970366008c2e180a283b3007c14488dd04b23ca486486010b8a01bc7b4841b0ab2018c196845f0571018e00f828911ba01bc20d8259219218cc7b480630cc2007c14488dd04b23ca420d85590b8a41cc0378fc11ed1014e02981d8843308a47b14053802e007c02989f1099a007c037855900a636ac00c83e710b2086456e44cd803e014c00c83e70ac61f4c56b84c780de3da420d88590ab2171412c90c920e6247c7a48547148110c631f832e8047008c0d94053802e158c3e98053086211ae00f82610032011c952855900de107420084930b8a3ca48398e7088bf151c2cf84d507b110c600c804508be10c4571445f8862007c02986e9008a011c3469207193635146318a67185110c600f80530ac61f4c00c832d07bb011c952432d80de3da420d89b304c215642e2865d219241cc520866f0a8e14d42f9405380a60762031c55900de107420081d50b8a0964839806280c321a403e88c680a7007c0308053008e01bc20d85630fa6156471e919e80c3006402984c700c22b7456b821984762a6457b8f631571018600f806f00a6018420d85630fa6156471e8047233d034e021891b00fd018e10c852c80c30064029801f00c616ac2e180d308d6131c0378f69041a0cb403085170862127422b85d7021e0f72218c5db086210b41eec61d08bd0cb600f84c7008e01bc1ee40d380c6170c00f8a271ac6145c037841b1ed2131c36d85ab0032014c02385630fa6156471e83dd0042034c8d0820d08d61332069c0470bda01bc31c832d093a40642fa82e70bb615ec6ca913f01a6) (ReplayFast.packedGroup 6 0x73c0158e0d0c3e3e9c8fe8ebf2321143628c84f30b3e16d2278c09706a232848ac8f850a1a13d4470852f09e1143628c8d5509e6256c286920d1a6d17160b59182870b436c1c28181117516d6116890a8b3f01f44524587a53e34da278cca11a6e13c45f2457f869a30d22bec48509ce193c25141e7844a090c0f3913e8abb121466f452786420d9a290c02d17c114362278bd289eb08941218f711a4913c602c816b1ef21bec37f875b0f1639f489844d3961a085459e44bd882a00b223bcddd1c4d11b65c7925917c1111e736802c85b70dc416d806c886b08fc1228b3c86a334346ae835106350d6673d90be86a30d640458d5d1afe0d445be435986b235fa1d5c1631ce90dee76e805f0c0e3afc1af835d80be377c219862a86b335746558bf70a123b3a1a8cbf7063b102c016431b87ce2bda171c3e31a8907a614e91811745015612285b10aa209cc20b8ffd1b8e36f43da8e11144a437c2c981e90a4201541bd82e285570a0449242a3a5260a1e23684a8836319ac75b804d0766207c25f8515091e123457086d91dba06c4882874d03c1082e8e68e3902ad081e12180790dea1bcc40e8739239a4a1c0ab41d98cfa0e8c75a41c7848a15543d3826f1fa238ba0ddc71516d22f8c8ea802d1a6a0fa402f906b1d7e30cc30f81b981fa42d20a8c2531f1d045e14488dd04a63adc29e907b1eb503668489170815333445b1915319f5018606c869d0152018408b857d227e068421a4117808e0f44257851680c302a406c806122d21a7428b80a880c3018404a40a9803213d405483510d061a7406c8df900c2054408b85d9077e07646494151803213d405480d90d3a37e45c28559033e229208bc69d0cde18742ac835d1149036600c84f501520364341835100c21a740a881b90a3a1a7400c81170aba145a08bd0a10d3a0e3434c8f2f1d5e470c7c982f505ce15fc03e83c70416022c08b8def11ae23ac35b88ec83731a7428e869d003206e206cc0a909ea1a7400c80d90a3a006427a80a902a2036434e81bb008e42842788149226a069c1c68f2f0d2638ac2eb82dd022e34ba0ddc01909ea018405480d90d3a06e61d5838d1d5e470c2bf853d0a99054605484f50d3a00640dc81510a3a1a744b08351040e1a7c23b895e82a3054405484f50d3a006406c814b07560e3434c8f2f1d5e470c173857f06ce38ac6f241b9815213d434e80190a2e036634e896106a2081c34f8dcf12bd02a603080190a59018605484f50d3a006406c80610d0614741a8406181b202a4030869d003206ec6fc851d09ea071c1438559054e0aac48588e305460d6449b81b9002d0a8e29e8f331eda33a40ee42878cda1a7430e41c789ea190c2b187d30d3a071c2ac82a70556242c2cf88e306b20a1a0e3c4471bea190c30987b90bf21b342f98937128a18d449f8339218a34a20ddc0190152036427a869d0a3a1a741a882070d020cb418d831d0b0d0366054806109ea1a7400c85b3245a32c41cd929701b237e40e381bb054623f425e8235170112f60468995203618fa0ddc69d0a1a1ee46da86cd002e235449881bb0372250c2be8902838f190c2d98cb10d3a48b41cd84f51aee448c3c286c7038e0a8c2cf88fd045e005a151c5590d3a41f20e3c69d0a1a1ee46da86cd002e2354498906f03722e0412c890281b313d434e80d923860a8a06cc5b309ea1a7406c81c71aee11dc25e89690d66259a25ec6a10d4e259223bc7170bfe14e48b841c789ea0364203869d090a192c253896910261dec353874f12ca153c2ff85390afd02a60e3868300c213d405443c78a7a456a1d5c69d223e372c1e443518d3a258c8e18df9054502a62d9869d00320d440548df9034a215c278866d095e18744ac847712d902a600c85b306a21a741d5855d071a1a647978eaf23861a4c7c984d305ee0bd4173857f100a17a42eb8639044a094c8f385271b2a068408b84bd088a0f1c054802b009e005c7838bd08abb447c76a81a124410eae00c84f106a10e360d3805286a31a741c6855d0639081e34e8206863b1a741538207840e0a8e82182be81b303643d68948838f006404883e715fd018627a869d0032095c03081c705461a0c28e838c8547071c030869d0032095c7c984f5054614742fd42a3838e018434e801904ae3e4c28d84f504ae242c34e831d07560a8c4928587065a0d44109893e8b0f17fc31085390b0d0c7627a89630d3a251410380630d4a14346da87b911c60a1e49b81b9218a338a0e3c0190b6a1a7412b8f9309ea071c28b83af0d3a0a1c03140618d3a00642d9831d00c232c453985c50bce4a3463e8f9d170118fe6588c7d15fe299c61f4061863a1a7428d801904ae3e4c27a806107261aec357863e80c30c7434e851b00321a7412b8f9307c619442d985630fa61a746e78a731a9a01841f3835d15fe203c2c146518d3a095c7c984f500c603644a4866f0c390c762d98019031616d400c8cb10d3a006412b8f93063a1aec3578517075e13d434e863f80c60a1c4b4431d8d3a13d428b83af0d3a006412b8f9300c603644a482878c420a1c18e4631846a473a2e2c28911ba095c2e245fb84ae19cc8bb869d096e0cb438b82068b8b19cc8a6813f21ea161c88686071eb90e3634e85c512c60e4c6fc838d057e17ec15845f59d5e1a4c31c84008bdb09bc49041d983b2))))) (q (q (q (ReplayFast.packedGroup 6 0x89486d88551881072e0e5867c8323046c683869301320644349851906a2121408d833d0bfa345c0748a172232389c303804700de017c7fc851911ba07841eb8d1483231a4c074811b06a228c45178c8b19fa2f04276848500ae05ac692819119e2146410b8c5103020c3442a88c30ad2413a10bd261130619f20c8c3c3042d015e20a84ed090a426402b877b0aa2305202bc16b090a42643bd87851b4a1d8c60a87231ef2430c04484cb0aa6064402b868506f23b4a10bc16b081a121410b8fdc8d2703a408d8d0107ce1a4a244c48921391a7e5e38d151dda005a34dcd8f07c203da349c08b15ad19861f38abc81d303a404b45fd8b5e1982074c0e90d26046c33741b1a146388481440e986a21a4c0d8811b1a2e2d3429080e883134414311921b0311148625f85210bfa0ecc335814b0a2a4544877916a81d323740748d07069a307a2fcd0a9071f403c3b640e981fa050c07481011c190bae07e814307660e3c0cd805f084a484429483f51b25040602f80410cfa0b4c10085f91d7e0f7c7968e2681d30f8c6798a2d177e13a402d8c4f10aa1bb43b5877b00f242a402ec56922f9016e0a180fd00e20cac05082eb2272040402e805b1d6203a2349c11b1a011a36273848520d6306c07e8bc10cfa06e48c7809b18a208e40b68e0e8d130fd440f41b18236345c1a8809703620252337c3e715ad06c6680866f19da23741f181b1168a13bc8a591191c4e10f4221852f046e0f8c5a289a30a2a22fc5a88fd504d21fea0d8c23919da06c450b46798c2e0f7a0d8d119088610f4713867d036214dc6dc82f90be60d7c33c467d9c4e01044df8e9107f22792337c67d169a33b43378d068cfb2d1c11c8ced19fa1214273859e8cf32f1c27b8c568cdf08e4336c48509d2167a330c80d0bc919761228ee28ca700fc17c8651a34a0dfa315c467114113de42a86ed085107de27b81f686d3099c41d83688bf713cc20a8489084239d2269c4d316b507de0fb898e876b00046de411b82360ed42fd862187c6352a2fdc3b514b618842fd8e272232181c02f804700de18ac71590151ff243740e5813d00fa0d7448b91fd1d7e152a0e5c06f008e44640f0808b1c4e017c89f81cb039e0dec0158e0d0c3e3e9c8c891fc8c5701bc023911903c2389c303805f202a112c060913f0396073c05e8e0c8183017c06080c50c5513366d5855f0836124403790dd1d6e3f5473484cc8c972ab40788ac68c7f44fc7f690868c4318842fd83b514b6046c1a8809716fe446421e8e270c0e452c31f8dc114e236247ea8515103e13bc1348a0f0ff518fe6c4914b103e34b412081b10bcd18e68a38d92871f1b5c798838f0351188604b85fb02360ed41a88b7f1aea017c20384e90c4237045fe85491d7e11341a68c3d038a31ec0b68e0310aa1e24376870f20a1188627484070c37109c855876d0dde43646968621137e186c2864621884e1db42ff8eb905df1dac6d2876d0e661bbc1778c028bff109c3b58da50eda1ccc377805f1d7e187c0dc8b9505df08ac17745fb82360ed42f1c3e715f917567678bb08a8b17542f1437ba232389c17c837a8a4f001c82c44c39d9e2f621a3c347111d0ed61da811b06a213bc20389bc897b473450d91f6876b0d441da811a88c3186c4df444f90a611fc4af43b5876a13bc1f2cecf16250ed6122840709de44a483341b18a2a01041e5843d1c4e14dc75b8e2b00be06c413489170ffa3c0c1eb8f2d23fa187c6c7862a870b00b44ec436f9c562aaa193c4ef22a50b461c382d083cf193c86240b98c8602e20f0c05f085e10ac1e0802a8237046c6b241758456433a08dc351070a118429381e11bb235a4574817507ca1c5469281e700de2ba452c8a55097a052475b851517ca1054028826f1df2046c1908c6b2026124480f842f1fa907862938461070a0d44193844f0b0e052475b87151a4a079c037804d06de1514577898b130e2a4c28a826f02362ad4248901f22a242dc21e865708ae3f5476e828103c22494491839309863c6a1b7c149227e013474084451f420dbc0eb80d5034a0ed40108ead04c115166b481490e2a34940f3851517ca30d420a80511df227840798339064631ac447882b0922407c85b854483c314548f9885b092245447e58fd5005217ec0f0910524e60b62227c527070a0c9c38a846106a2113c57285ff0f262a4c24285551e02003490045ff9a4a3a7c572444f889e0d421ebc2f90be6106c73d86890c660f5c36a41b191f60ecc28a91f3036117ee107869a8bf3187c8e380d48a4f11841c283511ad22ba404a8be5082a01442fc8149227e09941d985210cd63be488285268bf32ba40288f011aa917a61378f9a897b2ba4227cd55089e01445f24461870a0d4425e845b81162daa175c45b05d6118225ec4bd17c9179e28689be8baf34cc8cb8c5e8b6b01048ac8a291d21167e85681e488d711ac5ad45218a2a19ac90e432786a205d65f284bd16d5049e0ba8327024d143613387fc89eb14845b34385870a02621f2c3e51a6d113e7808be4870b025c0378351070a3764227805f1c4e446475f8753202913c66ef862a889f34dc2278ca117ca05ac38191591fba355437f84450e42282461a4385812e0d442788e270a5e40541c285190a1a2e9464e8415090a139c4068fe2870b389c02f804700de38ac27a83850396) (q (ReplayFast.packedGroup 6 0xc4e24384fb105611d482d431189f622920f4c06b003e07a46988e670cf635e46c485bd0c9e22bc0d084fb12c107a600f806b1cce03f41f1831103d2296c6968d4116ee29945f88e0d048205e40fc8c4b1af507a6188801f07c601ac73380fd0b7a0c4c4d88b55135e2c3c5ae82430832364c70681790a8607e45bc827303d10c4e188801f00d6399c07e835100be10646c98e0d04c20d844ec831286c303f470684191b26102c0d9805f0832098473380fd070a03b21a8c06b003e0f8c18885bd1cce2f54239802c8623007c035831114b603f4310805f0832364c7068261062705e40d94311803e0f8c035851320120c441898b53134a2c8c4d38179090e2d6427d85fc862716f4289900901fa0c4c70684fb08ee113a189c5bd07c62c9423984fb208a4a4a188c01f0b7a01ac289900901fa00f410383111c1a40dc27d844e862316f41f18c5b08e613ec2438fc708ea214a103c5bd040d0c1e27d887885930f6c8608310803f022c680801f16d50b0e17a8f2c803f007c5f282a38032072c6b342059e7234ea00fc01f1a01070e78883d08367451c71341198a2604620bcc51301da152407e8da306961dda00fc01f16d5046689b817701f64792076c68b00be144c7068ebf0a9240d422983a8817307e40ba405581fa050c036882b11be11fc456401f9ad2007c02a83131ad5015600f8055023102de1d9900905a640e202ac06b003e015405b80b9039603b20b8c03d038503b64b88d588173015405b82450a2601e437a881d0e821e8407685b104e628ac3da80b9053d03b603c86f10e1210646ac80ed18de38ac61c8035013a364c7139119228e10e477b8e0c81db10640bb81332316390469040b7883206cc5f481791a4a0ecc2d889d113aa091428984c1031601e437a86ed0de21bcc40e8da10e1228ac6d986430c9a191436a86d9040a2e6c24382a3171e00d421d809d1c2a3b2c83580b701660ddc183846701da05c41e287190e92174c29882c8854703f40a181a91056229426b862a840b127c8048131209a222c25041b382f234941d982450a2601e437a881d0f42359c51591f10f6905e620c82450c9e01e437a86f3103a1ce44ed817918de121c2548439087630e407e8d9320f2451c7064179848a01e437a881d13b61bcc39c9009187210ec6ec815680ab015408ccbe9048a1d8403c4055848a01e43768da500aa38446b340558dda369437a87a10e8234ec51d8a3d00a9007e0358513083a386c08c81b314b6355c3ab84cf02f201046c9801f06fe151c1028e9082f31d5c0b08be71a7224ac0bc8fdd097e30dc37d8d25006a1bbc47741b3823201ac151805f0d1610740208d931d7e151c6aa84cf1c4e06cc1e583ff0ac2495c16b42a385460ecc4e3866b06190a8e1228edb1a4a0a8c5f08b9b0eae05840bc8b8f1dc61bd437686e31b4227ca151cd25048a0a8c03c4179807a05e2151c6ed1b421bd437182451db60c9c6998c5f21761d5a14cc245064e34da08cc06b0d16144c08c82990766028c4e390350cca0d4214cc06b0232017c76d868b0a26386c20e8d2504820a8c52d8c6d1d7e114c2a483a904d20b0c81a832305310d462328e0c85473494327824100d63b6c03c86f30e7231ac24382a2823304645f38f391a71046676d824502320ecc4e3864306a2475462f848700f21bcc39c8ea3095210e421d8c2701fa050c1b0882286a30ecc4e38643048a3b6c5cd848700f2155437b4119848a127c76d8d2502322f4c62f80790dea1b8c2eb826f1c690466692864f1db6091420e83271736121c13482c30aaa0c8c2348119171e1e1407e8ea310690c9e34585130822380403c81610dda24243bc431383962f9a186cd5719fa34cc5f0841109e901ae045806a81b3027481f406b81d2006403580d9018e0bac0e88b8281b301ac924806b16d5031e07e80c680d703a42b180d90fa60c341898d170a2a199c29086cf1e7e01aa189c01906263cf40e88d831232101c193801686270f8c00c840f1a8a38ac1f18c291a9a00d427785b722bd0c3606c80e9061a0c4c1758a16862703a400c80fd018e036450b830d87c60c3418982eb1a890c4e1f1801901fa031c6a2430d87c60c341758d3f069a30a2186c01901fa031c277830c8153109c3b686ef07c6292c05490d90092348a186c3e31a9a263c75c876c83a3452c28a86670ee20f740ce8ce71c1903660e880e914aa35a452c85150cce1484367806b81b240140358f4083a335740e8857f1aa90bae02091191c4e017c29c844b085607841fc83da83a335740748d691aaa006407e80c703a20baa063d1191c4e383479e805f088214cc6c883df018e0bee17d831285d712145f28d3718d601640b68df1000604520e8c0fd0082006490d9105061a389c7068f3d05d60742186d1490882112445984e7090a006420f8a591eba4a6c2c0822522ce452210bc40b243d072e13984170aae08ac75c86110df60ed20c8cbc102da3142074c0e90236344a074c0e90d26046c46e83510322340427781cb174202644e583e3177e011c03791191c4e38ac8a5843d088614bc5c48fd5140a2f2c5cb88bf044a436a0e5cd0111ba085c04c816b09de285c88c8e2b039604f403e84b1096a060445c88c30ad2231210bc4ef11ba19845068c9b008e01bc88c8e27229610f4221852f1faa324c85188bf0ed6) (ReplayFast.packedGroup 6 0x7c2dd805500821a7409491351d6e018c8a58e2b1c4e446429b843d045219dc25785df0bd618d43178559102a37440cc8fd50c66479c2a5841906ba47f2031c179003e16ec02a84732492141c2dd806307c6419c3b686ef0eb616ec34e82450cba15cc29790791d0212bc611839903a1018e1f18d1f0732141c0314179803e16ec02a80410d3a04a489a81790c861924692823382962f7c1008233034e0e3434b88f706ce075c71342338d3a12ec15f838306590806321869d09ca1ad435e86a3097625341c1896c83a3251470b88a480c70a5c4b0405580c6007c02a86471a0d01560e88063003e1a7479585b90082080450b805f169a16e468380e30d3a015460f4201803e1a7433d817083a33404031c01f03a2018c32386430d3a16ec1f1837700be141c10080d191b20342100c201089e068c15f42018d3a145c1c684191c25034623b8e0c813f141c1f184c280c708cc00f869d025207442dd828d059e2e14283809f01fa06940d1831300c641e4317853f0ce9027e02f8e0d03f208041b082d3013e050c08080d10bba106430182610cea46941bc8e430c6a18bc1c8836304da089414e873f0e821d6c3b9856f07d6419a1b0d1190627180c0878674859f16ec2838170851b07441f1801f0a0e130a119c01f0b761a7433d8229845a3a720e8c01f02f2191c6aa4179803e16ec5b581c717c904a6045801f025205e40e88b070816389c2978507166e16e4119842683a3074400f8179025238ac1148baf181e00d414692428453389c29785b920521bd4377881d0eda423c4e641d182522d340bc8129003e1a7479580170b72092c01b91891786191c01b824b2052393416741799a0204a600f812908c216ec2f3412982f22cfc0e881790252007c2dd823f0a1a141c1f189ad135608fc0208e27079614bc45f8b631382101484b41d1802e05e4094801f047e2dd43ca840b162505e6094801f0b760914286836102f226fc28383e3143e287412280411c56389c1e58c110a5e00d445f913d19a227046654179803e04a41b08179063a2ed20bcc179003e04a42dd824506c21a743238229062603f41c24179803e04a42dd824506c20f8c020869d1992038c3238c11062603f40bc81d118850d867528f670dea20742dd908f0a0e454a1a8c40b080e2c42114c245045211543ca412996d6007c2dd812906a20d841b98b6686c30d847158c130436389c297909323321bd21b0cd5506a3007c1a8843516d608a62dd82291dc610e437a9079103a14bc7874351886a007c1a880fd06c10d4621a801f06a20d866098b1d09fa0d821a8c01f0b7610d428689bf06a10e167068143105611fc23b88ac86a3007c2dd8435093e0d4434e8647008205e426984fd06c2074462243618c8e16ec01b8f671c5e1bd437983f1103a1ce425192871e1d0d4634e8d250c920c4e135867b12290a5e0d3894e8453191c77191e30de60fc48ff41e984de468a0e8d0ad1dd505e60a190090142281c6b185171ec219d44b04171915e06844b0401f8116007a076c4fb1a7d01ae2db8bfe803f03b400c801f1a2e2e0c60081cb1b15007e00f806b01da00640b88179142d05c60b88e2682f3007c076801902f201aa054cbdd1a86102c27d80a882f3010479283cd02e205e492441718832364c0e8914702e20baa0bcc3e301f7353479d801680db09cc2db8f671b921bb40fc8da500da013c6de40ed81f6344c07d80ed003e01ac5a68d17178e07a420c8a3500be09840bc8fcd1a2907a61f18c19177e07a47e68cfa83d301041f180351db6313c03a86f30e72333491b8cf281f703b400f806b03d2296c5bf86211b12106402f8d930a860d2c130817907da43b46e090c101f62e54601803508123f1207dcdc10a26010407d8d8683d3007c076806b03d208a45c184190696364c28983ed052e43b41898351161e25c471391190c0e148c7968f0504d2245a1a8c4191b2643b420c805f0b7a01048608b8101f709cc3ff8925005611ec07d884286272c4c2de82970a2613ec492827317010a5e02f841904c226dc0bc422987c616f458d89a916162d94205822916c60a5c5ae8971234e2d4a14bc51307c616f427d843b214617f43b6848723d22c9408c8b5284530f8c58d85bd1db62c9414b8b5d12e2133c5a9822904d2375c74c429789f610ec2438fc683d3007c076831d0b7a2e4c094c1290cb906ce1f18bd881c710ec27d80e281db007c03580fd03d2345c51a8e67036628cc1f180ed19e506ce00f806b03d2345c0d98d1301fa144c1d9814303520584804836107c62efc6278b45081608e400141b383d228d468b806b01fa007c14b8a3707c633e4076c4191b26383407681b2852f07a4035801f1a2e402407e8b4d07c633b43278a35047201e437a86f3103a1ce48f6829700be106413080ed1cba316214bce5d189d07a600f806b03d2399c14b83131afa2dec18e8bf4862736241898351162d0c4e2de8143201203f4122831d06262e7a1bcc3ad074a0c0214bce67028603f428983b303520f8c14b837906c235021bcc3e301fa144c0a183b30352399c1b0837796ba0c4618e8bd4852f03f42898143076606a40b0900906220d841f18b6118ca2f6c20584fb0006229414b88988623144c0a1831086c3017c20c8e0d07b6135c81a435189f63b3a188c5bd0621000e70780030b51))) (q (q (ReplayFast.packedGroup 6 0x2d1c00c8d031782007c2a4805500be0b040e28c5109ee081467f40258016285c680800b8016017c01280c7001600940b880b90116007c16085ab0032106c02a8d930b32166c10081a30cfa018c068826902e9068e5e78b0901c62e2a0bacb1317de05d40fc81a284030804102c1790cf9080602f80fd1c7e07e42a481c50116018c5e8820106a22c3c58a9197160508060ba8bee804b017c00f914b1c4e009488c820100aa10f479e87710a66067471f8d911b2647f47ca841905f505c6005805f02e2031e06382018b96007a0e8c05f23fa3e5488c41718172002c045801f058216ac00c841b00aa364c2cc859b02e234b418e8b5682e3022c0e8867d00c60344134820116ea068c0b881ef80be3afc30f807103a6389a0d1c05f1d7e0104706837f034a068c0ce81971bbe363c1c881ef0bb611f2100c40b063a35fc27791be83a3022c02f854901fa071471f81f90cfa05e40b88175063a35fc10c8c7482f3017c07e8e3f0836098475f85490a26390c229877907520ff47139119018206a205cc00b1a4a057405c8be482bb017c00f914b1c56389c88c8443087a009402a85cb0a2a3cf433387710af614cc0b783dd033a008c71f8de308ee1b4a012d119087a110c8a5805f0082007c160841b00aa364c13085150b2e151c2cc8fd50be6009401386570c8214ac88786d28173002c02f80b90032031e1758e2701fa031c2998e3f083236446c940b9803e172c692800b0116017c020801f058216ac2a4841b1d7e015413080b902f22db46ab8c37069a357c2298edb06960fb4068815d06fe1fc4135887119b505e60bc8b6a81a3017c75f841b08a60d2c1f680d082f3090c0bc40b9803e002c045805f0b5603f471f81f903a22db411580790dea1d0405c829c83a3017c07e8e3f03f2007c2d58e270a5e0ad20bcc04100f21bd4379881d0e72082c6aa41579c6e0fc42cf400b803e055c2e5817903a2022c02a85150cce39cc10283e31a3e49241f1824100f21bb46a68da51c4e3c946de852f002e002c6cb8c2883a3007c0ab817903a20804102cbd907c605e2100c3e31a3e16ac045924907c609040768d4301c630b2076c3e304e61f0c076898e83a305e400f81570b9616ac07e808b036649241f18041015201b40d3cf25002d05e65f2815708b6072c102415782ae05e4045924882f3116c0abc01f00320154115815702f216ac1f1804100f21bbc3b683cb1256439c6a2417987c605e45e6831d1a5905e61f18d4b07c6081c1884157803e01540ab8e2b003235946928019045616ac239851500f21bd440e817917a60f0c0d3864322a241a45cd848917c5069e2d587a682f301e428a829902f2190c8a883b682f31bd440e85ab1d4a15ca0abc01900e60c34692822b00e6007c02a85ab00f21bcc39c817902ae38dc327843907e2167c23884e7034e10ec6198b8f064e309a0d3c019003e015407e826908de1b2c41e4179803235920bac20721b21bd437787410eda42a40ba8bf882e32d5c5be82191651051620382168253199c28a82c104ba162c852881f11ee3cbc247848d22c61b4c309853a81a3017c20d8261007e194205cc26f17cd027e3278fb92335018e1168a0f1ea501861f0861f1dcd01562e880190b9d014e21a823d19b5007e00f805300aa017c0318a3501163cf488c8e270a7214cc05c843d1a02018420c858b04c2098c4078cbd0be5018e02a805f00a600642b1808b1e7a44647138533013e1f4c05c843d00c610642c582611b2639c41318dcd1b220a2a031c01f0d3a015402980b901a2446421e914b0ac6027c3e98f3d0032022c03186730cb612bc6fc8973077a156205cc05500a6389c00c82eb015b03f40638e0d083218e2031c69d07ba1532030c0611a19015602a8cf707c6340402ac0550366027a02ac0531e4a014c00c801f0d3a14b404f83e30116010402a91351a9a09cc056924908160f8c6a6827300c5015602a81cb249101561f1805516c5027e04f8be4815b006434e852d0b1619cc0a58281083e249c2a687ff0bea08040d3832c813f014c04582a316d5018e0a287c3139901566688ceb1a85014e0298d130116014c5fe8b7f003e014c031805514b6102c056808b0b7e141c20584270ee61d043b686ef013e436469680b903960bba05cc69d00be10641ed845304c21524329837905ce1a443128559034a02e470640ad803e014c02a80630a0e16fc045861a813f2dfc5fe85070b7e13e400b406380aa014c31040559aca014e04581290082007c34e80551d6e44d40298a3500c6452c71391190a6e10f468085b9013e052c11484bb07ba06941c68e0d1bc6073c47b409f946a33b43249119087a389c29b8e2b00821a7489a8eb7013e19dc25784b5015a18d42ac81a3101238340e7833e813f452c020869d226a25ac1ee894f0d8605c2031c06300a6285a031cd0100a7018c32180550082007c34e8129226a3adc04f914b1c4e44641ee8537087a014c40286151e063f542f986370802106434c821105ea152c8fe409f82f2007c03186490c8616ec02a80410d3a04a489a823307c62f342838ece80c705e400f85bb00aa04a4031809f00be389c88c8537087a074425782291016495a114c65f0ce20b5c30b91fc83a3446421e8e271c56452c0a580410d3a44d440c8bdf07ba3c0c1bd80530d2e42e40eb836680c7) (ReplayFast.packedGroup 6 0x14cc057817308ae066c0cb8189051d05ee879817a815f028476280af07ea43ca06ac04b1cee366c1e380d482f714e40bd41b9865e18f421841af84b201bc20c8fe10e8e11242208f5d1f7e16142c085c91e3d068e8518e8924b90676220843680272d5c00b80131651060e8ce88e082f73d7494d417996ae15ac58f4157849a055a0bac6470b7243120b8c0190bc5057680e8734818f031c68f41439bb6421a094c24d0b3d04662aa8e368203171c5c140d181a2079207ec5c7247d03ee82e925c81db397c3ad906281c7125c6e94013890e155c8aa822f0dc6004c3a840e1890a3052068c3231cc5031e11b9196817315442d78e36816f208447840ad8b62276c139879b0e863a4a054cd9300be136a012c4ed004901b62d887e080b70df41c0915c80a7125c4e4402582d63e0475e401fa2a6333c8a981552265002e005808b003e0154012805300b605d4924405b80da014c012808b24920bac00f808b004a014c036805b00aa492416085cb01a219f202dc06d00a60094005808b003e0b0402d82eb0cfa172c08c80a916922c6421d81ec81532dd45be84e907ca2dfa036c00b028603f400f805507660b0403685130352016c02f84191c1a0f6c13084771c86135c36986690cf901b6005814301fa016c7068101003202b202dc02501164924029c0250016007c02a85ab00b6172c334805300da162c28a8e7302ea307c01a840f07c633d4277915e80db007c036805300b6172c01285ab05d60f8c67980e3183101b600f805b0b9602b40708053803e0154005805b0b9600941f18053025205d407d4053803e016c2e580b9004a007c02d85cb00da3c941f185ab17b2102c0298d4d09f603b411e8cc880db00941f1801f00b6172c02a800b011601042d580fd21662f64054806d002d016e012801f00aa002c16085ab0032016c05b80c702ba017c75f81710c3e06e40bd8bc9081605e20bdcd070bf2038c60e41799a1230847fd8d0e82bb007c005805500b602dc06380e0816f0b0434484bf103e0fec247843d1c7a02da063c02500b6006400f805500160b042d580c700be3afc0b8861f037205746bf840709de42ac2ff415d82ba05e418e8bec82f30e3c873415d82ba0c740718b9082bb101c24284e9215244cc3b680071fb5046602f8ebf0c3e01040f78118818f009400c8621063a06ca02dc00b0116007c02a801900b619f406380e1942e009202dc3b300b5031e01283e30032002c00f8055011616ac06385131a7e03840d9840b09f6014a070c3e31432050c1338306818f0f8c2028d4b05c613bc1f191530ba9014e1f1915321563042012c08b16d6009400f80550016014c6788175018e014c005801f00aa0094678817519fa0b0400c80e102e205720bad14b103d0576681802519e2002c3468cfe81c300940298cf100c7006433e4053803e014c2e58f25003e015400580530b9619a401280630b1647ac40f914b1a7628fc5e98d3518d60bfc139884e80c7007c02985cb004a02e469b4053804a007c02a800b0032018c40f89712296014a031c0e100320094005801f00aa0ecc02082c10b56018c289868b02ba05c60bc80d082bb08ac5e98d39038e09bc321807907de1b4c37a81f9220a20743718e9b1b61018e0058019003e0094070822b00aa0ecc02085ab00a6017c20d8ebf1b261664031861f17c6357c6a981b9038e15540dd8c330c8613946f486d30a5e222c1e74063804a006400f800b01c2014c02f8ebf04560b040ae861f037211b420a802d1aae018c636415d81160104195846b00be3afc0f7861f023344e41bf405b829619ac28a91511ce6016a070c0e102323572093cd930a8e266a08cc41d003200940208d370207364c2a38e9081c3006401284c10cfa014e5e984471a71009622d8d0117ca007c01282a30b950096029800b003e01541d9808b05820064012814b0cd61a2425f881f0a2a111421e83fb091e38f402d80b79dba39e202dc36904ce1b4c18b836c80a7007c02a800b058211640de80530b96009468040538656116409883b30cd23ccc29e825d0a8a06bc8b1836d024e42dc16640258032002c00f805507660b04012805b00a602dc0b885130d1603845f38be113ae2e6c5c78245090e3b8c21d87870de6058439c877909ba12a424a849309c2190c44586d281c3006419382451ac902de00c811902b9014e6ae801900e6014c1938be480b700941158f3908d900961e9800b003e01541d980fd0286009408181710a261a2c20e81a902c205ec02d81b901c2136405b86cb051d016e00c807300a62f94208805a82e300640aecd5f23aa2f8a081c1191ab90096206802504562f946aa8c6b00c705b4001405b97ca35540018c6a804b002c00f82c109820f4c52c805a8017002c676802502ba009400f8063018f172c05cc2eb015b02b47134063803e0154012808b001633b416085ab0032018c063867d01a2040c05c8b211692060c58c410380be3afc30f841b04c215240f78e0d0206377c0ce8f970cfd031e2a4808b00be33b416085ab038a19f40bc80b916922d3c0f38b4a817333b405c8bc31a12314c27b8d048173283c67680790dea1bbc40e876d21523a7c68740638032022c0058ced0082007c2d58cfd1a062d1c327823900c6306c01a8ee31c5e1bd437983f1103a1ce471d857280c7002c67680250116)) (q (ReplayFast.packedGroup 6 0x1d6c39181e281ab03540a88047200205c40478107038a2b7c56981cd155d0716023900102e2023c08381c503ce079400b41e7808e400456e41e5808e40040e6c2c7038f14240788827109204f4259807d109620cc1a48343108e1ec442241c5808e40045568aa3154a26541178a89153e058c7c440d582a2011c8008aff15321424851876d0e6603520a8c08f1589048e00183e71c562bca049c3e7000623740e2809315322bcc54181c9038e013475b812300322bdc57e8993155608e47b28ab900e2124471883ca824707240e380190246054457e8aab16022b742aa90fe838f073420d801915ee2bf44c98aab038e08e428a8f65157201c4248915120423acc331855f1cd1073600c8afd002e071c8148edb0eae25c437a86ed1572058456e86e31b4218c20e4c0ab06dd071e57e8017160200dc1259242838b0f9c54c83e700062bcc71581c51506178c57f8aab006a01d437a86e31e4a3d4400b41c587ce471454141bd89de2bc20ddc1d5035f067405f417582c63ffc8e886fa82e30b74221860881cb058c7c18fb68043456409e918d230a3fdc80980e5004242020b6c9c10795054675b848b08361444724814b228a2f7c21e89c10cbe19c473d8edd004e3b82091ceb7009a122c288841b1c92171c50a83b91f5a1a2c32b872f08a240d476e910508be434208bc40923ad03be30c867881db3db4129853d022e05443c885408007000c33740d18b5616cc07440cb890e08dc06840c39dba0b5205fc4e11dba11241ac90188177032c05f80bb018618fa065c1c9039a44fc0659086817316ac2dc80e880070f9c001805c815f05d402b40859b4a02ba02ec3e315c5000e1f38002800f1bbc38791ab00e9000e00380031532023c27d805d24c2095455c8ac51556121c0b18e1522b2368466c405d811e2bfc0b88add24ee2b12001c0030125006e2b280e08007001c07680b901de2a0c57f8a990b560ebc57e85b91602000c57b8edb138e2ae432184fb090e129c6e1900c8007102c274801b00062ae200dc485132604c42aa82390036005c127856b155638a43e892010dd9006e11c8555026212142059029035a1bd437686e31b4a3f7c110800d064202140b082bb02462aac00d8830800705b442a80030ef60172077c00701722a0c54c840b01de2bf2076c0ed0125069e11c912a81db02e40768add034e2a0c57f8afd049a16e403c8b010de63b6c27d873925262ae20d3c0b91506178c126866d15ed03b605c80ed14ea2a4408c8a9a81df13ec1c7842681db102c27d84270eda03b453d900f1a5903b620584fb084e1db43ad86ef01da01e411c85e281db3a7c54240b980322bfa003c007017209540479261081213ec5628a9915722aac243816301e210840c740b9800e102446e80b901de023c27d9265034e06bc21380ed0ed906be5488abf043a2aca0d3ca9b158e087455d40ef800e237405c80ef0832102404784971ba613ec9328427034e1db454880ed1535069e111854f0812109c3b687730ed61dd472f87070f423694391860f034e260455f8aa51a5a102486180f10876449c05a81931f9205a4181839f0eba442c36e82791e85069e20484270eda1d6c72f81a720c62ab4325926e834f2a84563819b8c9e3b32077c0ef15222a5c54d85af03cd03be047840922b210e407785af158e3bec57c40ef8dc2127c213876d1cbe03bc55f8ad9228103be0f884ab0c9e2be205cc047093e023c81980b901de05644c981ae81df02e420c806f1fc21624111855b008e01bc470915902f60b5c05383d903e63cb206acadd2046005a05cca99011e1b8457b80b9090a1dec4f340b99b4a2b1457b80af82d60354070400791ba2a0c05780b901de066c0dd9265000e140c91d8a8c800f10248af84270002001c3b58da5034e2a2c8d98a9a834f09dc7a1419b834e13ec93284092156066c5568fcd1531066e24b8419242205840cd90f30ad5066e20484270ed636941c4819a834f125c20c80710802153c54c81a708122682077c0b9015e03bc0dd9265037a13ec204915f084e42ac003876b153e46cc55641bda4ca13ec2048427037a1db48bd8e5f0c8645f455d8fcd151506f6204915f084e001c01b876b15622b420ddca991e4a10240d8c197002d03be1d7841900e2125c8049137026205dc725801b014e06c427d80ee8363095c2008e7124523d741e885750c160db205cc0b9012503be2048a9901de499485540ef9f9a2ab205cc0af01de02e20cdca9b03622a3a0cbc557134103be0cb8a9915722bdc077819b02da42cc81d80168337102457e8af70aa216bc27d852722bd03be55c8af7160216cc0774197953210244c98af70ad6062400b86ed197d06266d2827721e2104a057c0af03122a0c5558e290de61ce46668ab8831302bc541840901722aac01a8a990446153c8b787a881732bdc1a68aaa815f024c0578189032e02e4559848709f616bc20485e5000e457a0cbca7b14ee13ec8518e8925250626057818901723f345484189825a028480480710b5e012c4ba8a7b1502439c3b68e5f0eb615f478c843914f23e5c77382d0815f02bc0c48a851a5a2aec24384fb144610e411a905a831310247928a831e9a01e43768add218e2ae20b9c7df0f9e1f543eb82a705961f62057c0af0bc5035618587b6815f04b40509009009603542248441079a) (ReplayFast.packedGroup 6 0x43c407911908ba10e4808811f2351043e58a8557021d048e00180ed8122002a05cc0ed028a056c2b1812301720cf4213876d1cbe1d6c04b85cb01d2062434e8d0b1a0a2f0c646851b0d0605ac4618d8d12c506262b185cb01d2456421c818909d634420c4c56311c2172c29785ad01d1048e0768003011a048c0c48d7116f22fcc6548f21214e388c3b6800120ad06260918003011a03b4713852f031206647e68ba6833316bc2a88199047242520cccfcd17d906262d78b73165e2c3c0b5863b214d048e07681231962066411c81888333000c0468b80831301e409086ed0de61ce46c0801b17fd048e0768189024606642748fcd1751066611c81dc8313000c076808d028a48e4851876b03322cc40c48b04833348e4851876b16fa021458941238b5e047611c812081db03b46bb81230006024c04b80ed1962032408e80ed049e000c8b28d2e824703b4658811d01da08e403c86ed0de236946d087090242066463e812317fd066600184191b2614a402f8425033200dc01a8c168333000c20c8d930a52017c02080710056026c2128f8b23bd048603c86ef0eda140c21383e907d6073208ec00301262e04076c12101da056c945811d044a092c0648198823b047409041dd917e14bc0d3ce27000506667e68bb4824303b42d784090aa2000c20c8d930a86024c05e8b0f21461dcc3d0810f84ee164a076c10f01da07942b1811d044a0324643411d823a44a4851411d9f9a0662087c5af01da10240d340ed83ca000c049856303ce08940648b2b03ca079c11280ed0193000c02f841907b6114c6c98015012601041018f7f021e148c860854b03b60ba408480c92231043e02f841907b61144077804120f2077c0ee80c9021d03b60f38225081215442d780030832364c2a18093017a428c3b987a10b221a042c987750e461db43ad805f07b611442b180410a5207b40388497084a03b401586870a3e16b426f852f02c2047409090790a0a422c16d836b167107b62a8840921461dac08f82131da1047e13b8b0281db000c20c8d930a52079c04981e500be0f6c2288453008201c4212802b01da41e48a385231c7e22247d340ed844a158c001843921160b6c0768b390762047a0f3c003012602f4494411f86ca047c1b641e58006024c04b415b8512025c0ad81450512158c470852f0b9603a415e909683c7377c71f40bd89f602f20e6c003008229a403c415b8006024c2f840bd8a122cba049c05f08320f6c2288d9300de23848ac8607228e112c71f80c5017a3f6489f40038006102c0f1400382b6000c049802d03c5071e025832482b7071c1f1815a838f071c0f284ef0635071e1f38a83038e10641f3800303ce122c0f284e51c920a2404c89910399079e1f381e703cb000c0498ecf03c70f9c54c41c780de106404980030b7a071c0f1848b029214446428bdf1c92100489f8443087a190c2a782250ade079487c852511c107961f3800301260acc4bb8fb11331078e001828903c6052c1f381e503cf13ec57941e587ce024c00185bd03ce1db472f875b03ca12f47678a9483cb0f9c00180931d9e2a420f1c3e70126000c2de828911c214bc0f184fb152a2bd44c68cb92431078e1f38093000616f40f387ed0ed9071e3e580028333142427d8ba6818f353c6a28edb018d028e0a4806f017e32145ef8e5b05ca0b0472c81990c46028a0a5c7150131031e69f80c718c5044e0fd862c81270f8c0ad85e307ce044c0a5801900060a240e3828103c62a741ba826f0125078e0e3801700062a6400c81c703c6011c14492a5044e33bc0d687351b8a1ca439e836f07aa23841f98dee838f000c1448e248297000c144809482273c940f283e7038e2bcc00c81e30006044c54e8ad306ea10fc57d41138032000c1448047254a078c001811303ce1db488b814a838f006420c8aff00062a6400b85b70816089c3d181c71e0d079679283e70032000c14481ef03da00640f281ef8032078a0f6ca9514fe2b3463b912f15e9079600184fb03ce1db4377873303ca07b43de8db714e907b654e8a8715a60dd487d41e78006109c4c7840b15390796115822714f1078e00185b715fd07360378f1c8127000c1448093041a02640a488668393406c86d8432838f013c3d741bd851216ac2df811a834746dc695415184e21da42d284c51f11052e5649231151d048e20587c6822713ec0de40ed8a06068a05fc14917be3214288848b00de10747248e59017e24aa065c555019503562848ed88007000c33740bf80de40b42af841b029232142888bdf19ca39642288fac812714d41dd405d893602fa022c14b2289000e1f3805d07ce000c46e8093008e2bcc0479001008a00640e4810701aa2b1c4cb8aad1a5a2a6c07684cd1576058c04e8323224e1c3408940ed9a5a2ab40b881cd15a103560478047200203b4562825121b62a641b780d5157103b60e48151008e40040b8808f020e0dbc56e81c7058e005a06ac163224e1c748e88adc808b024c023800307ce2bcc800808f0246035475b82510f76078c2f187c901da3ccc17686130c2a25f42e482af096a12c416c85090089078e06a8251011e2b1457f808f020e0dbc02390010a1203c485187750e46449c0f2816303c62a420f2c0f10a12011c86d8ab303c708dc0e2883913fd07162a885af0a12428c45f876d0eea)))) (q (q (ReplayFast.packedGroup 6 0x15641088699058647f2010c06f083218cc16484010c7a008208fc67d000503260648d4b0192000c046811da4923f345ec4117811a4922076c5af08122b6c9228c108193000c20480090082017c71591191c4e0234297809101da19f41018f7f01a203247d481db044a045c5d68b3523b6303208bc5510b5e15b43cd86c716663b8c60540ed8006002488c8e27012214bc02f808d1c56010433e82031efe03440648fa903b60894076927b08122ff48ed8c3c81db142445f8b7e8193093c06440d1a1823fcc1e040c981920fe420c8ddf078243847d340c980be0f6c86090e12229031681191250e25004e1f18d3e80130f8c0098d3f0026002404240b98122000a035c1b116bd002600180ed0012004c03580b9018a0f8c1878c9b177e2f34055898f0ee61d048db40c5993610241f180ab219a1db439980b9018a03249188f25196903267928cc0818b0f8c0db81651dd902e61878c9b081202e41f18bbf139e02ac062915324ce2ec40248b8c818b000c5df8b0b131e1ba41c5876d171a48cc5cc40b9993610241f180ab219a1dac6d280b92492499c9448001006e36f465a8a2d0092306205ccc9b08120f8c05590cd0ed636943b68707043a000c374838b07ee30144f48dbc815716dc67b406b802600240d98003011a10240ad92488013004c004812319350026035850300260f8c0048cfb17ba3b3c6a8400987c601ac2818013081202ac67c8bdb131e07dc4f1876d0ed6351c63286ef0e0e36945128dbd02c20004004807516c2405c7c58c2a81570f8c035801301562f642d7850321461db43ad8e5f20c60f8c06280c9130602e2064cecf19d9031628190a30eda1ccc1f185af01923bb411280c5227d03262ea8cb4818b059409d80b99d9e04da055c5af08120f8c035801301562efc8968b0a8157004c7e6924880d701ac009808587c63532035c06b0b5e004c310406b80d60234001406b80260f8c03584090a06109c3b58da524924a240008ec680d72f6c08e8b0a8027048c0358ca700d635dc042806b002635bc0fb8bee8027004c683806b80d6048c658806b0026048c05585b7192102ae035800302464464042843903e232aa035c0b90006446421c8013010a02ac0628d15028a01ac1498d80818b07c46c040ab8006389c29c85330246005402f80ef00824464009809700de07842f9808501563cf406285ab0b6e16cc68b8d0d178e19542c691570e66089434f40c58a06000c88c8439010a05140918013084e1db472f90110e66389c29c8533002a017c0778041012e01bc0f085f3015603142978f3d019215e42bd81f122820fc40688711022e3152068c7730f421d043b687330e4e034408b92070345045e6778c4881a332ec5e28c1d023e3152064c4ab114a190c03e9156818b021409185188173048c00980850172031468c8d85037a429c601876b02d6369413787b6818b021400980d1010a048c05c81170a06004c21380970eda45642e58e5f087203a4808869d0a3617640f888a5027631e2055d15911c2017c6c983db228e078a042c0030246024c04b8013815602140098145018a2fbc0ad8d76818b021409180b91ae902ae05580858026048c05c80c9010a32c400180c522323cf421c8173177a2fec118855c82e7282c6c040c5980636145308a0a810b03240018013028a048c04281731e7a03120b9c085024602e465740858192000c00981450246005402f80ef010a203c88c8f3d0872056c0b99161002e2fdc536855d048e2f420b9d28903e200dc5db415b80063cf40d840858192004c09180b917fa140c001808d00be056c7bf80eb1afe02140b5927882b7005c6bf80371c0e1632064c003011a2e04001808d02462ccc0098003011a0324589411f84ee1c4c2ca8d2b0d020c22064c003223210e477d8b7c8027004c0918cb10246004c001805f08320f6c22884531b26005407780c9101e0bac6cf845d1c4e3f848a38f2d1c7e0bd40e3817f17fe43dc63e40c9824602e46c380138246102400980ab0192047c5d381971905032600980ab0812000c09180b91e7a03245f882250aae09dc832411f802602ac204800300be10641ed845108a6364c09180b9002a03bc08f880f05d6367c22e8e271fc2451c7968e3f05ea071c0bf8bef21ee065c623411f881233840cb8bf08157000c0468b748027000c09180b900263cf465781230006004c064822501720234055824f1e7a01e437987210dda36846d286f50dc6017c7bf80eb0812140c0c7816117fa056c2ab8277204a014a055c0031e7a2dfa009c4090246004c05580c5802e065c5d540ab80261024001805f08320f6c22884531b260a2409180b9002a03bc281811f0b5616cc0d391471c7e03ac86080171e5a373401b82e905ea01d408486ed0de602ac2128da51b421c840c98393056208940ad91191ce2095c1b880c521de06e40b9415b97fa1f1c63d411f8a06000c02f841907b611442298d93024602e400a80ef084e44ac9448775044a00dc3918e27228e148c71f80eb03260e4c8608f2d1b9a0ba415881090af2109408f91191b3e39c4931837121de189c0c282b8823f2eec10e8c4c821f0ba47d340138246000c04680bd0812017c20c83db08a202e400a80ef021e16cc0d38b7f1706203c0bd8a6d0025043e20480031b26150c02f80ef084e1db43b98e5f0f42) (q (ReplayFast.packedGroup 6 0x4c45a80090122006c706802717dd007600180090032010405e801b8366004e007801f000622d4144800900320194205801d093e006c0db8203049e004c02f841b1d7e03bc0488e0d1b26389c297853f08ca155411c806b23c2031c28190fd11222434464864d03fd031e24f8cb320621404448406b8a8e171c1d880c92411004e007801b0006080c00e801f07c6102c2aa82390122326c87e812100f216ac3768da51b421f1c1278a471a9e318c904856b04da004c614401b8006002400c8041017a007405c8c9b003e002400c83e3242e01e409085ab000616e437a86e30dda1bcc39c801b002e353c6a2857710bd0076007801f000622d400480b900d6080c127801d00be106c75f80ef1c1a364c0138e270a8e14bc29f85550472119406385ab0b7235e41d8923f0193167436b81010669031e719856c803b01ac05c83e3193634fc0018203003e0f8c00788b5003a291c614850901e227b40b0816301ae318a035c00300120064020806b017b106c081406b8aaa007c004801907c6485c20580030512019403585b9017a332401b902912ae1bd413a881d0e561b8c713852f018e15c205ec01f001200641f192170172326c205806b0b7215541448003008201947158e270796034429780770c221bd413a881d0e561b8c2b880bd018f06b46cc904703820c140fe8340817b14241f18cd3182224ac07889ed02d6332a035c555000638cc7d1405382c6063a013c05f1d7e037c20d8d930a8e03bc7158eb722320424734802721c1004e01a8610801f007c004801900d6241c00780bd17a1003e00f807300060024009801900be3afc20d8091120e01ac057844d0082102c05e8c950aaa140c0908079198616ac4bc86f50dda1bc43798d2b0d161b8c6d28da10e121c843e38c5d018e3dfc075818f02c2014c1909047000a003c0d58f8b100e3092063c5771d06005a05ec0030c9e01e437a86f30aaa207439c857109f614bc92384aa80d7004c057806b17dd02be004800300be007c03988b5003219f404880211efd01ae00480130006017c00f8073116a00642058907012201ac7bf80eb0042349c65384290dea1bb437886f30dde1b8c6d087090e421db4942914318e635e483f80710aaa329c101805f01de3afc020816102d635bc22880530642411c10f8005035609b4212802b159e30ec162853f1cf501ae0018009003219f4009402180be3afc06f841b1b26151c0778e2b2296389c75b911902120b5c7348ddf05ce1f042b0868f0372137c257864080270f8c5ec83e31a3e000c00f840b07c6004c24f8009049a45943368021193616e406340218232007a009c01307c62f64001801f0172326c1f188b50012010468f8a4708521bd437686f30dc63684390919318c601c471583cb138230a43fb8d44803f002400c8003011a2dfc00180af011a007c45a8009017202f40108203019226ec924805f08363afc7068d9301be151c07685ab00d648fc1d8827d0b3a07d418f8e6f0dae040632c84510a3103b60018203015e02349248e0d01d6017c0048ebf089a2c4c2058b3313760cdc144821d084e2ca43b6876f0eea05e472f87070ece1c8c21d9127032612047e480b502d20a52064c003011a007c5ba40af80060234004801916fe000c0468b5700060234589800301720024010808d003e080c5ba8b332492017c75f8e0d01be03bc2a480bd116a102c0578555019608dc22890fd16522e0c0808071074e06ec32780eb02be2c7c084843b01f60b9c18f910306720cd484586f9112502be4da89b9162602bc5be40c588760b1c07880fa810b106c093406b8b722e0a00fc003116a002402080211d6e080c00f805f1c56452c88c8e270836383475f90f3012210f429b82d71bbe44547ea835f0d1e0b9c18a87bf004e137c0ed84af049e06e414d402180120064001867d003f045c0014009818a01ac04280090006007c00580150082017c715914b2232389c06a80ef087a073c8a380971dba436c8fe806f00420d7200fc01f018b0324042401f8172007c1f18003001203141018d4d01ab38ac88c8e271c1a14dc05540c5803e000c33e8d4c810b007c042406b8006007c33e8084803f0f8c0048e2b003e3c94004801f019201ac06a80031c4e14bc06240d59e4a000c02089f716be005c01b823100ee1bd43718cef19ed01ae00f8f25003e032403540d1806e0552062cbd9002e30a40628d1e80d7000c046840900d62f62064c5630fa6000c004804100be38ac8a591191c4e3cf40779005087a14cc4b9865b0192002c04b8021015638348a391fd05f60742064ce270a66446404880ab1c1a0ab415285828157010406880ab222a037c174854b03a102ae02f91fd07b63cb41fc810e803f032408f8d4b0012007c05590dd000638ac064800b023e326c06a852f01da08b493d40ed8006002c64d8c19038a33b206ac8e10157032408f811c803f032408f8d4b0192002408f801f01aa03b40018041015503b677a801e81ab000c0058c9b1ee2089406a40ab81563f5c65a8243198102ae001800b24f6326a00fc0c9023e0024001800b193602ac2048e271c5614bc0768cf916c2142400f40ed8006002c64d80ed16762d1411f927a823f000c00580150012010402f8e2b2296446471380ef088610f408f8edd0b96025c86e802101d21a741df861d0a3a) (ReplayFast.packedGroup 6 0x120c24384df02ee2ae2129c1411dbd091e04781228483048c04780de8117022c06f41d9809a076206dc13501b504360189002803b043400e411b8512046a11ec4431cd1036e03880da825b04b41684233882e4422118c42f0859072e27e829081bb037408540df803e08c41198f250396002c06f84171a26081442840df8396037a119c2311e4a007c04881d7082e15442f78120802310ec079864f09521dec3bf874f0e120044059421d882e0872118c01f032f065c00b422b81e608aa0cbc417032d01ee126807a844f04f40f68227210508be031816f003d08ae019805103f60a0a113c2dd0c0a182c8ca40b781ea03c40d540a5827a062c0788825016e029418c416f82de02bc033c0670316048411387bb0131089e09e814f043d05c60d58ab9037603c42798f1680cf062c2c4806702e2437408c81ed02061f2403681d682e30234091416f815e05c4007c00f03160262007c047044e27dc0f680170b12048c13983971c5605bc0ef80f100720b1c0078179027a0a0443f400f82c60274007422982c604da113c0170cfa048c0eb8215020505c6057808d1c56011c80081ed02e2089c86d82a1002e062c083812103be03d416382771081089e090821f83be1fac0bc421d84ee36ec41b415d858e0574811421b84ee36ec81142179bfe056a064ceed019106466ff81728007000c0c842138006480a108c003251d082e001821a840f000c74642058006474a100c0030c1907fe00184c683fb000c4fe41f9800626120fbc0031ad507d60018d6683e7000c52a41f1800629720f7c003149d07b60018d2483cf000c5b741e5800629420f1c00313d507860018a7c83bf000c61a41dd8006297a0edc00314a5075e0018d6483a7000c57541d18006336a0e7c0031a7107360018d5e8393000c67e41c78006355a0e2c003149907060018d5a837b000c6a941bb80062b9a0dcc003186506ce0018c388363000c61841ab80062a9a0d3c0031811068e0018c1a8333000c6b0418980062bb20c2c0031ab105fe0018d6c82f7000c67f4179800631aa0b9c003180d05960018c6c82bf000c637415b800631120aac00318d105460018c66828b000c63841378006317a093c00318a1048e0018d008243000c574411f8006357208ec0031ad104660018a58822f000c69d410f8006309a081c0031a6d04060018d3281db000c57240e780062b0206fc00315a9035e001898881a3000c66b40c9800632da063c003159503060018c80817b000c66a40bb8006304a05cc00319b902c60018a20815f000c5f2406380063554031806b80063282033c05f007601bc71380d50a6e073c0e98d91039247f2031ce2b0006162400f808b0292023c6808c3517ca296457482731de203cc01880510df61c0437e875b0e821bac0338bb9227e1f2486588e1044a172c6b291f51a4a14bc0eb829f068e15ca01bc0030b0d007e0018b6a8037000c6aa401581d6014a009c22702a100262488008801f063438f80b0801304f425d4003800600241f18bd90006006c004c00f001600540098009012e007620d8d930a8e017c75f804100de23848ac82d703c207546ef90eb01cd006e00d80090032188200dc003001e002c00f8063003a003c284803700363b3c5a640378012018c001841b1b26151c009805f01de3afc007800b002a0104035806f11c2456429f81e105ae39a401b406b803a1424767800f1699018e00e85091d9e0f8c0078cf6803b0074001800f0016326c04b801b8026000c02f80091d7e01bc84d898311c2456400d835c803b000c007800b003a007e0398096803b007424f8003001e002c64d80130012106c6c9854700be03bc75f80150082007c03788e122b214fc0f082d7006f112c0ea835f0182187c6ef80bb20e1007e001800f00162cca00ec003001e002c64d801300be002475f801d0c3e025c03788e109e2456200ec003001e002c64d801300be03bc00a8009003638ac597806f0375006e001805f00123afc228801301de003c00580150696025c03788e10a7e3f52009c00900c6000a007c0090032004c0078bfc8027006c24f800f003e01cc00188b50012006402080b90026017c20d8ebf01de364c226801d04063dfc07580bd0a06330c01b824f1c4e14fc232806b23c235fc22880c3092a1a3c26f816113da063c61e871d0ad6001c63d4037803602f4281801f0006004c039805f017200747bf80eb0012102c0078289003216246968a6f14d6241c03c912b0dda1bcc6d287212186063c0c9816907360e542e087a522161b7413a8086803b006c05e8503015e0cdc00180130012106c6c980190082017c00f840b001e005c01b807525121bd437686f30dc636946d087210e721f1c63d8529046206b4403801d187902f600480b9001e006465740af8006004c004841b1b2602e400f801b001e0064696800300be102c657801720de12943768c3d1b4a36843e384db18f50076078843b20d6449c0c984ab0e160fc40b486bb0bee0adc110401b8026006c001801d0406383405c88b5001202bc013c24f004d00760048019000619f4009401b801e002400c8d7480270f8c004800f0032352a007c003001222d400f800f0026007400d8091093e093c10189df175608e41f1812117b216e402f841b1d7e38346008d931c4e49d4035401b801e007412780030406))) (q (q (ReplayFast.packedGroup 6 0x1c08b871d002a3832033c00303ba15ac0f6806700db38ac0c24067849a0136026807880930414073900d001e1bd437686e3047201340f68049010a022a024c23900ce005c0d68555208e0384190889f0091019e00680a8809b1bcc39c8038809336946a287251fba05846a281550aaa0f0c2088faf242100e627f887d250e4972012c04d006e39e41e58119083614dc11e400f800607d2005c2391c9d000e00180d8801339941ab80cc800b053c86e848b202e02840be8fcb09a20022000c43b01e23f0c00080fe800700940928073000a000c00580c9013201240ef8f25001e006c07884ff13ba040c708801702f21bec1c58707013d002e01c8025024a0324005806703be01b40b7801a80db105c27f843b02b2021c02c928103ae05e4036898303d9021e20b81cf0aa202b404381ed130604da0acc10303ae085400b40678b124054033809280730094092807302b2002c0248f2503be03c40928005001e006c27f843b007201642d3811e809301241754159800a000c2c480c904e6004c2e5811b0d3a142c28e82aa821306e490681b08073043c00b8d45007203fe0788ed681cb48ac14282f705ce0422041c16b2369009607280c9024a01cc792804900361ba40f6839704e613fc04180250dd207b400b811f02f208ec80b81611f11039e715801a81cb04940648273000a000c20b858901ca426c0f6839701ce026471581c701fe01b412190e5020205ac04981bc81cf426c0f68273000a162427f8159026a172c07f85c281cb049403980c90092006c0398049000a000c27f8099202a03940c580e681cb03fc2c485cb00de09cc14089250a32405c24b84d101c905661398397015a020c0b24125800a000c04b40ff8b1247d2073ce1104522892064c0050245012624f822e801700140018098800b0324073804900163c940028afc81cf002c76486fb0dde3b0a055c50b09fe0702024c0c901b2039c27f800b0006105c09280ab0232075c081855704ee1cb483286fb046a1bbc0f68e290092077a055c203007e105c2c48f3d1c1a07c4075855704ee03fc0b29065046a389c0f685370ad602ac1e54125800a002a07fc1631f6a014a073c2030016000c2c4801b0232035426a82770206075c6d68f450472496c37d400584ee3d1411c8005222201e2072c577080103260cb800a818300d47bb408b82063a1c0bc40639b22451c91a400d87f226fa005c08b1e4a105c006806301ea007c0458259001613fc07280c10e2205e2060c41701ea13fc07280650006005c8ac81df02f210e40ae926103d9027e92981ec80c7022c00180631e4a0302031c09f001a014420b806304aa086c0f64063813e018c006805100ca000c20b81a70876039c0f6926118821f14064870481cf000c0d380f302b9022e0eb801f001a105c2a880d901ea03fc12a81ed01ce13fc072808b1f66058408981250f7604d40bc412582b6405c068411389fe09243c140e784aa07b40068051082e039c12887bb203604d40ba815081ff003406c8551003e019400180ff022649840f681df01f7193c27f80f5087603ec88183450f05044e20b80f509fe03940bc40ff801a000c07387bb01fe04f400d40ff81fe43740d887eb02a103fe3dd816f02b1039e0068051045e087405e40df9eaa0b74305908681b3000c03540c99b4a3b1a04fc0031665022e7c180fe810f058c9259010801b0034090404f81ce49844ee8ab8801b023400f400b845e006a001c08b01b2003400581130192037c7b590a1113a097c097819f032a4a840f68051013e013c20b85890502081404386fb0e0e1ccc09284e711e6247445e833b1c3e000a092c1b90f8a0552064c11301b2007c0068051001604940648ef103171bec3998cef002d049604f804f024a139c10285890502002c108820d119e0684433412581a205ec11581b882270364088c00b02410366047801e813f062c031808b80e6037a006c08b0316037c0398063009e0904006871503da095c0dd81d3090a139c04f400d8b12013c009818b01be01cc031800d00a203640f68147227e089431681fb01a23c040e840d99de21bec3ad805113b6074411d8112802716ac6fd811a801b062c06f807300c6013c20b81bb03a6031c2d88f01001a004a04fc5b10aa249a404f40d3811a002a027c04f01be27d41208289009e037c04581ed01a63bc437d873301b240249508cef042d036612080d31de21bec39981ed0316037c039806301b205e40bb812f20820c8470f40d99de21bec399870703da04443e2819081a707b412082730512037c027806f01161624069900902824a840638207050222042ab8f99234247047b98ae281a707b4144818b00e6018c24f8589035610ec0698ab902ee125c09781251ed60a0405380c7110a0b1c225860b10fd034e0d580d903d9032620b808f01a64a8411282051b760322027c2410316037c04584c1046607b40a390cb227e08940278ef10df61c043ad87330e821e8412e8cef03a1097613985510b621ed42b790df053e0e843ac8628809f105c0e980c70aa216c43d18f99043a150c571804f1fe108ce06f818b00e6018c11982579de21bec3ad89db03ad08ce0c580df00e6018c04581d313b61e4c3cb8da50eca1ce43da8681046606ac12b84191c222b8a119d0091572121c11942578c9e10ec0cd84a909ca) (ReplayFast.packedGroup 6 0x1bc00e803509fe00e40b281cf02c6121c1d58411084100e601c81ec806b0e5c0a8810102c625fc37f87211a3639d2006c027001a012c01d8007004201bc00e814d00fe426c02684ff007e05940e78163090e00d201fc14d009601fc84d804f02c6121c081803592fe045401a86fb013603ac72f9075019d00ae0c0851910c5009e006804b0076001c1448021026a01fc01581ed1b52009c1cb8519007e036c24d83a3003622644548e950c9e218c0b581cc8057003401081351fde01c400e803b000e0cdc865804d00ae00ac0e7920d0399015e09a90cb140e012c03f80a1113e3c241a9855f1d1e033480c806905fa06d424e402b82064834015404d838e0134080405383f61b9c73f404f826e08540ad404d842a02f2024d2930efa0eaa020c34f10ed00ee715800d83be075c0038289013200ec00680f1000e000c2f8806f003a006c27f843b13ba00540f68041009200d40b0804d006a059c4ee81fd002a07b4116899d042a1e740a2815b0df61bfc345825b1cbe1c1c390883f095602d40c982df03d5013602c8411083a267477f814509061a2c271881722b101064c185b48077003401d81c70002073201dc007051200ec04c403f89e613fc0de403b801a03c4003802100de007401d84f302d6000401a8100807703c40de8d4509fe10ec00a802b13ba0552015c1ed1306085406840218be2001a006c0070f96001c14485f1004200ac03781d5205a1074245803b11c20f2c0068577087a49fc0f98edc8043001c2f8802b01e2040c02c8f87023d0036037902d0abe07548578021001a270402a82f8805701bc00e4015872e4722006c50f1256407a003c007001a001c00a80988043421c09e901f232a143c7d590cb1d51005601580071c0a00748d84007802a00fc0038021011a000c0c481f700a2011c80081ed0082267c4fc815f080605d2020c0472002000c0c480f5020e06cc3f5815f027a1eec11380b88043001c01f808d000606247d98198800f00fc0038020807f0054715802b011a00ac08388dd002a00fc020804d1f6605c2026c1bb03721fac0aa4041808e400405b806f21b6094415082a90b420104027804d083636ac2af823d210e3eac8ca404f82d613cc05b8034809b043c1138016808306e411380d0807f005446e848b083a00fc93f89c2807f01bc0ea80472002436c15082a90b422704843901f232a143c7544015802a048a00ec01d137d00f631981d8802b0054046802a8073032c0bc40359f063f72015c007003d005600a81d68043000c5c04015801e00dc0108007002a03b40f084ff00de07540158107016e06ac02781ed0c9e031401a80c6805709540f6802701962ae200ac01b003e00ac083821f00de075407a87e9002a3c240f6854f0c9e03ec05d803584a2076411b883c805713fc07a825503da009c0bc81631de64a4a013c41d01c50086003811f1f6603b40f081f901ae05ac00081ab04aa07b484c80570efa06fa00ac7e9044607b42a78112801b000c68a400783ae003401c810511ba01cc0158007012e00fc00a8021004e03c401a8e290de61c843fb805f1c521bcc39086f10e121bd440e8035026e35147bd805304721554245843909ca070a013c173021e0804743402182a206c40608100802b080c00180410036080c70680270041001e0db84ff002a068c0b982030e4a001c01e810e8057003401c810511ba00ac0ef8e290de61c843fb801b001e00fc038811902da047a020c0d5030900ae00681b70072077c00ac4ff01e238a421d870b0de61c8439c8193031e066c7e484ab06060b840b48e1c801b01cc04b8105008200e4105802b001a19f4026801500bf3ddc0bc40159c521bcc39087f70de21c2437a881d01e2005c09b81011a8a092c0b187f500a6122c722843909ca0fc40e1400d820a00e4015800d00921c940bc400d801a364c042849f0082018c00a404d821e3ddc0b9404989fe043c1aa8136802b000c00a815e805700e4105810511ba01c4015867d001e012411c80770dda1bc46d2801b0e12124409f8103078601647ee81611bc2026c05386df009a03c4059843920f244ec25c8fab0c0219ac2f090d10a3901360d680ba809319f40078071041607b403d86ed1b4a040c02c8f79003615dc816811e8057041401c820b000601d437686f31b4a1ce4015800f009a36b4024826d0aee077c567843b1f920472026c239041601d437987210de21c2437a86e309fe005c08780f1087602cc8358555035a08840c7809b09060c842c7402b841601d4378870900e20104006805f1b2601342a48547036a00ac04d8f8b03bd01360d990c101e210ec7c6802a8093082c03a86ed1b4a3f740b08763010608e437887090dea1b8c27f849f021203448358f8b0aaa06b49028220807300e40eb403d81d6383201cc1050092048c46e8067009a00e401e82031c56017c0778e0d1c8e054407580f902c608e413d80790dea1bb437986e31b421c84318805303da03f4055403980ce00e401ec239011500e627f8203007a017c20d80ef1c1a152475f8e4701d603e4226830104f6330c00381550472067434880790de61c8439c818f032600e40b0839303da0e4412783290185001e0b180070e3a014a026c04d0232006c2b58f6e809b04642b58239009a07b2033c2030006019c0af806d002b058c00184ff0e4a)) (q (ReplayFast.packedGroup 6 0x399c24584cf0a22321472489c105ca0bc40f181ff11ba02c4179820904fe03cc0fd882e8013000c037800b03aa001c032841d00021c540f68237001a004c01e8009003a0ccc0bc80158c9e0c8c00a401d811e1c5403781d5083a04bc0bb812b092e46bc7259027065e029c76e84e1041e08c2004c001011e1c540f6806f03aa07140f78009201206bc0a88feb020100260f6805100ca00040d880f3001200b40a8400983da01bc0ea8047025e05dc76d91af08f2409c00481c1065e0104014839905ce037442640138e2a107475b80a2801b0004001808f0e2a07b4005806f03aa001c20e88dd001a00f4008864f002640240a083330426225a009c0010e2a023c0f6864f046e01bc0ea8065034603cc009833304260056480807d112d004e38a808f00de075409784971db646bc23c90b7105a345c7208041034a042c18f81ca800b07ec019826f003a00142f491a308f611d42b3900b0e6d004604781c8801b437405f400b800e002c00a817b003e003406881fb0bd10036005801502f6007c00981bd03b6079400180010022050489f8225000e01940a581ed04de3a7c3c98da51b8a020471a8473001a055200ac0250026005400340258016048a00ac0510029004600180130306004408f401f8b5616ec0744011882a000c00380650016052c0f6801300a2004400acf01003500460e481a3090a00c400840139c560004001800b000e007c01281ed0e2a00ac0008003000e002c00f802503da1c5420a805100ca084400a869d01d216ac0098122804b0144012815502f606e4016c3231df239ac1f48798804b009410c8178804b049c49a81a2803f000c003800b0002011c0a4807f003e099442d806500de009200fc0010006002c003871508b2007c015c0d102f606e4010c0f30039007e0058007082a005602880650422015407481230b76004a008c5550021002e001808f00010026324864f0381001e090800301a60002001c1d7000e019404a8003000e007c017800b0012006c08e81790c8e13f448840098016000c00480012012006c08e81df1c52191c27e843b24e1002e00380030012000476d8a150c86006c00586f302f21ce4243828722f9000e00f8007005e0004004841d0916144472480031cce01440bc81df013a415437686f11b4a36843849101021a058421c8045096e0f243008780800f000400381108013075c08f84150012007c0168122802708b486a400390b6000a004c11f000e019401b800909ce121400f8007025207b4028802f1be20d340bc800102620ebc20a849f05122374009851703be028489c823900161eac376826d1b4a1cec0b08eef03521264231869a8027171c20d800909ce121400f8007025207b41a6841500020a2446e81df0096028450391390472002c3d586ed04da36942d0873b02c23bbc1fd84990b4613242a3901901ee3aea006c07100960184096849900b9002600d801f000e00bc00480650512237401b811908360004001800102661244038806508363acc256855f244200947d583c8801301d4376811f10aa05e2003c12101220002001c0712042000c2af823c800b08fc0d6920b224a3f3a000c00100d5000e0388491080100060078019001a001c144800303ee00140048185000213fc0f685c5002a06640d980130092010c050805b026a3a9a009c1f703da13fc0f38dd902ad0026002800d000e0a24001801303da0efc74280210056010c0a7901b0012057c7af80390332122c2878ff709721b2469084dd0832382a004c49101420e1c004402b8042000c00681f7000e004c0f68243000a0e4c0d9803b02be000c0d98289050200d2009c0050726000c00681f7000e00ac0a9803f02be058c026901b06b63c6c0098dfb1fee05fa026c00302be058c86e80b903ee06cc078818d0e3a1ccc0f4403f800600340fb80070056437405c823f007e05fc2aa826f1e1a39848a7402b800600340fb800703ce091401581b3009e01340af404f800a0e4c001800d03ee001c01f8e5502fe05846fd8f1a8057000c00680050726001c0788e290de61c84842818d02fe058c01f815e800b000c00681f7000e00ac0f68397048600140c284ff0b8a193c0cc80211ca200540d9804f009301240af404f892e04d47f3401589fe03c421d8014800b000c00681f7000e00ac0f68243072e0a2401080050b9a05fc6fd890500fa226a002c021000e00ac0f68397000600340fb800502be058c01c81990a1e00ec0d9814f10c2461419891bc8077058c1cb80f1031a474438e4005804200ac01d8187000a04e201dc021027a000c00681f7000e00ac0f68243072e0a240d980f11052039401ac26f014900ae00680070512000c000803b0b9a05fc1ce8dfb050217b2000c003001a07dc0038289030a00d40af80210002108c0d9814d2196013c04c4001801a000c0c2803502be00840b184ff033200ac000814d036500d6001800d000e07dc0c28021006a0664137822d05120a0409d886f0132096c027c0930172085408b403b8cd600ec02781531fed013e0068003007e057c0fb800703ce0914026d0530dea1bb437186951f9d00ee34e803a807f19ac34e813f1fee00ee00680070512172c08d403982c617ea01ac26f02d6105424280891dfa1bea013c017003b0144029400d800e0a2404c803b000e009c00681ed0042) (ReplayFast.packedGroup 3 0x57800f0032075c001800100120014008828904a6000c004800501be0004005800700ca0034008828903da01bc0ea833304ca44fc0a4819f0036008c72b80128023000c000800b000a237405f8011002700140008003000e0194004800d001602fc03781d503da08dc1998179002a0e8c0a1400d811e099423c40058012000c005800700020034009801d2012006c0bc8487000a005a00ec0130002003400e801f004e03cc05d8173090e001200fc001001a004c00e8147235e0c840288ef9004e0fa407980050175007605e80210361004e1238000801b023c032841d00de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27346 : (runProg 6 (evenMask 217) (s27346,get4 s27346 0) p27346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h21 h36 h38 h44 h52 h71 h72 h85 h98 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s27346 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4442,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,Z6274,Z1018,Z1018⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R (R Z7169 u52 52) u71 71) u116 116),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,(R u121 Z2977 121)⟩,⟨⟨Z317,(R Z5103 u14 14),Z317,Z317⟩,⟨(R (R Z1197 u71 71) u85 85),Z6726,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u44 Z2246 44),(R Z7403 u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3211⟩,⟨⟨Z605,Z5452,Z605,Z605⟩,⟨(R u91 Z1393 91),(R (R Z6880 u52 52) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2449,(R (R (R Z7663 u52 52) u104 104) u116 116),Z2449,Z2449⟩,Z3388⟩,⟨⟨(R Z772 u71 71),Z5985,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1585 91),(R (R Z7032 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2802 u102 102),(R (R Z7844 u52 52) u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4904 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z6370 u104 104),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u36 Z2016 36),Z7235,(R u36 Z2016 36),(R u36 Z2016 36)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u65 Z437 65),(R Z5168 u14 14),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u72 Z1230 72),Z6749,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2341,(R (R (R Z7464 u52 52) u104 104) u116 116),Z2341,Z2341⟩,Z3266⟩,⟨⟨Z656,Z5538,Z656,Z656⟩,⟨Z1447,Z6920,Z1447,Z1447⟩,⟨(R u57 Z2490 57),Z7702,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3472⟩,⟨⟨(R u72 Z818 72),Z6046,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1629,(R Z7070 u71 71),Z1629,Z1629⟩,Z2854,Z3824⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4966,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1109,Z6578,Z1109,Z1109⟩,⟨(R u98 Z2152 98),(R (R Z7303 u52 52) u116 116),(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z3155⟩,⟨⟨Z492,Z5247,Z492,Z492⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6785 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2382,Z7513,Z2382,Z2382⟩,Z3282⟩,⟨⟨Z708,Z5703,Z708,Z708⟩,⟨Z1507,Z6956,Z1507,Z1507⟩,⟨(R Z2589 u116 116),Z7784,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3550⟩,⟨⟨Z908,Z6098,Z908,Z908⟩,⟨Z1658,(R (R Z7110 u71 71) u104 104),Z1658,Z1658⟩,(R Z2881 u52 52),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5062 u14 14),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,Z6654,Z1141,Z1141⟩,⟨(R u44 Z2227 44),Z7364,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3195⟩,⟨⟨(R u91 Z554 91),Z5394,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1371 27),(R Z6848 u104 104),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2433,Z7554,Z2433,Z2433⟩,Z3325⟩,⟨⟨Z724,Z5848,Z724,Z724⟩,⟨Z1544,Z7006,Z1544,Z1544⟩,⟨(R u101 Z2740 101),(R Z7810 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3661⟩,⟨⟨Z933,(R Z6158 u71 71),Z933,Z933⟩,⟨(R Z1817 u97 97),(R (R Z7146 u71 71) u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u121 Z2936 121),Z4194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4546,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1036,Z6294,Z1036,Z1036⟩,⟨(R u37 Z1961 37),(R Z7194 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z5115 u14 14),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1201,(R Z6731 u71 71),Z1201,Z1201⟩,⟨(R u37 Z2291 37),Z7425,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3239⟩,⟨⟨(R Z614 u108 108),Z5478,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1398 27),(R Z6890 u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2453 44),Z7675,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3415⟩,⟨⟨(R Z776 u71 71),(R Z5999 u104 104),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1592 91),(R Z7041 u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2806,(R (R Z7850 u52 52) u116 116),Z2806,Z2806⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4910 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1097 21),Z6390,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z2086,(R (R Z7261 u52 52) u116 116),Z2086,Z2086⟩,(R u57 Z3106 57)⟩,⟨⟨Z455,(R Z5176 u14 14),Z455,Z455⟩,⟨(R u72 Z1243 72),Z6759,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R Z2354 u14 14) u38 38),Z7477,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z3270⟩,⟨⟨Z669,Z5587,Z669,Z669⟩,⟨Z1477,(R (R Z6928 u52 52) u116 116),Z1477,Z1477⟩,⟨(R u121 Z2529 121),Z7721,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3491⟩,⟨⟨Z826,Z6065,Z826,Z826⟩,⟨Z1642,(R Z7077 u71 71),Z1642,Z1642⟩,Z2858,Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4984,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1113,Z6590,Z1113,Z1113⟩,⟨(R u98 Z2163 98),Z7315,(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3173⟩,⟨⟨Z501,Z5320,Z501,Z501⟩,⟨Z1329,Z6795,Z1329,Z1329⟩,⟨Z2404,Z7533,Z2404,Z2404⟩,Z3294⟩,⟨⟨Z712,Z5736,Z712,Z712⟩,⟨Z1515,Z6976,Z1515,Z1515⟩,⟨Z2639,Z7789,Z2639,Z2639⟩,Z3566⟩,⟨⟨Z914,(R Z6114 u71 71),Z914,Z914⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z7115 u71 71),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,Z2900,Z4054⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5076 u14 14),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1145 u85 85),Z6678,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z7372 u104 104),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,Z3199⟩,⟨⟨Z560,Z5402,Z560,Z560⟩,⟨(R u91 Z1380 91),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2437,(R (R Z7562 u52 52) u116 116),Z2437,Z2437⟩,Z3352⟩,⟨⟨Z732,Z5852,Z732,Z732⟩,⟨Z1550,(R Z7011 u104 104),Z1550,Z1550⟩,⟨Z2768,(R (R (R Z7814 u52 52) u104 104) u116 116),Z2768,Z2768⟩,Z3670⟩,⟨⟨(R u27 Z945 27),Z6190,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),(R (R Z7150 u71 71) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2940 121),Z4207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4666,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1041 u116 116),(R Z6318 u104 104),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1971 37),Z7206,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u72 Z396 72),(R Z5127 u14 14),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1208,(R Z6737 u71 71),Z1208,Z1208⟩,⟨(R u101 Z2311 101),(R (R Z7430 u52 52) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3257⟩,⟨⟨Z618,Z5493,Z618,Z618⟩,⟨(R u91 Z1421 91),(R Z6896 u71 71),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2465,Z7680,Z2465,Z2465⟩,Z3445⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R (R Z6014 u52 52) u116 116),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1603,(R Z7048 u71 71),Z1603,Z1603⟩,Z2827,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4952,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1101 21),(R Z6463 u104 104),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2102 121),(R Z7266 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z480 u14 14),(R Z5191 u14 14),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1249,Z6765,Z1249,Z1249⟩,⟨Z2368,(R (R Z7484 u52 52) u116 116),Z2368,Z2368⟩,Z3274⟩,⟨⟨Z700,Z5601,Z700,Z700⟩,⟨Z1496,Z6941,Z1496,Z1496⟩,⟨Z2548,(R (R Z7729 u52 52) u116 116),Z2548,Z2548⟩,Z3517⟩,⟨⟨(R u65 Z866 65),Z6080,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1647,(R Z7086 u71 71),Z1647,Z1647⟩,Z2863,Z3862⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5033,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1133,(R Z6610 u104 104),Z1133,Z1133⟩,⟨Z2207,(R Z7335 u104 104),Z2207,Z2207⟩,Z3180⟩,⟨⟨Z508,Z5345,Z508,Z508⟩,⟨Z1347,Z6803,Z1347,Z1347⟩,⟨Z2417,Z7537,Z2417,Z2417⟩,Z3312⟩,⟨⟨Z716,Z5749,Z716,Z716⟩,⟨Z1530,Z6980,Z1530,Z1530⟩,⟨(R u37 Z2703 37),Z7794,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3577⟩,⟨⟨Z924,(R (R Z6137 u71 71) u104 104),Z924,Z924⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R (R Z7124 u52 52) u71 71) u116 116),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R (R Z2911 u104 104) u116 116),(R Z4131 u14 14)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5089 u14 14),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1152 21),(R (R Z6692 u52 52) u116 116),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2236 44),(R Z7376 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3203⟩,⟨⟨(R u44 Z578 44),Z5420,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1384 91),Z6869,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2441 44),(R Z7652 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3375⟩,⟨⟨Z749,Z5872,Z749,Z749⟩,⟨(R u27 Z1558 27),(R Z7015 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2778 u38 38),Z7835,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3692⟩,⟨⟨(R u91 Z971 91),Z6222,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),(R Z7160 u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2944 121),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4714,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1057 21),Z6354,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1995 101),Z7229,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R u72 (R Z404 u71 71) 72) u104 104),(R Z5141 u14 14),(R (R u72 (R Z404 u71 71) 72) u104 104),(R (R u72 (R Z404 u71 71) 72) u104 104)⟩,⟨Z1219,(R (R (R Z6744 u52 52) u71 71) u116 116),Z1219,Z1219⟩,⟨(R u101 Z2320 101),(R Z7453 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3262⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z5507,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u91 Z1426 91),Z6905,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7685,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3463⟩,⟨⟨(R u72 Z811 72),Z6022,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1621,(R Z7059 u71 71),Z1621,Z1621⟩,Z2837,Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4959,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1105 21),(R (R Z6518 u52 52) u116 116),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2117,(R Z7270 u104 104),Z2117,Z2117⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z485 u14 14),Z5215,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6775 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2377 u102 102),Z7506,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3278⟩,⟨⟨Z704,Z5636,Z704,Z704⟩,⟨Z1501,Z6948,Z1501,Z1501⟩,⟨(R u98 Z2584 98),(R Z7773 u104 104),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3524⟩,⟨⟨Z894,(R (R Z6087 u52 52) u116 116),Z894,Z894⟩,⟨Z1652,(R (R (R Z7091 u52 52) u71 71) u116 116),Z1652,Z1652⟩,Z2873,Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5058 u14 14),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1137,(R (R (R Z6616 u52 52) u104 104) u116 116),Z1137,Z1137⟩,⟨(R Z2220 u108 108),Z7341,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3188⟩,⟨⟨(R u91 Z541 91),Z5382,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1356,Z6833,Z1356,Z1356⟩,⟨Z2429,(R (R (R Z7542 u52 52) u104 104) u116 116),Z2429,Z2429⟩,Z3316⟩,⟨⟨Z720,Z5813,Z720,Z720⟩,⟨Z1539,Z6990,Z1539,Z1539⟩,⟨(R u101 Z2729 101),(R Z7806 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3614⟩,⟨⟨Z929,(R Z6146 u71 71),Z929,Z929⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R (R Z7141 u52 52) u71 71) u116 116),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u121 Z2932 121),(R Z4146 u14 14)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R Z5095 u14 14),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1167,Z6717,Z1167,Z1167⟩,⟨(R u44 (R u36 Z2240 36) 44),Z7389,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,Z3207⟩,⟨⟨Z593,Z5436,Z593,Z593⟩,⟨(R u91 Z1389 91),Z6875,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2445,Z7657,Z2445,Z2445⟩,Z3382⟩,⟨⟨Z757,Z5962,Z757,Z757⟩,⟨(R u27 Z1571 27),Z7025,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2790,(R (R Z7839 u52 52) u116 116),Z2790,Z2790⟩,Z3727⟩,⟨⟨Z989,Z6258,Z989,Z989⟩,⟨(R u101 Z1897 101),(R Z7164 u71 71),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2973 121),Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4526,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1027,(R (R Z6278 u52 52) u116 116),Z1027,Z1027⟩,⟨Z1958,(R Z7170 u71 71),Z1958,Z1958⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z5104 u14 14),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1198 u71 71) u85 85),(R (R Z6727 u52 52) u116 116),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2276,Z7405,Z2276,Z2276⟩,Z3219⟩,⟨⟨Z608,Z5457,Z608,Z608⟩,⟨(R u27 Z1395 27),(R Z6885 u71 71),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2450,(R Z7664 u104 104),Z2450,Z2450⟩,Z3390⟩,⟨⟨Z773,Z5986,Z773,Z773⟩,⟨(R u91 Z1586 91),(R (R Z7033 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2803 u102 102),(R (R Z7845 u52 52) u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4906 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6378,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u36 Z2017 36),Z7239,(R u36 Z2017 36),(R u36 Z2017 36)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u65 Z441 65),(R Z5172 u14 14),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u72 Z1235 72),Z6750,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2350 u38 38),(R Z7467 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3267⟩,⟨⟨Z665,Z5562,Z665,Z665⟩,⟨(R u21 Z1455 21),Z6921,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2516 121),Z7703,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3475⟩,⟨⟨(R u72 Z820 72),Z6056,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1631,(R Z7073 u71 71),Z1631,Z1631⟩,Z2855,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4975,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,Z6582,Z1110,Z1110⟩,⟨(R u98 Z2160 98),Z7311,(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3158⟩,⟨⟨Z495,Z5294,Z495,Z495⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6788,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2389,(R (R Z7518 u52 52) u116 116),Z2389,Z2389⟩,Z3283⟩,⟨⟨Z709,Z5732,Z709,Z709⟩,⟨Z1509,Z6958,Z1509,Z1509⟩,⟨Z2594,Z7785,Z2594,Z2594⟩,Z3551⟩,⟨⟨Z909,(R Z6102 u71 71),Z909,Z909⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7112 u71 71),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2887,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5066 u14 14),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u85 85),(R (R Z6658 u52 52) u116 116),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z7366 u52 52) u116 116),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,Z3196⟩,⟨⟨(R u91 Z555 91),Z5399,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1377 27),(R (R Z6852 u52 52) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2434,Z7555,Z2434,Z2434⟩,Z3326⟩,⟨⟨Z726,Z5849,Z726,Z726⟩,⟨Z1547,Z7007,Z1547,Z1547⟩,⟨Z2753,(R Z7811 u104 104),Z2753,Z2753⟩,Z3663⟩,⟨⟨Z934,Z6170,Z934,Z934⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z7147 u71 71) u104 104),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u121 Z2937 121),Z4198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4658,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1037 u116 116),Z6302,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1962 37),(R (R Z7198 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u72 Z390 72),(R Z5116 u14 14),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1202,(R Z6732 u71 71),Z1202,Z1202⟩,⟨(R u101 Z2304 101),(R Z7426 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3245⟩,⟨⟨(R Z615 u108 108),Z5490,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1399 27),(R Z6892 u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2454 44),Z7676,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3417⟩,⟨⟨Z777,(R Z6000 u104 104),Z777,Z777⟩,⟨(R u91 Z1596 91),(R Z7042 u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2810,(R (R Z7851 u52 52) u116 116),Z2810,Z2810⟩,Z3754⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4917 u14 14),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u21 Z1098 21),Z6458,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u121 Z2093 121),Z7262,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3112 57)⟩,⟨⟨Z459,(R Z5177 u14 14),Z459,Z459⟩,⟨(R u72 Z1244 72),(R (R Z6760 u52 52) u116 116),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z7479 u52 52) u116 116),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3271⟩,⟨⟨Z670,Z5594,Z670,Z670⟩,⟨Z1483,Z6932,Z1483,Z1483⟩,⟨(R u121 Z2532 121),(R (R Z7723 u52 52) u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3495⟩,⟨⟨Z830,Z6066,Z830,Z830⟩,⟨Z1643,(R (R (R Z7078 u52 52) u71 71) u116 116),Z1643,Z1643⟩,Z2859,Z3854⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4989,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1114,Z6596,Z1114,Z1114⟩,⟨(R Z2166 u108 108),(R (R Z7316 u52 52) u116 116),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3174⟩,⟨⟨Z504,Z5327,Z504,Z504⟩,⟨Z1330,(R Z6798 u104 104),Z1330,Z1330⟩,⟨Z2406,Z7534,Z2406,Z2406⟩,Z3301⟩,⟨⟨Z713,Z5737,Z713,Z713⟩,⟨Z1518,Z6977,Z1518,Z1518⟩,⟨(R Z2642 u116 116),(R (R Z7791 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3570⟩,⟨⟨Z916,(R Z6124 u71 71),Z916,Z916⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z7116 u71 71),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,(R (R Z2908 u104 104) u116 116),Z4062⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5077 u14 14),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1147,(R (R Z6689 u52 52) u116 116),Z1147,Z1147⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,Z3200⟩,⟨⟨Z565,Z5412,Z565,Z565⟩,⟨(R u91 Z1381 91),(R Z6860 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2438,(R (R Z7563 u52 52) u116 116),Z2438,Z2438⟩,Z3353⟩,⟨⟨Z733,Z5869,Z733,Z733⟩,⟨Z1551,(R (R (R Z7012 u52 52) u104 104) u116 116),Z1551,Z1551⟩,⟨(R Z2774 u38 38),(R Z7815 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3689⟩,⟨⟨(R u91 Z964 91),(R Z6202 u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1880 37),(R (R Z7151 u71 71) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2941 121),Z4218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4667,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1044 21),(R Z6320 u104 104),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1972 37),(R Z7207 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R u72 (R Z401 u71 71) 72) u104 104),(R Z5129 u14 14),(R (R u72 (R Z401 u71 71) 72) u104 104),(R (R u72 (R Z401 u71 71) 72) u104 104)⟩,⟨Z1210,(R (R Z6740 u71 71) u104 104),Z1210,Z1210⟩,⟨(R u101 Z2313 101),Z7432,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3258⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z5503,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u91 Z1422 91),(R (R (R Z6897 u52 52) u71 71) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2471,(R (R Z7682 u52 52) u116 116),Z2471,Z2471⟩,Z3446⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R Z6016 u52 52) u116 116),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1606,(R (R (R Z7049 u52 52) u71 71) u116 116),Z1606,Z1606⟩,Z2829,Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4953,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1102 21),Z6472,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2106 121),(R Z7267 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z481 u14 14),Z5208,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1254,Z6768,Z1254,Z1254⟩,⟨Z2371,(R (R Z7485 u52 52) u116 116),Z2371,Z2371⟩,Z3275⟩,⟨⟨Z701,Z5606,Z701,Z701⟩,⟨(R Z1498 u85 85),(R (R Z6942 u52 52) u116 116),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u98 Z2573 98),(R Z7770 u104 104),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3519⟩,⟨⟨(R u65 Z872 65),Z6082,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1648,(R (R Z7087 u71 71) u104 104),Z1648,Z1648⟩,Z2867,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5038,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1134,(R Z6612 u104 104),Z1134,Z1134⟩,⟨Z2214,Z7337,Z2214,Z2214⟩,Z3181⟩,⟨⟨Z509,Z5356,Z509,Z509⟩,⟨Z1350,Z6804,Z1350,Z1350⟩,⟨Z2418,Z7538,Z2418,Z2418⟩,Z3313⟩,⟨⟨Z717,Z5750,Z717,Z717⟩,⟨Z1531,Z6983,Z1531,Z1531⟩,⟨(R u37 Z2708 37),(R Z7803 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3589⟩,⟨⟨Z925,(R (R Z6138 u71 71) u104 104),Z925,Z925⟩,⟨Z1765,(R (R Z7137 u71 71) u104 104),Z1765,Z1765⟩,(R u57 Z2929 57),(R Z4134 u14 14)⟩⟩,⟨⟨⟨Z247,(R Z5090 u14 14),Z247,Z247⟩,⟨Z1158,(R (R Z6696 u52 52) u116 116),Z1158,Z1158⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z7384 u52 52) u116 116),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,Z3204⟩,⟨⟨(R u44 Z580 44),Z5424,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u91 Z1385 91),(R (R Z6870 u52 52) u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2442 44),Z7654,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3376⟩,⟨⟨Z751,Z5954,Z751,Z751⟩,⟨(R u27 Z1559 27),Z7022,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2779 u38 38),Z7836,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3694⟩,⟨⟨(R u91 Z977 91),Z6224,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7161 u71 71),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2945 121),Z4259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6358,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1996 101),(R Z7230 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z3074 u52 52)⟩,⟨⟨Z406,(R Z5144 u14 14),Z406,Z406⟩,⟨(R Z1222 u8 8),(R Z6745 u71 71),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2322 101),(R (R Z7457 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3263⟩,⟨⟨(R Z644 u5 5),Z5510,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1427 91),Z6908,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2485 u104 104),(R Z7697 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3469⟩,⟨⟨(R u72 Z812 72),(R Z6030 u71 71),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1622,(R (R Z7060 u71 71) u104 104),Z1622,Z1622⟩,Z2839,Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4963,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1106,(R Z6569 u104 104),Z1106,Z1106⟩,⟨(R u44 Z2130 44),(R (R Z7279 u52 52) u116 116),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z488,Z5218,Z488,Z488⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6776,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2379 u102 102),Z7507,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3279⟩,⟨⟨Z705,Z5648,Z705,Z705⟩,⟨Z1502,Z6950,Z1502,Z1502⟩,⟨Z2585,(R Z7774 u104 104),Z2585,Z2585⟩,Z3525⟩,⟨⟨Z898,(R (R Z6088 u52 52) u116 116),Z898,Z898⟩,⟨Z1653,(R Z7092 u71 71),Z1653,Z1653⟩,Z2874,Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5059 u14 14),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1138,(R Z6618 u104 104),Z1138,Z1138⟩,⟨(R Z2221 u108 108),Z7344,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3192⟩,⟨⟨(R u91 Z544 91),Z5383,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1357,Z6834,Z1357,Z1357⟩,⟨Z2430,(R Z7543 u104 104),Z2430,Z2430⟩,Z3317⟩,⟨⟨Z721,Z5819,Z721,Z721⟩,⟨Z1541,(R Z7001 u104 104),Z1541,Z1541⟩,⟨(R u101 Z2732 101),(R Z7807 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3615⟩,⟨⟨Z930,(R Z6150 u71 71),Z930,Z930⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7142 u71 71),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u121 Z2933 121),(R Z4162 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),(R Z5098 u14 14),(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨Z1181,Z6720,Z1181,Z1181⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z7392 u52 52) u116 116),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,Z3208⟩,⟨⟨Z596,Z5441,Z596,Z596⟩,⟨(R u91 Z1390 91),Z6876,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2446 44),Z7658,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3384⟩,⟨⟨Z760,Z5966,Z760,Z760⟩,⟨(R u27 Z1572 27),Z7026,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2792,Z7840,Z2792,Z2792⟩,Z3742⟩,⟨⟨Z1001,(R Z6262 u104 104),Z1001,Z1001⟩,⟨(R u101 Z1901 101),(R Z7165 u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2974 121),Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4538,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1029,Z6282,Z1029,Z1029⟩,⟨(R u37 Z1959 37),Z7179,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z5106 u14 14),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1199 u71 71),Z6728,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z2278 37),(R (R Z7407 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3233⟩,⟨⟨Z612,Z5460,Z612,Z612⟩,⟨(R u27 Z1396 27),(R Z6886 u71 71),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2451,Z7673,Z2451,Z2451⟩,Z3412⟩,⟨⟨(R Z774 u71 71),(R Z5997 u104 104),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1590 91),Z7035,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2804 u102 102),Z7846,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4907 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R (R Z6386 u52 52) u116 116),Z1095,Z1095⟩,⟨(R u36 Z2028 36),(R (R Z7244 u52 52) u116 116),(R u36 Z2028 36),(R u36 Z2028 36)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u65 Z443 65),(R Z5174 u14 14),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u72 Z1239 72),Z6753,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R (R Z2351 u14 14) u38 38),Z7474,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,Z3268⟩,⟨⟨Z666,Z5568,Z666,Z666⟩,⟨Z1470,Z6923,Z1470,Z1470⟩,⟨(R u121 Z2519 121),(R (R (R Z7708 u52 52) u104 104) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3488⟩,⟨⟨(R u72 Z821 72),Z6058,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1635,(R (R Z7074 u71 71) u104 104),Z1635,Z1635⟩,Z2856,Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4979,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1111,(R (R Z6586 u52 52) u116 116),Z1111,Z1111⟩,⟨(R u98 Z2161 98),(R Z7312 u104 104),(R u98 Z2161 98),(R u98 Z2161 98)⟩,Z3166⟩,⟨⟨Z498,Z5296,Z498,Z498⟩,⟨Z1307,(R (R Z6789 u52 52) u116 116),Z1307,Z1307⟩,⟨Z2398,Z7519,Z2398,Z2398⟩,Z3284⟩,⟨⟨Z710,Z5734,Z710,Z710⟩,⟨Z1511,Z6973,Z1511,Z1511⟩,⟨(R Z2618 u52 52),(R (R Z7787 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3563⟩,⟨⟨Z911,(R Z6106 u71 71),Z911,Z911⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7113 u71 71),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2889,Z3883⟩⟩,⟨⟨⟨Z141,(R Z5069 u14 14),Z141,Z141⟩,⟨(R Z1143 u85 85),Z6664,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2229 44),Z7367,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3197⟩,⟨⟨(R u91 Z557 91),Z5400,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1378 91),(R Z6857 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2435,(R (R Z7557 u52 52) u116 116),Z2435,Z2435⟩,Z3339⟩,⟨⟨Z728,Z5850,Z728,Z728⟩,⟨Z1548,Z7008,Z1548,Z1548⟩,⟨Z2755,(R (R (R Z7812 u52 52) u104 104) u116 116),Z2755,Z2755⟩,Z3666⟩,⟨⟨Z935,Z6174,Z935,Z935⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R (R (R Z7148 u52 52) u71 71) u104 104) u116 116),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u121 Z2938 121),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4659,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1038 u116 116),Z6304,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1969 37),Z7199,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u72 Z391 72),(R Z5120 u14 14),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1205,(R Z6733 u71 71),Z1205,Z1205⟩,⟨(R u101 Z2307 101),Z7428,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3247⟩,⟨⟨(R Z616 u108 108),Z5491,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1401 27),(R (R Z6893 u71 71) u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2455,(R (R Z7678 u52 52) u116 116),Z2455,Z2455⟩,Z3441⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z6005,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u91 Z1597 91),(R Z7044 u71 71),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2815,Z3756⟩⟩,⟨⟨⟨Z35,(R Z4919 u14 14),Z35,Z35⟩,⟨(R u21 Z1099 21),Z6460,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u121 Z2096 121),Z7263,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3117 57)⟩,⟨⟨Z462,(R Z5187 u14 14),Z462,Z462⟩,⟨(R u72 Z1246 72),Z6761,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2356,Z7482,Z2356,Z2356⟩,Z3272⟩,⟨⟨Z698,Z5596,Z698,Z698⟩,⟨(R Z1494 u85 85),(R Z6938 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2537 u97 97),(R (R Z7727 u52 52) u116 116),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3510⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6068,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1644,(R Z7079 u71 71),Z1644,Z1644⟩,Z2861,Z3860⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5010,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1115,(R Z6606 u104 104),Z1115,Z1115⟩,⟨Z2170,Z7317,Z2170,Z2170⟩,Z3175⟩,⟨⟨Z506,Z5328,Z506,Z506⟩,⟨Z1344,Z6800,Z1344,Z1344⟩,⟨Z2414,(R (R Z7535 u52 52) u116 116),Z2414,Z2414⟩,Z3303⟩,⟨⟨Z714,Z5747,Z714,Z714⟩,⟨(R Z1521 u14 14),(R (R Z6978 u52 52) u116 116),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R Z2644 u116 116),(R (R Z7792 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3572⟩,⟨⟨Z918,(R Z6134 u71 71),Z918,Z918⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R Z7119 u71 71),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,(R Z2909 u104 104),(R Z4122 u14 14)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z5081 u14 14),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1148,(R (R Z6690 u52 52) u116 116),Z1148,Z1148⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z7374 u104 104),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,Z3201⟩,⟨⟨(R u44 Z569 44),Z5413,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u91 Z1382 91),(R Z6861 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2439,(R (R Z7639 u52 52) u116 116),Z2439,Z2439⟩,Z3372⟩,⟨⟨Z739,Z5870,Z739,Z739⟩,⟨Z1552,(R Z7013 u104 104),Z1552,Z1552⟩,⟨(R Z2776 u38 38),(R Z7817 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3690⟩,⟨⟨(R u91 Z967 91),Z6210,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1882 37),(R Z7158 u71 71),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2942 121),Z4226⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4670,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1046 21),(R (R Z6334 u52 52) u116 116),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1973 37),(R (R Z7211 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R u72 (R Z402 u71 71) 72) u104 104),(R Z5134 u14 14),(R (R u72 (R Z402 u71 71) 72) u104 104),(R (R u72 (R Z402 u71 71) 72) u104 104)⟩,⟨Z1214,(R Z6742 u71 71),Z1214,Z1214⟩,⟨(R u101 Z2316 101),(R (R Z7440 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3259⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z5504,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u91 Z1423 91),(R Z6898 u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2477,(R (R Z7683 u52 52) u116 116),Z2477,Z2477⟩,Z3447⟩,⟨⟨(R u72 Z805 72),Z6018,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1618,(R Z7050 u71 71),Z1618,Z1618⟩,Z2830,Z3811⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4954,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1103 21),(R (R Z6478 u52 52) u116 116),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u121 Z2109 121),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z482 u14 14),Z5210,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6771 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2374,Z7503,Z2374,Z2374⟩,Z3276⟩,⟨⟨Z702,Z5607,Z702,Z702⟩,⟨(R Z1499 u85 85),Z6943,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2574,(R Z7771 u104 104),Z2574,Z2574⟩,Z3521⟩,⟨⟨(R Z878 u85 85),(R (R Z6085 u52 52) u116 116),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1650,(R Z7089 u71 71),Z1650,Z1650⟩,Z2868,Z3868⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5039,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1135,(R (R (R Z6614 u52 52) u104 104) u116 116),Z1135,Z1135⟩,⟨(R Z2217 u108 108),Z7338,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3186⟩,⟨⟨Z510,Z5366,Z510,Z510⟩,⟨Z1351,(R Z6821 u104 104),Z1351,Z1351⟩,⟨Z2420,(R Z7540 u104 104),Z2420,Z2420⟩,Z3314⟩,⟨⟨Z718,Z5751,Z718,Z718⟩,⟨Z1533,Z6986,Z1533,Z1533⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R Z7804 u52 52) u104 104) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3603⟩,⟨⟨Z926,(R (R Z6139 u71 71) u104 104),Z926,Z926⟩,⟨Z1791,(R Z7139 u71 71),Z1791,Z1791⟩,(R u121 Z2930 121),(R Z4138 u14 14)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R Z5091 u14 14),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u21 Z1160 21),(R Z6713 u71 71),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z7385,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,Z3205⟩,⟨⟨(R u44 Z583 44),Z5431,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1387 91),Z6872,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2443,Z7655,Z2443,Z2443⟩,Z3378⟩,⟨⟨Z753,Z5956,Z753,Z753⟩,⟨(R u27 Z1560 27),(R (R Z7023 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2781,(R (R Z7837 u52 52) u116 116),Z2781,Z2781⟩,Z3696⟩,⟨⟨(R u91 Z980 91),Z6234,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1895 101),(R Z7162 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2950 57),Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6366,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1998 101),Z7233,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u1 Z411 1),(R Z5146 u14 14),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1224 u8 8),(R Z6746 u71 71),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2325,(R Z7462 u104 104),Z2325,Z2325⟩,Z3264⟩,⟨⟨Z645,Z5535,Z645,Z645⟩,⟨(R u91 Z1429 91),(R Z6909 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7699,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3470⟩,⟨⟨(R u72 Z814 72),Z6034,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1626,(R (R (R Z7064 u52 52) u71 71) u116 116),Z1626,Z1626⟩,Z2850,Z3818⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4964,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,(R Z6571 u104 104),Z1107,Z1107⟩,⟨(R u98 Z2148 98),(R (R Z7287 u52 52) u116 116),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z3149 121)⟩,⟨⟨Z489,Z5228,Z489,Z489⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6781,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2380 u102 102),(R (R Z7508 u52 52) u116 116),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3280⟩,⟨⟨Z706,Z5661,Z706,Z706⟩,⟨Z1504,(R Z6951 u104 104),Z1504,Z1504⟩,⟨(R u98 Z2586 98),(R Z7775 u104 104),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3545⟩,⟨⟨Z904,Z6090,Z904,Z904⟩,⟨Z1654,(R Z7093 u71 71),Z1654,Z1654⟩,Z2875,Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5060 u14 14),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1139,(R Z6620 u104 104),Z1139,Z1139⟩,⟨(R u44 Z2224 44),(R (R Z7349 u52 52) u116 116),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3193⟩,⟨⟨(R u91 Z546 91),Z5387,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1358,(R (R Z6835 u52 52) u116 116),Z1358,Z1358⟩,⟨Z2431,(R Z7544 u104 104),Z2431,Z2431⟩,Z3319⟩,⟨⟨Z722,Z5820,Z722,Z722⟩,⟨Z1542,Z7003,Z1542,Z1542⟩,⟨(R u101 Z2734 101),(R (R (R Z7808 u52 52) u104 104) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3616⟩,⟨⟨Z931,(R (R (R Z6154 u52 52) u71 71) u116 116),Z931,Z931⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z7143 u71 71),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u121 Z2934 121),(R Z4174 u14 14)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z5100 u14 14),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1183,(R Z6723 u104 104),Z1183,Z1183⟩,⟨(R u44 Z2242 44),(R (R Z7393 u52 52) u116 116),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3209⟩,⟨⟨Z602,Z5443,Z602,Z602⟩,⟨(R u91 Z1391 91),(R (R Z6878 u52 52) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2447 44),(R Z7661 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3385⟩,⟨⟨Z766,Z5972,Z766,Z766⟩,⟨(R u91 Z1580 91),(R (R Z7027 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2797,Z7841,Z2797,Z2797⟩,Z3743⟩,⟨⟨(R Z1014 u52 52),(R Z6263 u104 104),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1902 101),(R (R (R Z7167 u52 52) u71 71) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2975 121),Z4354⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4542,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,Z6286,Z1032,Z1032⟩,⟨(R u37 Z1960 37),(R Z7180 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z5111 u14 14),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1200 u71 71) u85 85),Z6729,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z2285 37),Z7408,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3234⟩,⟨⟨(R Z613 u108 108),Z5462,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1397 27),(R Z6889 u71 71),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2452 44),(R (R Z7674 u52 52) u116 116),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3413⟩,⟨⟨(R Z775 u71 71),(R Z5998 u104 104),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1591 91),(R Z7039 u71 71),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2805 u102 102),(R (R Z7849 u52 52) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4908 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1096 21),(R (R Z6388 u52 52) u116 116),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z7257 u104 104),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3105⟩,⟨⟨(R u65 Z450 65),(R Z5175 u14 14),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u72 Z1241 72),(R Z6756 u104 104),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R Z7475 u52 52) u116 116),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,Z3269⟩,⟨⟨Z668,Z5582,Z668,Z668⟩,⟨Z1476,(R Z6924 u104 104),Z1476,Z1476⟩,⟨(R u121 Z2523 121),(R (R Z7719 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3489⟩,⟨⟨(R u72 Z823 72),Z6060,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1641,(R Z7076 u71 71),Z1641,Z1641⟩,Z2857,Z3830⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4980,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1112,(R (R Z6588 u52 52) u116 116),Z1112,Z1112⟩,⟨Z2162,Z7314,Z2162,Z2162⟩,Z3172⟩,⟨⟨Z500,Z5315,Z500,Z500⟩,⟨Z1324,Z6790,Z1324,Z1324⟩,⟨Z2401,(R Z7531 u104 104),Z2401,Z2401⟩,Z3290⟩,⟨⟨Z711,Z5735,Z711,Z711⟩,⟨Z1513,(R Z6974 u104 104),Z1513,Z1513⟩,⟨Z2632,Z7788,Z2632,Z2632⟩,Z3564⟩,⟨⟨Z913,(R Z6110 u71 71),Z913,Z913⟩,⟨(R u98 Z1758 98),(R (R (R Z7114 u52 52) u71 71) u116 116),(R u98 Z1758 98),(R u98 Z1758 98)⟩,Z2894,Z3888⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5074 u14 14),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1144 u85 85),(R (R Z6674 u52 52) u116 116),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2230 44),(R Z7371 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3198⟩,⟨⟨(R u91 Z558 91),Z5401,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1379 91),(R Z6858 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2436 44),(R (R Z7561 u52 52) u116 116),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3351⟩,⟨⟨Z729,Z5851,Z729,Z729⟩,⟨Z1549,(R Z7010 u104 104),Z1549,Z1549⟩,⟨Z2764,(R (R (R Z7813 u52 52) u104 104) u116 116),Z2764,Z2764⟩,Z3668⟩,⟨⟨(R u27 Z941 27),Z6178,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z7149 u71 71) u104 104),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u121 Z2939 121),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4662,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1040 u116 116),Z6314,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1970 37),Z7203,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u72 Z393 72),(R Z5123 u14 14),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1206,(R Z6734 u71 71),Z1206,Z1206⟩,⟨(R u101 Z2310 101),Z7429,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3251⟩,⟨⟨(R Z617 u108 108),Z5492,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1403 27),(R Z6895 u71 71),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2464,Z7679,Z2464,Z2464⟩,Z3443⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z6006,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u91 Z1598 91),(R (R Z7045 u71 71) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2821,Z3757⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4938,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1100 21),(R Z6461 u104 104),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u121 Z2100 121),Z7264,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3132 121)⟩,⟨⟨Z475,(R Z5188 u14 14),Z475,Z475⟩,⟨(R u72 Z1247 72),Z6762,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2367,(R (R Z7483 u52 52) u116 116),Z2367,Z2367⟩,Z3273⟩,⟨⟨Z699,Z5600,Z699,Z699⟩,⟨(R Z1495 u85 85),Z6940,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2541,(R (R Z7728 u52 52) u116 116),Z2541,Z2541⟩,Z3512⟩,⟨⟨(R u65 Z859 65),Z6078,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1646,(R Z7083 u71 71),Z1646,Z1646⟩,Z2862,Z3861⟩⟩,⟨⟨⟨Z88,Z5029,Z88,Z88⟩,⟨Z1132,(R Z6608 u104 104),Z1132,Z1132⟩,⟨(R u44 Z2175 44),Z7334,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3178⟩,⟨⟨Z507,Z5333,Z507,Z507⟩,⟨Z1345,(R (R Z6802 u52 52) u116 116),Z1345,Z1345⟩,⟨Z2415,Z7536,Z2415,Z2415⟩,Z3311⟩,⟨⟨Z715,Z5748,Z715,Z715⟩,⟨Z1528,Z6979,Z1528,Z1528⟩,⟨Z2700,(R (R Z7793 u52 52) u116 116),Z2700,Z2700⟩,Z3575⟩,⟨⟨Z922,(R Z6136 u71 71),Z922,Z922⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z7122 u71 71),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R (R Z2910 u104 104) u116 116),(R Z4130 u14 14)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5088 u14 14),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1151 21),(R (R Z6691 u52 52) u116 116),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2235 44),(R Z7375 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3202⟩,⟨⟨Z576,Z5418,Z576,Z576⟩,⟨(R u91 Z1383 91),(R Z6862 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2440 44),Z7640,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3373⟩,⟨⟨Z742,Z5871,Z742,Z742⟩,⟨(R u27 Z1554 27),(R Z7014 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2777 u38 38),(R (R Z7833 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3691⟩,⟨⟨(R u91 Z970 91),(R (R Z6218 u52 52) u116 116),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1883 37),(R (R (R Z7159 u52 52) u71 71) u116 116),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2943 121),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1051 21),Z6338,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1974 37),Z7213,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R u72 (R Z403 u71 71) 72) u104 104),(R Z5136 u14 14),(R (R u72 (R Z403 u71 71) 72) u104 104),(R (R u72 (R Z403 u71 71) 72) u104 104)⟩,⟨Z1216,(R Z6743 u71 71),Z1216,Z1216⟩,⟨(R u101 Z2317 101),Z7442,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3260⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z5505,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u91 Z1424 91),(R Z6900 u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7684 u52 52) u116 116),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3449⟩,⟨⟨(R u72 Z808 72),Z6020,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1620,(R Z7056 u71 71),Z1620,Z1620⟩,Z2833,Z3814⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4957,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1104 21),Z6484,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2112 u97 97),(R Z7269 u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z484 u14 14),Z5211,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6774,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2376 u102 102),(R Z7504 u104 104),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3277⟩,⟨⟨Z703,Z5634,Z703,Z703⟩,⟨Z1500,Z6947,Z1500,Z1500⟩,⟨(R u98 Z2577 98),(R (R (R Z7772 u52 52) u104 104) u116 116),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3522⟩,⟨⟨Z883,(R (R Z6086 u52 52) u116 116),Z883,Z883⟩,⟨Z1651,(R Z7090 u71 71),Z1651,Z1651⟩,Z2869,Z3873⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5053,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1136,(R (R (R Z6615 u52 52) u104 104) u116 116),Z1136,Z1136⟩,⟨(R Z2219 u108 108),(R (R Z7339 u52 52) u116 116),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3187⟩,⟨⟨Z511,Z5369,Z511,Z511⟩,⟨Z1355,(R (R Z6825 u52 52) u116 116),Z1355,Z1355⟩,⟨Z2427,(R Z7541 u104 104),Z2427,Z2427⟩,Z3315⟩,⟨⟨Z719,Z5752,Z719,Z719⟩,⟨Z1537,(R (R Z6988 u52 52) u116 116),Z1537,Z1537⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7805 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3613⟩,⟨⟨Z927,(R (R Z6140 u71 71) u104 104),Z927,Z927⟩,⟨Z1811,(R Z7140 u71 71),Z1811,Z1811⟩,(R u121 Z2931 121),(R Z4142 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5093 u14 14),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1164 21),Z6715,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2239 44),(R (R Z7388 u52 52) u116 116),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3206⟩,⟨⟨Z592,Z5432,Z592,Z592⟩,⟨(R u91 Z1388 91),(R (R Z6874 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2444,(R (R Z7656 u52 52) u116 116),Z2444,Z2444⟩,Z3380⟩,⟨⟨Z754,(R Z5958 u71 71),Z754,Z754⟩,⟨(R u27 Z1565 27),Z7024,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2784,(R (R Z7838 u52 52) u116 116),Z2784,Z2784⟩,Z3703⟩,⟨⟨(R u91 Z982 91),Z6238,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1896 101),(R (R (R Z7163 u52 52) u71 71) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2953 57),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4726,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6368,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z7234 u52 52) u116 116),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u65 Z434 65),(R Z5161 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1225 u8 8),Z6748,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2329,(R Z7463 u104 104),Z2329,Z2329⟩,Z3265⟩,⟨⟨Z650,Z5536,Z650,Z650⟩,⟨(R u91 Z1430 91),(R (R Z6913 u52 52) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7701 u52 52) u116 116),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3471⟩,⟨⟨(R u72 Z817 72),Z6038,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1628,(R Z7067 u71 71),Z1628,Z1628⟩,Z2853,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4965,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z6572 u104 104),Z1108,Z1108⟩,⟨Z2150,(R (R Z7288 u52 52) u116 116),Z2150,Z2150⟩,(R u121 Z3150 121)⟩,⟨⟨Z491,Z5236,Z491,Z491⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6782,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2381 u102 102),Z7509,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3281⟩,⟨⟨Z707,Z5689,Z707,Z707⟩,⟨Z1505,(R (R Z6955 u52 52) u116 116),Z1505,Z1505⟩,⟨(R u98 Z2587 98),(R (R Z7783 u52 52) u116 116),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3546⟩,⟨⟨Z906,Z6094,Z906,Z906⟩,⟨Z1656,(R Z7109 u71 71),Z1656,Z1656⟩,Z2879,Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5061 u14 14),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,(R Z6624 u104 104),Z1140,Z1140⟩,⟨(R u44 Z2226 44),(R Z7362 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3194⟩,⟨⟨(R u91 Z548 91),Z5390,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1364 27),Z6837,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2432,(R (R Z7553 u52 52) u116 116),Z2432,Z2432⟩,Z3321⟩,⟨⟨Z723,Z5847,Z723,Z723⟩,⟨Z1543,(R (R Z7005 u52 52) u116 116),Z1543,Z1543⟩,⟨(R u101 Z2738 101),(R Z7809 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3642⟩,⟨⟨Z932,(R (R (R Z6156 u52 52) u71 71) u116 116),Z932,Z932⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z7144 u71 71),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u121 Z2935 121),(R Z4178 u14 14)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z5102 u14 14),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1195 u71 71) u85 85),Z6725,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z7394 u52 52) u116 116),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,Z3210⟩,⟨⟨Z603,Z5450,Z603,Z603⟩,⟨(R u91 Z1392 91),(R (R Z6879 u52 52) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2448 44),(R Z7662 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3386⟩,⟨⟨(R Z771 u71 71),Z5982,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1584 91),(R (R Z7031 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2800 u102 102),(R (R Z7843 u52 52) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3745⟩,⟨⟨(R Z1015 u52 52),Z6270,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 Z1903 101),(R (R (R Z7168 u52 52) u71 71) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2976 121),Z4406⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27346 ok27346)
