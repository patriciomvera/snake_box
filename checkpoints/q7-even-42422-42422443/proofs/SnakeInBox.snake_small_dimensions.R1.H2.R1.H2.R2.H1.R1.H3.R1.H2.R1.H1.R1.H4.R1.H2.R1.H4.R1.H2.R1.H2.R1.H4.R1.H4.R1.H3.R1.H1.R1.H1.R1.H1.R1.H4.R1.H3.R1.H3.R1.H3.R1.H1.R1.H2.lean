import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s30288 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326269) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 1026922980091658298) (lf 1368103) (lf 1368103)) (node (lf 745539) (lf 1153042462899437660) (lf 745539) (lf 745539)) (node (lf 132507192058031) (lf 8781641067768174051376) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11678236816) (lf 3359103) (lf 11678236816) (lf 11678236816)) (node (lf 11216124835161333678120) (lf 9150539916047970631720) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6376087579) (lf 1153030365654286348) (lf 6376087579) (lf 6376087579)) (lf 16980549845)) (node (node (lf 270361) (lf 1080959577745129518) (lf 270361) (lf 270361)) (node (lf 4362543157) (lf 8855446067257749012544) (lf 4362543157) (lf 4362543157)) (node (lf 1144036915530088606) (lf 114359544397850) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304358985967)) (node (node (lf 14966595743) (lf 8412526029114077249560) (lf 14966595743) (lf 14966595743)) (node (lf 8523358271) (lf 114359947681824) (lf 8523358271) (lf 8523358271)) (node (lf 16040911015) (lf 8707655926492527198244) (lf 16040911015) (lf 16040911015)) (lf 3383707))) (node (node (node (lf 1335431) (lf 3195229) (lf 1335431) (lf 1335431)) (node (lf 3825606697) (lf 1117024659453182064) (lf 3825606697) (lf 3825606697)) (node (lf 14430134419) (lf 5903651734897633214476) (lf 14430134419) (lf 14430134419)) (node (lf 1657395039200722992) (lf 1062963873886076988) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 1812127763) (lf 864783491928686632) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320616) (lf 837768498280611892) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1567320846489067610) (lf 891800697081954324) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 17249018041)) (node (node (lf 87421711769747) (lf 1117015862554853472) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622825) (lf 9150666041026793046100) (lf 16711622825) (lf 16711622825)) (node (lf 123710025113761) (lf 1153030366593810458) (lf 123710025113761) (lf 123710025113761)) (lf 70927023841377)) (node (node (lf 1297089473536073752) (lf 9150593950447406153752) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 17114325151) (lf 130853897093162) (lf 17114325151) (lf 17114325151)) (node (lf 131956832239784) (lf 1071971071530221604) (lf 131956832239784) (lf 131956832239784)) (lf 3244315))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 8855446048566051340318) (lf 97318390243469) (lf 97318390243469)) (node (lf 118211661586583) (lf 738667307521572876) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248952497) (lf 1062970471626932316) (lf 17248952497) (lf 17248952497))) (node (node (lf 117108257235091) (lf 837753103238774808) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538661720085) (lf 1008922876307046484) (lf 33538661720085) (lf 33538661720085)) (node (lf 1135030266232471708) (lf 936845489448812564) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 68727732019293)) (node (node (lf 103914386186381) (lf 1080949682677350424) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 806229005090111500) (lf 35738222026805) (lf 35738222026805)) (node (lf 15369789603) (lf 990879885126090784) (lf 15369789603) (lf 15369789603)) (lf 70926620958785)) (node (node (lf 8264866511433774596240) (lf 810740302372831272) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557171377) (lf 114361826246707) (lf 106115557171377) (lf 106115557171377)) (node (lf 13429788193594314408036) (lf 1062952873400696874) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326245))) (node (node (node (lf 147335430619140) (lf 3457393) (lf 147335430619140) (lf 147335430619140)) (node (lf 61026184060971) (lf 9297969753449839362088) (lf 61026184060971) (lf 61026184060971)) (node (lf 794709) (lf 936845488911941644) (lf 794709) (lf 794709)) (node (lf 1859763) (lf 1153051260938616940) (lf 1859763) (lf 1859763))) (node (node (lf 10268893331) (lf 963857191340261406) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123072213014) (lf 8855446057362144362542) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424664121374) (lf 990906277163663380) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224653501)) (node (node (lf 8117414157133615939724) (lf 9150341748868272947224) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472885) (lf 806241100255068180) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789605) (lf 990900780410830880) (lf 15369789605) (lf 15369789605)) (lf 141304224686305)) (node (node (lf 10773348927599102173218) (lf 131952939335792) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 680003) (lf 140750777376896) (lf 680003) (lf 680003)) (node (lf 1135039063399366828) (lf 8707709976285125509168) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3309873)))) (node (node (node (node (lf 155655) (lf 3440961) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 1080969474155085888) (lf 11745435815) (lf 11745435815)) (node (lf 1925339) (lf 1153052358504087662) (lf 1925339) (lf 1925339)) (node (lf 140203773485231) (lf 9445732861622180626480) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026940557) (lf 3211649) (lf 14026940557) (lf 14026940557)) (node (lf 106114751783085) (lf 8855446054063609479208) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853147) (lf 1071971069919608844) (lf 14832853147) (lf 14832853147)) (lf 16443416757)) (node (node (lf 828750302635278484) (lf 1008908580776837178) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362543129) (lf 9298185939426093072448) (lf 4362543129) (lf 4362543129)) (node (lf 53332690051105) (lf 8117360110635189665818) (lf 53332690051105) (lf 53332690051105)) (lf 141304358756543)) (node (node (lf 14966579355) (lf 8412580072309605793816) (lf 14966579355) (lf 14966579355)) (node (lf 4228243487) (lf 1112518861070893088) (lf 4228243487) (lf 4228243487)) (node (lf 16175128805) (lf 8191201135623248773156) (lf 16175128805) (lf 16175128805)) (lf 3244301))) (node (node (node (lf 106501) (lf 3342685) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 1144050655263965304) (lf 11879653543) (lf 11879653543)) (node (lf 7852499029) (lf 8191048000041778364428) (lf 7852499029) (lf 7852499029)) (node (lf 17248952559) (lf 9445723861019995635772) (lf 17248952559) (lf 17248952559))) (node (node (lf 10403111059) (lf 1134999473395925003) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827363070096) (lf 1135006073687605300) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 139103322218715) (lf 8781370836397368541204) (lf 139103322218715) (lf 139103322218715)) (lf 8523833403)) (node (node (lf 837756402579759250) (lf 711654513232298008) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33539064422427) (lf 9371972933313251541088) (lf 33539064422427) (lf 33539064422427)) (node (lf 141302345474209) (lf 1071971070859132954) (lf 141302345474209) (lf 141302345474209)) (lf 70927023808577)) (node (node (lf 88521357598865) (lf 9298239960631389061144) (lf 88521357598865) (lf 88521357598865)) (node (lf 70922862567473) (lf 114361223217200) (lf 70922862567473) (lf 70922862567473)) (node (lf 1925227) (lf 9445723847825856102436) (lf 1925227) (lf 1925227)) (lf 3359007))) (node (node (node (lf 1368199) (lf 3244397) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 864785697729937448) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108003719927611542) (lf 8117306059743079727116) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 958563) (lf 1153043563686133854) (lf 958563) (lf 958563))) (node (node (lf 99516071190661) (lf 1026904287588679704) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447589) (lf 1144031964640034902) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690001951) (lf 8781442893991406600212) (lf 53332690001951) (lf 53332690001951)) (lf 68727329366109)) (node (node (lf 103914654638229) (lf 6198817661073102192664) (lf 103914654638229) (lf 103914654638229)) (node (lf 1423205656265465914) (lf 806241099718197260) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1053968771944571042) (lf 6936768493214165762080) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304359002353)) (node (node (lf 8265006124671490523280) (lf 1026913084487008296) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197728433) (lf 999902483382517820) (lf 141300197728433) (lf 141300197728433)) (node (lf 1639378441600868452) (lf 122059079008298) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3195179))) (node (node (node (lf 95118293082253) (lf 3424627) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 9150422822457658785832) (lf 12819243183) (lf 12819243183)) (node (lf 696345) (lf 8781442889593360089100) (lf 696345) (lf 696345)) (node (lf 8389599349) (lf 9445804944504986124382) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546515) (lf 837761899331797032) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 8264979113515059462196) (lf 1515671) (lf 1515671)) (node (lf 123710025195679) (lf 1153035863749296148) (lf 123710025195679) (lf 123710025195679)) (lf 139104664395965)) (node (node (lf 18144022454295) (lf 864785696656195608) (lf 18144022454295) (lf 18144022454295)) (node (lf 103915996946589) (lf 1112518860265586708) (lf 103915996946589) (lf 103915996946589)) (node (lf 2007269) (lf 1153030366996463648) (lf 2007269) (lf 2007269)) (lf 141303956119745)) (node (node (lf 95119098552483) (lf 864786796436258862) (lf 95119098552483) (lf 95119098552483)) (node (lf 1736836) (lf 122059750096947) (lf 1736836) (lf 1736836)) (node (lf 69826572574799) (lf 990900781484572720) (lf 69826572574799) (lf 69826572574799)) (lf 3522869)))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 11745419399) (lf 1026943870812586080) (lf 11745419399) (lf 11745419399)) (node (lf 16107962577) (lf 666609713483513868) (lf 16107962577) (lf 16107962577)) (node (lf 1144046262788374702) (lf 114362498383932) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 97317584773261) (lf 94568201084952) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751783057) (lf 9298185926231953539112) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698569883) (lf 9445723834631716569100) (lf 14698569883) (lf 14698569883)) (lf 974935)) (node (node (lf 101165808427158) (lf 1080969473349779520) (lf 101165808427158) (lf 101165808427158)) (node (lf 12953526453) (lf 9372026958916594040896) (lf 12953526453) (lf 12953526453)) (node (lf 8657838173) (lf 9445525683944693301274) (lf 8657838173) (lf 8657838173)) (lf 9445881521099734106334)) (node (node (lf 1318945) (lf 7896161310237346398232) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 114360216117284) (lf 12953575599) (lf 12953575599)) (node (lf 16175128745) (lf 990900780679266340) (lf 16175128745) (lf 16175128745)) (lf 3178773))) (node (node (node (lf 2483134469) (lf 3293535) (lf 2483134469) (lf 2483134469)) (node (lf 12416589993) (lf 864785697058848798) (lf 12416589993) (lf 12416589993)) (node (lf 14295916693) (lf 720652909012058124) (lf 14295916693) (lf 14295916693)) (node (lf 141303419363505) (lf 9445795918614033694780) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 46732801155093) (lf 1008911876090257472) (lf 46732801155093) (lf 46732801155093)) (node (lf 417811) (lf 1080966176693944378) (lf 417811) (lf 417811)) (node (lf 139103322218709) (lf 936838892378947604) (lf 139103322218709) (lf 139103322218709)) (lf 16980598971)) (node (node (lf 981886983952621714) (lf 810733705034629144) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105016045559963) (lf 9372026976508780085344) (lf 105016045559963) (lf 105016045559963)) (node (lf 1153045214564941984) (lf 891802896910549024) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926889590897)) (node (node (lf 88521223381137) (lf 837756402578964510) (lf 88521223381137) (lf 88521223381137)) (node (lf 96718788228421268288241712) (lf 999895882286219312) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040960235) (lf 8781713118765142343716) (lf 16040960235) (lf 16040960235)) (lf 3211553))) (node (node (node (lf 2751668231) (lf 3162479) (lf 2751668231) (lf 2751668231)) (node (lf 846773498580074636) (lf 1144008874627416104) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8120885333) (lf 9445471633052583362572) (lf 8120885333) (lf 8120885333)) (node (lf 2007267) (lf 999920077514719324) (lf 2007267) (lf 2007267))) (node (node (lf 7822122132367603810436) (lf 1143997877900525592) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103915996881045) (lf 1135030262943416416) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909938719) (lf 8191201126827155750932) (lf 52232909938719) (lf 52232909938719)) (lf 114852565098911132447113276)) (node (node (lf 121508719763613) (lf 774711505085333528) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187741) (lf 114361222922252) (lf 106115557187741) (lf 106115557187741)) (node (lf 13134604257418382426148) (lf 8191147090228696973344) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 141304358969569)) (node (node (lf 2886000675) (lf 1144006674798854184) (lf 2886000675) (lf 2886000675)) (node (lf 141300197695649) (lf 13960265779) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104396091621) (lf 129756331606058) (lf 139104396091621) (lf 139104396091621)) (lf 3326251))) (node (node (node (lf 94568470151309) (lf 3408249) (lf 94568470151309) (lf 94568470151309)) (node (lf 16040583343) (lf 8265006128515753967656) (lf 16040583343) (lf 16040583343)) (node (lf 8120967193) (lf 8191201122429109239820) (lf 8120967193) (lf 8120967193)) (lf 8389566549)) (node (node (lf 14429642887) (lf 95669055520814) (lf 14429642887) (lf 14429642887)) (node (lf 1466519) (lf 9298167918430513791028) (lf 1466519) (lf 1466519)) (node (lf 140202699612375) (lf 720660605593452570) (lf 140202699612375) (lf 140202699612375)) (lf 9445872513900345000124)) (node (node (lf 10551816850933027127318) (lf 1026915283241828376) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 9298023808194401697964) (lf 135803645935642) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15906676901) (lf 1071971071261786144) (lf 15906676901) (lf 15906676901)) (lf 9482770506747171569856)) (node (node (lf 125906229469349) (lf 864790094971142196) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 129756332187756) (lf 127008023044231) (lf 127008023044231)) (node (lf 110621361578709332567834670) (lf 1153030368070205488) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 1135030261869674592) (lf 2751782949) (lf 2751782949)) (node (lf 14430150867) (lf 8117234002149041668108) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202605) (lf 1071965575582695484) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 936845490254913676) (lf 123155772080195) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 97318390276241) (lf 9298275998224501112872) (lf 97318390276241) (lf 97318390276241)) (node (lf 68725987057755) (lf 9445795892225754628108) (lf 68725987057755) (lf 68725987057755)) (lf 2023639)) (node (node (lf 10404224882845061103626) (lf 1008923973939626070) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953526441) (lf 8265105231896812109908) (lf 12953526441) (lf 12953526441)) (node (lf 123710025212113) (lf 114362498105370) (lf 123710025212113) (lf 123710025212113)) (lf 9408965512754617893054)) (node (node (lf 53330676293657) (lf 8265105198911463276568) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 13289021482) (lf 12819325087) (lf 12819325087)) (node (lf 16711983273) (lf 1153030367264899108) (lf 16711983273) (lf 16711983273)) (lf 3293461))) (node (node (node (lf 1155205) (lf 3342691) (lf 1155205) (lf 1155205)) (node (lf 10994736881380318601226) (lf 1144008873956327454) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 16443416725) (lf 8117288045344570212364) (lf 16443416725) (lf 16443416725)) (node (lf 16175177905) (lf 129756332343404) (lf 16175177905) (lf 16175177905))) (node (node (lf 83418980840614172431630340) (lf 756688309945958424) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466515) (lf 1080969475228827712) (lf 1466515) (lf 1466515)) (node (lf 1135030266232520916) (lf 108861583605780) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16846250171)) (node (node (lf 121506840682651) (lf 963856092365504536) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004373065261234) (lf 9298276037806919712880) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6913040483) (lf 8781388857392947822624) (lf 6913040483) (lf 6913040483)) (lf 70926889525313)) (node (node (lf 106113677861009) (lf 1116979579476443166) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691421857) (lf 1071955129416925232) (lf 106115691421857) (lf 106115691421857)) (node (lf 16846282987) (lf 1153018270220419114) (lf 16846282987) (lf 16846282987)) (lf 3326241))) (node (node (node (lf 106507) (lf 3309935) (lf 106507) (lf 106507)) (node (lf 1062952877763625100) (lf 6862999535715749363752) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510272537) (lf 1071933684510441484) (lf 6510272537) (lf 6510272537)) (node (lf 2023635) (lf 1062971571809648734) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957885309060) (lf 136349912006776) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 1144050656337707128) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364418591) (lf 999907978860281876) (lf 69825364418591) (lf 69825364418591)) (lf 139105067049149)) (node (node (lf 121508719730829) (lf 7822176175558769311768) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399599773) (lf 999897532962947084) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906676963) (lf 891816091050278944) (lf 15906676963) (lf 15906676963)) (lf 141304358772929)) (node (node (lf 1351717) (lf 105564660269120) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545760) (lf 122059079704670) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1135039063399416036) (lf 891816092124020784) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178801))) (node (node (node (lf 11745353873) (lf 3219847) (lf 11745353873) (lf 11745353873)) (node (lf 62125695688745) (lf 9371810772940340330536) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376104027) (lf 990900779068653580) (lf 6376104027) (lf 6376104027)) (lf 16980582645)) (node (node (lf 204823) (lf 123156846215264) (lf 204823) (lf 204823)) (node (lf 1368215) (lf 9150593969139103825978) (lf 1368215) (lf 1368215)) (node (lf 1144037465621479638) (lf 8781370839695903424538) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 2089087)) (node (node (lf 10805829787) (lf 1135001674298916888) (lf 10805829787) (lf 10805829787)) (node (lf 9298023808193998979228) (lf 792721503333777440) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1612353544697692198) (lf 114360215486500) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3162371)) (node (node (lf 8412490009117514285188) (lf 1135006072613863476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126458200121478) (lf 140751448465536) (lf 126458200121478) (lf 126458200121478)) (node (lf 110621361574202983892762670) (lf 1071971072335527984) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3195197))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 3154452519) (lf 1116994972639232058) (lf 3154452519) (lf 3154452519)) (node (lf 876611) (lf 1062971569863491678) (lf 876611) (lf 876611)) (node (lf 140203907735727) (lf 9445723854422925869104) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11678236806) (lf 3383707) (lf 11678236806) (lf 11678236806)) (node (lf 1369155862660497448) (lf 9371900844932887904296) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14967087323) (lf 990906276626792460) (lf 14967087323) (lf 14967087323)) (lf 16980549813)) (node (node (lf 466969) (lf 1144009972528431150) (lf 466969) (lf 466969)) (node (lf 3825639449) (lf 9150593972437638709312) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 6936768489915630878746) (lf 1843297) (lf 1843297)) (lf 141304358985951)) (node (node (lf 122608365609119) (lf 9297969744653746339864) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341807) (lf 135803645984800) (lf 4228341807) (lf 4228341807)) (node (lf 15503777959) (lf 8781442902787499622436) (lf 15503777959) (lf 15503777959)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3244381) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145828) (lf 1135039057962696816) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 981902380739747986) (lf 6493947545257412608012) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16175194349) (lf 1071971073140834364) (lf 16175194349) (lf 16175194349))) (node (node (lf 10134659219) (lf 954855485616971816) (lf 10134659219) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 864790096044884020) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1567320846287716436) (lf 936836693355659284) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 1153058410315284664)) (node (node (lf 102815008792731) (lf 1135030261064368224) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622809) (lf 8855446079352376918102) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490593) (lf 990906277566316570) (lf 141302345490593) (lf 141302345490593)) (lf 70927023841345)) (node (node (lf 88521357631633) (lf 9298167903037351002136) (lf 88521357631633) (lf 88521357631633)) (node (lf 1581121) (lf 846775148047990832) (lf 1581121) (lf 1581121)) (node (lf 136354878750888) (lf 1153035864823037988) (lf 136354878750888) (lf 136354878750888)) (lf 3277083))) (node (node (node (lf 188423) (lf 3539303) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 783720904437121064) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976533143) (lf 6493992581253686394892) (lf 122609976533143) (lf 122609976533143)) (node (lf 16174948529) (lf 1071977670881689692) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108525670547) (lf 864774701003046936) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337380) (lf 1080980470345105492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1826911) (lf 8117360107336654782484) (lf 1826911) (lf 1826911)) (lf 70926889492573)) (node (node (lf 121506572230797) (lf 1116978479696379928) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 806232303625043980) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772475619) (lf 1062937480237760544) (lf 15772475619) (lf 15772475619)) (lf 70926084087873)) (node (node (lf 8265006124671624773784) (lf 837761900137103400) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557171361) (lf 114361827221564) (lf 106115557171361) (lf 106115557171361)) (node (lf 1639371844329750628) (lf 1153024867290284074) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3375401))) (node (node (node (lf 147335430619140) (lf 3482023) (lf 147335430619140) (lf 147335430619140)) (node (lf 11142328850567662002218) (lf 9371756729744811786280) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 8120967253) (lf 8117360102938608271372) (lf 8120967253) (lf 8120967253)) (node (lf 1728691) (lf 1153052360450244718) (lf 1728691) (lf 1728691))) (node (node (lf 10671562903) (lf 1008893187614048286) (lf 10671562903) (lf 10671562903)) (node (lf 1515699) (lf 9150593962542034059310) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424395685918) (lf 999913476418420756) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224522429)) (node (node (lf 8117414155484147122316) (lf 783720903363379224) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557073053) (lf 114361222987796) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443613413) (lf 999907979665588256) (lf 16443613413) (lf 16443613413)) (lf 141304224686273)) (node (node (lf 10773348921001831055364) (lf 136350985846904) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 811075) (lf 140754065866880) (lf 811075) (lf 811075)) (node (lf 1957999) (lf 8781496952580097933360) (lf 1957999) (lf 1957999)) (lf 3375413)))) (node (node (node (node (lf 286727) (lf 3506497) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 1135012669683630144) (lf 15503532199) (lf 15503532199)) (node (lf 1917146) (lf 5682263784414951669772) (lf 1917146) (lf 1917146)) (node (lf 140203773452463) (lf 8781713125362212110384) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879587985) (lf 10470162499) (lf 11879587985) (lf 11879587985)) (node (lf 97318524526737) (lf 9150593959243499175976) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967070931) (lf 1153035863212425228) (lf 14967070931) (lf 14967070931)) (lf 991351)) (node (node (lf 87971199107220) (lf 1080966174814896186) (lf 87971199107220) (lf 87971199107220)) (node (lf 8120705081) (lf 9298194946625347829824) (lf 8120705081) (lf 8120705081)) (node (lf 8657838175) (lf 8191147086930162090010) (lf 8657838175) (lf 8657838175)) (lf 140204578824415)) (node (node (lf 14966579351) (lf 8855301930079440338968) (lf 14966579351) (lf 14966579351)) (node (lf 8523341871) (lf 806241101328810020) (lf 8523341871) (lf 8523341871)) (node (lf 16711999717) (lf 8707709969688055742500) (lf 16711999717) (lf 16711999717)) (lf 3260685))) (node (node (node (lf 172037) (lf 3162463) (lf 172037) (lf 172037)) (node (lf 101716705222821) (lf 1144052854287220860) (lf 101716705222821) (lf 101716705222821)) (node (lf 6241820693) (lf 8781343810401557757964) (lf 6241820693) (lf 6241820693)) (node (lf 16175194321) (lf 8707863105269526151228) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161240211) (lf 102266124656698) (lf 14161240211) (lf 14161240211)) (node (lf 434227) (lf 1144013272942362676) (lf 434227) (lf 434227)) (node (lf 139103053766869) (lf 9445453623052120358932) (lf 139103053766869) (lf 139103053766869)) (lf 17114833147)) (node (node (lf 981871590655615122) (lf 756690509506084888) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638576050203) (lf 9298194964217533874272) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345375905) (lf 1153035864151949338) (lf 141302345375905) (lf 141302345375905)) (lf 70927023743073)) (node (node (lf 106113677910169) (lf 9372026936926361485336) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567457) (lf 135803646115888) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449976939) (lf 8707863092075386617892) (lf 7449976939) (lf 7449976939)) (lf 3440927))) (node (node (node (lf 1630343) (lf 3260781) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 1008900885806055464) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553853078) (lf 8191093036038052151308) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 111830139851395718072385586) (lf 1071986466974711916) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108257235077) (lf 1080947483117223960) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447573) (lf 1035951071141085280) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825498701903) (lf 9445525680646158417940) (lf 69825498701903) (lf 69825498701903)) (lf 68726792364093)) (node (node (lf 121506840682645) (lf 774706007527112728) (lf 121506840682645) (lf 121506840682645)) (node (lf 1423205656064114740) (lf 1112485874379390988) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1876069) (lf 891809493980413984) (lf 1876069) (lf 1876069)) (lf 141304359002337)) (node (node (lf 1335331) (lf 1080956280015552552) (lf 1335331) (lf 1335331)) (node (lf 141300197728417) (lf 1112511166368432188) (lf 141300197728417) (lf 141300197728417)) (node (lf 132507057873069) (lf 129755660517418) (lf 132507057873069) (lf 132507057873069)) (lf 3244331))) (node (node (node (lf 774704907479523460) (lf 3539315) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131404458762415) (lf 9297996775047603634216) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120868889) (lf 9445525676248111906828) (lf 8120868889) (lf 8120868889)) (lf 8121131109)) (node (node (lf 14429642899) (lf 963862688898400296) (lf 14429642899) (lf 14429642899)) (node (lf 2023609) (lf 8265006135112823734324) (lf 2023609) (lf 2023609)) (node (lf 140202833862871) (lf 9445723839029763080212) (lf 140202833862871) (lf 140202833862871)) (lf 139104127525053)) (node (node (lf 34636831121435) (lf 954857689203769368) (lf 34636831121435) (lf 34636831121435)) (node (lf 139100905971869) (lf 806241100657721370) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443547813) (lf 990906277968969760) (lf 16443547813) (lf 16443547813)) (lf 141303419248833)) (node (node (lf 99517413499043) (lf 1080959578550435886) (lf 99517413499043) (lf 99517413499043)) (node (lf 1867908) (lf 122059750793310) (lf 1867908) (lf 1867908)) (node (lf 62129856700463) (lf 999907980739330096) (lf 62129856700463) (lf 62129856700463)) (lf 3359031)))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 1035951070067343456) (lf 15503581351) (lf 15503581351)) (node (lf 15034097808) (lf 6493920523659648335884) (lf 15034097808) (lf 15034097808)) (node (lf 1144046262788341934) (lf 990900782289879100) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 114909770817677) (lf 1008889885857701912) (lf 114909770817677) (lf 114909770817677)) (node (lf 132504104607919) (lf 9150666016837537234984) (lf 132504104607919) (lf 132504104607919)) (node (lf 16846119067) (lf 8707863078881247084556) (lf 16846119067) (lf 16846119067)) (lf 2040055)) (node (node (lf 101165808427156) (lf 1135012668878323776) (lf 101165808427156) (lf 101165808427156)) (node (lf 12416622761) (lf 9298276011418640646208) (lf 12416622761) (lf 12416622761)) (node (lf 6510321697) (lf 891816090647625754) (lf 6510321697) (lf 6510321697)) (lf 9445881521099734106302)) (node (node (lf 35736342749209) (lf 8265096191712208519192) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 135803646017572) (lf 12953575583) (lf 12953575583)) (node (lf 16711999657) (lf 999907979934023716) (lf 16711999657) (lf 16711999657)) (lf 3195157))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 828759099802173604) (lf 1008900885134966814) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16443482325) (lf 6493974566855176880140) (lf 16443482325) (lf 16443482325)) (node (lf 132507191877809) (lf 9445804925813288452156) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182836929063844724740) (lf 1144037459110920259) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482931) (lf 1135009372222488634) (lf 1482931) (lf 1482931)) (node (lf 123709890928797) (lf 8117306064141126238228) (lf 123709890928797) (lf 123709890928797)) (lf 17114816747)) (node (node (lf 88521223397525) (lf 837755302798901272) (lf 88521223397525) (lf 88521223397525)) (node (lf 138001528627387) (lf 9298276029010826690656) (lf 138001528627387) (lf 138001528627387)) (node (lf 9445746397716005126304) (lf 936838893184253984) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70926889590881)) (node (node (lf 106113677893785) (lf 864778000343236638) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268288241696) (lf 1112511165563125808) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726115) (lf 9445795905419894161444) (lf 15906726115) (lf 15906726115)) (lf 3244321))) (node (node (node (lf 335879) (lf 3211631) (lf 335879) (lf 335879)) (node (lf 1062952877965025444) (lf 7084333443002902364200) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5839167513) (lf 108861046734860) (lf 5839167513) (lf 5839167513)) (node (lf 2007251) (lf 1062970472298020956) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957885309074) (lf 105563586428992) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859460773) (lf 1144037462198173792) (lf 134702859460773) (lf 134702859460773)) (node (lf 69825364451359) (lf 8707709960891962720276) (lf 69825364451359) (lf 69825364451359)) (lf 141304224768221)) (node (node (lf 103914386137229) (lf 6641584554839210524696) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472891) (lf 114358605504524) (lf 139101174472891) (lf 139101174472891)) (node (lf 1603340847750594596) (lf 8707655924293503942688) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 141304358969537)) (node (node (lf 11208532131) (lf 95669055619118) (lf 11208532131) (lf 11208532131)) (node (lf 141300197630113) (lf 13960265907) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507057823917) (lf 130855843250218) (lf 132507057823917) (lf 132507057823917)) (lf 3359023))) (node (node (node (lf 94568470126724) (lf 3424633) (lf 94568470126724) (lf 94568470126724)) (node (lf 1071961176731410598) (lf 8855301938875533361192) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 991257) (lf 8707709956493916209164) (lf 991257) (lf 991257)) (lf 8389566517)) (node (node (lf 7895918115861830975622) (lf 98967590404148) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 9371954894725486215220) (lf 1564839) (lf 1564839)) (node (lf 122610245099679) (lf 6493974574551758274586) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513899808129212)) (node (node (lf 10551960982613844549658) (lf 1035922482496585752) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 9298023808194401697948) (lf 1062947928685772826) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16443547813) (lf 1153035864554602528) (lf 16443547813) (lf 16443547813)) (lf 9482770506746634698944)) (node (node (lf 99517413499013) (lf 963869286773473332) (lf 99517413499013) (lf 99517413499013)) (node (lf 15436792007) (lf 135805525426284) (lf 15436792007) (lf 15436792007)) (node (lf 110620845065368920025317422) (lf 990906279042711600) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 1144037461124431968) (lf 3288670247) (lf 3288670247)) (node (lf 14698586323) (lf 8707529812508821061644) (lf 14698586323) (lf 14698586323)) (node (lf 62129856946225) (lf 1153030368875511868) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1204243) (lf 131951865233475) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 9372062974519473537064) (lf 106114751766673) (lf 106114751766673)) (node (lf 68725987057749) (lf 9445804899425009385484) (lf 68725987057749) (lf 68725987057749)) (lf 2039929)) (node (node (lf 10404368998033136959498) (lf 1144031962760986710) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526425) (lf 9150548947436481200212) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490653) (lf 999907979262935066) (lf 141302345490653) (lf 141302345490653)) (lf 2105473)) (node (node (lf 1297071879269629976) (lf 8855401009271242670104) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 17114325179) (lf 13960110122) (lf 17114325179) (lf 17114325179)) (node (lf 16712081577) (lf 990906278237405220) (lf 16712081577) (lf 16712081577)) (lf 3326229))) (node (node (node (lf 11074183301) (lf 3391845) (lf 11074183301) (lf 11074183301)) (node (lf 10994736881380117200906) (lf 8264925058224903012382) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1098999269653364884) (lf 8707583855704349605900) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419347121) (lf 130855843971182) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10182981059645083369476) (lf 94568201715736) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1482805) (lf 1116998272247857216) (lf 1482805) (lf 1482805)) (node (lf 1008927827197329564) (lf 114359141744660) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16846119099)) (node (node (lf 86322065875085) (lf 1008892088639291416) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126003273486450842) (lf 9372063014101892137072) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 106993846205060452603936802) (lf 792721498568998944) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 70926889394241)) (node (node (lf 123705863905425) (lf 1144001177240715294) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691323553) (lf 1112519961656279088) (lf 106115691323553) (lf 106115691323553)) (node (lf 1126030764565946594) (lf 108864268107818) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3195173))) (node (node (node (lf 221195) (lf 3342703) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 7084360464600666636328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 991319) (lf 1152998479011069964) (lf 991319) (lf 991319)) (node (lf 2056403) (lf 1071978771064406110) (lf 2056403) (lf 2056403))) (node (node (lf 2080579607) (lf 138548935262332) (lf 2080579607) (lf 2080579607)) (node (lf 9002839869819446395028) (lf 1144052855360962684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364353055) (lf 1062958373643583508) (lf 69825364353055) (lf 69825364353055)) (lf 141304224719069)) (node (node (lf 6936696433977169445004) (lf 7895963151853741735960) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021037) (lf 1062947927746248716) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876195) (lf 936852087323983904) (lf 1876195) (lf 1876195)) (lf 141304224751857)) (node (node (lf 55528088969251) (lf 116559776546900) (lf 55528088969251) (lf 55528088969251)) (node (lf 9445602264933595480224) (lf 129755661099116) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1080994218402152620) (lf 936852088397725744) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3211569))) (node (node (node (lf 95668115996806) (lf 3391869) (lf 95668115996806) (lf 95668115996806)) (node (lf 62126769446959) (lf 7896161319033439420456) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241869907) (lf 999907978323410956) (lf 6241869907) (lf 6241869907)) (lf 16712114389)) (node (node (lf 2214797333) (lf 131952939237488) (lf 2214797333) (lf 2214797333)) (node (lf 2023591) (lf 9298167921729048674362) (lf 2023591) (lf 2023591)) (node (lf 1008928926708973726) (lf 891802896507895834) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70927023726687)) (node (node (lf 122606352326811) (lf 1144008873553674264) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592315) (lf 108863664947232) (lf 4362592315) (lf 4362592315)) (node (lf 16040911075) (lf 936845490522554404) (lf 16040911075) (lf 16040911075)) (lf 3227907)) (node (node (lf 8412526037914533249156) (lf 864793393506025530) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 745551) (lf 140754065948800) (lf 745551) (lf 745551)) (node (lf 140203907735787) (lf 1153035865628344368) (lf 140203907735787) (lf 140203907735787)) (lf 3244349))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 286725) (lf 286725)) (node (lf 6912548903) (lf 1135009371148746810) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 1071986465699643500) (lf 876635) (lf 876635)) (node (lf 140203773485287) (lf 8707863098672456384560) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10805715085) (lf 3441023) (lf 10805715085) (lf 10805715085)) (node (lf 1369155863667154990) (lf 8265105207707556298792) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14832853203) (lf 999913475881549836) (lf 14832853203) (lf 14832853203)) (lf 16443547861)) (node (node (lf 88520954929301) (lf 1008905282241953844) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639541) (lf 9298167925027583557696) (lf 8120639541) (lf 8120639541)) (node (lf 6510338141) (lf 891809493577760794) (lf 6510338141) (lf 6510338141)) (lf 141304358887647)) (node (node (lf 10671579287) (lf 9150422813661565763608) (lf 10671579287) (lf 10671579287)) (node (lf 4228341791) (lf 990890335050367008) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 9445525689442251440164) (lf 131407143297191) (lf 131407143297191)) (lf 3178765))) (node (node (node (lf 89070240841860) (lf 3277149) (lf 89070240841860) (lf 89070240841860)) (node (lf 97318121824421) (lf 1144046257217454192) (lf 97318121824421) (lf 97318121824421)) (node (lf 1744981) (lf 891797398010150924) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 1153035866433650748) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403094675) (lf 1116985074618007563) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 1008905284121002036) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1567320846489067604) (lf 8117288049742616723476) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 8523849851)) (node (node (lf 120407194837147) (lf 1144037460319125600) (lf 120407194837147) (lf 120407194837147)) (node (lf 9150449853405299277976) (lf 9150593984532266614870) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345474257) (lf 999913476821073946) (lf 141302345474257) (lf 141302345474257)) (lf 70927023808625)) (node (node (lf 106113677910173) (lf 9371954879332323426328) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356162593) (lf 1112492473865175088) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355549855912) (lf 8707854084876131860516) (lf 136355549855912) (lf 136355549855912)) (lf 3293467))) (node (node (node (lf 319495) (lf 3178861) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 810742502201393192) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108007568553951430) (lf 891802895568371724) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419117745) (lf 1153042464174506076) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117110136283283) (lf 954846693550620696) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 1117009267364134996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332690001999) (lf 8191147083631627206676) (lf 53332690001999) (lf 53332690001999)) (lf 70926889492541)) (node (node (lf 121508719730843) (lf 1134992878205894680) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860085) (lf 98415686270988) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504007331) (lf 1071944679626719264) (lf 15504007331) (lf 15504007331)) (lf 116061638510497148122693696)) (node (node (lf 8265006124671624773776) (lf 864783497901375528) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197728441) (lf 114361826730044) (lf 141300197728441) (lf 141300197728441)) (node (lf 1639378441600868458) (lf 13960265770) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3408169))) (node (node (node (lf 17985282058) (lf 3539313) (lf 17985282058) (lf 17985282058)) (node (lf 11142328850567662002214) (lf 7084387486198430908456) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6510256153) (lf 8191147079233580695564) (lf 6510256153) (lf 6510256153)) (node (lf 9224480056518695862450) (lf 9445732885811436437596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893319) (lf 1144001176435408926) (lf 10268893319) (lf 10268893319)) (node (lf 1564857) (lf 9298167915131978907694) (lf 1564857) (lf 1564857)) (node (lf 123710025195735) (lf 1062963871201722388) (lf 123710025195735) (lf 123710025195735)) (lf 139104664527069)) (node (node (lf 8117414157133615890572) (lf 810742501127651352) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472877) (lf 135803645886484) (lf 139101174472877) (lf 139101174472877)) (node (lf 1941733) (lf 1062958374448889888) (lf 1941733) (lf 1941733)) (lf 141303956250849)) (node (node (lf 10773348927598900822020) (lf 138550009102460) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369674885) (lf 120960239165532) (lf 15369674885) (lf 15369674885)) (node (lf 69826572574827) (lf 9445579739234849751088) (lf 69826572574827) (lf 69826572574827)) (lf 3391797)))) (node (node (node (node (lf 155659) (lf 3522881) (lf 155659) (lf 155659)) (node (lf 11745419427) (lf 1008922875233304660) (lf 11745419427) (lf 11745419427)) (node (lf 7449862223) (lf 5903624713299868942348) (lf 7449862223) (lf 7449862223)) (node (lf 1144046262788374758) (lf 9445795912016963928112) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14027071633) (lf 131951059927107) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 9298167911833444024360) (lf 132503030849709) (lf 132503030849709)) (node (lf 16846151899) (lf 8707854071681992327180) (lf 16846151899) (lf 16846151899)) (lf 1040503)) (node (node (lf 828750302635278484) (lf 1135009370343440442) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639529) (lf 9150666030031676768320) (lf 8120639529) (lf 8120639529)) (node (lf 6510338081) (lf 8707655920994969059354) (lf 6510338081) (lf 6510338081)) (lf 140204578824383)) (node (node (lf 14966841503) (lf 9298023787849274884120) (lf 14966841503) (lf 14966841503)) (node (lf 8523341855) (lf 114360215560228) (lf 8523341855) (lf 8523341855)) (node (lf 15504023721) (lf 9445579732637779984420) (lf 15504023721) (lf 15504023721)) (lf 3293453))) (node (node (node (lf 303109) (lf 3211615) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 9297915704756752678942) (lf 11879653541) (lf 11879653541)) (node (lf 14832804051) (lf 9445426597056309575692) (lf 14832804051) (lf 14832804051)) (node (lf 16175194289) (lf 8781650081564498575420) (lf 16175194289) (lf 16175194289))) (node (node (lf 7748434236364146507923) (lf 123156845822019) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483379) (lf 864793394579767354) (lf 483379) (lf 483379)) (node (lf 121510733455517) (lf 6493992585651732906004) (lf 121510733455517) (lf 121510733455517)) (lf 16980599019)) (node (node (lf 981886983952629915) (lf 94568470216728) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 94905178124558541550665770) (lf 9150666047623862812768) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214564942032) (lf 9445732849527552720922) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023743041)) (node (node (lf 106113677910161) (lf 9372080980121890029592) (lf 106113677910161) (lf 106113677910161)) (node (lf 70922862534689) (lf 990890336124108848) (lf 70922862534689) (lf 70922862534689)) (node (lf 7315742763) (lf 8781650068370359042084) (lf 7315742763) (lf 7315742763)) (lf 3490079))) (node (node (node (lf 13355901063) (lf 3309933) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884133) (lf 1116987276863143976) (lf 130304812884133) (lf 130304812884133)) (node (lf 9076798001593970114710) (lf 8707601870102859120652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 1153051260267528300) (lf 2023669) (lf 2023669))) (node (node (lf 117110136316053) (lf 1116976280136253464) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 1080987067414872160) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332689936415) (lf 891816090244972564) (lf 53332689936415) (lf 53332689936415)) (lf 114852675792889672658419772)) (node (node (lf 103914654638221) (lf 8264852997332330070040) (lf 103914654638221) (lf 103914654638221)) (node (lf 1423205656265465908) (lf 108863664783372) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 59930162520101) (lf 936845490254118944) (lf 59930162520101) (lf 59930162520101)) (lf 141304359002305)) (node (node (lf 2885984291) (lf 1116985077034582056) (lf 2885984291) (lf 2885984291)) (node (lf 106115288670369) (lf 1153024870713393212) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307900350637) (lf 120960238452778) (lf 130307900350637) (lf 130307900350637)) (lf 3260715))) (node (node (node (lf 85771571798148) (lf 3252619) (lf 85771571798148) (lf 85771571798148)) (node (lf 16040468655) (lf 9371783751342576058408) (lf 16040468655) (lf 16040468655)) (node (lf 991329) (lf 891816089708101644) (lf 991329) (lf 991329)) (lf 8121131061)) (node (node (lf 10671546503) (lf 1008898685172187176) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 8855446060660679245876) (lf 1564851) (lf 1564851)) (node (lf 123710025162911) (lf 9445732846229017837588) (lf 123710025162911) (lf 123710025162911)) (lf 9445872513900345131228)) (node (node (lf 52229017165851) (lf 963864888458526744) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905906333) (lf 108863664898074) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876133) (lf 999913477223727136) (lf 1876133) (lf 1876133)) (lf 9482770506747171700960)) (node (node (lf 99517413531813) (lf 1135002774078980142) (lf 99517413531813) (lf 99517413531813)) (node (lf 15302557828) (lf 122059750301790) (lf 15302557828) (lf 15302557828)) (node (lf 69826438291535) (lf 1062958375522631728) (lf 69826438291535) (lf 69826438291535)) (lf 3424567)))) (node (node (node (node (lf 548899) (lf 3260747) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 1080987066341130336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16107839632) (lf 891794099475218444) (lf 16107839632) (lf 16107839632)) (node (lf 1144045712696983726) (lf 999907981544636476) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114910844559501) (lf 11544002627) (lf 114910844559501) (lf 114910844559501)) (node (lf 132503030849681) (lf 9298239969427482083368) (lf 132503030849681) (lf 132503030849681)) (node (lf 9224371956933029675162) (lf 9445732841830971326476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2089207)) (node (node (lf 1269787) (lf 1080980468466057300) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 9372062987713613070400) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313249) (lf 936852086921330714) (lf 70925010313249) (lf 70925010313249)) (lf 9445881521099733975230)) (node (node (lf 53328528793625) (lf 8855392002071987912728) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114341567) (lf 1062947929356861476) (lf 17114341567) (lf 17114341567)) (node (lf 16712081637) (lf 1062958374717325348) (lf 16712081637) (lf 16712081637)) (lf 3227925))) (node (node (node (lf 10000375941) (lf 3342687) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 1080958479173025822) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14832803989) (lf 891800696545083404) (lf 14832803989) (lf 14832803989)) (node (lf 17248952557) (lf 120960239321180) (lf 17248952557) (lf 17248952557))) (node (node (lf 10182981044251920580612) (lf 1144052852273938499) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1532083) (lf 963875884916981824) (lf 1532083) (lf 1532083)) (node (lf 139103322218653) (lf 8707601874500905631764) (lf 139103322218653) (lf 139103322218653)) (lf 17114816731)) (node (node (lf 88521223397517) (lf 864776900563173400) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001394393243) (lf 9372063005305799114848) (lf 138001394393243) (lf 138001394393243)) (node (lf 1153045214564843680) (lf 8117306070738196004896) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70926889590849)) (node (node (lf 106113677893777) (lf 963857192145567774) (lf 106113677893777) (lf 106113677893777)) (node (lf 96718788228421268019740704) (lf 1062947930162167856) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846266603) (lf 9445804912619148918820) (lf 16846266603) (lf 16846266603)) (lf 3277089))) (node (node (node (lf 335897) (lf 3260783) (lf 335897) (lf 335897)) (node (lf 1062946280693858444) (lf 9297942731852075089960) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 794711) (lf 114358604873740) (lf 794711) (lf 794711)) (node (lf 2007219) (lf 1071977671552778332) (lf 2007219) (lf 2007219))) (node (node (lf 7822230218758660702340) (lf 123155772473440) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 1117024660526923888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825364418639) (lf 114362498056212) (lf 69825364418639) (lf 69825364418639)) (lf 141304224768189)) (node (node (lf 121506572181645) (lf 6862945483724127797272) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916399665325) (lf 135803645820940) (lf 103916399665325) (lf 103916399665325)) (node (lf 1603345245797105700) (lf 8781442900588476366880) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 141304358904033)) (node (node (lf 15235063971) (lf 98967590502452) (lf 15235063971) (lf 15235063971)) (node (lf 7121298999747529801888) (lf 13960265847) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104396091565) (lf 140751448047658) (lf 139104396091565) (lf 139104396091565)) (lf 3440943))) (node (node (node (lf 10671497351) (lf 3449251) (lf 10671497351) (lf 10671497351)) (node (lf 1450033) (lf 9150449844055423057960) (lf 1450033) (lf 1450033)) (node (lf 12691900407449786155032) (lf 9445579719443640451084) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 7852564533)) (node (node (lf 1253401) (lf 102266125287482) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 8265006138411358617658) (lf 1564823) (lf 1564823)) (node (lf 140202699612319) (lf 891800697484607514) (lf 140202699612319) (lf 140202699612319)) (lf 9335178535360133824700)) (node (node (lf 10551960982613777399830) (lf 1080958478770372632) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9298023808194401632412) (lf 792721498770374688) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892455) (lf 9445732852826087604256) (lf 1892455) (lf 1892455)) (lf 9482770504547611443392)) (node (node (lf 6641602578041397330052) (lf 1008905283047260212) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14362927238) (lf 130855843815534) (lf 14362927238) (lf 14362927238)) (node (lf 110621361578709332567638062) (lf 999913478297468976) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 1135032460892930148) (lf 3288670245) (lf 3288670245)) (node (lf 14295916691) (lf 8781316788803793485836) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202545) (lf 990906279848017980) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1543675923) (lf 810740295393411083) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607913) (lf 9372080988917983051816) (lf 132504104607913) (lf 132504104607913)) (node (lf 12839492374438441861204) (lf 936833394820726804) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 13872528070710259515448)) (node (node (lf 10404369013426501148682) (lf 1026943870007279712) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16711688377) (lf 8855446078252865290324) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212065) (lf 1062958374046236698) (lf 123710025212065) (lf 123710025212065)) (lf 70927023841401)) (node (node (lf 1297089471455674392) (lf 9150548914451132366872) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12819226783) (lf 16577593386) (lf 12819226783) (lf 12819226783)) (node (lf 136355549855972) (lf 999913477492162596) (lf 136355549855972) (lf 136355549855972)) (lf 3162395))) (node (node (node (lf 1220741) (lf 3424613) (lf 1220741) (lf 1220741)) (node (lf 90068884532267569981440010) (lf 8265006123018195828766) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1761367) (lf 8781370831999322030092) (lf 1761367) (lf 1761367)) (node (lf 132507057660081) (lf 140751448621184) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981059645284720644) (lf 783709907710230552) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538930286629) (lf 1135012670757371968) (lf 33538930286629) (lf 33538930286629)) (node (lf 1135030266232520860) (lf 6936768486617095995412) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9372081034554964132026)) (node (node (lf 103914386186389) (lf 1026906487148806168) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126004372998078618) (lf 9372081028500401651824) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504023779) (lf 108862388912160) (lf 15504023779) (lf 15504023779)) (lf 70926621089889)) (node (node (lf 123708011454609) (lf 94569275555880) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197744817) (lf 1153019922709741616) (lf 141300197744817) (lf 141300197744817)) (node (lf 1941613) (lf 114361826246698) (lf 1941613) (lf 1941613)) (lf 3227941))) (node (node (node (lf 352267) (lf 3375473) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 8264952085320225423400) (lf 1433647) (lf 1433647)) (node (lf 712729) (lf 6936768482219049484300) (lf 712729) (lf 712729)) (node (lf 2056371) (lf 1153043564357222494) (lf 2056371) (lf 2056371))) (node (node (lf 2080563219) (lf 139648446890110) (lf 2080563219) (lf 2080563219)) (node (lf 9002857884217955877012) (lf 8265006131814288850990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105785658228184424664186958) (lf 1071965572898340884) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224719037)) (node (node (lf 8117288054694580748428) (lf 8264898033328603856920) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021021) (lf 1071955127001006092) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789605) (lf 8191201133424225517600) (lf 15369789605) (lf 15369789605)) (lf 141304224751841)) (node (node (lf 55528894308389) (lf 123156846313568) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933327044768) (lf 135805525344364) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1135039063399415980) (lf 8117414165925346115632) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3244337))) (node (node (node (lf 10604380294) (lf 3416479) (lf 10604380294) (lf 10604380294)) (node (lf 62126769446953) (lf 8265096200508301541416) (lf 62126769446953) (lf 62126769446953)) (node (lf 8255152219) (lf 1062958373106712588) (lf 8255152219) (lf 8255152219)) (lf 16712114357)) (node (node (lf 2214797333) (lf 138550009004156) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361316282518) (lf 9371954898024021098554) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465621479582) (lf 936838892781600794) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 115457138711704186634747966)) (node (node (lf 10805829783) (lf 8264925054926368129048) (lf 10805829783) (lf 10805829783)) (node (lf 4362592303) (lf 114359947124768) (lf 4362592303) (lf 4362592303)) (node (lf 15504007367) (lf 8117360116132747804708) (lf 15504007367) (lf 15504007367)) (lf 3318163)) (node (node (lf 8412526040113556504708) (lf 954865386053599290) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876623) (lf 1062970470351863900) (lf 876623) (lf 876623)) (node (lf 132507192090799) (lf 8191345257408394657840) (lf 132507192090799) (lf 132507192090799)) (lf 3277117))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 548869) (lf 548869)) (node (lf 6912598055) (lf 1008911880117026880) (lf 6912598055) (lf 6912598055)) (node (lf 12175328519692063621130) (lf 1153051258992459884) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 131407411994799) (lf 8781650074967428808752) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456909) (lf 3473791) (lf 11879456909) (lf 11879456909)) (node (lf 1369155863667154984) (lf 9150548923247225389096) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 16846135515) (lf 1062963870664851468) (lf 16846135515) (lf 16846135515)) (lf 16443547829)) (node (node (lf 101715631349909) (lf 864793392700719162) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543145) (lf 9371954901322555981888) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329693) (lf 936845489851465754) (lf 70925010329693) (lf 70925010329693)) (lf 141304358887615)) (node (node (lf 12819095707) (lf 8265006119719660945432) (lf 12819095707) (lf 12819095707)) (node (lf 8523341883) (lf 1062947929088426016) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 936852087592419364) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3293533) (lf 1089541) (lf 1089541)) (node (lf 11342766245) (lf 1135043456009207928) (lf 11342766245) (lf 11342766245)) (node (lf 6241820755) (lf 936833394283855884) (lf 6241820755) (lf 6241820755)) (node (lf 132507192107185) (lf 8191345264005464424508) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161191059) (lf 1116985074618228776) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497287824) (lf 1080962878159061044) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 123709890978005) (lf 8707583860102396117012) (lf 123709890978005) (lf 123709890978005)) (lf 8389615675)) (node (node (lf 120409073901723) (lf 1135039057157390448) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 9150666042126304673878) (lf 1531963) (lf 1531963)) (node (lf 123709890896033) (lf 1062963871604375578) (lf 123709890896033) (lf 123709890896033)) (lf 70927023808609)) (node (node (lf 123705863954589) (lf 9150666008041444212760) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738221944865) (lf 108863665078320) (lf 35738221944865) (lf 35738221944865)) (node (lf 136355549839528) (lf 8781641061171104284708) (lf 136355549839528) (lf 136355549839528)) (lf 3326235))) (node (node (node (lf 1237127) (lf 3195245) (lf 1237127) (lf 1237127)) (node (lf 130304812916909) (lf 837764099965665320) (lf 130304812916909) (lf 130304812916909)) (node (lf 1108007568553951382) (lf 936838891842076684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445818464107209818288) (lf 1062971571138560094) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117108525703317) (lf 1008889889079164952) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568007182266614972436) (lf 1080981569856733270) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825498701911) (lf 8707655917696434176020) (lf 69825498701911) (lf 69825498701911)) (lf 70926889361469)) (node (node (lf 88521223348365) (lf 1144000077460652056) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311925) (lf 135799081615372) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772442787) (lf 1153009474127347744) (lf 15772442787) (lf 15772442787)) (lf 141304359002361)) (node (node (lf 8265006124671624741008) (lf 1008898685977493544) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557105825) (lf 135803646214204) (lf 106115557105825) (lf 106115557105825)) (node (lf 1639378441399517284) (lf 120959567364138) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162411))) (node (node (node (lf 147335430619140) (lf 3391859) (lf 147335430619140) (lf 147335430619140)) (node (lf 11879702695) (lf 8264979106917989695528) (lf 11879702695) (lf 11879702695)) (node (lf 991317) (lf 8707655913298387664908) (lf 991317) (lf 991317)) (node (lf 2007157) (lf 9445795937305731367006) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 94569275457576) (lf 14429659287) (lf 14429659287)) (node (lf 1515687) (lf 9371954891426951331886) (lf 1515687) (lf 1515687)) (node (lf 140202833862875) (lf 1071971070456479764) (lf 140202833862875) (lf 140202833862875)) (lf 139104664527037)) (node (node (lf 1302559) (lf 837764098891923480) (lf 1302559) (lf 1302559)) (node (lf 139101174472861) (lf 1062947928283119636) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676901) (lf 1071965573703647264) (lf 15906676901) (lf 15906676901)) (lf 141303956250817)) (node (node (lf 10773348927599102173188) (lf 139649520730238) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1867988) (lf 135804451684444) (lf 1867988) (lf 1867988)) (node (lf 69826572574823) (lf 114362498285616) (lf 69826572574823) (lf 69826572574823)) (lf 3424565)))) (node (node (node (node (lf 286731) (lf 3547567) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 1026938373254447190) (lf 15503515811) (lf 15503515811)) (node (lf 132506252353681) (lf 6051198665889813790732) (lf 132506252353681) (lf 132506252353681)) (node (lf 1080995317913796782) (lf 9445804919216218685488) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14027202705) (lf 85772108062744) (lf 14027202705) (lf 14027202705)) (node (lf 97318524493969) (lf 9371954888128416448552) (lf 97318524493969) (lf 97318524493969)) (node (lf 14967070875) (lf 8781641047976964751372) (lf 14967070875) (lf 14967070875)) (lf 974951)) (node (node (lf 101165338640532) (lf 1008911879311720512) (lf 101165338640532) (lf 101165338640532)) (node (lf 8120639513) (lf 9298239982621621616704) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329633) (lf 8781442897289941483546) (lf 70925010329633) (lf 70925010329633)) (lf 140203773386943)) (node (node (lf 8191210140627843104918) (lf 9371810764144247308312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575611) (lf 114361223118884) (lf 12953575611) (lf 12953575611)) (node (lf 16712081639) (lf 114362498187300) (lf 16712081639) (lf 16712081639)) (lf 3326221))) (node (node (node (lf 1409392645) (lf 3277151) (lf 1409392645) (lf 1409392645)) (node (lf 12416524453) (lf 810742501530304542) (lf 12416524453) (lf 12416524453)) (node (lf 121510330785941) (lf 6051252709085342334988) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419363537) (lf 8781713131959281877052) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1220629) (lf 131952938975299) (lf 1220629) (lf 1220629)) (node (lf 417827) (lf 1008908582655885370) (lf 417827) (lf 417827)) (node (lf 139103053766813) (lf 891802896105242644) (lf 139103053766813) (lf 139103053766813)) (lf 16980599003)) (node (node (lf 981886983818403986) (lf 783712107270357016) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 94905178124558541550665754) (lf 9298240000213807661152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1013431976714698912) (lf 6493992592248802672672) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70927023611969)) (node (node (lf 123705863954577) (lf 94568604467230) (lf 123705863954577) (lf 123705863954577)) (node (lf 70922862469153) (lf 999895880608145456) (lf 70922862469153) (lf 70922862469153)) (node (lf 7449960491) (lf 9445732855025110859812) (lf 7449960491) (lf 7449960491)) (lf 3178785))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 1135001675372658728) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510272597) (lf 8781388846397831544844) (lf 6510272597) (lf 6510272597)) (node (lf 2056437) (lf 1153052359779156078) (lf 2056437) (lf 2056437))) (node (node (lf 6641530511650192507012) (lf 1134990678645768216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 1117015864433901664) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825498701855) (lf 936852086518677524) (lf 69825498701855) (lf 69825498701855)) (lf 114852675792889672658288700)) (node (node (lf 121506840682637) (lf 8855148807692109463576) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557187757) (lf 114358604947468) (lf 106115557187757) (lf 106115557187757)) (node (lf 64328745918501) (lf 8117360113933724549152) (lf 64328745918501) (lf 64328745918501)) (lf 141304358969585)) (node (node (lf 6644080675) (lf 1134999475544096808) (lf 6644080675) (lf 6644080675)) (node (lf 141300197695665) (lf 1153057306910392380) (lf 141300197695665) (lf 141300197695665)) (node (lf 139104127639725) (lf 122059750096938) (lf 139104127639725) (lf 139104127639725)) (lf 3309867))) (node (node (node (lf 94567664820356) (lf 3375481) (lf 94567664820356) (lf 94567664820356)) (node (lf 16040452263) (lf 7822284270745919422504) (lf 16040452263) (lf 16040452263)) (node (lf 794649) (lf 936852085981806604) (lf 794649) (lf 794649)) (lf 8389566565)) (node (node (lf 14429708439) (lf 1116985076229275688) (lf 14429708439) (lf 14429708439)) (node (lf 1466535) (lf 9150593965840568942644) (lf 1466535) (lf 1466535)) (node (lf 140202833862815) (lf 6051252716781923729434) (lf 140202833862815) (lf 140202833862815)) (lf 9445872513900345131196)) (node (node (lf 52228882915351) (lf 1008900884732313624) (lf 52228882915351) (lf 52228882915351)) (node (lf 7084401006900703232156) (lf 114361223036954) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16443613413) (lf 1062963872007028768) (lf 16443613413) (lf 16443613413)) (lf 9482770506747171700928)) (node (node (lf 95119098552453) (lf 837768497206870068) (lf 95119098552453) (lf 95119098552453)) (node (lf 15302557828) (lf 135804585902174) (lf 15302557828) (lf 15302557828)) (node (lf 110621361578709332567834702) (lf 1071965574777389104) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1117015863360159840) (lf 1384489) (lf 1384489)) (node (lf 131956429430928) (lf 936830095748923404) (lf 131956429430928) (lf 131956429430928)) (node (lf 1974385) (lf 1062958376327938108) (lf 1974385) (lf 1974385))) (node (node (lf 114910844690577) (lf 105563585798208) (lf 114910844690577) (lf 114910844690577)) (node (lf 106114751766697) (lf 9372026945722454507560) (lf 106114751766697) (lf 106114751766697)) (node (lf 1810525) (lf 8781713105571002810380) (lf 1810525) (lf 1810525)) (lf 2023655)) (node (node (lf 50031738740763) (lf 1117009265485086804) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 9372081002112122585152) (lf 16711622837) (lf 16711622837)) (node (lf 8657838113) (lf 8191201130125690634266) (lf 8657838113) (lf 8657838113)) (lf 9445881518900173848766)) (node (node (lf 53330676293663) (lf 9150539907251877609496) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325103) (lf 98418102239274) (lf 12819325103) (lf 12819325103)) (node (lf 16175112361) (lf 1071965573972082724) (lf 16175112361) (lf 16175112361)) (lf 3277077))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 10994736874783047434250) (lf 1135001674701570078) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134705007206549) (lf 936836692818788364) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175177937) (lf 122059750948958) (lf 16175177937) (lf 16175177937))) (node (node (lf 10182981059645284720658) (lf 85772108693528) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1466531) (lf 1008911881190768704) (lf 1466531) (lf 1466531)) (node (lf 139103053717661) (lf 8781388850795878055956) (lf 139103053717661) (lf 139103053717661)) (lf 17114816699)) (node (node (lf 103914654638235) (lf 954848893110747160) (lf 103914654638235) (lf 103914654638235)) (node (lf 855787295844221082) (lf 9372081019704308629600) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214430625952) (lf 8707601881097975398432) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70926889525345)) (node (node (lf 123705863938193) (lf 1008893188419354654) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691421873) (lf 1112518862144634928) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040943843) (lf 114361020842026) (lf 16040943843) (lf 16040943843)) (lf 3293473))) (node (node (node (lf 1188972293469028356) (lf 3285391) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 1062952877965025420) (lf 9371729708147047514152) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8120967255) (lf 990868890009813004) (lf 8120967255) (lf 8120967255)) (node (lf 2056439) (lf 1153042464845594716) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957683957892) (lf 131951865495664) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 1135043457082949752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641437727) (lf 990900779605524500) (lf 52232641437727) (lf 52232641437727)) (lf 139105067180221)) (node (node (lf 121508719730837) (lf 7084306412609045069848) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021045) (lf 990890333708189708) (lf 139100906021045) (lf 139100906021045)) (node (lf 1603345246266892324) (lf 9445525687243228184608) (lf 1603345246266892324) (lf 1603345246266892324)) (lf 141304358904001)) (node (node (lf 1017911383462019235) (lf 102266125385786) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9445602264933595545776) (lf 16577593542) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104127590573) (lf 1153043558988234794) (lf 139104127590573) (lf 139104127590573)) (lf 3506479))) (node (node (node (lf 11745239175) (lf 3187075) (lf 11745239175) (lf 11745239175)) (node (lf 35737416622121) (lf 9298023796645367906344) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794139) (lf 114362497990668) (lf 1794139) (lf 1794139)) (lf 7852433461)) (node (node (lf 2214797335) (lf 105564660170816) (lf 2214797335) (lf 2214797335)) (node (lf 2023615) (lf 9298023806540972556346) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 936836693758312474) (lf 140202699579551) (lf 140202699579551)) (lf 9445872510601273245884)) (node (node (lf 88521357615255) (lf 1116987275789402136) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298010295745849426076) (lf 806241101060374560) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13208400242012121219110) (lf 8781713116566119088160) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9482761497348356702400)) (node (node (lf 8412526040113757855906) (lf 1026919681556774964) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15436669062) (lf 135805659644014) (lf 15436669062) (lf 15436669062)) (node (lf 110621361578709332299202606) (lf 1062963873080770608) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3178813)))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 1117019161895043174) (lf 3825541157) (lf 3825541157)) (node (lf 14698602707) (lf 9445399575458545303564) (lf 14698602707) (lf 14698602707)) (node (lf 70926084186161) (lf 999913479102775356) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1812111379) (lf 810740296400142376) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 1008901985586118702) (lf 132504104607889) (lf 132504104607889)) (node (lf 1567305453124927572) (lf 6493974571253223391252) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 17249018101)) (node (node (lf 10404369013426299748362) (lf 1080987065535823968) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12416524441) (lf 9150593983432754987092) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490641) (lf 1071965573300994074) (lf 141302345490641) (lf 141302345490641)) (lf 70927023841393)) (node (node (lf 1297089473536073758) (lf 8855446045267516456984) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 17114325167) (lf 120958292295722) (lf 17114325167) (lf 17114325167)) (node (lf 1117024664420122792) (lf 1062963872275464228) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3195163))) (node (node (node (lf 1351813) (lf 3408231) (lf 1351813) (lf 1351813)) (node (lf 103915728511141) (lf 9298023791147809767454) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609976631495) (lf 9445453618654073847820) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248952529) (lf 999920076843630684) (lf 17248952529) (lf 17248952529))) (node (node (lf 99516071190675) (lf 810731505474502680) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 1144019870012129344) (lf 31339638464533) (lf 31339638464533)) (node (lf 1135028616763703452) (lf 891809493175107604) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2072701)) (node (node (lf 121506572230805) (lf 1035913686403563544) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 9372081032898448162936) (lf 1548349) (lf 1548349)) (node (lf 15772459235) (lf 114359947051040) (lf 15772459235) (lf 15772459235)) (lf 70926621089857)) (node (node (lf 7084274890716363292816) (lf 783718704608559144) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197744801) (lf 1153057306105086000) (lf 141300197744801) (lf 141300197744801)) (node (lf 68727060930661) (lf 999902477677985834) (lf 68727060930661) (lf 68727060930661)) (lf 3309861))) (node (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 9150395800859894513704) (lf 26941189349415) (lf 26941189349415)) (node (lf 8120885273) (lf 891809492638236684) (lf 8120885273) (lf 8120885273)) (node (lf 1859795) (lf 1071986467645800556) (lf 1859795) (lf 1859795))) (node (node (lf 5838725143) (lf 94568604368926) (lf 5838725143) (lf 5838725143)) (node (lf 466983) (lf 9371810776238875213870) (lf 466983) (lf 466983)) (node (lf 105784551419033653416149022) (lf 1153030366191157268) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224653533)) (node (node (lf 8117414157133615939732) (lf 8855193843688383250456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557138605) (lf 1153019920293822476) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906676963) (lf 114362498154528) (lf 15906676963) (lf 15906676963)) (lf 141304224751809)) (node (node (lf 10773132748219717271556) (lf 125355869569124) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 9445602263833815416992) (lf 130855172726894) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1135037413930598572) (lf 8191201142220318539824) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3260721))) (node (node (node (lf 11678122118) (lf 3539325) (lf 11678122118) (lf 11678122118)) (node (lf 1369129474381430824) (lf 8486457129393218813992) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6241869851) (lf 1071965572361469964) (lf 6241869851) (lf 6241869851)) (lf 16980549861)) (node (node (lf 204821) (lf 139649520631934) (lf 204821) (lf 204821)) (node (lf 1515577) (lf 8265105220901695832128) (lf 1515577) (lf 1515577)) (node (lf 1144037465621446814) (lf 8707601877799440515098) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 115457138711704186634616894)) (node (node (lf 12819112095) (lf 8264952076524132401176) (lf 12819112095) (lf 12819112095)) (node (lf 4362592287) (lf 114361223086112) (lf 4362592287) (lf 4362592287)) (node (lf 16040911047) (lf 8191147092427720228900) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 8412526040113757855876) (lf 1008908581582143546) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 647179) (lf 1071977669606621276) (lf 647179) (lf 647179)) (node (lf 140203907735783) (lf 8707854091473201627184) (lf 140203907735783) (lf 140203907735783)) (lf 3309885))))))
set_option maxRecDepth 524288 in
private def p30288 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc00c8cb907f63ae406a84250946371a7b0cfc502ce0ffc1fd8f6d1ec23ea44224fc598a63f141d383fd1f963f342e28bdb1c723474044848f00fa020400f813108160e5c35c83389f9b211c425887910ae1f6c3fe82850692097419380810106022400f8d19091e04c27e5c3fd1f8e171471c80890102097414287db10f21fe41a48fc98652372a7e3c847109621e442b87db0ffa0a141a4825d065202040448dc49f8b314c6af8f6d0112211c040887904ba1f6c14283a91ad23f0e31f851f082d314e1ff83fd18a6385c7a98c6c98a70ff47a883a718a6059c7e08c7d1f7b17147de88469f833d441d383ff00ca1e1c7dec8790f623ed2629cf51074e0ff47b58c5310f21f6c142825d0106007c7de8c2518fa123c09885c5064e212c1a48fbf90ae1ff2629cf51074e0ff47de8c7d0b8a212c42b87fd18a60d227decf671ef53d461ff8f6d1ea230d27ddc8030f1d3b1e28e84831d8d3ee61ff806480c30ffc1fd80609f6f18a438086109f6b04040cd47b590ae1ed27d9c7db05093ec63e38faf90ee1f627d6c3ff07f6211403088770f3a0474629c32918a53eae43c88209f5321dc3ce8fa7823a0ca469e4fa5808e11227d1c4ff1f43122c7cfc69908913e761ff83fd04ba3e446e54f9b9c9a3d9c6404f999c963d9c63f4f97810a3dbc7cac01900f93e4e1ff83fd04ba34f47c8c32904713e3e24184fc9f1b02640404f8989061c147c44f8b89063e2628d84fc9f0f14740a7848309fa12ec25e870b1f0b1a043774f8380723e062b683ea9eff029437b4f6780523d9a7bdce1704ea31f47bd88790fb60a14143825d042e020c00c80210052087474a8d950f1a20cc3ff8f7d869a0aec12b81f49ef731f41ff878700c93de63c680649eef02947bac48f02553dce55e806912253dc61fe85c51c8d3dbe042814f00d93db61fe85c51ac93dae3c3884707fa171463e8f6980523a527b3c3fd1e953d9634c86950a013d8e34c869509f13d860c0818919e93c0e777809f1e051e8e42b87a29ebf1c1427e46dd8daa1b743324f5d842609ca030c845109a21dc419879d0f1a01827a5cf4b1d293d6e2518f598a963d5e21283ec9eab1b2c7a9c5c51ea339f40324f4f8b8a0f4679d8826877f0efc1e882fc9e9b0ae415b80249e9739f42e24f4990661f827a3c18109f53d167a28e570a0a39727a2c50b0a2239427a1c03d086a0fa27a0c17d02fe0bf279fc2051cd9019e01780671e7b39f42e14f3b9066213279cc03f07d93cde18f81109e6b102427d4f338bf6102a798c0eb088d1fae34a839b0fd51c5634a87149e5f0d6c35886ee9e5b02940124337856a0cda795c62f082d3ca60a8814908753c9e21886649e4b15942ec4f23839a39ea790c63f08213c7e31f84169e3b147425e4f1b8a960fba40cc819080d0cde1cc83369e330e541eb46a38d261a8a777c02f1d291e0e436878291033bbc4404f1790f2211a748c6931d21218e43182c49e2b0c8c7484f13818e0432788c0c707d10cbe156832e9e1f2014786c88311013c2e17a83dc9e1306d41ed4f07813e046a030c0610006046a782c0611e07046c780ce7f0f093bfe0778efd8832112277dc54b07d52036406880f10fd1f9e43a87e69df302c416247f191061fc22acc5590cc93bde77382c49deb187c30e8e5e9de70e4c1ee45d18cfe174214ec319072a0a741eb47e98aca0faa3bfc77f0fd10b1615582c49de31a5435587109ddf220c4374eed901221ce43a887285bb0acc16e4eeb8d561bba774c2b306220b622e8c5d10ddd3b9e3f288709dcb1e1c771c8790f613b863bf880c90c7201c3f2c87d0fc91fae35b87148f031e043f582e090c3218c4304edf8cba0bf276ec0f305f90b5e15982d685b70acc16d432d855a0cb276dc5ad0b893b6635587129daf25dc231896a9dab039c087421583a608523cbc8570f2d1bde244812a85ab0acc16a46f38dee193c3794ed38d32039c20c84469da30ad419b4989931626242df898c9d9f1a0437a4ecd86fa0ed4743c2e11d0e20121efc64f0cb610ea089c11305d2042a1edc3df05ca0f6a765cb0716621cfc59a4ec9961a2ce43918b3a9d8f052c21a84ba9d8b02940954ec3829e3b0601c806c9d7f2adc3948ad29d7b051c75dc03500d906ae18d81ab02210ef61e783bd05f93ae601a815500d93ade01c83ea8fab099417087d510ea1fb275ac03900dd265e4cb82f50e2d2a1e18c831f038d2a16120806e94f7039c08849978d2a111c32d8710889f3ad44cb899d089e268222bc457150e2a2c2278a8088af115c542845114f9115e22b846314f53ad64c8899908a2264a4c8c45708c62642759c0ef09ee0e84223865b0e293ac60188e951d5f0a0c756c78710f21f6a755c05d046d3aa643b87c69d4f1284752c78b1d47215c4124ea18cfe19923bec77d0f9d3a7e2d8840a8f7f20cc3df4e9d8916199274dc8790f913a66247840a9cf700c473d8e949d2f18ac20a4e9580b2018a749c5af04c208da748c6790d453a3e18d83dc9d1b186c2e14e8b8b5a170a744c2e10fc63a1e44187ea9d0b15fc1fb4e8381f60672740c7c710ee1e1273fc8770f3939f642688330f1939ee0f18e798f121ef643687bc8ce3126c33886ce9cef0c6c0dc81109ceb084c2c34e7381ce111a738c23104520bf2737c30106820ec2736c5390aed39ae0f481ef0049) (ReplayFast.packedGroup 6 0x146c38284b909f23bf634c8efc9c9f16e42db86648f8f09741428faf0f8d347e2418e4f1ace347c28d83a7097a055466e8fc99e0e1e7443b87af01f6066a7ccc7451f323f127e3c1811ebd390636286c71c813f1671c86cb1c693f0663e86cb18f13e9e1d3819e9f331d147cc8e391f4e31da7dac7fd06521f343d1811c9f4f1b1471e85290d7e0ff47da84891a323ee43c68785106621dc42687e10f9e1e742e18fa70a963f140b38f071f8233527e2c0831f8700641f54fb58d7e0ffc1fd84bd0972052c09c84251f693f060a58fbd886a13027daccd51a320194017809f0f0a1e2443b886d0f3a1e5408f834501753ea61df82fd0d421dda7d3c3ff07fa09741428dc5068608e27cec0190042095c0fc4f9b8f0e21e43d88f509f3309d463b8d5f1f720e9c3c68787106621e43f087b1050a097404c8d5f0102059c7da4f939c76103471b4f91850a09846e24f7d813e02ca775c4831f123bac27e4f5f8a463d7a7bdc70f09f93de629384129ee3095c4f04f6d8cf21bd27b5c6b106713d4e09d80a5019d3d4628681010341211e43c88469b9704d403647c78f3a1f1c78387fd197136ee724840d1c9d344e535834114c1211e42385c492270c6c1ea490786521ff41a487c710ee1fda444c50709411ff61ff83fd1f211d163fe87451112021475e8ccd1c2e0ff4483816702f2344c78387a70b8a200c4274907810a3af466683fd07f63e5c70985c51096215c41289068ffb22243a2808507fa1ff40b3818102f236ec75e8dcb1ee217142068d1d19b6392c783879d10ee1f644898e4d0a563caa6e5c745111202143fe8167030205e46dd8ebd108e21e43ed8dcb1227021438d83a9050a097403f80191ede01b437981a51225372e42288770f3a372c2068f511e0e346c7a98d209e0f0ffc1fd8f069ea33d4466f8f538a56105a7a8ccdd0c5e337a6e5ce490a56104a6ddc3ff07fa0fec71c8d190b8a211443b879d18a704741948dc48ffb22243a2808507fe0ff41fd8f9700fa020400c825d0ffa01b40a3813518a6171468e8cdb013e3e746e587cf065220cc3d2811e98a70fec423884b10f2215c3ed8825050a0ea420985030a56128472249078856128a3fecf97010a0ffc1fe83fb1c721ff471a85c507462114424884b10ee21b442b879d0f2a20942508503038a071c0a3813501ea335468c809f0056047c1a080b291133dac3a283ff07fa0fec444816702f2241c2e28c7d1a3a01943c288770f3a3f2408e490787fe21347d688331ef23092444c8890e8a3d4c04682751b76314c1d489070a4e103420b8f990c5e3e6a629c08d120e10347cc825711f623f431786f2920f391c7b38c7a91131d147a987c9811a1484209474587fa241c62987c91c2a385c6ac8e1101121714423884b10f2215c3d88889104a103470c8f511c360ebc287874509b6067a7a8c3fb0c5e105c28185250942384a66cc06d0ff301c401b82528f93314c48383fd07f63db41d387c902ce3dec0448f7d19b221e442387f910423dc42e28349081a34741938e4b1ea212847208143091201b400d812e99b302243d887db0336067c142850304ba105c03f801900da3364206850f0a12346c0a18e450c5e390a68dcd1f0c5e348266ccd1b01f604ec66c4f7d98a6241c7b687c902ce3dec04483a707fe0ff41fd8fa91ee217142068e4b1ea2067c3d888790f3e208408d84a1013e390475c8cda9ef70e9c1fe8e371c72171442388790f6214340cf47c99eda0e9c629890707fa0fec3fe808900fa020400c825d00da0a143ed8879108e1f244108f710b8a3e7468e81431c82142425047fd87fa38e42e2884710963f1c43c88571a321f6c3fe8285050e0d341a4825d042e087415d83270102020c6c7801f00320084094806903e93db6629890704ea357c7b68d6301122114423884b081a21dc43c88571ace1e743e387db104a3dec0b38f7d19ea3e4c1ed8d690752234c48981430de53e4e1fd862f082e140c29284a11ac13df61ff83fb1f4d3dee04483fb00fa020400c825d1f2601b41428cf502860ea46b08d69094218bc281841698a7314c7b5ce171ece31b27b0c21d18893d46281850f1e563932629c9071ea20e9c6dd816718a63dac43c87b10fb6066c0cf82871ec214347b84f6181ea0e9c1ff884b109a215c41987fd0f1a0d3403282bb18f63094284821d01f631e46228c150076029409f80ce9ea70ffc1fe8e391ea631da6ddc3fd1ed621e43ed8285050e09740418019004236ec10b827507fe212c426885710661ff43c68065043a3df46224c539ea2241c1fe8f6102ce3f0463e8c530b893d861d383fd18a636ee2e28f7a98a70ffc42688330f1a019463d816d1f59243668c8cd51efe38d2483cc53120e38440448e1707fe0ff42e2884510ee1f1c4868d130312123c03e8081003e09740988327047236ea486c3fd120e385c2e2884710f21f6c42288770f3a314c70880891ab209d41ff83fb121a386c1ed83af12260a14379825d1d72020466681671e0d24360448fc2920f314c1fe8fc502ce06340c48f61074e241c7de8d1c920f0e9c13a83fd1f52171471c80891da2372c1948907121624343b183da9f530e9c1ff83fb108a211c425887710f2215c3ce87b10fb61ff4412811d0236066c142834d0652026c04f80f504ba0aec7d44fcb884a128a7d4cdc50112)) (q (ReplayFast.packedGroup 6 0x3d6e7ad85c6a00f12b40ca861707f63ff43828d5f1f8a38d41d39005200e13f428184a11042040443c90098f620682803c16703123eba802c409091e184468c825d120e3712256c1951ffe120c25681951f8e3ff2801c69f0eed12b60ca8fff032a185c13a851b20023e24256816703121afc7d750019ffa06527d7cd5f1a3237141d38fae9fff38e430f8e3c9ffb38e430d8e3a9fe3123c0c48ff09ff721e43c34ff98c5621327fbc51908253fd628f8f209fe7120c25d4ff182563fbe00f807c9fdb05e47bf4feb8d6a1c527f4c6cb0b893f9e21580b49fcb0b941394f2b811a3caa7efc31b089204427ecc70704e218427e9c31b0892042266cc14319b13f062078b0e9f5f0ca43a24f2b8a3e3caa7d6c51509413e6e17382729f0f1e7405a88770f213dde7c48f869ee701f40238f718a461c147d18fc6908321d44204f1f8652373a78ec5230e0a18a43b94ee988321992726c6a105f925ae215896a9c332504034897490cf219c3254e138ada07ea3a2c3ff07f61d126b4cf7314153566041801f0261346e69583291ba920de01081f88f5b20dc3d64ccd822624d23a2c349023a39fc3fb44c58c12102a256c7051a3506563a281951c2e12b42628ccd1c261b0c70d8bdd8a562f72666c4c51fb612b2262c4ad032a385c3a28ccd1c261b0c70d84c518da3e4428f8e15081a3864317884d81121052262c3ff07fa0fec032878d0f1e20cc401884d1052170c2a58d590a06131424f4d598d863c8470d4ccd895a06546ac87450d7e09d46b48e151c9a022475c8ccd1dd2149470d83db01fa0ebc044811311853ba6044840d1c32356413a84170c5e386c1ed83af0a1e243a726c195095a35646368e4d0a06149470d83af1e8633347ef8eee9c9b06546ac87450d7e12b46b48e15081a386413a8e4d1c360f6c1d7850f0c562c02726c40d1fae3862725c16d1c8f1434720c101033935a628c8f911ad138fe07e802b016935a628c8483097235641ff8c6d00ca1e1c43c87b11ad2386c1d78435199a145c6ddc0fd034135a628c8f209a3b06247bb4d1b8ee61db418e83d5031a09c427e84090c211316212842b07da00f466644ad9c2206563a281951c82131468d84ad011235a4726851f1f5e103468e8e4a9ad313143a281951a3612b40448e410d96391428f8e3f081a390c68ec62f082912b672083ff1f8234743658e4d0a56147c78e84ad1f5d34767e08e4107fe3914295851f1e3a12b471f479390f21e4a68dc745032a131468d8e411e42393268dc745032a39043658e451e4213125eec08d1e3d112617a83d4832b06542628089089228d601c806d09660fa2224c1951f2213120cac449098a0ffc0ca8c7d1c8e28d429384ad1ac928d60ca84491c8e10347258c7d17b62f7426287450d7e2ac42448d1d146a0ffc1fd816d1e063d0c66d4ab19fa612e2553c433085a393a51acfdb1ac9065622484c50e8a0ffc36281950a4e14946b48c811c9212b61d38f9b00c906563a286c50892131413a83ff07fa0fec7ed8fd9074e36ec2f18195091212b43178d1b190239240b68f031f5a3c6c66f44ad8e8a1afc26284490d8a3f6c7ec8275074e36ec0ca84ad10661e343db8fb91ea231ea256c48904ea0ff442685c30a9628d42568f70946b13041f7803d02b5065635f84bd097210d4219815b04ae065431783db1c92143455b419595722b347748113154e25d41a281951562048c51a4dbb8d8a3c846dd4fe3886a3f5278dc5c3086a00f478d4fe1807e0faa7efc0fd1fbb1e2c3da81a09fb702347bc4fd99ac635a42068d671faf18bc2084fd5807a0fba7e9c4331fa310b47e64eff8d323bfa7d2c0fd01693e7631584109f3321b43ca4449898a14642248f918112104a629c20904e5112626287450d7e146424184b90892120c28c8181011a1f1e7b284fb0f8e01f2224c7450d7e131428c848309720ffc2248d6518fa0e9c032878d0f0e20cc43c87e10f620a1412e8c5302ce066c2378fa698a72f74241851909f6020c3e3c4191f4911263a286bf098a146424184b9097a11240c4843502b511263a286c5098a146435f8483097209d41ff83fd09f613f43e383a708923204032878d106621343f085c3050a0a1c2a5825d042e08740418f9d1b3111262418f6504ea3e24384844897c70ad419c4449883211223e3c519090613ec20c84fd1eca35a47c487090893112417c804704e6020a262c7450d7e09d47cc8e391f8a1b2c3628e3d17c61fe47c986bf1abe0e9c26287c7030a050c0808629128206ac50447c782ce357c1d383ff07f634647e48cd502aa314c7de44c59abe3e4c262811502861224486812b015e03ec00f81130106102c2fe8940898b38dc6af83a71f262f5c1ff83fb1a3205b43e380810106011c2628c538a063e9c4d8c7b110f21e7c62944c5936201a425e89b7090a131422689b4936328c45198a3509961d5c51c47c79a3209c43e381551b8a3b4419489b097c738f428d8483097a053c6af83a7097210945f181431a32055466a809f029e357c07d802b016a1e5443687dd1f212f8e71e851b090612f40a1814f1c763e240b3818b17c53ebe71f86cb1c8d3c766b286cb1ac11fe60a78f6f010a1fe268fc4831e391ee640187b897c7120c68f8faf1ad22f845f18d21074e3f2466f8fcf82aa12fc21b842f1f9b393c2054faf8906) (ReplayFast.packedGroup 6 0x3aac10b821d0472152c00a8d871032007408b82bb1466252c23280ba90f7059c0c088590902387a43cc14b199e00bc74a87851cfe04e468a827501223c1c0b38877811621d603e886d80963842033c05900cd21ae2dc8fb690d31a3c79f48678d2a265a428c471132108d602e82348477017411d46ff8d1e39b22bcc68f0af115de3478576847b017411e423980ba08e234ec05d1d251a2e345869c8d1b1a3437f46fd8d1a1bf208cc05b0231047e02d811e823b016c08e411b80b6046a161c2ab05850b1e15582c6907b0dec737483b82663fb2407c2b51ed51fd640787f4902721d440942e190ea0b82401c8751079200640188008fa3200c3e847c190061f023d3c8030f4d1e6e401879a902321e440847bb90f21eea41cc87d10cd20ce43e887a905721f441d47d391061f4a3d4c8830f511ffe41987fe802f21b400b481d90da20723bdc8770ef51de643b8778902f21dc428481590ee20aa325c86b0c95204e434864a8a7720e429d4407902a101a408c813080d1fb640b84068ef7204420342e18fda0b8200bc77b002d1de63bc801691eb1a4c78a48f388423cc2474c6951db10a763ab829c91cf1a5475947118d2a1c4219ec2b506790cee15a833a8e331a5438c47138d2a1c4a38bc6950e2d02b615c80ac85b30acc16c48df8d2e39d22c3c6970b0d075e15b81d690af1a6473944458d321112226c6990899111e34c844688971a6422540919bb6215c0488c6e90af38446ed8e21178e2f0c045804b00fe01f412e826704da059c0bc81811e8236f47118d151c3e0f342d6848111be215c0e48107199e2166014885890af140c2948e250df621562fa84e1105f215442b882e90b3016442c48df80b2052c7818cce90b3027c782482585fa041c16680ce904300fc7c047e1807e10cc2b983ee8673121c19c47cf884a0fa23cecf43199d1e56436879501691e3e13382148f0f099c17e4759906621623a5c55b0ad219923a2c0590b5a019a307c6fb0be9136e241851d1e8d1336136860e899716b46de43ff90f21e1c74a41ff8b5617d2048c0911d8507de36584a08217040428981a080c7018c70840658ada07e2031c1951ffe0654085875900c6059c0bc8d191b8a0ca4117827b0e89018e0ca80651f26042c3ac806303ee2f5c5e989390c2e09d4040807d04ba09c400c80471b8a0bf41ff8dcb0fc207fc68c43ff84ea095c46f88fd099a136c47c874b11fd07de0fb816702f234944d9827b1b9e08be1ff83fb1f6907de5f78beb1272185c13a808100fa09741388019008e373c1df82fd03ee372c69287e103ff241c194827d11d223d4117825283ef2fac13a825711fa23dc7b5827d11ea239c1a0831311e5018e3ac810b032a01947c98275010a20840318079034606b412b890c80c7021463b83ff0052018c3c688330f0a21dc3ce878f100620a43e783fb104a07dc71a84a10946132c266825703fd26c611782fc83ff28dc4d78a39036204cc380894b19aa1bd40588683145d07de1ff83fd0272122437b812d003e0c9c041825d0472371200ec1ff003a07da49cc04904de01fa486c9d904f6274a3acc10b04ea01947c98fc50ff214a435f83ff17a62f5c63b802900c61e343c2883310ee1f3c3ce8759104b0ffc1fe83fb1a32371419489389043019471b47fd8cfe1bd20d5c41b0929042e032810b1f8a0fec71b8d5f1c6a14241d384a1104e2094410883310ae21e43ff878b0f620d347dc82bb035631da11bc18505f906ae6af83a7034203d407d81ab19aa00d47a9410b846e059c085806504ea357c4868eb919aa1ff466c8d188ffb0e9c7e442378ffa042c03e801900ca38dc6af823700da050c68c816d136126ce6928f1f0e890ce62428664821726cc03c810b032a01947c98d5f17a62f5c1d3890d136a061c0a189bb09121b6c36989ed067204ba4f6c0ab1f9926ee13a8a0b13da0f5413c8319139d26d60b38fae9367042c3fe49398476004408f47fd80ca3e4c71b8bd3046e1ff40d5cd5f1a3205b47d7410b80ca06ac085475989122ac20d5c1670d7e3e4c71b8d5f17a62f5c1d3890d136212240c28143089604040d544d58016015a0d5c4bd13661d640d5894709aa24e24d9cfcf199926c66af83a70d7e0ffc1fd8d191f9233540aa8fbd0a0626c40cf490d9abe38dc0b38c771f721e1c43c87b10a1a3e9a3fec48902861bdc096801f0106102c13885b906711f86768833b0b723f62085c6bf092e01940ca8f931c6e357c71c8bd317ae16fc11b87e1022a12240a184bf0dee243420e80a5015203ec205810b127a1a1472747e19abe0e9c68c816d1f9233540aa8fbd13661d644dd810109aa24a44da80e71ced08de0328d5f074e2f5c5e98e371f2609d41ff83fd18ee3e347dc825d04de09c43c68dc504ae20cc3f087cf04fe08e43fe8237042e0c9c68c81cb039a12240988d8f003602ac05481f5089a0bf41888ab509ae28c2032c19500ca3ffa7b9c4830a3a131427e406580ca401c0c08f732001403e2628080a01b0f442e350058efa1e927fec2c11b411fbe170880f0fdd01960ca80651ffd12b64f281b5157901968038085095a01940ca4f6d8ee63db43ba40658302185c1ff8ffd18ee3f143828f5f00ca123c802878d1b8a346413d88330f9e1ff2803c195200e3ffa3cfc8790f3d3b8e7718820a017169c2d2853d0b0d))) (q (q (ReplayFast.packedGroup 6 0xf9c2168433067219942da840a84bf01641dd808b1c22222c12f4fd9807a0faa7e7c81110593f2618b86a281b3008c0fc40d381b2006c069425f809601845e18bc7011618e44f6887d00fe36f4711817f030205f40bc825d04ce097c2d78e711c3e34547a08481079a1fb4154877d04863aac0e68d869f8b05e40414fbd884a20327dcc1cd1b793ede24886649f6b022c457826d127205fc0be8f411ce20f341534551907e20ac2a840a182f202827d7c397101d3e9e7fd8f689f031df43cc455f87d60fa4205855f0ade106c24686649ed71b7c2ec4f678062073474a8f539d021a721ddc3bb00c23d1e2b28eb69e7f0fbc798c3130d120b624ddc2491d690eee1dd8e11009626ec0308dbd18de00a42d78f1b00963c1412e80610486361c759c1cd1d653c7e01f857107dd3c6e74982509e2b1ddc3ba8f078d561c62782c07f0346020a2b1c39b0d6e1c622acc5630ab10eee6de83bb18dd3ace74a8e811d550eee7598d87039a018401483bb1bb63a543c6877d0aca1a747618e22877701845e18bc7011618e41dd823104523d0403e8081008e09a417e43bb81160aa415183bb034a0f341338f0380fa011c17e4e93807e3a4a76cc419088d3b0e2d886230bb53ace01f80611d2715c41f54e7788f2127a406c479101939d67dd8e949ce71e1474a48778ace176a195c6810de104d621280b480c301846378085026a0cac43b4bc5883a02b243bc13510ee21f40318dda8abb1c1427c413580c231bc0428ec10aba060470f81791a2a12040308c6f010a059c71081351a2a016c3d187a50efa36f42d68407002a3844025807f04ba3aaa076c0e901da009209ac135028e34546678bc1813e046a51cc6bf0b8d26467c18252921b1b0c30f85c89107073475548758afe0fca406c505093d200e361861f0b8919be00a8eaa8abb0184637808510e90cbe2a58eb684430214761406184420184195c99104bf10340c08e1e84433da403081670f0a05e41978d1480c32434030419583aa1572050c1331d89018671080611c46186c43b8dda81231d2c1f5406181223874710805f04420fec1fe819502ce06040bc8e1f1a2a10340308e231c22171402586c31ed205e468a81670f1a1e143be8e7f0236047400880a104be0974337425f93da095c6ed81791a2a06445e08bc500fe36f40d181a9035a3aac195892d13b2097c1848a38832b388411088771bb60654025808304ba3da43c68f49050608746c3821707fa3cec2e1877d00be220a110c22102ce05e468a832f09971e147b4432f812238747108059099628ba110cf691c42024470e89910f1a3cec1978ddb032216ac2e285c30d861b24110825d101908863c687591e9217d42f98283050a14e4110821d07020ecc40488030aa939be23d8812865f0164457808b1c460cbc7b447f584d22f8a197c5ab17822f143c68fbb1e761d643be85c50b861b04364808104ba17d42f98dbd0a723aac11c8015070e206423d864b08fe1fd41974e6d809609740414e2583a6009266cc47f0239333620284a08ae715842b98664956b123c7af4a399d0e0eca51bc01103c5209601d8824945f39fc23f8a2f023522161708884946739fc23f811f145f004c3bd487b8856129243cc09f023d0246710809110f221ec6ed861b1c46241c031487b90f602440c08e1f081a388c7088997809627b243dc8791c4221dc4cb8dda90f302441fe8e2110f205e468a887b199e3da43c68f3b1e3527b604589d384da01fa43cc09107fa388443b8ddb032a3d9c7b4804b0d7e1e340418f3b1e9209742e182850506152c1d18217043a361c43c851d1c3e10344ddce851c4521e6048804b010621dc43c805f17862f1c0e18d1f1c3e1034711827104de15fc12b83f9003a039c18a82fc8f3b39c41534091812205e468a887b0f3926ce24088588cdf3aac6de4091812226ca08bc105020e0bf2048c0911c42045c2948e250c32187c71188af1bb5045e3c280910c2e21e47108bc3178e19bc30f861b1c4a388c08b86f7091204b400f80a9010609c4137880f1f5115762ae857b0a9119be04888791c42376c33788af811621b613680808cdf376c71186191c4a0f4c04581c481233da4710866f02f2345443d8ccf0302387c2408167012209d443c805f00b21e147dd881510da140c0d7852909c2137c712843d0df63844711804b07f201fc30082571b7a22bc2d6881890db3884265878d1e76171435f8fbc8cdf3da404888791c421e343c2877d0cde388c08b86f7091204b400f8327010609746de85ad0471045e13a8d15101a09c47688116901b21b4041466f8f1a3cec24b81910b5617142e1866f13761d647a48285050617d41c083070e461a941d9880d0d9d26ee1308dbc936b012c04149b39d2a00bc3ce48ff8d6e0e6c5f141179c42017c02c8dbd04ae16b444a89d7135e045c3bd487990f2388447f89978c362646711890d9c22241e0258e8491ff376c0a58ccf02723454045887b10e921f6025807c90f338840a58ccf005e3a543c6887d07fa019c3c28e7f02723454783816710f2376c0ca877d1e92017c025808304ba0a0c10b821d1b0e220e2a58dbd04ae3aac0e5803f03f121f643c8ddb1c42052c667802f1d2a1e247cc878d0efa3d247dd81391a2a027c02f80591c22012c43d808300fa09740db81b11b7a095c14185ad0e8a) (ReplayFast.packedGroup 6 0x43c601181fa8cff19fc1f350ef88b62462801c15900e53b361fb8f9e8197032c0608024956715cc79c4aad93ae27541a089d89553027c0178ecd023d2a8e15a82b321dd2a8636d9002943b287455e8aa906822aca50eca1d155a0d145514a1d86860d1c55040e5819a2872070c0e501c20092300c60107ed13060a886e3098143be0a883cb0dc60dca876c0eb00493b363d18b258f163a5250ec68905b5267650e8b25133211b44ce4b2588e611bc5924a1d88aa116c22e89a0940309dc1018ecc93ef28744fb83451401277e4f089df0b7e279283ac97912ea16fc4b84b1f8cda41d258dc77f10fd2c66439885e90a3102434b86950c19117e02683f688a700ec06740a38146033a227c44f08be214422c8453163d214658d84651649117e235885108be2c62875c42b21c943a630d85c4a1cf11fc08d50e59dde438e752849ea1c31b2c86fc47f0941204602e8810a1bb0e7413950db811201b286cc159048a01c286bc7a50efa08e286ac1390ded434e23f8bc0a1a310ac40650cf8f4e20a2866c32910321f4411c50cb820e0f340e450c982f201f2863c2cb019d43162d6823aa187123c096420d804a3d3410682fc8d5f1ab4357840aa1830c8c088438b87161bf285fc019004207f285ec27102fe020285dc261047142e6025807ea16f1d241cf860311d142d61c083b2a1670dfc1d950b19e661c4a857c6ab0e2942b61f383e90b1200641fb50ab8c6e1042444c479111142a6241840aa14f00c474a50a587421c62851c32704712a1601b8a84a1433cd427c83a10e2541be8378ec49f6b18b47da509f890613ea84ec4890975426e41587c4a133102425d5097808e0ef284ac51b0ab9424e21890009e4f10e47935091891204ba847c47f093d4236751849ca11704cc0bd8ec49fdb1a4c2cf45db8bc2176c3568feca11315947f15087830201f283dc181038940ce36f8529097a10242ec502d84ba0202711c5b50b6610cc710c42d0cc9387e07f80b48f831f044274e1d8e0a13fa708c6df0971376e2b890329b7b07340f14d878052170c73e8e949ab706044574d15830213f25e3cf49050d083e28d84bc82ab12fc35685ba818f0fa41fa8065885a111a030c06500c23d1c710406180ca384402580611d82021c6ed88211b0e087475b83f70b1215fc2c68e230c36272a030c20f00ca00d409d8d1500c2356c0638e1f02da055470e850908fe04048164bc3831601f22afc00900ad031e0638e2100ca083c01a8bc3178e0fa421c84312002157a063c0651b7a021c0348ddb1c22012c032820f00c2356c080803510423adc1f483f71b0e1634063821d12a136f6032820f02aa38740308d5b0a2604047088dbd009601fc12e887d02ce019410781551c3a04ec68a847f00c2356c2d6907b0f62067283dc79f1d3641ec08d50859e761fb2841c48d081542062d6877a902316b4408502d833a1ec47d5902ca0ff16b4755507d825e406c095507b80223aaa83cc14300d941de3618515094941d6182868aa0e70be41395071897a12ec34086ad0cc91ade04f903e87371adc1cd8712a0df0e64097506d82ce0672743ce870761083e708804b041e019401c8eb707d20fd4342906b883210ea834c3df0b75419e24984910ab121b6043886c999f3a8c203420f80ca00e4107814309123b04039840b010e3adc2e6882104a5083e667802b00c2356c03280391c2203f468a809f1d6e0fa4212842d016a1e4473f903f1c3e120c205853f00960fd41fb8443015a0094107856d03ad41960a180871d81418e0128545841e15140eb506181de112a746c5ab1d19417e3cd849ea0bb10343bd478780fa1e1c03f505b862a0b623cdc79b10514166249839717c5415e137827105f910be2179000a0ab020c829c18b031a0bf23c3c39d0f0d41462b68f38a09f10847cf4e778a1239da821c277149540ee00480b49f73097403f4c6f827e0294097406598de01846ad802902023ee470e85131d2a1e343c5877d0f6a06747088167009621f404180991b7a01948218d8680cb01846ad8c6f00523ee470e8e951c220404289878b0f6a06740b3887d0132012c041828b051e1e343be803f2076072c0324fb99042361c0308d5b020231bc708804b209e3da43c6878b0efa1ed4828887d010602647dc903aa0a301846ad8167031206742868e1ea09f384402583f718de01846ad8f43199e044c08080291a2a056c04f8f690f123e6405a842508ce0f9c826c58b1285412e32d8be2a093102c09790478d722f8a822c4830971029e053843f0845410e0e6903aa0830b940c7503f82da40f6240811aa07709741368e231b7a40e62d78eaaa06f011c02482fca06b00fc24984910ae60fba11bc187046d40ce121801ca06323fc098502f91fe1402816c7cf093d185630885890c2940ae2d6823b1d023da2814c7050a6d3e962158fa4a04f044c45b5025884a408e04f80b4a043208412c88baa03f026c09844378dca10dc25f501d8b623a6280dc399101d0eee2b88fe280c30eec03080851d814066283849ca02f02d480ace9520271e5c3c550119f321e827e4c67d1f91401e29484bca00316d47f6c5b30cc9097e34382dc8173008c04d81f5057602e2030cc6f00c2097c6ed8e1100963fb27ffc0590b5e3da47dd88189fdb0fdc2bf8e231d26361c7b38dbc9117012c1fb857d0aca)) (q (ReplayFast.packedGroup 6 0x47d60bc812ca3df090c31c8567045a3fb400e82b323dd47ce045826902fe01ea8f7c08b23de099c1348f0323e30f3411882a8a3df022c03f80810546011c0bf8e70a3db1bac2f051eb8d2e0fe28f4c2471e3140e60e69038a3cf176420484b8a3cb12043bd505d88f216bc82e51e38c72445a164c22b0591478623f84791a49477e240816d0239477615982b506ed476e15c82b5025d476603e81850f0d475e0c4807d0516020a8eac42522053ede2498fb6a3a73a8c44451d183020202164c2c90039473e052813085af1a1c16b4f039e823c0a8e6c04b07ed472e34c80ef05f9048e1b8812306f13fb634b8feca39338c40ef51c78292045c0df51c58dd6054468f460f881a183a8e1c2d1003928061838a009467016c5194a2f80b628ba3e3c87d0f8d46467789190a1fb103487e4f5580b23d52773c3051dcd44de23f91368307148c0c1513b802a44ea29dc3e30a75372e0428dcaa30f0e048c35175870e45d2260c52909812ad60bd8ab4a31706341cf808286c30d848c551c180720fa2072c31501c946fe0738efc832b16dc0ca48f38d3223ca8dec5af047546ee36f84bca3730ebc14251b78c3617ca8dac47909bd46ce0b38130a3631ae42dd51af8906147425d41f5807607d28d6c03900e53dfe09f8f7ea357121c2ac51a98912051425f51a782f6123c09b812aa34b20a47dd8eeea347146420b463d8c7a10528cec3230d4538ce1298eb49c631ef43e540bf817e0092714ce710551386e23c84a09bcb021c4e9432b865601826c6c13b1a390cae1958d8d1bca025604a8dc38c8610526c6ce1b0656208475b8d8d0a9600b410e8e291c6638c46e14ff980ae002c0f14e3184c236f414187bd0fb938a67fc832a9c370cac30b884c98eb10b42538fcc86570cac7188c7500c2386c8ce8de50c3638cc71491a4a33b018404791a29c3731d403091a3011e379470d8821120e3634719821d233a3ac28d1c06118ea468c8d2c8211b19468e74b8e33065638c42d580291d2a1e3479d84150c2e190c2e18de50a96087475883eb04ba006403f51a1892602043fa9192a33f152c1f3508b891e422a78dc0fb022622e2195c32b00c12f36045910a86572f3478d8637065619fe2b285e086571abc378832b0cfd46761308dc29e373a4c8cd919f082a02248cd8f1a979b01845e6919b8c7a2f3e0478414979b44545e78bcd233610cc8008061233a1044253840aa33b01847499115179e2f348cd8433200246748cfc5d31d6e09428cec637082212c42ee519b885a44528ccc03500e5465e28c8410a32b1064222518d88f24172319c633082938a68cb91951c5200c474a878d0f163cec3df877d1d46463431584110a06127c21283e900323a1470d51978b7a4654379805f03b209d412d854b0c56105420883eb007a277c0db8164a32b087402f81d90b7a09d412d80311d2a1e343df91950a9618ac20883e7096212cc4ef51959b7a370a8c6c4050b86370c0e68dbd04f241fa1adc35b1f5d3b9e8c68ee7163d464e05281289c4b013c71240938a56024c20b51918e2e1fac1ca8374a0b71a9c36740cd8d12033482d518f861a1a2a8b9c38722e50b1633982c4a31b19b4161518b86221a0c16b475f8ebe0c74748518982a245da8c3c723230b1a94346518386e646061cb833ca2ff0e5c30842359d5239fc11c8235080a004408f4e799cf207928bec51d038545ee1cf90aea2f311fc08d8f011ed145de37184bca2eb1aa434651738d52133c346517187260f628b7c09f017545b618b82d8a2d70c5c33e82d686970ca474a834b1f7e1e2a8b4c63b0dc217728b3c78300ad3c6637585dc9d5b0c743a98f18905f0a1c7568f6883071c240c184fc8bef17dc41784dca2cb11fc1949137200a45328b1c36307b5458614183070509457e0a18072a2bb073434e46e98dd219928acc48322b1011610e82868087010c022515b809600928acc51909f9455e0468412a2a304ec75d4037806e45428aac037049601ba8a9c3a7021545461258072a29f0124139514d8b5e42ea7dcc0411f71452e18f8232a2930be41195147862a0b528a2c04b01de0fd28a1c1d7004945061368087217144fe02d83290b5e28ca89ec26d217120de00c883690b71f4442d47d586fa1f52757ceaf1ed144ee2008013080644dc19491398f4a1df411d51378652047a0bbc0a902ee04aa89ac31305a907d616881f4a26704f468e51319d4a3da287ec5af21f9215603e807f02ce097442a512f810606bc03f512d8d9616ac7a547ef855a0e143f7482580760b440fd8023056e074c41245798a7215e2895c3650de544a6249840aa24f104427588748fdb18dc20a42d383f200740ea82d30cc9101e02d85ad0652101c3f687a30efa047c00890c480e3093c03851258a1211e40fb51239cfe3aa408e823502ce40b2890c6bf0b810ffe1ff87b0a23f0ebc87d50b18d6642c288ec07d038e011c02483bea237106488cc0ef088d445e2b385e0a22b15941f35113894239d673a8828a22302ac21150e3a1c63a52887c68108754436042910b830221f2884c3c10541441e37085e0a20b120c28d8e10a207438c7b45101863e042287fc189026143f637d85ee958300e41f74045808a1e02235cacf08d62b0287dc517034124c61608930a1f3012c1fa50f786360f6287ac2f505ca0442879c29b07b5) (ReplayFast.packedGroup 6 0x9a40414155859a055282acea5094920de23b840a8dcf00f43f442cd807a159431c83ef08621b9a0aac157086a3f8c2ad856906720554205420d845a15b48e141d3810e01ae01a806a81b300ec16681f9106e03640e9820d20a94bc60e6805d25e14c1e04f8d22a60b021c54253038312020a980c48f031213ea97fc6bf094944862a59120a35712148d552fd8c821594883523d890648f2147c083051e01f2956c16d0d6e1204956480185821b1440052fb884a0f9a97cc3390a3612e43b9842d25ef1c0c33252f5864e04c296ec53712dd47b6123856523d9407e1938167203d04d609a83e696d33bbc3c48f9900620b0496e80bd002210948cf8b68a5e70c9c89c52f1813e0ca400b87cb22714bbe247818902554bb60c491cea5d707342d58f3b0f7e1df42e381e5068a44e2974c32922714b9e23f8fac8a77073c29d45c18d861702400d2af10021722186c30d04454b9636584a4a5c71acc2dd52e18dc646a296fc7c10b852d1e7778b470f15101e23f913b080d4b2631d92c8906b1e9c41a52dd806646f616080b2a27307348de4e7989020ca40e685af227221e25b4c2c11cf23a52035c24500d50836134820c96cf2da45b382fc968f3a8c8684b45968e2d1417e52ad8f3e20b42704b8982f24ab25c3cb8717120bf2154c24705514b6e098812b026e2f8a154c63b05511ba637192868db31b643744edf8a2a394232bc6571dbd4b6632885baa5af235c469872d11b94b561d583488457026c8d342258456089417e52d386a204c2108c20d04220bf2028c1df0012014405952d18dbe14a48f352cf86520ff20e4c8f50ebe07221fec3fb07fa047e08f801104751b9e12385e10dce176a966c149078e0722965c6c711114b2636f85290ee5441e1239106a58f102425f4ff38a323fca962c2130b3d0d5e1ab80d6952f1bec54b51ed8c7247b2961c6170c8244b472b4ec5827a3b12960c6970d261692154c3c905514afe0c4807ca57b011c1c981faa5774a1435185a6a57339c415141fb9fda07ea95bc54308154ad674886a30cf612fa959c3c1054d4ac61de82a683f707ec935c2b324d51e3e371815a8b0b012c11285850f1d0856024821482330ca4862801102314abe36283ab069938c67188dbca55b04dc0df52ab8b76102a954d05d1ce54a9e362923e859308fc16451d3a3a61e2a952c6c3247d4a8e2e387390b854a8675184a2a53f196c37645c18b5618642e0529d8d2a184a94dc40509394a669158dc4a52f18642d592958d8a3d2a91fc619247d470e11f91c2a51b0f1c94652938d261a543ba404f8c8215fc027845f04d639c2944c7750b4a1be4944404f8c82013a948cfb702614a3e40788ff0ee54a3611f82a8809f15fc74285a508be013c35082fd04d709ac3838612a5170ca411a8e72a51315d42fc4fd78a4a3f5a0cfc16d033d3eb63618faca50f12240a284bc88a70b4422952858a4a3c82822c519208902e600d80b881a30344223482582922092941c40d242d3dfe0b3816d1efe346270dc5091c354a061948234a3ff123c8ff527f84aa23e268ec13f1a3949f604f8d06a4f7072c7554353871e0d4c40751f5827212248fa52798d863d2a93bc237136949d61d781a0a4e707540125271997648ac65851b98c3e46e2937c489026117962f284dca4db15d42f9526b86220bf2428c8511ec949a602583f724b742e410990dc9b97496c6e551e5881a47924d8c9b103f5499e194914ca4cb060404152638b5617ca930c3d10b91034620c80d0a4bf059c43e525d887a059c8da525b80320214864525980fa007c0678311037d495e7cf8500a4ab1a6434a84fea10301748404c598b5a3162929c74d11d143560bc90d4a4a309541bc524f91e60fe27bec0fb05823df2926c5ab2319492e1d48d72a4931b2c91148578832215c067523b8c3648ea3efc7b50fbd1c5e1ca8716a48f102c922c6b90675490e0b6848109c1477e19491de94f723cc06b80d1062a29ea82ec05d20b9490610b81fa841f120c107523f8b56171291ec51b09711af638586bca477098414245518a7215442bb4fcf80b612047e79216a4730da40fd507385ea41ca7f2c2e71fc93b9e1a38ee6a46f435c08c5235839641fa919c2b3056e07ea918c1ed06260da416a406b82a601aa917c79f21cd08f6193823ca45b04f409740e381c60bf2915c5ad110548a67129227872e09ca905c5af241539b60b38e6ca44b3cec2d692251d153fbe0c48fef026148963be87bf1b7a09e444152158b5a36f43e085c6921b187c1d792151219488e0d08ee3094917d613085f4900320044274ff98f063fe2910c2d106e1487e00f81430dee01d4036521d84e20634041419f875e143c0cf49b1844e26c290dc0a9026148660a18489097d08562c082149f0f03ec35b809f1f0d485e0b6848109bd003e3de800f03c5485690982869e9f44943658f4ea4273c5c3ed4453814a04f422952118286122409651e580b647928e7c48f239d483e838840aa1bb21f486e90b8a41b0514096520b84c217ca904c3af050d31be2448c6ea40f14541d5819ea40b09a404083930549036600d80d8859b08ac166801ca40705948e781609787011c5e152019b36395481c8dcca3ff06246ac51fd8d2a1a640c085008f0f01243c351fb84d202028fcc08b009621f40be8786a3ef1a5c34c804b07f1)))) (q (q (q (ReplayFast.packedGroup 6 0x134e88c89b4859b14342898e50818f145c4cf401d818e335460b8b6516c6012c01490f907ee160c1668443087e044c08084d319c23a54289878d0f161df43da819d02ce21f44da828f04d20a2c27182fd0ada007421d8f3889a7012c87c843f08860fdc2be858309a6208474a878d0f161df43da84e320da26d2271c25d24e1134e5b18b650a06145c6748641077a253c55092f71f150b3666a804b07ee15d487c843d0052338c20682cd19c23a542848479026a1e143c58ce9102a3a8c32084dd224a386c37c80610d7e0f242978772859b3354671850d081a43e421e80291d2a1e143c588150f6a485c64e848908160404479819d02ce26d437b813104d2051482340c7859a00ac07d80c6864b196c2dd40c798ee012c87c84d307ee15f42c18b5116aa031c64184e3088610fc089842b0f1e19041de894f136a0a3c13482fd260e1a8419287030b4e1a1c332494f877a19040c684f71ce24c1a3c7cc83191614dc3618993221e268a271cc8318ee012c87c84d30b563214206847918aa0174089852f1126333c868413588f210342d586190df63eb42f78817103d031e63b804b21f2134c1fb857d0b062d445aa85bd018e110c21f8113026a322c32084418a36110209ac4830816012c1fb857d21f216f42f18619026a21f44da8295052216ec4c586af0d6626a439189aa826b059c0c484ed033a309c4cf87b1013e16243c98134818f178c63b804b21f2134c1fb857d087a2d445aa8c85081a044c479878f129e06743d887af0f3e205435b84df09c6309c23b86f90816031c1e7d1b10261031e320804b07ee160c87c8187046e03bc73886a1079e111c06383250ede194c01f86e305b9253e0b3816d184e122409891b108151e3e64285e3191614d443386fb1349134e26985131905134e28183f70afa160c5a88b550a1a3214221843f0a2e322c3208441877a2a8433286af25f10b3601580fb04ea3bbc3c4878b1f321ed475184410226134c26182cd1c6a144c215810b033a127c25280bd016a0dfc23f83470d860c0404e85f382ea0ec42f4c7ad10150b36220811309a63bbc3c587b50f123e643c6877d1e7600ac07d85ab0bc6120c2f981a1033a059c2f48e3d0a360b322f4c5ab0c321e3c2f483e7204a34623c7c54b254517a62f48dc50a961d122f9c4831dde1e247cc878d0efa00ac07d85030a2e38f42f982cd859a346404f80b5084a12ec2fcc78f097117ce77787891f3200ac07d81890bf23462269ceef0f163a8c3da87851cfe03ec2d585e31c6e1adc72390d11ea234640b38e3509a617ca2f4cfe107d6363c00d8b690bd21bda269ceef0f1a1df4166c48908162f4c5eb82cd003e006409883eb07d21ae42ad85691c410b363208bd317ae134c04186a104ba099c6e282cd047202a497a45f39c6e143471e8535075624ec2f4c14500c1134e041828f04ce402a220ceef0f161ed407d85e30096110420681130bd2134c0ce816710fa020c14a828b12e9134e02583f70afa160c87c8eef0f161ed43c48f990f0600ac07d85bd0be6145c08980fb09a64c54320894102ca05741e481891316065c4a745f38a2e17cc3208e5c8bd303ec777878d0efa1e2c3da8441022610341fd804b07ee15f42c190f923ee178c30b86190bd617a494481a1033a0e8c0b3887d01060a3c134828b261e110c21f907525ba43ac5f2930709d625ba83ac5bd090641d4971840aa513044c02583f70afa160c87c91f71dde1e2c3da87891f321e0c01580fb0b7a17cc22184d3251221f4041826905164c542898be508da0bf43508976a51313dc0c4815d128d134e28184830816118401580fb017a02d415d809b0012027c02b84d3042e4c4427e87030b7517ce28190f91dde1e247cc88f317d639742898e510be634942fcc09f08c202d22f9c04b07ee15f42c190f923ee4c32220c04b07ee160c2ba90f923ee3bbc3c587b50f123e643c1878d0eb203ec2d585f90bde17cc12e89b502ce03bc0ce819b0e5e044c22092892626190498ac5131cad1106777878b0f6a00ac07d84410c82391c72e496b9cae142472e45f980960fdc2be85830aea43e48fb8eef0f123e643c587b50f061e343be8759005603ec2d585e30c2e18640898441088610fc94481a1033a0e8c0b3887d01060a3c12e8269051617e437c907525ba4c1c32a8be5087625aa983c2fd0d42169c3b783250ada15a436e82dca0eb16f42418f8b081637542dd922b0d5e368c2b69074a513044c01580fb0a064c4c289846117ca395c05a9307077a06241668083051e1a8412e9288a627140c01580fb0bc6120c23080bd016a0aec04d8009013e015c10b84d32622020c7c5825d0df217e2988c167031206340cd8b6f23960e8c350832489a734ac0c48131073613f2220d0f900963bbc3c587b50f123e643c6877d0f0a01642d585e311e6134c72e8441033a059c041825d261f373c91588211b3911065f5804b07ee15f42c190f923ee140c28984611ca202d4009809f0ef6349423b844089a73bbc3c587b50f1a1d647dd804b07ee15d402c85ab0a1a06740b3887d0106097414585f909a6224440c530d89121106205930905d20bd4220818523b241c40418131028a4c2e148928ea613012c8fb83bd059a1a8478acf150eea09a41d089b4a387059c7234fe780223f9a00ec2cf0ad60072166c23705fa) (ReplayFast.packedGroup 6 0x6747d387b0979710648568410825f12245e48bcb025d2f265e4801f0156111c1fa4bcb979243e42448ed911e612fc80d86f69793013405483f501de1bda1f9c3f308bf117c76c4b21881612f425d86810d5e10b43328543239905de2448bcb1792149c09c84bb02ee10b42238e1508160fcc2a19070838307040e2831b021d13b62768ed8932b26542398b208caf195c38a52fb993231ac30d8c9a9d4f3a9c7775239a47207e297cc60325ef0e7c38952f583ba1c846d752e3a0b609ca96ec6631f3d4b0e9478ec925474a3c9515299a5863b249479298a5871c94396871f16254a8e39c8b3ea51f1cfc394928ea5331c9438e8b0ea51f1cd459e52898e3a1c9c582527585e2198c22352718a1a3a0a923c08f082d138e24984e286af0d5c8d450078dbe401a917c54b158148b690190c2a443388c2055217a24202d275dc1531d75477695f81890882476e0249227010147662d5861b1fd146c61e48772a2b7062427e512580320fa2890c54b25f5442e55390a8921f14dc1ed890ea1cf3da43c6878b1e763a8c40184051f59180685c8601082941d6046910a8ab315642ec506b86761aec9234f89828200da77fcf690f1a1e2c79d8ea3199b33342e3435782ae02941ab8c6e9dcf19ec8354bc58e6a3b9a090c121178a2c0c3968b34978b1cac3a18b1482431cfc39e8725160d03a601d82d103f9030e074812101862f122aec4830aba3bfc7c4505b80fe0e7403e50478d520cb281fc51524e91f4621080eb01591e9e33d86a2823f1e9c3e8811e9fdf00fc116889a9f9f0ad415c8179026604a27d8c0050d393e2e24782b505723e2a491c0851d7901c60a6807092130adc15c915a8087010c4024905921224141a289229f1705ec0984051801601427bfc2b5057205e409b81289eb309847abcfb105053a7e07d88b897ff2ffc1308b9e9027120c74f4427884e204a4a7c03f049a253a7a8c06912553c5608088b89c430d148624e1380723d3251cc2b5057249ba4fdc24502bd262e12291ac90c7055c431494f856e0acc2b881fc91370adc1598e1290c71bac8ee483d8c5a15fc1fa84f70c251e3e01e802489a70adc15c804b00720092220c48f1fdd0836180834110c620f20b5ca0b068a27ea09ac14502690556339905a819f04440674073849e01ca09ac48923b5036602590f907ee23cc2c19142803b1904221843f0afa160c2204007800e036463b802917a62f445eb8bd5003a178c13a813500c244cc68c8e950f1a1e243c58f3b0efa1e0c3da820d02aa363c71a92a50202042c289819d02ce05ac0b484d30106010402b830704323a1a269c25d253104d663b80290b563a543c6878b1e763a8c9538e3d007a04d471a86cb0b8e152c28984a19eae4b9209ac4351fc6120c28d854b147212e2003c0d918ee007401e8e370bc63e4c014805917a62f5c2d5800700c208340aa8d8f1c6a3da423c850922061e343c2878b0ef6109479d87bf13163a8c00a92a51a32128471e80a5027a190406b889b057616fc0f240079c6e00a40038e951c6a1e2c7bf87b51c8d001e02c85ab224a207c414918d1f76001a06cc0d909a6007401e8b51009647dc2f1820d02aa43e41fb8c830afa160c28981352266309c3c7847f0b563884623804b18aa075c4a7809b00493886422881f0b863d6424f494f9cfe3aa48738e6d11051e3e21f844316a247dc30b861919160f243c786dd129d036606c8060954315842dd498b9cfe4794009903e81b3134c00e8f431906144c365813501b2309c23f84a1104e207c3be8c5511ab39fc967913e826b134c00e8f431906012c1fb857521f210f42d585e3190a14bc479840d026a23546458c270c82262a46ac50902da3f3c90b8013245e20b2271c0a5066a48b2269c01d09a600a47a1804b007a3d348fb85ab21f20fdc22185831d2a1e3479d88d509c614dc27684eb0c820ef44da828f04d20bf435085a722421dba271c02901b23a543c58ea30f6a1e2440e878d1e76012c1fb857d0b0643e421f8443087a00f47a685ab09c62a84320858913560fb42128e211e96040423a87350341388672b908f1a552a868fb878f1356247c0148e950f161ed4080819d159a059c53dc28b136926ae28b931489c716ac03092a72586138a46ac0291e863a543c68f3b00960fdc2c190f9088600f47a691f70b56185c30c88d50a6e13b427583bd136a0a3c13482fd0d42169c3b7854b1471235630b802901b23a543c58ea30f6a1e343be8f3b00960fdc2be858321f210fc221803d1e9a47dc271820d0f1e4c546d18101033a059c4da825d245637523c7c3c90dba1e3a271c06109c64c5472b90e11a55138e02583f70b0643e42218f4d23ee0ef43c786bf1df6171a06cc04b07ee15f42c190f9088600f47a691f7014a06248eb8025051e075c2b680d889a700740148f43059a14bc01e804b21f20fdc47985830afa009427188d509a5138e74a804b07ee160c2be803d004a235403085e30f1a1e2c79d8ea3254e4b0c4c584e291ab08340eb44d38a5e00f40b08a7b11aa2774218828b09a5262e025803d004a0fdc2be858321f23d348fb930905d20bd407791d9136a0a440eb8f15041a1a7c9479290929f13b427589b50ede09a4726478f8eee1dcc350870905f90a5614a887c8d0f08fc91044e39cae449472e4007800e3a5214ac2951369)) (q (ReplayFast.packedGroup 6 0x263c4a389a50966103c25a83e70b164b0a300c04b0c011f1e28c8483011a06048d191d122b21f1c85b90449c073f747b448119d362044130801520fd37ee35987109be3141c8724db98aea47326c2c709073a13f2420c87d108201f26abc31d2569079e016805683c3079c00281e0999b0ca48ef81cd200a4312578caf106822c1258ccfab1e2e3332443d2a1109521863b4853090bf2c6434545e78bce1bf21f8c8f3004a0fc4420c0f108951bf637e862110c2221a2bbc62110be210443985770c921a2a1f9c15307e5332e17982e50465213e129806e823f047c42747c19b7a1f0474542bf823e20a2033cdf100ce332c01e90f9239a37ec1f483eb057e162420844178a4206040468bc30102105c827906f1f3d344621292fe99a739d44064bc99c5a412241ac08d2191019e0338dfb106a3f6c70148359bf637c441a8c6b146f334c75b4835885603fc0158067106a3bbc3c48f99017a02d404d809f1a2220848d38d8505820caa41acb471c111fb686988352369019e6fd80af00ce28dc6ab87ed01f62f247048db91c06044c28688b7118e37c425991cd082a16241f34bc99fee059481347ed9bf61fb470180671fee38243f68e031aae28dc6358067015e03ec77787851cfe1adc6888145204d1fb65e48e0d1bf6019c3f64db9946e2d1c6354bc9885637ec03384130a0628dc635802f1aae03ec7b487891f3202d4008809b0f161ed4872847708fe34447418167179204c251bcdfb00ce105401c83e91aae37ec01c8067084a28dc83c8d111eb23fdc7044a37815e019c75a83df146e3adc34285d30876197c6c4c41b255528de3158dfa8be728dc05a40679bf6355c0338e030a2610ac07d802b011231ac7778b4721d61e243c5847f1f321ed47518fa5017a042c74184a5013a0d1c180837f0be5019e0448067104236125e4c327205636e2033cc6b00ce355c07d8eef0f161ed42088b690a061464195819d1c12392c0b38df11a2212240a28bc90255019e20786171aae03f43158e0f104218dc6c28e0d0b56019c0448c6a80cf00bc5b48eef1e960cac03387890d7e152c7cc928707ce40946884bbf81fa408a1f1c3e3039e1de25dec2710105149e24984910e950fce1279198857f208415f84ed07e623cc76c83f105f2149c1f28d888a4f382475b83eb18d600f46658bbd0a4e2d1c7014bbd9c1210946ab85311eb212cc37b8d10857f20846c2802d09da106421e84250a06148427285191aae04045de8eb707d631ac01e8f6919961e243c58f99103a1ed405e84750342067415f82c106fe41325dec1011c06102c6c2802d084a2ef45df854b0d0a14fc80086651f9a10ec70686b91c1e02bc6dc91cf039a344423f849f104e208c3df92eb103a36f40f28475043e19b2837c65b09164be427e504f89f613fc24692f896332c643104f07873e3c1a77bc72d166d19b63368ef7163d41361d88eed9dda2c7a764cf871d924a3c588504785ce0be40884fd186723f4280dc04b2172499404c4f878df24a62113c729251105561a28154842b089c10a4f5980563e1a717d1f723f138b6052906e913700fc44d4e2b870e411a053c48b014d385e31d91069bc3006490f4dbf8486478a276c0ef09d903ae075904e90ab103442a45f7881a17da169d23305a5362e20490709a2f1acc2054c7380c231cc75b8e1719a702248e68589082931ce4108cd30a9631cc6df8de11b16087468b8e7a9c4f08740148dc1a14e39ec3c4800b22cd334e63983e71b7e37847f08d8b043a00a42128dc10872334c77780ff1c2b1e243c18f992076015a6e0cdbf1bc23f846c5821d00c20fac00c803d1c2e3a141fa8e2f083210ec942832b0c3a37047ac915c9bbf144c8814dc388621d2a6dfc061011e370c0304d898a7a450a6aec179011621f268bc1cd1b81334649c90bd1e0531c62d5840d236d2f2e4e9804704da18b490292b891fb274c49c90968c673a1400c87e8809b013403040978b564214746404d809a38b45e58e96809b18cc63888fd1c56025c4258ea3009a0cac31f884c809b18cc63891c1084a013471386c31796104c28184a4979718cc0448c7091fb18cc7a38c70812f025c01c8eb70fd2152c7468e2a8c67385404b88fd043a18ca47ec8fd1c5a2c96742857f00320fcc1f448fd91fa38ac04b88211b12429c3c68f491e76186c74682830a9609741f390f9223626d247ec8211b12025c88a83f30afe38b47b38dbe8f2f0ebc195463d8b5643a204bcddf011e025c31e8e2a812f025c319c8211b11025e04b86450829025e0268e2706561b0c2de86f303b223f40268e27012e35743cb8d1708fe18cc7d64797809a389c36180971aba14543cb84a50c67209c79d92a50c6638b247ec25911f91e5e0268e2722a210ac66846518cbe194421d41778c3216ac93c4097812e370a026c04d1fb63572026cf43009904be01e83e880cb0ebc08090fa809b013463880891d82104c25991c0809b013468b819100be056c668802f032203f408980650f2e408c2128e1500960f9c1fb8467209901960178b24809b385487c812f0032013403283e8825f23cc244840b025e050c09f8cd118e205dc09886b91796111c17a8be2979716a420c8bcb07ce14942a5832b222a38ac74280670c3238b20bbc1771aba04bc0a18c71027e334407e816701de111c5e585031f4f) (ReplayFast.packedGroup 6 0x2ee4760863f00ce470420984250a0612cc5d686c3254a0f4425241b3977216bc5cb4135826a043430b86371b0e2ed209ac10d026a18dc5da4135821a18fc033854b0c2e00a41f383eb084a00f45b09279252a2eb43e7813516d6069607f809f202d065e241818e82ab3da473e8e8c821b0bbc08682e3104208ca0a7c539107e20ac2aa410d9752043410e889b171d04360868ba8829b16b42d58ba0821b290c38d90710c2e0ad41598bf514ae2fc42d581550746065c0868191029a053c0308aa306e62f943a4875b0b8a21140d28301036629b45348eed216906ce180837b0766202440288731e1a2c7c45288a7153646348ba41a5856a0acc44e889f14b2297c531918d061642d47879174829f0ad415989c10682270a0a6cbf10cba19540a6806114aa1bd40a5814f034905360a68149034b2d445b18199805e3d2a086c15516fe0e9c03083a314860ad4159810d06e61b8c3b08be50a26271a0cbc1550746290c15a82b30d7e294c0308373032e0664086c10d02b20692086cb7f0caa0b8c33182f117ca06940a98b63021a10ec07e842b12b106965bf82e305e2044404c8f14833319543318aa3029a3ca40a48be516a22d8c2158b4714fa148c5f5419782aa295c5f881a50cba0bb48388a430a060e8c35f87710e320ad41598a5300c20dcc32a82e30cc60bc414081991e5204340cb84f713390666529806107460ad415986bf06e60a045b185030ee20ae422b84f109ee04c45b7809f032e2a8c0a68be516a2126c0178eef15021e242388794832f0b8c1788b7f021a06640cb8948834b0e8c15a82b30d7e294c030837320e22fd4521874f0b1e06940d982818292055c5bf851317c906ce1d182b505661afc529806106e616ac5b181b3154605345f28b510932126c02c8eef114629fc54187850bda1dea0d9c2e305e22dfc086819908c225620d2c3a3056a0acc35f8a5300c20dcc32a82e30cc60bc47948b7f0332144c5f2815902ae043404c88b882ab290c32a82e30cc60bc415a82b3034a01840d986bf02aa1d9c3b2837314e211842378a6f1e26255a0aac1b300c241c45fa871b0c2e195433182b505660e1c52d8a65114229d43538305163e19b44378871015e20cc0aa8497050229e43aa8a710ce210ec53742819e1a1fc41c58e2b22ea0a0482e87d8870f1c6c15983cb0eae1dac5bf8387148a0d8c4e04387856a0e1c526836313990e1e58f886f10e23c344198387148e0d8c4e1438782aa118c1b18a51070e292a231c9c713a20e1e2848387230906ce03081b30ec6293c1b189ce836701845248a7706da27120d2ca43036606943b3875b14ed06965218a5703660cfc32e8655034a271453b8a750ec21bd453884b708c629ba0d2c33f0e360bb417182b505661d5c3b1876b07aa2a745358a6115322a3458f89cf10de06947869173145906ce19f82ed05c6344c3b3876b07aa0ad4159895514ba297c4e084710366254a4aac34514ce29a44e181b308e22552689c2b50566296c1a28a6494af18d45214a55856a0acc6898a53856a0acc1a1834714b1290e838865d05de0bb417187130c8e2fd45d48bf904e62e6c1308a5514862e3c12683d714a6018252ad0710c2e0bbc176826122ba09cc5218a571d5217543ec8a550e460a02529c3a914a53c4e7948f128f8300b410e87c0a0e318ac827506f856a0ae423b847f21fe2dba827c90717a541260a68ec0a04b13c47f54a038d862cba4ffca03142e27fc50a4a039406289c39b8a2094071cf45015013a58e3c627fbc71f14513f361c8829107b93d661ca87149e6b0e543a983dc9d3b1ad474e4e838c3e37ca635cc6b0d86319a32cc659087539d6361851515a1246e017891a9c5b1ccc3908ad88f0f0bec3c3491b9dde404c05e48e591b6237438e88d891c71ccc3908a2891c3122425c44c991c6132447284c711c1132626484cf123528ae3938a2a9bc7285c50c871d1435288e70687310e3a2892501c733144527fe3988de293fb27f4501846313fd2496322924692331a4c34b85a291c7249448c84d911c5383e34986950ed938365118a270e4a28aa6f1ca270e7a28626eec16524de056a6ecc6cb1dfd35261c78be29a07012403e4cbd8092099c03d40c993ba279424d89da817f032405f46a9863e4524880438b8d521fc47868e2b04c20e2a62ec02b0856387a3f6c43d0fd91ebe73f87af24e11f3e03087cf1bb21806300926897473e7c20c91c090cf10242808f350c120e7c28f8712901b16e420547cf80c22e8c62e802910ce37743e78e950f121e2c40e87b51d46376487c843d0a260404085880d1cee129423a804d0e6a3fd4195480d884a10ac1f4803d19791f3e6f18cbd007a1fa46398de3197a00f45d18c5d0052219c6ee8e950f163a8c681804d0f9e2032681c8671bba2e8c62e80291d2a1e2c7518de3197a352484585211a063824790832a9c13144436190de9bc735245d18c5d0052219c6ee80ff168e3bbc215804d0f1214847cc8411016a185c04f8d0321563c8474c8c73065616a493c4ba58d8622225d1c08900c12c8636186191351219e030886701123172433c06100be2e945d1808d10ce01342418519081637647a18b21232e056c0c49159136a1acc94292f890cf37642618061011a35240258f43239a43e465e80fb0226143474292851bc6219c19583db0df6))) (q (q (ReplayFast.packedGroup 6 0x1a3c34a84f11d3a21a4333856b130224f406d87810fc627dc1614981930227cc22c89f490d30814347886910861fbc06d85d5927611b44a145d1938217442a585a28ba317444e685d5138d17461a289cf0ba227222eac61706561f3c39982870fb63c5c2e48c730baa174c5484929936e26e42388928927f1c4c2ff8a1f127e11c4509464986220d7c1eb45578b62188c30645538aa619242ab4a459c624572450cf3d214d227e1a289d48ab3228444f44bf897e4b1c2ac4a43849a178251cc6af0dd910be375842e945b098434e828313f7072c920442f9e3210bc80949d18302070a074c24d01d1270e2d68f4a93172cb459787351601255e294917692ab401c31a895486670ccc1b94955a35640ca4a9c339241d156624284870ab125267dc80569207388c79248f1890a121c3a583e70866102419c857d0a9200841fb48a7966a2cdc39a8b06914b00fc3f0856d032a3f441f748a386e228743e748a191422af438e8aba91431ca43918ad6913f2b6c55f873515b10d5e01e843506ad19b60a98036860b0c14336489d88f21b0c80c42d98d060b62038c08500e1226e0a0898a90e71abc7c244f389e64462186c20304f20c32438c42d07cd01ee04590d502f2007c03d48478906462241fc04b10fa416c8a2818e90671b0c9308ba4905711e488947f182f204cc050905923251e5605081790266022c8d0477b828a424221bc48b081510be2048437085d1dc682d818e8daf1b5c4108cee8ec73d5c8ae46d78dae30843b18cf68ecf42344254763946e33d236bc6d719f2241c67a46d78dae33cc7b4878d0efa4574678474f8b5a3fa23a4c3c90edd1b5e3388cf68c4f16c431391e88d533ad44fd8ec08cfb10cc63a46718c862f3a2efcfb11d290756365911281d33c7c2b88439086203a480081d50bbe1b5c3324661a4e6199232ec26d042a18b411689d301020a9c00c802125790a8e03f80470546481411242ab85560dfc74481ee8bdb0e547f5439d87b245c41c7812c81c70e7407141ef8ce60d1c16141938cf646720b8c19301b605c20f4c67d22d903860d886a9220207a40f780e08b4b19f418b82da81e303c4876449988323b3224acdfb1de21772002c0051d290e2e212922e85030a041c58134850304d40d980291d2a3fbc5c78b9b039a198432e878d0f161df43da8ea30b4a12640458b7f0bda2dbc7258beb05022f94241840b0b5208ec194806123da413c2dd428181162dfc0d98fef171e169424a828117e244542128dde850312540458b7f021a0a047d68bf517f21c14309857f17a517b60458b7f0bee2fac2f6911517e20a045fa867100ea3a145e94671936a2f4a2fbc2b50572123c87f45ed884a39dc5f291c3147112667f78b8f0f1a1df424c85a584ba09b481c8bf48aab1afc7e545398052148674a878909a73e6424dc09f18b91256837847917d5118e0b389b2836706cc5a8838b821a2f3a0d9c09508c5065e0468414826b04d44108b8a826b04d45d4414d9f0e4b0c58b4135974e04d493a90f8826b2e9c17781d905c608cc086865d0caa0b8c1788411232e147c2908bad00ce1a8c5bb81110b4e169408085650afe2ed43768b211771043609a814d032e04320a6c10d0c8605341c581b308c7134c5e9438b821a190c1c58b8f0c822fe40a682810b7a185c24a8061078e118c1468499a1722f4a24ac02d050216ac24a929516a112560168e131b963af45cd804116de2d8c89d92f088c7197432a82b505660dc41b781510dd90ece28e81811f1d0e2e7f7810c856f16248e64281810e022c0d9c00716fd067e0438eb4832f18e45f8414da0e22fd409ac643021b043431b810d20e2185c0a68c05026a18fc6038bdb011a012c83a90b9106a300c12e8f79239a43e45b984810df62ff42ba843d0a0e17da09ac14d026a065c5ad82ed05e20bbc1718b87021a185c31f8c07075e067c5b38f4317fa14540808e02833f3bbc3c68f49008a20845ca414d832e04d408690710c2e197417782ed05c60bc4139814d0366103c046819f16ba2d145a182610c7e1c4c1ee8b5f075e46e456f8add0fb61c84423419f850204340d9808d05da41c417782730cba19842dd81351ed21e2c3da863f05da0bc420584830912063c4da8bd917c22dec0cf8b6c850304340d9808d20e205340cb81350c2e0a047aa838b0c7e302415b815487171b0c1c3c0291e950ade2a5865d0caa1bb417182ed07ba0ad4159832b06e23f8412a4281821a41c409a8bff170a3da43c68f490c7e46e460041b385da41c41778273032e04d430b90dd00fe020400c816703660adc5a6838717fe2e7c7b4878d1e763d24745854b05010e1e5cc9071029a04d408690710c2e00a47b48f4b0f1a45e4361877d00221a7431f8c08856f0bbc83890dd173241c409a8197021a0bb4177827300fe006430b865d056a0adc5ae8b4104c2110438c8b5912061bec31f8b5e856f0bbc86e82ed04e63da43c68f3b1e923a2c2a5828104c22f7a140c2b7056623c4141924104a906ce176907105de09cc08680810cba19842dd840b09120bc42418f79031d065e08690710cc2197417782ed05e2022413985bb00fe0204205801921b604940d98f6f032d06ce086808905da41c41778273010201fc00c90db024a1974331849509d23e440864135821a18dc838810d036604d45a48bb50112) (ReplayFast.packedGroup 6 0x289e5688acf0e6a2ada1d0c3a10d990d165688aa5068a2aba471cde311c628ac51346bd891a1af2453c1871779089e453822716661c8c5814af18d3247aa1a5ce930695275e4eb8af115f5275e4eb8347068a2bd24ebcae906862baa44fc9e5113e275a538c7050a461dd250dc1211d962cb43948b00942f285c3928a1a829b3e1c0a68ec9127e1cc458a434b9e8e0d2a319c6bb17c5189e3df8f990001188e5c58a708aab0e84857434b869618cc6c7434b8b6218cc63b86230aaa0d2c31386eb1bce176410e8b98869718cc63b80610aaa188c01685b11e4a159484486bf19aa3714160834b16e63462415c3270ba515563198c771c6a429c3c58ea30c4600b42d885651056346423f8554905716c43118f250d7e38d463b8e991c6e0b5c4154b998a963c8c6e24b978e3614b24e7c9cf0e76271a5c5ca8d0e462a3a5c3c04b21723f1404c45558bb215541f34b858dc21dca3b8c77100f92dee2a283f885530aa42cc876e8c9309442f0410585821922051c03b05a2052408280a2884f10a42134b7788fe438a324c64901752dce24483eb07ce006c25b907c96db006c3f44b6b8406099215cc031005e32c2067c2b905660bc417180ce8bdb17b43084b679e02477a5b1c17905612d8682a8eee96bf1c2c380853096bb419c2054b5ba022434a5acc0610f2e492c6a64b498e0a147c27e48778b62093443b4b458ae2290a5a1c21108b1177e7fd8e9b0bbd2d06971807e94871bac5214a138906284c28d86e30d322ac219ac137066a04b2590c42d1e3d2c7e00d90f0963716d484145f58b5e17d257cc3a117792b7e045907a94a314a45284adb890e102a56bc01b20f92b160b38a2e958318b45604a518aca18e413a828107a64b4452892931c452b0613686971f691a26344843a94bf0fa452f83ea957b1ce40d04abb815604c254dc4831ec6442a354c0870d512a660428a91862638ca00bc09f00b6073419480170f4221e24aac6df1c1e2552541d13325da123c0c4902e95030e2c9724a7f839608f253ecde11bc91e5e3cb806707561f3a53ac85b0c1d138e21884e30e9529be365803923820fac212854b201a4b92536c3df0ca24aaa535ce19119529a608980fd1281299e0528bc894cb4704212908e94c713f48e584f894c3098483f40b7858202da3cbc3a70f2d297e2b4855b1fa1297624792d31ee9296e7408eee94b3093488b4a57886615a45604403802a100c96f81e294ab0ca404f923694a7401408e485390a6482a528c6351ed5292611892b28cbb15b432e4a4790463e6405b46978d2e4a7250fcde50032021c037474da0521402151c3950e9a42ba120c24104da021c1514485890a10b48884a1389064252508c5c71c420792507c1670312434c36b476384c208743b1478f814a1e3a158c13323250abe15782b10ef11a163428ee8940b47344fbc57d01b10c4e042904885af38d42828e36817b12cc2588378816f02f400180b683e30c4c0f882d693eb10b425d48e9873e0842440c74711d11b367f58d170e2903361aa80cc8d170d1c36646698cd21a2a3a9c15f02ba01a41b8428b8516489a345c30b0d1622048c343d9872a0c743a983d888930ba4224436586ca43ca366c67303de2c6c3664073828201ca1bdc27b053d0cb6353837b06860cb24f9c4092141255e0a88956939b091c8b448478a36211a181c3031df105c61bf817093030e8c4c0493f8e5a24fa4e4c02f252d27061918ed489e70c7479a421584de085220fc41f09e501461ca92528003000402849b9820e496246acea911a926de0179278930b4b0480549819f0e4b0a49fc6172545157628d855c800f0644003493d805a3df2494c62b224d21a60de83dc901b0d6447f47fd8cf21aac37647ef80fe06b404141ef860207ba3f1c20b0b0d1d5e34482dc8d6b0c0482646498022077a0f9c48d101907ae0f581f30049175e1748f0a82d705ac1a083471409174e09b817b82f6430a2e8d0cf178115ae8d284a289e3470475b84250a9649842514471a536200a232ced708ca11c456240e7891e456a071c31b0722038c17e80e70a010e4e1c9839101010e162eb87fc853f0df41d8429d890612f20cac195053a0f0c14f87570d6a0e1497c83950d2a043422cd03701050a7e79983950eae345c389429d853e1d5c0ca8459049e0a7432384f11e66139c2f644f1832a1164127829d053e1d5c323839509e2409479944f18eae0a7c1ca83dd063a0b0c4ce429d872a1d5c14e829f072a1d5c16183dd063a103c2b58f3309e226722b5c7570bda345c7ac44598eae11642f68f330e2d116614f83950eae0b0c1ee831d08b213d4278840f133913d6858840a88b30a7c04c4385870a06b41ca829f0eae0f7417484590e2a13d479944598bf61c2c894818e870b0e543ab829d853a1c4a161c1b91d1d065614e8194855b036c3f7429d8d66081635a840a832b0a7c1ca87571e1243cc0dc81bd1d5a24fc14f87571e1243cc0dc88ff037a3ab40ca8205130a11bc57c420588e624ca0cac29f072a1d5c324829d1e1243cc0dc81ad0e2617fc2f1871507ae0bfc0de8ead074624a42e881950ba63ccc2788869127a283c22c8a10832b0e8c14f8757072a1924756829d1e1243cc0de81b907ae0bfc3898715035a23fc2ff85e312521744086825704a63ddc89581951e6607641028385055a)) (q (ReplayFast.packedGroup 6 0x1e343c587bf1d4607dc03081491df608740f08e27057603d47de80d28bb731dc0148f690f121e0c7cc8d8f19aa087407f80571c4e002490b40978b3a1f8c2d3400f9d1a025c00788488a13013404c8d5f0a1215b42ed8f430a5e143448f891d0b7e38d423c8c770052444a2edc1130bb614bc378c50d0202231a2edc56d007e0fbc28681011196231c46484b10b7e233a284c04d1abe02642ed8509092e14bc93f45db8bb61b967a18e348bb702640898e351abe335407e88cb0bb61b942df88cf096e22da372c6e51abd176e04c804d1abe335408986f107ce152c2ed87250b32143407e88c711721da413e88c28e4b1c9466a80fd08ce2332392c91708e62312378c113122a11a446546e598ee363c5158e268bb7322c6b98da30bb633a2358cc891b42339c2edc0fb1c4d154e4cd8473164d1086011842088ab2a8c4ab83cb252623c212dc52912ae096c566845508c22b0a22ac52912ae096c566846f08aa25d47698ac681a323cc068445f8afe117c43a454d8072242475b91c121f212562ad83df0d090d860428eb506262642196c04b104227dc1fb42dd80960fdc2be882100720362155c82101b1013672e8e59009a0aac16e83130ff10b7672c82ab1bea35b416e8e5b0c3604047a1811314d50aae6fa8c85065a20846ce803105ba396c30d85ab1e961afc155432d9bea32146b688211b3a429c16e878d1cb63cec30d8e8d0a963f8c671811301320b5607d88ca809b396419682d5009a3e0c6ce404d9cb239440168df5043a0c4c02686cb06c102ee05d879b09450b567288df51ada0b5402686cb074e153424a8d9c8a9b15b479c84250a26040491144958d96087401683619d6e152c90a8dce85ab37d41b08d9d05ba396c30d82d486c335b4728824b0cda14bc08081130a2625ba196ce5d065a0b7472d8e590b5637d430d8c851ed200a43c68f4b0efa1afc1558d9d007e38dc87c91cd07e2072c34e8dce85572fac10e8eb104ba38dc02591cd0b0605fe4da912f02fa05fc155432d86c2394472c8df5190a3da43c68f3b23b20184746854b0c361df47a4832d1b3a00fc04c88fb11ae0da45168dce865b39446fa8c851ed21e3479d863d0d921b048ec80611d1a16ac30d85e31e923eec02c8be917da3d9c2a68099043a011447d888d11ae0a0c1ac825d121642e41968f930fe639bc40c436185ba396a1a0c25511f50c3610b923885bb241c71b4289805e2efa124c243222d077613a828104861f842ed41218e360d2c506812103ba422414486fb04921bac16e850b1662269430e80ff19810b7638d88f513de0c6c1eb82f5021d092637d850b166218741408bab04910a260ee908906961c6c5068bf517ee339c28580ff04921bac37282891e3e109425b873c8513018416e8494849315947928e2323cd077638d8f4502420d2c38d8a0d03ba1bec598861d14363d1c3738c61168e33020eec34b1caa3d1c55641218a1609241b086e523da0184844834b0e3628342b285bd0242090c16e84950df62cc45948af306822cd44f7829705122a3c57381dd061a426c2a943418ebe3a4458382e50682203c57e44958e36339c6d080ff058225fc5798aed11ea1c94577412184920d8437291ed211209d4140834b0e361254030834b17ee339c2ed8acd1ffa04821b0c2750502159479285e123ce388c3498fed0a160a5c4c542498e363d144fc86fb06961c6c50685650e622ca44598aaf048e090c12480610d620a5c1b08a8f15e607746238d9b1af200a495446b18e3627bc583867922d61bc457986b106822bf2557c34b0e3627e424ac6fb092927e61a58e5513f2067c556c34b19121b9c5a38ce68e6336fc2f0824700c227e437d8b3116522cdc34c87310d8e0a5c59a8d9b151e45ac0ee8af293f309241a58e5519120d2c123824300c227e46d045db8ae22c842ed4aa58dce443c88a4a7b8ade176200bc02d002d28562589114941b37ec7788f248d331a6477b8b048bbf09842ef8fb28e7b1c6c50a873d141a064c49d4a2b81f63352514d1df200a4ba2511ca7b10f9286e72a861d1be5125624a8ad287233f341c88f9a840b37ec102871082af091c0ab41218e3612540908aa4942f4784313c4811a45005e1608481002e0ca443c87a50c4e1e8216ac7631b9d048616a916b06220482507c6c7222527e68538ea5259511ae232846a93e312c478f49ef8242286c4f787410e5e2cea4f7ca1b02422c443938b0c85b30bac57882d9217d1cf650b873d0e5628a2319c6330815253e8fb927690c749144fc45ed881217b23c3c181141d055e43181568843006c21046bd8e6e27c234cc73913dd03a64a780e88d0b1a6434246698e5219a233bc2ef0f0d10be2dc86bc84d718c413543038cee0c0a155ce0f1f51055e0ab842e85330c0415540e1853203823c3c2f90f0d1a6e34d8a22882f41d420b49eb8412184a344cb1f018a1a22226c18124ad108621080f1089911ae235896e92d725ac4f58edf1ad928260c48a5c84f31cdc13c496b92d635ca4f5c50f0a0e35aa4f4c1790255272e5988b2f0e462c024dfcaad00c109e639e8743162509de13c8a09139609dc4f54279937e09ec13c89c4937f26fc13e89e893f323fc8bf8ed09317262c4fc8b330e7e2c124fcc7390e6e1cc458149f18e861cac58b49ef8e3e1cdc583416b82d627bc4fc834313e1) (ReplayFast.packedGroup 6 0x22ca154c2a90a5926ee01e8f1089fb13f427f848b091a26ea20fc447083e27d254fce6d05052a3e4bd866912ed291e5238a9e815b208401c8909015929ae1ef8d89087515e6314804c829f053c2bc4a678082079a52fc085210d291e8218ab6945b156c06c4a2b82ba22da50bc101142d0b0e87a82c2940b097480d40ad815a00e45024317862e0bf250dc07d003226e250bc0ff1951179640a85e4939b062443e479d8c5a1e72154c247139a1b8431d82a91c2d23a6244813f14cd179623c85e5231920f6042925a8ee31c14314860c8d7312240a1907915ae12f2356c08b23a1017602e848121991a1634a88e889db18e471441f78b5a07da076c04b10fa1dc40778b7b01d9110e136804b107a26d2056d0a90072012c7a18eb72382473487c855b085a15143428443004a1ab435c84ed01591fbe01c910d0fdd28360a891ae8ae315c485349f9a3ee222a4dfd1150c7212c44df49f7927a3e049744773805a00ac65b44eda382050c908829d212213b400f83f48ae33a0497443bb8e061dca16cd2212229090e1dd82430ae2077416c8248939b158c8c886e106e926fe88a8f2523ee388a226d1a7089926ee77e8ab283ef11fc0fb42d38ae60b4a4dbceb51d76094a068c04b217226d4782817d0352034236ec3cb0dba0dd24cdc58907d5264608080ff193d0846839804b23ee09cc17382130421034601e80d084230fe44798210892323cc22384910255247689f84ca922f09a43194915884a445216dc37105ca0b6a485c9cd1c2e15bc80046bb8d721aea3f9c1010fe523262b788c88c672f8c35c863291eb15148e640a78862029a226c18100fa007c5e1848f08824b6c47f865b089923b62d7902d110523268008b5c818747340258039260a021c8e0806d0a8a030c43e48c5810e26ea165c425025d034e08382cb02924b3406982bf89da43e20fbc2bf03ed21d6847879b2045117e75b855b238221d422f81f30d0922ce52392e4857f0ca415f46bb8d76102a446c3db0de635a2438c48f2459215e2e485c50a9610147e583ec90a71e9c4ce4841a10239ca061c0c300491d9e12b846a8be71b143638dfe8ba3009432f81d68aa71b2c3b38fe888bb154c22e85f288ab1b0c77789b70f16101495043b987860ee417e42ab813e4592026c00f1bee013400780390556379a0d2c5d121a101360d2804d001e02646a6845518c10696007884100ce0694026443589360cb68088bc0834b3184014832d1be61b8c29484c1084a10d49438cc1034a341a196cc61168e330401e832d1bcd2106007804d108231844298d4d013211567b4878b0f6a11546f3485398c200a43e78f690f123e646f388211e8635ec87c8cc111e603fc16090d524fa02ca420cc610f9e37cc23c85050d61203e07292508ff31ddc1ca876c8fe703fc65347ef8096437492d924f1c491966326865885bb43e492e89b483c34184420400f801e078416e8e3885573adc2ad82aa83c3003c026882103c238e46cf8d6f190e00c474a878b0f6a026422ad1c310f90786007804d1cc220843f78e531c7214a46438d9f006208747a1845519ca01841608e950f1a1e243df8f9903c2448408247ef9c72321c6cf821d08f214145a38ce5007a43e48e683f1039639ec2a591d507d91f8e82f849a8ed3035c87c473d96b6126a398c40d1022214a06bc8f310ae035a392cd9b05823382358d13103ed17ce22d89a682ff0dbc4df400f82fe0b7400745ef8442248c2a6400f82fe3e0c007414788f21414365849c801f05fc0268147001d137e24d879b21a1051e1108d8f09be051c8d6831304a5137e71a8cd501fe10ac282831300c21b2c1608a470949003e0bf804d1b1e003c01c8bd317ae297c71d84038c360d063b18dc4801f363c71a852f06824704218843908f23adc2a5800f1c7a2f4c5eb8e3b0e96393c38086af0c1a162c3b643419c6a044c6af85050202231c4b780691275003e206800e85af00b407d8e77104e208c3df8f990be5003e30d821d005a100c007417f904205fa12dc4791bbd05fe1a082d7009a17bc5a88c4719162d5410e817f190623c412d861b09bd05fe23c850502fe137e4838c8882ff2d4430d85ab21f24734025843d0aea160c26f88450fb2171414186bf04ba05fa26fc40d102a205c26f8e6d18e117be1a082d7009a17bc7a18f690f123e643c687591e7600a48fb90f9120e49d447988f121aa1ac47318da119ce34a44ab80ff013e46f403046b1a3ee23c420591cd0afa15d40258e8d18e2152c12e88711e0a44bc6c545ef9ed21e2c7518785102a1e343ac87bf1e7600a487c91cd120e10f447985750bde39546d08479168e141410e8ce703ee00f403083f10292072c0f181df0a960aec42b83ec8bdf012c30d840d0b5618f463885ef0d7e097437c89b5170e1fbc8978167142e1dcc7a284de86830b5c02683410132311c61b821d0a1a0404358852f1e86044c12a88ba8d63231c47685dba08e452a1a0c0990d623d0c1a08b2505723a543c68f3b0226176c6b8854b0a1a04041f388c7096622da1a0c61b06811ac604c852f120e3da43c286b10f163a8c6d08d711caa14340808e1b123e16fc71346b180b2186c358891f0a1a35aa358c61b0b5622348c645db9d1a1ac46b842d790420b5a284c32706e50b5e284804d0bb63d0c01e8c771b1e38d416b8f6908f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7b4878d1e7647640018dd0800301842b88001057202dc6d08c891cbe339c3b98dcb0d9602ec69442b99532320a05bc061016e31846bd8cc11bee372c01686cb0176341a05bca9900c2321c6238c1723b203fc21588491f3202da000c061000220f46d08ad719cd000615c8df31b3633843928e95043a03fc3c687890f7e1e0c7cc800100ad20f615c80611d2a1e3479d883d23b235ec56b8cc0907b339456b8d9e8ae301842b88923190e311c6448c8318c247644228ea9158d15c6030805f007a15c46fc8e551cbe3da4365878d0f0a1e2c79d8ea31c76215c007908b203634a412e92811ba515c602f85711ca637cc6cd861b043a3ac412e8e352036034487c457180523a543c68f3b107a35ec6fb912d254e185c026908b1a0e15c46db483d80523a543c68f3b23b21fc66cf8f671ba10416749810485571fc45c3400384c24594001928a820b01841558df91caa36840828c891b96248c6948ce7013e126c3c88e7f226e374a082c21d214e1e343c487bf1f321b9c673842b02090aae0308dbf0556366c6238d7b1b96248c67e8cb1013e45946bc42ab855638d4155883d00c231dc6e58dc51a324ba43e58f990936335241ec2ab0fdb248c63b43f98aca18d47ea8d111e490aae03087ed1b36311c6bd8dcb124633f465882ab07f11fb603087ed1906372c88689231a4639446708e791b991fb602580610fda1b9c6e1910d010a384c01c883d2171370e0e6802d18c2305c10e915d0582472241ed05b04211fb66e18c5507f3012c6e5910d010a20f46808dcf10fa0fe465d840d0a0a059c3f64dc3924631526dfc0611b7e377c6e190a70f1a1df48ae8de69bbf366c6bd82611b0e00a47b4928b1b3a1e343c48cfd21161df47cc8cb10d3a03fc7f34dc380c2012c2d790a70f1a15c43be915d1106341c12e8fc49b7f01846bc8db7214e08743c687890f7e3e6488a86e7084a041465d4d89810e43626c3c029081a11e47ff8e95002a3d4a493c8d706da249a6b4c06102ca0e9c4698fd3116d24a607d83af1c05155e2bf89290aad132e84084ca9a93270c6e24d138d86145477f4cf99c7230a46f34cf78a0e2cba67ac40718a933ce1948dd099e34b3c20347978de60f6c3cb832b0d86187c7e08b048f7320a43dc920699df280402b4ca98d8638f264fc3db0de6282a1fbcdf71ade01841d38e5307ee3982610c3a70d960d2236ac0610de60f6c6108d6888ab187c22a43bb8daa0eea63ac8211b4131768458d2898b33d0c67240bb885602ea616c42b028d30a630b861f009915e638d857898431b143658e56981f006c24a4c09805237cc6918ce11ed203fc04f87890f063e6402b80b5043a10948288d9a980f3c5c76d8c54980b335429c8d1898071e448288c01884a2bf25b0c42b16c12ffe329929e97fb309c641879b182d2fb65a38cd497d728bc7394be99e86338a553caa717bd11c6361851108e12d7e0a490c68c2b3e7401e8b7307d616e45af861497c303fc6554bdf8912102a5edc6250b623b0c1b685d890d3091c49642b385660ad417182ed10d20dca5ecce931b4129ee8878a7b08752f3e289915315021ec25e4c65114d52c661b188ba95033eac3658a8116312efe1a78d48977b08740f3468b8856144c07e90eb12363bbc11d847d0f1607643da8ea3207e068434584a4977314bc16688c6976b208412a4bad874e49225d4d07f00223e925d3c50d0a2e39725d0cf2723812e7e4258b999d464b9a0fbcdd303ee34a2459c51319aa22cc6c74b8b8b7216dc79383ee96e700f45b94b7b805a00ac6074b7387d6370c1f44abd957a171a5aec489081616dc57a83e8883b006c20e4b5b8ca241a2577d1f715dd08ee6cf8ce5005e03f42898eef21d61e343c4878b1ba2101423b877d1f321ed40e68fa5033a407c11d4b3b83963cb2474cfa50136125c2898165033a0d648d9435786ae23a2472c8e5081e238a32cc1010a26380a20ec3eb07d2156c2b48659087610749484b379f6e102a466c8cd1342103c4d3449587d212541f5423d802208f40984a6f8a2629ba59ac96f12f214dc3b08974966730a428f8c2c966338e46e281f71a312ca6671849b1a492c9e6ce915d1b9d003e30b8ef5001d1e6e215879a955f045424d8aae910f476436588869643367c8ae8dd0960f32c424d8cfc889b273422647318c361cc2412c0a310492bf60158e1e82ef00c40bb4243968a090a1c8c291072125562948954801f09d400741218986048243bc62510ed19de173867695f7466c1a546258c4a0d2a082c02f02092bd62198fd095e716ac62c49558c6a2552344c41d0d112486877892083fb144411341f983f23cc40fe45538a0a154a578c42b0a221b0c3cd4493a1a2207c4118af120b90cd6249833495e33e6400980b495df00f41f584e307d122862d5861911411e6e23f849b0f361272573c3d10b8115be2b784391fa91dd63ba8f070eed2b5e21590a70f123e6407f80b7816e0182568c0ff16d126fe35f923e92cf00c48de434392f225a41a18966926303f449846e98a4a1ba20d9c1b3137d190e3219196958f457462a4ac39f06366a557cc9d24ce32ea049c64501252236913813087ef1b1c446401d87ee00741fa45f38f9e17cc03349f5891227d2556c42b25c902ee160847f013e02ea4fac14309791d360c4874d260122ce21582c101fa) (ReplayFast.packedGroup 6 0x357c0258d3f11aa298459d86d6818b031437380a518c215346f340c581a2035c06241059f02457206bc1011e8e02646b440d1818a02947a38061074e144c5a88b550132454c2b7890f0f623eac2b283f921263f52062c0a5017f3d1c61b40a580c2029405f80c51a9a37dc66085130d962d82062c061018a144c1d38f690f1a1e2c79d87b51b76339c8ec8ce4818b35c465181991add02fe03080bf1a9a37dc01e85131ed237643c5854b1d46128205fc0611ed21e343c58f3b0f6a454c05dcd7123b235ba052c05f0dce0594051c099022622dc04ec10101fe328a001cde724be0672000c001000602741898c82813b37cc72a809d0146394c2d58f690f1a1d643be8e35239a37342ba826104721a746388327001639442e98c08814737347b38e931b3502766f986e70013394c7b4803d0f1a1df472a8dcd04c2480416880a0800700040018009006202741898c60813b0c4c644861b10420272050c2610c363cec7a4877d1d1a0a0c34e854b13f502761898c470ec63152018c313190d00260018001001200c2038c47f193900c6410803080c700a4693852119c900c60188cc108562d1c7778df50f123e6424d8afd0456341a018c029006236846738f69043a03fc2158e14806300c40bc87f100c6097413089b51b89018e7b4878d1e763a343c48f990eb23d242d580290c363d2c36186c10d920a148b08283043608740a78b8d172232c42f88c7108562bf41c0868d013a2212018cc0500be00c46938cfd193a186c10e8b471d62281469240318052017c74a87850f1220547cc849b160e339410e861b1d62097480d8031165100260a4800905a200f40388dd31c76012c0318c5d0141018e72f8f690f1a1df42d6803d00be018a038c009014600f40388135175602ec0bc8453014a0ac41988107168502ee0388df7029200246db85ab00520b4401e805f1a0e3a543c6877d1bce018e02580a1203609740318eaa8143035c1fa40718012028c01e80711efe05e42299133014a0ac4198810716862e746c38bee80e300a40a4800905a20164050847f1d2a01c43c687850f163eec79d877d1cfe3a8c05d8e390b5618f470488191b8a1afc71e83fd0796142205dc0151c7229846e240a18052349c68085ab0c363da413085df1e961e341d186bf0efa428c1b94071a3ee012c014814900120b4401e805f1d2a1e3479d8f490ed2406c12e80710c363a3431e8eaf050a152c35f82170746460c199882480e300a474a878d0efa374434e80638016072c01280291d2a1e2c75187890f0615b479c8689084a085c847846f00ad00260048da11bf2087472f8f691c761e343be805f00c6406c12e922b1ba5018e025800f1d5e0fd412e80d0801300a40a4805f001235ec6fb85ab1ed205dc3c680671e761df41e582551b6e48ac89c832716c60dd468386bf08fe171444a85eb1081002601e805f1ed21e343be80631efe05e489982b106622c9c6c380091b89018e7b4878b1d461e343be8f3b00c637148ae8d8e80c7017c12a803d0292012c8fb8909239a43e42a285830afa03c41f880250772029c80d922706de1b741ba80c5017e3f2435f84650c7a437c6934031881a141416e40038002000c749807118c232246238031182e31548ae87cb1f32126c63b8c2702f204dc5c390730fd243e400d91a7092100c60388c61188e322462a803d043a00b48ae87cb0f7a3bec6de4003800637e45ec8029043a429c3c487831f321b9c67380ff085640ec0f340039d2600040018d7b00621b9c66080ff085614e46838db709263bbc6fa878d0ba61df4979400984222e1a001c0010dce3da43c687890efa3e64001915d1b0e4534583882b1b39000e7b487891f321e0c6bc8cbb043a03fc21581e700122bf2000c061020a00040018e531caa37cc0318c831b96248c6918ce1013e373413092811805018e6f98e5500c23da43c687891e761df47cc8e8d0a9638d40318ce11e72109457e801114c23732031c05f007e39540318d2302f202941589229170d018e6f992671b99000e0308003014237e46448e5f1b96021469487ef00c602de2038dd28143000c05080b718c202143f78de6816f018405b806123b2212c7518fbf10923e643c18845102e3aa430d86cb032202ec6e5817916a62d3c60b80ff085600ac5568c2d15fa128c2818511190a026c004809d07f611dc07381310df20c9c0ff8cef069102ee5578c9d08562bf468080110d3902de6728c871b96349c04f91651ba102860308923190e2d445aa8c610b56186c05b8c270142422c23b9035190a10942a940b79246318403091d9108a235462a400380c2017c0018e5f0d963da401f87890f163e6475180bb19ce10ac5a3849b15fa128c72d8e3b1a52026c23b8181016e406a05dcf690f163a8c3658bf517ee02ec69480a108ee3f2c81a40bb9ed21e1473f878d0efa33c46e9400380c2000c05d8cc11bee10ac77786cb0f121e2c5a38b611f323a8c6fa850309362bf425181811a0e026c23b903101cd02ee00180bb00c106662d586cb0c36066205dc05f1ed21e343c48f3b1f324764672803f08562d1c24d8afd1cb238e4693809b0302406c24780b79c4a2232001c061000637dc0148e95225a1e1430b8619009a422c68388d51b6d000e0308f690f1a3cec8ec8e3900c23da43c68f3b23b2017c00182ab1a4d)) (q (ReplayFast.packedGroup 6 0x1cc6ae80bf18ee2fb471b40038116028c1e380bb02f204dc05f80028177028c004808b0176305c613847f013e126c3c88e7f0236059c43e8c76817702ec04586ad04d22f0c12383c7011609d414080c50a722dc427640c584ea0a045b284ec8177022c062816710fa371471d8e37005202ec66a40c5a3c2031407480d319ce069469440e9a3c2338c594832d1a49034e2d78029081a02ec0148beb1939031665d84351a01028e00480731aba02fc0518c76817f022c356908704d2007c22640a39aba37140148e950f1a1df45f68e5b02f2022c47691ef1b3901ce004806102c601cc60b8c27013e126c3c88e7f226e3152039c08b00e61ab40c08bc304ba070428185230052028c9458c9d1a561b1c5b040a3997634046ea86c70f3501ce0398f931b8a028c67380b7968e396a051c91d193a2d1c692407381162f3443e90b902ce097401480a323c200a403980b7193a340405dc42b01fe124a05bc40d123a069465d4009811609d414086e700120f1c05b8d5d02f20ac41988cbd17ae471a05bc6e7001200f413a8281014a1fb40a483c7015e022c0c88275050202dc356818117862b7c33b89b904d2148c17e8bfb17ee2fcc30c86c30b560e1a05bcf931c76478471b8d191c7216ac01482750a0a37145e88bd510823a545bb8015112e226444a878d0f0a10a4296823f0f7e1df45198a2f0e36363c755820d02de28040ef40a5811638bc069887c80131e5404580090d5a06045e68bc30cee09741348c7700c200a40518275050202946938b71225a0bf408b8619079a071c2918d2a814b4a2c6e2400980c200246438c89184e32142068cf480130184045802900123e4c0528e5f016e34a2052cdc5123a3462004d1e110fa42e40b3825d00e60024051cd292516374a039cdcf25163492004c40d0a0a00240ea8d26801324746e885ab17d5000e15481c48003000400180091be639540398e530c3637343b18ac280e73d1c00440539b9a1d8c6cd40099ad6002467080fd0226028a004c0091be6320c72a80990dce394c7b4803d0f1a3cec746854b1c6a273443e90f9030a3b641f640099ad6320c6f98e550202014c0048c831be62f9c0748d9b1ece3732029c09900c205841d388b71fbe234a001c001014a01cc05d8d4d0a26014c660842b01fa000c02d8d070282044c0a7893a80b700ac43a4053814a00f40298d07027a000c01b82111bcd014e01e8d4d0a26016c00181531b6e00dc0808d7b039a00b46f3804b239a47040bb8545084a0094065908f0136223c40f80530ef102ee00080bb00e6029408980bf0a2604040a3813b018a05047c4810b19ce368410e842b0332053e49b852f16b63a62085c1010226186c49d89410a6e14bc3b587610eaa1d942618935128a251c3348942818b02ec05f85130216339c694842b0189042e0528073017602fc0a3861b0226040409d8513029e092c085414f92de25d459a85370a5e1dac3aa876509862a3c4b4413b8132053c09d8ff101ae22ea0a3c1010226051c672814f0d16321a05fc0a50176044c05f854d1abd02fe65180ff186e02645a388bb116e035c6b640bb80e6029405d80bf02a600dc0fb8d8d001e086c71d83411b1d086e01e8211809623d479641ff8c361d8a0fbc10b1b42040410e8e3b02ef012c8e08eb7239a15142c680cb1255042e0858e390806363a085c1010a2605dc30d81ff171a2e4467e8d7908fe07dc13087b10fb6206c8b0911f0216067414183a502d2086c3c091c109e243e443784250d9210f48c7847483ff186c10e87631a0207dc3d887db153e06720fbcfab1e2e423c1c58e8c833324ec2ed89c682ef367c6938dd122ba1f347518a64817f0264039803d014a02ec28980bf05a205dc6438c8918aa31dc08080a110fa1edc83641778a2605dc0808fa702ce21f471d41778a2604047b4878d0f161ed40ce816710fa38e40508dc4817f02640bb80bf191105de04c80730a2605dc6438c470c36040410e8c7710fa42e40b3825d033a1f7c1414177813202fe08085131ed21e243c587830f6a06740b3887d00fa363c0208bbc817735c46b7861b007a02ec0a98d3f006e1d8c69940bb8c3630dc04c8f690f1a02ec69982d1014234fa05dc21d1d62097485c8d5e80e702ec6a680bf198210ac28980a5000600e40398d07018b11fc3f140bf817602941f980039a9a3184289809902023da43c587b5000502ee37380c5022602ec08081771e8e322404c8c55029e09840c48441017e22f20bbc6e7017604040898f470275053e04c8a2a827702645dc40d786b211040ae40d19b8a3d9c6c740c58176017c37381130202028e04c80a3177247740ae40bf9a06489a05dc0bf0dce328c7778b470f0a35b473f878700be026443e8d5e814b029405d8c61018a35346fc8df70b5629bc03040bb818a029403080d10176144c06b8061020204ec0a3c54d1c7104ee1d385131502402206bcc871912305c8ec83d1155902ee6b88d6f0176328c30d8845109610ac73f88171d46221c0a38aad07f611fc6b685030dae1e1c07386f903fe09744da8d5e81a3018405280c501a2144c06b8f830a26018412991ad0276053c0fb8e5e829f144c0a787b122a5053e74d8a811641035e6438c8923b216ac30d884b1e9e3efc7518c851842438419392ed184d034601e8061017621147548d711ade) (ReplayFast.packedGroup 6 0xcce630860118bd0cb61738b40861b0b4c6604307a3ee488216ec39f0d990b4e6588cbb0ec6339a15cd181067a0e6404142b1a14a1c64155c39f01010aa662992c4851f29e43908a76806700cc10e80fb0abe38fa142d1970a32165c4ae4247a11e3b8c72540138d0228e2006c013001a493211fc57b0ee108f60e58dcc8477095c0fc4235a3ee2f5a118c4970001047e2d6874f08fe047a115c5bd1851046e00984010235072e7b4878d0efa41fc0e58f3b1d163abc2a5830c84373e643d9911e82a70cf40a9421181d617447cf41f78dc646a491e818e83eb120c205909f0a02146c30480d30e2507563d786b6838f144c07e8033038310ac43a41a58df6103428792ac833316b40e68a1080133da43c587b5001105de6b680071cb505be1e88eda80071b0c001416b927209b431888fd01020a9c1189052800b1e943d1877d0f1600148624161869600020a9c753230605ac030414f932a119c23489a6829318fc35085a681d303a420541478c32200209eccc1150a32c209dc61d152d042e0c88497065614543cb40f595ce41da074c9f309f2034e2468d16818b18743b140bb903e21142e09121113902e62d586190c1d029671191e880b726ac6b940038a222d82000c001000638d40618e351caa09d4140804b00b6338407f80a51aba044c6b580071ca602e403080c5048e35ac29782cd12dd02e66418d5d1ad6338407f804b067e05947b4892d0f16475c51187b51ca2059c93840a580b633846418e551a46029472980071ad6022c5e6887d08c63942052c05b1a46338407f80a502ba044c6e680b910d2018205cc33f065241ac49940a5813e022c5e6887d217239440b3825d207a1e943d0877d1f322bf42128f1f2401016e72a805b1aba029202dce5500b602966b580070dce394a02dcd231caa09d4140808b179a029443e90b91ca201846e6816704ba120419485af21ae0472001c00100062314061805b0172372c6af9305113601844598e3881730004001805b0172064435440b98002000c02d80c3118a357c18980611c721b2c68c847f19aa10ac04f84a3104602de7cc8afc80b7030c462808722a2021c03580611246357c2898b308023397c6e88d271b3e11fc1948a5325d1000e000800300b6009400880a79abe028e71d80071c71009661b8c87000e3222008c04b0002016c001801102260094289810100523da43c687890f161df47cc87b5033a059c51189b5051e097405180a7000e339c5d48dd2814f144c72f8ce50476374421590eb1f4a02e42d784770479028e0ae892c804b000400180110226016402d8d71194635bc07f85ab004a028c0c4852f1ada141423c90d1081a224c66740a39ade009408a80ff085600a40258275144621f414a89b5051e34fc14889510926252c4b48975060e0dfc30c83b50bd205ca012c5390dad0046025805b0022144c7b4865902021e343c583a30efa1ed40ce8167144626d4147825d004a028c72f8dd3246a1e3a051c0071ba21e3c2d7927a804b3da43c58ea30f1a1df40128061014e397c6948dd321be16b491586bf01463682053c0071a4e374486f85af0d7e028c81c8d9e814707d453f8686804b00a40128007014634a2012cd2725163742008c05b000635c46b7801100961e3c0e5802525da0c9c8158d3e804b00a42978d6d0a0a11e420681d500c204f469f8899108100466b7803d00521b5c23f8f690f1a1e143c58f3b0efa3a8c7048d73016e029c05d8061079200444da80d31a7e09742819113245608d435f8d33064e1a1a008c3c91cfe11fc01e8d6f0b5600a40258167145e336408d8327013600440128d3f20fe17ac7a586bf0d0e23d2069c3c923ee012c13a828114460a544da828f1a7e0eec12e82d3245634ca05dc5ab0d963d6a05bcd6f1ed21e1436b847f0b5614bc6b68505081a2b140148d6f144634fc456884081473a5475290e080b7000c02d80a318ee357c080851300523da43c4878b1f321ed4751819d02ce02dc66a842b168e43ac7d284a51c6e11dc04d86bf1eea23a431c867e816f357c7b48bd70f163a8c2898275050215bc09784250862127c80088368147016c00182750502012c37380a3186e305c0808513085602dc05d80c5a60609a406240bb9912044c2978c8513260f7c05d90a5134a1bec645863b0dc246c205dcc8510fa0a544da812104d20a446458719170902de089804b02ca24ec49b852f07be062498187f510e1028e37380a30202144c001811300b609d41408f690f161ed40ce8167144626d413480b70176031606292fd0a6d031658d91f72602039c21f890b0e2502ee297896e816f059449640a38dce012c02d80031ae2328c014842b01fe34fc2d784931ada0624981828f04ba3bbc48d878d05761df46ed88831a65016e373805b180a31da02dc0030dce05740518c37182e040461385130856016a051c1130146144c7b481010f161ed40ce8167144624b2051c6d70a72328a039c101177100262898e408007022c004800300e60f1c0518d5d026e2e247f880f518ee33546e280b7085600a42498e368147028c3568bcd04ba31dc66a842b0052371429c8d271d2a1e343c4877d1f3241fc0088afc8147028c60b8c2709be3212051c0a319aa38dc868882309a63462051c029011621f40b380e9168e339c6728c9d0b5610345f540738012))) (q (q (ReplayFast.packedGroup 6 0xefc0e28fa11a2a060c342811704762a1c0498645251a02fc0b1423b811a05ee8e881811a06018c139403f82e605ec20c81810a46495401f830309063e5c4238f8f0fc23b1c205870305e22f344848665060e15cc2a3823a85e310640758efd05e2011c330430380c600020bdc1810a46018c01f8f1f0002120c7c783ef08161c0c550417380c60604291909f03da05ec0b9908683db148c0c0909f00c62494000417b8a46060427f8709213e018c8a791d102e70234000406380c63d1c6ad836080c705ec0b9804b003e356c0f68303082e018c1aa81bb091e27a40db90bd0899018e0bd8303082e0d2c0f6817300960a047c5806317c90d560c092551ab60c0c20b817b03da05cc023804b003e0dd427e870b0e1e0dc40ddc34b1c6a018c6fb8c6100ce000c660406380c606ec60b8c2715e2322a0ddc02903760d546e243758606100a1b8c48f25b50c0e0b98047009606047b8407197fa00a4889843500e108f61a5830283db07b411e840b0696356c8fe8fc702e600641b88c8716a231846458c550c3e2e2c2a5856d0f82311a1b8c173003205ec0f6834b047a47f42058fc700520dc45c5856d08050dc61408b9b17e22f945fc83558c3e072a11ec1f302e6006411e8b5516a2122c048423d82f6122c0f9817300320d5411e8be717ca02421aac48b21162dbc5b88090847b0d2c24581f302e6006411e8bf317e2024211ec0291d2a1e2c751848b03e605cc00c8181047a0d541b880911c122fe21b8ce0917f50d562918e1c847b05cc023804b1f3d07b67958416839716b493c417b89b61474409848302e6011c02581811f3e3bf43298a0d1dd612e20b9c18124ca3dcc0bd812f02e505ee0f99087011a05cc212803d1e9a422c52f81cb0a0607b4793817b07d507b65aa8b7117ce00a45bb417b82f6421c0468a5f0ac2100a0e5c173086200f47a681f3030249543a58fd902e505ee0b9803d1e9a07cc0c08f5f0a461c14245925509fe05ec79383eb0a8214f40788ecc82f71d2c7ea4173a10e06040f9926504ba487452f8d5b02e60ae40bd81cb1ebe148c382840909fe3b9c0f6875b0c1a162c1f341ed82f606046ad8a5f210e4874932825d03e602340b982b90396148c38284ff13820d2c0f681b51e3907b629189d10796018412b81e9113d072e046834b1f9207ac0f6825504ae072c0de81b706e5072e046834b037600fc7e4823d06e606c41b8835501fe330465d8c1719ca187c0e543719ca6320c6f98dcd1d06072a1aac51113460c0e361806380c6321a11ec31d03fb1e9c82841ed83da06d418e837707ad07b650e837100c107ae33c86ec82f7421c046834b02f607ac5ff910f03da06f40dc912b08d507b66ad8a5f210e02340b981eb02f607cc1a586ed0d0619543268bff221e1afc15c81ed0a062ff40148e950f163a8c21b8e85086907b604681ed156609520f6c1ed02fd07ae0bd9087011a297c0c08d5b06963d7c291848b221e07ac3148a7083db06c423541eb879606e43b3417b82f6148c38286290ed905ee0b99087011a297c0bd81bb9cae33a464585391a5505ee843926502f606f40da89ff0c06238a0bdd087011a297c0b981f30572356c1a5926504ba05ec30b86030ab2095412b803f0ada06ec1b981b703fa394c641823d1be506ee01f81ed03d61a241f7417ba10e023452f81731ab60d2c0bd825702c6278c4f0873f13b105ee0f981730572421c0bd8375036e289c13c8ab90e822b520bdd265029a182c843808d14be05cc0f982b91ab60d2c12e82550ada167c10b81ed06e606dc4c582790a22320c7578df282e707cc843926504de060490e85f7091e4b6c05491fd02e606d41dc8be302f505ce24791fd0bee49940c0921d03e64b6c0549057156a421c0468a5f1ab60d2c0b981b71a2a13ec30591cd01d505ce17f848f25b602ac011801b01520454261817b17c605cc12a83550ae626c20b9c33f032227644d7837f02e61eac3d687e7101642cc1bc86ed0d06443c33c89d513b6278c1818741125a06ec4ee437993b20de44f28fc90e6a278a21bcc9d21be338221acb611c69100e4838d5b0696379c71c8c771c7a363c7b480290c3e08743c687890f163ac479d87831d460974932804100ae03fc2348cd508e21b921fecca91c710d461c783510c650fee0808be081430284724410b81123adc42685971e35028672e867100ce042c6ba88211b5e028467683f9146e32521fcc21d01f600ac853878d0f121efc3c18f9900ae00cc0058425233e078a085ce491cba02347bc83fb1cc902867248e5d014202341fc40a181423d0c73240a180963a1472e83fd011232546ba8f690f1a39a40858daf1d260282085c3fd1cba023c0338089192a39a47b38dd6814300ec79d8e5d011e019c73391d902160b440508dd687fb0fe472e43fb80963974046883510fa34b40b3873d19da0fe601e91cd13361052147c28f0e761cbc54e43f3904200d601a8a6a87e3102c21b848d0e950f46204886701a614020eac16d03a90eee0c880af14d10ed62d68b9f10050e960d38f94870f142c42a418d831a47ea1c0ca0908910dbe0a2863286af123c0c48b48806b3aec01a8095109d0d06044915485571c4c0c682aa823f0ca408f433d986631842de86e906ae019c4c881130a2e2ed4199cc6112de0ccc2078c5f12ea012c30c8e8518d1) (ReplayFast.packedGroup 6 0x24ec45b823902ce012c4da851f081e47341fa89410fa21394275840b128e181c396806704fa24ac4968e6b0b1a164c66581168523144c01f8029020219647b4811304721e2c45b893b0f6a3a8c28f840f12820a4465f903f19bd0a46289842b0382129439c8d2081d7038c289805f007e062424780910126102c05f85a9087a040400486591ed20dfc3c687890f161df43c18f99103a3a8c0ef80eb25de04c40b28327067e0a44215891b08ea12945e2873500661ad2148ccdd197e42ec65c41df812602440ef848f0bee062420e813081c7038c0488093017e123c2fb8189181e04c40ef8de91c86371c4108f671b21077e0c491cd136a160c91340e380be00fc0ae80e301fa077c11cc08f204d077e0ef80e301fa00fc02f815d022622dc6f48ff500960fd44838067087e380428b893b081e13ac4a089470c321c7c6ff8aa51289077e01f811301c6017c0ae80fd10423fd411c8e4503be364211cc82101fa22dc48383f91b4e36a428b861d1276103c1dd40e3807e017c0ae8113020222dc0478cc310423fd465981df19d502fe247840b03124c0428083d10a3e0e6c6ac4093807e02fc0718093120e08e40c4848f04e2102c1e880eb026218cc76292ef0202044c1ac83510616131430385fd098625d44a5897912e625a44bd838d0d4a1ce433485e712ee09f477389510b320f9a11cc09304ba02fc0718357203a02442478189007e102c2d485fd07a221340758c3502620c9c7b4878d1e761df411c8d3b1a8e35044018d4281270624041801f25de02fc0408089008e00644da80e3007e0a440b2809315050a468ff81890106007c977848f1eca17dc762833106b2116417f8291017e123c20581890a0218140409301081e00fc08985a923fe020c00f92ef06a202240208019136a0d5c80e85e301220d7461a805900523da43c6878507d63cec157854b13221fcc5f0861f0b850d7608989b506ba04044ba896312d209ec62f435d822601640148f690f0a0404157c96d112225d44a5897312c625a434880df055e081c13d87d4852306240418047003226d404940e798c6019c635851510f5038e24785f7031214648ac90a926023dec26285b723fe0dbc03140bf8122123c0c48f650bee00fc0718aa701ce09bc04c84411fe2051405f426f80724864908835b22bd039e0c4803f1f1a378404140e3807e123c0c4874d01c6241c07592ef0262050431982f51745038e048803f03123e34247874d1eca17dc48380eb25de04c4071826f0a6e039c40680991c6a23e4288805a84df00fc350905701322f0a071c03f012206247c6848f0e9a241c07592ef02620c2c13782711eca17dc14880e70a6e18a43b780e314ba0f54188838102ca3bf401e80d486170d747d74291807e123c0488189098a3e32048c09106e2011c025803f0522123c000874d1dfa4492148c189011e02040488371008e0064247801f0262012c20586bb0126219a095cca319ca001c6734091891e06247b285f7052204ac861801b01561aec04842918c860e7c98191d704d24afc148814500c2347424781891eca17dc319830b0262006c41083eb07d21d5c2ad817b14390e7e24781891eca17dc00f80190096011c977813116ba1aec8548145091e062447f80e70a0212cc7cf83ef0cbe0de62b285ba86e34c0c95f826d011e0002184d0b902ce097452a42e19d2a3b9472541dfa23e3b9485341db8ac613220e0c5130381073e366814c81ef1b242a785c681bb00a474a878b0f6a1e243c1878d0f7e03dc0218057043e0ec4404880705c2144c0ce80dd039e1b0423e9112839f016474a878507c6073c2139102839f0164200847b0ef2073c0ed88390d923bfa021c00b0086087c18081de8087010c1d840f7861203dc7434133811a0dc47e781790266286c6684377a352051436c84850156418437b43759fc20954496437196c620d40bc91da86c30bac17d823325810d5630f9208861f193c96c430b83122aea181c15d05e3044c080893a85531464822836d08d509264c3893b119a26941ed83670e3a268a11dc2e905ea0be427a8a6283db0b9c18c89848307062407388ff10e106064f8824882ff2f7c2428e2311920fba0bdc6af1d41039622e9195029d02fe3198187072e0202031c4831ec63fcc20c8d8a80a3109404f8afc807f1f24028803f00c60c0c24184db08161acc38982f52316006402580939dfa0fa2028c0630766000201fc051050209d4176803f00c605ec046808517ea2e3c5cd8f6716a1014604980bf00c6000424181830a4606047c7817b01ca06d40288d1e81cb018c04980010906060c05f817b03023e5c0f680610a463e3c47f803f04a205fc11d80e50eae052c4e8423b817e07b401f916b00c6024c00081811f2e0944291846b1d8e451a0bfc17f143a06c444084b708d502fe291818100c6024c0008f8f0e06120c05f925501162f345e1911d1f3e46fc32f9105255507b60c08063012600047cb803f02a21b8c1e584c1238a203c8be417382e62c0c187898682e70c2418589a0822f0aa413940bf80c6024c0c08523213e0002049c1810a4641d40468bc323a2024c6c2839f1f45024e046852303024954681911d23a2018c04981ed04e5024e0469087003241d48df83e8807f0604291925502e600fc83a808d0f8e421c6818bc323a2007c00c92dd223a)) (q (ReplayFast.packedGroup 6 0x18c434b8303136a112c1e4833f038a03cc03a834b0bc614bc38d811502e222c457f8add1602037c1c4862110ba1ea43e9817504c6134426b8c77099638e20b8c27506fe076c570862110ba21943d48ee102e20ec4127897c83b70dfc13a813103b609943eb87d30f5a20140b8829f133e093e17f811083b70dfc13a82df04060ec454488051e6e1ea40b8899e8303013c1e4833f0ce202440e280a501e60004318826d0bc614bc38d8275148228f451d837d0263188442e88650fa63b8413282df06f5013e0b3807504ea19c414080a5000218c41368697038a013c63b8e350012357a079c2cd1ad614146b6407584ea19c414080a5000218c4136869706060714048852f010e37948a0886d127201d4830818706e20a9a052c67101e612240e2827505023d0c089813103b618ec0c09115046a12cc18380a50eae335403089311b1d076e83286711e8604c408081c50226076c0798489012209d41408025046a028c12783c9028a1b8c97082bf241a26d414a8a230dee158c1988267017a02a418b8748849f140c030805f1ed21e2c3da819d0342059c1d180a31446093c25a892c849f288c4da8917068504c63388f4303b607146af8d711946030c61b81311a7e296c12e903903ef20846994131838a19c46af80c3186e3d0c0488b8304ea0a0418189b5030e04fc65181f700c2414409841db838a19c40ed89071abd076e244840b0b6e07143388f43022609d4140863104da1a5c553830314fa0d2c0798503012204040ed824f089622941bb848504b201847278f690db61e2c4bc87b503420e8c1a382a1226a2592127c9b502ce3e9a0edc67114fa04b64838c7681e709d414080f30c6209b434b830309120244558840b0db6393c2428907089503ce24481c5012209d4338828101e604b45c18d5f0096102c25e84bb0dc61b4c36d842d0cca150c927907c825b19c404881c506ae122407991bb025a14347a182f0827f3b6487c412d82ee3962079c489012203cc09684471db2196c32f8e11255504c65688d32825b19c404881c506ae04b40b390f91abe38dc72387b11ff63da463b412d81e619c40a281c5027e044c09683570912024413a8281049e04c400d88f321f2357c0ed86951c76001c0bf8e38849f158c0ed8295136a09a498541db8896357c71b81010a1a25344d284d9133103ce0a281c5027e044c096848901220ba417a82f9008e061405480f3055e076c825844483b709d414082952616253a096c357038a0244338812d027e05140ed824f02260a94025905b0cee42e48fb827505020d72152cd5f0de238da0edc2750ce20a041a5826d0c6224e4127869701020ef40c382a4825b07140488275050204b40c281db04da18c44e9913d1272078434b8075046e0dc679b83211339076e0968187030a024413a828103b647dc85c867706bb0ef4320829883b719c40c281c5012241846af8e3702021434463811106462482096c489012219c443e86f7025a007c21089d303b638da0e2c671011605e41e988af000204e429481c486af021c6c486b886831994727857b099901d6024807525610c0e17482f5030a1162157c18524350a9e11b8458854b0a9c152822504b10a663ba92931c990a4636386c318e5093e023818500f9086e204853f079d083604891dc83bf0404461410b934a268c391898681c700fc0ae80bf8122024c8ee409586da057a037c03f017e023c04480e310fa01f400c806f21b6057c127810b19b6023c04480e3010200fc05f807d003201bc86d809502be0d040ef810b10fa045c1b1836906da0d640898cd7195e230446788bf118622e436486c3043a08320efcccb1d2e314a085c1df007e02fc047808901c621f403e801921b6057c04a8117068200ac10d810b1a0a07046f4421b90fa33ec015887d038236420e8c1d10531042e10e810a83bf00fc05f808f0112038c43e808104ba01f400c806f21b6057c1a0824f0dae32846b2803f1a6234f491587cb1f32126c6b04117820203fc65040e3811e0224209808f01123d1c274840b23823a5c5ad40c59196230c13e88b8811f00fc071811301d6023c01f80bf1455023e01f80e301d6023c05f80c5020a045c60c8c131822302c28983030a3e307c1da8c1b0aae305208bc03f01c602fc07580c5020a023c7fa890718f2309462f8117190104164838c3481d7040407f8c0c818b03ac01f8113011e02fc0ae80e309863fd441080c50a260c0c2078941020a308c609806718be1e6c38f804b07ea13ac4a34105820a307464d8c2b022f086c24d41058c3a307c5998c5118b6041424d40c5987a30cc6188c3f018a30ba075c03f0226023c05f815d01c630e463181011fea323c62b8261125e30e46488391075e24d205fc5f7012602fc247840b181e062409886bb01d614fc1bc40eb83be024c05f809107d60f9c77e801920e64c0a071c03f01d617dc04980bf181e06242478131064e02440148e950f1a1df420585a901c6077c6a58d3d2176359a075c03f01c61b5c08b80ff194a00fc07f80291ed21e2c7fa8ea301d60fea08bc03f01c61b5c08b8ca5013e19c46a78f690f123e6460088211a6a0f9c11cc54b1c4d045e071803f0dae00a401f8f690f121e2c7cc8ea309363fd465580eb8a2238245bb8915194d038e02f803f01c6144c075815d0226040400486590522) (ReplayFast.packedGroup 6 0x3361a487f71cfe3aa48628119039a33f2052c0871491028e63b806d0146022c012826d136a0294066857f0742184a066c0a3011601b42218024814b028c045806d004a02942218c8481570ba482040a58146022c036802504da26d4261914504da26d4011818f0afe09aa051c04b00da321c0118c2716aa09d4140913d10fa42e433b905b191200940be8f41007e0f3464284810002028c0528299191502962d5804b0df618641c340a3807e32142d5804b0a0614a464586fb0c322152036c34b00023d1c63b802304ea3d1c613806d007e3214240834b1912022c140804b1c5e47cc62a83cd0b5e02449648c8b0df60e1c13a8f4700da0a0471783cd069600fc02591f301224b246458c850c2e06cc09040918e321acc56d406d84ea3d1c1408c7700da322c048816109060c1c88240919e8e01b4645834b00023154642863b18ee30dc0118c2716aa32241218c47145201840ab81d5182d01b61a58f4718ee30dc0118c2719120244642806d0a1e103437d8617248620c43ac8c551b7243f2048c34b04ea3d1c5aa8281000201ee24182d880db1c6c64285350241013e6728ce919c62e94670402384ea19c4140806d158200040368179011632f441d91f521aa01ec09c801b004602a41348091009e08b494690510ada07e458f81fb019a06fa027c0f300da01ec12e82750ce20a045608d5d007e013c71d8e3d1c6e371471c8d8f0172216c915409180da357401f90d5084202a402791f50fd604e403d883b04ea19c41408ac102f2022c1468293037e043c1918e3b1c7a38dc37d8ad908b62b22036c06d0156037c05286390ce2357c02780910a6a0d5c05140a58156037c338806d009e024429a8e3706ae029206fd0f900da013c33880910a6a037c31c8295030a111c76c86530cb603e43778145083d037e04888f3009e19c429a806d01be09a408180f90222111c329865b213a01b40278671046a122413a8281028a0b64377411189120614157830b0ded040e47984891db20614157836f0ded03e60278671012214d447040df812223cc02786710a6a08d4036827505020c0c4da84471db2061c73891cd0b06253c07c80df11c103e603680f38ce208d4244827505020b6206fc65b0ca6013c37791090cb6194c3778f2f0ef502ae027826d0c5a02ac025857f136a0fd44738612815709d4338828104da18b434b830300da0d2c244804f0122037c07986130b0202ac0818c6f1ab208dc225853501f2044c1e08873089d040e055862d04da013c03684890122037c079867106a603e629a89ef1c7902ae316826d009e01b4244809101be03cc30885b90c261a5c338834b04ea0a0433c85931c9e1bbc05581450ef6355c79782a081e71fac2aa8d5881bf18b4136804f012201b433886970a6a122413a8281156101d64c5827900ea1cec3998b0c80eb09e45878741167101b60488671000201b403a8671009e25ac299827505020d2c136862d0d2e0c0c2f680df0c26160407c82e507820c4407986f300c218cc879890481f3013c13a8281046e0bf41db838f24060e72079c04f0ce20b941e083110de60184319834481bf09d4338828104da18b434b834b009e3d643f582a301be0f04188806101e60a6c1a240f384da18b434b8bcb0cba0962036c075009e09d433882811e8e021c079826d0c5a1a5c6f28a1f12720c0c1c98019048a44ac935806112d614cc0368351120903ce338800081bf1acc13a8281099a1c342c082a6815f1a644e540a58ce2357c0278e3d0242028a03ac671009e25ac2998275050200042f1834b04da18b434b830300ea3f2406f80a5218202ba052c04f0ce200041a5826d0c5a01d406f853312d609d4140869706063f2405285e3020203e45be8b811ad635cc6b786c315ca2c143ea8203040e2a342c98b2a815f267c4be898712fe02bc4d140df83d61aac0b840af86fa0d1c39c8130814b0bfc0818111130e0c044bf407584ea19c414080010c5a09b434b83030696013c4b58533014a395c6b980a108f20404057807505fe04440b940af8ce2013c1a58e6104ea0a04316826d0d2e0c0c596899f21ea044c08883150f3a02bc5768087060a1ac464540a5931627bc5ff90af0d56111c87a86ed0d02113a03ac671000209b41a585e3009e25ac29982751cae35cc0508e610c4211e4080885d0fa601d442f86c9085212744148fbb1ed238f48a08c8a80eb09d44d08b0315c63cdc1be8b6b1515013e13a867105021c6c04881c5014a000429785e3069609b43188697060601d4079804f01be05d40c083bd1eda1c1c73882a705420bfc35081150eee112c76786f508ae199c0ed8b0315c62cb41be82030c4209943e9885c83b7217c591845116390606136834b0bc609d41008229208e160412c861305422b344b78acb07b2040c2bb8ace82eb1c040b840df8ce2013c04881c5014a09d414080010c6209b434b83030a5e037c02589b50b0a229c11b83bd044a045415041718b72184208ac86b0afe1a842cf83850eed037e33880a5000218c4136869704ea0a040ec804f0122071407983030696178c297871b089621ac1168215077a3db438388ff054e0bfc35087771d9e1bd422784570cce0b3c08980af01be2b8442f8ae281bf080c11187c30f8a1f4c3f28265058e0e0c574404f830219c4052800104da013c04882750502)))) (q (q (q (ReplayFast.packedGroup 6 0x7740308dcf25d23672002c0230ce20014003803f1a4a0074000806b0f1201747cc8d9d1e8641440288ce280d700443388005000e00fc00e80011dde2fa202ec671000a001c01f8dcf00da007472d85ab01161e343be888304ba42e471b401d800e09d41408ac0800f19c40038d5f120e19c40368011000e357c02580051ada008c36b823504ea0a04014805f000235c47a1812b003a34fc74a809f1ae61e2430c8f990e8a448457e40078ce208d4002801100da00a402f80071d2a1e343be805d000205dc0538483081616a4035825d1ba6220c63a406b8ce200040258101002201b40148e950f161ed402f800704ea0a044da8167033a145c00e8e6280bb19c4008806d04da00a402e8e950f161ed43c487830f1a1df402f8007046a001413a82810202241c71b8bd517a201ac71a88a52152363c2d48dc5039a220c815832900c2284c71e85171f4e06840b38169075a020c3ea80410406015a035c671002200a474a878b1d46008c2898c050596423a02ec06d0022017c3388007000a008c6928d2908863462002c005010e0174338806b1abd001602e8671010e030c66a809f000a03fc0088e3b0002120403680291dde2aa43c68789064e3cec7cc8afd0166109415d90511b1e259c03083c702a213041b989bf1c79030e33880cd000b022c043805d090209d43388281002201b44f688af003e00640b380c3000a26cc030823519aa33440838b5e8187021c3388dc4810f021c13a8671050238bc17489970002130c052d1f711e243e48e6840b088e15f419240878ce2017403581f700da19c4483801100ba01ac6b885ab0002017c85387851e8639fc8f281130256046c07f816714462242035c01100520b8202ec67100da004402f80231a32017436b8007120e34a202ec6710046346403584c30116265c85c8d291a02097402e406b804619c468c8907004619c40368011080a017c69480070dae022c85c8d0104ba20840358cfc80db19c404380231a4e02940008e5f018600fc0458e5910fa1204206816700da398428586fb09c220b47a1879f17823392036c2750502021c0618e2f01160294000852901aa01b467240d5814a397c04380c31ba216bc045887d02ce012c03f825d0046349c01f8e590902000404f8bc10f423e6457e84250982295463940c38046349c00880291ade0354672809f0186109480a8e3e818703540898087014a00046b780c31cb242a4080801104ea0a048fb80df1cc2145c87c91cd07ce0c3c21f857d0b12162c332817b029e3da4069893f1fb9037e241801100be008c28d85f92131035605280cd9e860002061c0231a4e029400081d518b1029648380868147146424180e8810f19c471c406d8296432a002c329000a0472035c01100523aca02ec5af002200a40118d251a4e103474a88410f1a1df43374031a3c2189c728402580222d9c7b440178d3638347fb8a20802319c403680a300ba0094043801700220294035803103a6018406180cd217218b406a40c3810e037a035c0870c2e008c6bc8cfd1b36047c030806b0d5102960088087004609d46c48eb900c202946bc8cfd027a16b46c78309052902960438023014a033485c8d18814b021c00880a50186037e6e290b9019b0a340cf40c39b12018406180d4814b36240308011010e3ae430b80230c6221b48a081671c7a1b1419785c9108a39fc75480a5023234fa052c6c50756200465d8329019900460528d8900c218b400840a59b3e37440e68d6f0046349c0438e5308fe00c40e9806100220ca431891231cc21fdc14892d48063008c3544017804a017403680a5002e00c403040a5804a088405180870c2e008c75a8313051a018485c8e351b8a047c68c402598ee028c3208c8b00da0294012803f190a022c6438c890b56017462386172172097462a8a752455029631680a280bb01b4051930500ba321c62a8617014a01840118c2716aa09d4140811f114a320a02ed30518ee01b40519305014a01840118c27004a31546438c89007e3214206832901162bcc14a90b9066e097414688ab00b90296051930504ea0a040528c771c5e0adc16440a580da028c982862d0049028e03680a3014a09d414080391ede2b040004017807e021c0118d271ba239646cf913b002e3af467240a5810e008c05280df260a00e407640df810e2a1471c80df010e008c75a824500c2357c6e28d19199a363a06fc0a51c6e021c011883e814b021c05280df00c2436400040df810e2a1405280870046004406f8d7919fa16b46c7887d2172059c12e8a55045e32c42038eb91b35037e0618dc501ab03546af8087039a0ca486287cb1f3224f466a8eb9000103560118d188023021c0118e391cbe349c6e88d6f1b3e21f44fb816719ca004475c8e52814b450471c8023010e19dc11a8275050206345e182fd04da09040528061228205ac43681671c7a035469f8d011af2037c6e68eb9197624f416087990ffe4aba06fcd3f0f724b9a06ac0870cee08d413a8281031a2f0c17e826d048202940308023228205ac43681671bca38f436280190f3a49ac87b83a310c6007c066832919fa1b5c01680df0de6348c21780f3069a0b0464e80d5087210c41a040f38fee1fec3ff8fbf1d521ef4413884b20ee0e2c0cc40df80461b5c67e8061010e3ae40f98c9d01f60b0452b86ef1305) (ReplayFast.packedGroup 6 0x179436580f70d8200541f0864b03c607943bf821f0589009674b8025000a001c20a8589239a352a012c005000e00942b284150b1247346f64025800a00fc003854b004a381c5ee84151fb6019c30b88331c01009600285bd007e001c2a5856917ba104c20a8fdb00ce02042818589147247346f48005007e016436185c1108a212c7518e09003a2ecc685813316c2331200ec6c3249a1bec45a4007803a0234044882107d60f9c00c8027007a1094003808302ce00947fa8f21250a446c28190f9006601ac0808009033a364406a87b280d7358c6698d60806700146228c5f01d630d40ce87b10f661e4c3c1803280bb186c4af403380663052012c82107d600640038083003a023401e8113004e006c1f38089010e01ac102807b00ba446c01284b1133900961f383eb0032001c041806b22360074044808d1042006c013803d010e081403d805d086610b4055811300fe022c15a802481570bec061407f800a0f9c03d8433085a208400e808904aa094485586371e4a12cc1b082b32001009635d82b9004a0e64319807f081e4a1a045c00501160f6c779877b0155022e2ac83fb01d9017600281130d263f243d38321063a0ba417182e501563b645ef8e2304aa022c3bd909110e612cc50e88a300ba0cac1478a4681172f7c71185a9086610b408980250c6601fc05e81230c2e1afc045896912da25ec4b7872f01bd022e3f98f4b01d501ee043806b07d60074046803d07ce14c4855807b0115029e08580a7135a1cec4c740a78e421cbc4c6408b80d60074046853107ce42ac04383eb0032001c041803d0112022c0ae812514d9023e76c899c81170f9c035801d011a14c485580130822021c10283eb007a044c47283fb0ba901ae1f5803d003a0224047800507d60064003808303160074046803d02260f9c4108089010e028c28c9197215213dc77e84992156185c086857d0b22163c0318255096e01ac1fd897708da25ba035c06d01160e8c0354007803a021c03c8007250a029c8ac80d325ed029e003928507ce007405380e901e6103c25392b700fd03ce00280a7003a0fac046803d02260f9c8ca8007250a021c7f2885281d3001c94283e7003a021c46f807f021a18dc20780e905ce08243d385a281d30014003928507ce10cc216801d00f20fac01e801b104202340448087018619944a986bb0d5e377412a839105b609ca061c00505d608cc48c40a7800a021c83980c2800f00141f5803d07ce208400e808d010e19440538007081e14c407488df042643e40618ee705d208cc2d340e9800a16842ce82090d4208ca003c0a707d600f41f38821010e42ac003807b8cf62f22003c0050ca2001c87c88df00f6168a003c005000d01fe2d0859d06421e9a00ec3e7082a18fc1f5801900fe021c074800520b6314c00e40e9800a0cb43d340e5800a3d1c54840df898e0282043c0871f39030e09f83e68167001417382f307b902061d082dd0101021e75b8fd90166021c04681a71f8601f2043c0b3010e12cc1f34087800a044c05980870a6205940ae862f17b620841f58b2506c20f9c12a801b0032009c8ca88a70186169c2d0814910c21a7c3ae85a50b0210ec09186631db9030e0028425232a14c40898503042e037c002825501ca030c07687f301d203aa076c97708b625b2074ce950f1a1e243c587bf1d4603542528cd30b7e36f46e440d5800a3e643c18cd71ac200cc6f440c3988a3644698825b1b2502ce1f38fd9000a030c2d880b30c5e14ac043811310422c9412a8051000a035406fc59306421d444f5823281ab00142d8825502261c6c2f1859d0c0e160411982ff0632037c4c8897712e203544ba40df8226045c4b4897504f6258a06ac66b10bd030e05985250c5e14ac205841b07d600f453d910f000a0fac01e80c30fe6044c1ba40c3800a3f84317825513bd02ce04380b3081e0fac1f38019007a01fc2fe840b094e0f7c2988835035502ce1f38005010e065c298843310420d8433e82e305de08cc95d40a787d63adc01e808e810f3adc0438fd90a32023a045ca4b149e1ccc52640879d6e0fac1f38411007a043454d808e802f00142f08649002e0d8c0a6407b9996314a036c22700da1ccc3938741162d01b6036872f0e762cfa036cb130e422c52035c06b1c5a01544bc406b800a0154124405d80aa25bc4b8897b12ca25e44b684c725e901464de80551259009635d8127256e199200ec01d0b45008e0028254803b416c7ae4011800a4bea003d0731db10016338800515f60004003823504ea0a0403d4007800a007431c8011000e022c13a8281081619dc2e7920523e208d4781401d800e004404580050c722bec0008275050200742b285e100463fb417b869317f60a5c0e740238aca3c9471184bf09720e941f7401d8022001457d8a510001001e002863908123c94002863915f6000420491e900c2008c00884870676022c00386df095212ac25781c90242346c4fe4011800a18e457d800104ea0a0411a8011081246ac00e85d88023102c0028afb046a000413a8281003a388c008401d800a18e40038afb0002008c37586df00c214d4090801c8023001457d82350c72000413a8281097e42240028afb0002004402f802323da056a00ecd2b1ae600946ea400780223da43c6877d000a18e457d8e5b17de008c692800123da)) (q (ReplayFast.packedGroup 6 0x942c491cd188900960028015032210544d482c3161d0046006801d000e15942ad8821002a06440128011189a31247a192850226314430f8c45239a162c2c4814f232e0f9406c4011804a003400e8015000e152c10e8027002204bc7a1810100660d54648863f1fea31e448391cd21f2323c2c68ed300b90046006821d004e009400e80150322001c2a58101022600cc1aa801119222d5c31f8c79120e473487c8495191e162c1f2861b029d004600a800d043a001c2a5801d020200cc1aa92850022241c6404011a50a003400e80070aca00b430f8010805b4a14003854b001a0874019802d003a005414383af1936291462d4033805a1f6c3ee87bb1ff1009e012800d003a001c2b28015032232347a192850202044c64c8517050a324c63e8907239a325c102858d0b1204ea012c00d000e159441080150a9600a401280271e86369410e81011b81009e0128029001a001c2b28821002a06442a587f30066009c6d24033800e159400a81910fe600a40068821250a00cc6d983af0a2e0ffc0d04033800e159400a81910fe600a4006854b004f08746e04025801a208400a80070a963da43c587b5004a241c0138fd70202389c0328d98804f009c6c84025800e152c0068155104200540128f431b4e009e0808e26804b00347b4878b0f6a001c2a58155104200540c88a171c4e369c94280651b690036002801d000e15942b4855b104200540c88135004a019c942863f1e423fd41b08503004e00cc4c8800d18c6330c6fe803503aa241c87c8fa71a1223cc0b3821b166d00360028191022626441b0806300523a54701878b0f6a06740b3837f0086016421283e90032020c0028deb000a00a474a878b1d461e247cc87850322264409a85651c361b04006806b04aa24b44ba815d0dfa149c262897a801b00140068fa5197d01ae0028dee8087001470180291d2a1e2c3da819d06fe059c7518785102a0e8c2a58dd900ce04d42b4855b120e473487c858b087a23cc02184791c3605b435f876f0df2158c26e9291081a343a021c00500523a543c487830f1a1efc6bf8baf1762010c06e821903cd018e0028b7b182631948688c5f103e208c4838f9918d200347d24033800a00940338ff5250a007400a812f084a00cc01a8c5f00b3001412d8dea806b00146f44033800a20840128067007a3fd45168006804f001401280671fea4a1400e80070aca319c6ff8e050052334c5a38425025e331a012c005000e15940128033004e009438d801d000e00540c8854b006a3e7429880051042001c2a58015003a009401380350c560d8409a81f316e601ba01ac00518d2344c7004027800a00940038027232e162431591cd1bdd009e0028025006a3d0c09a801d000e15a42ad8821002a152c0138d8318d22eec7038cc9214e0ce428780fb0f1a1e2c2058f3b0f6a16a455e85c2804f001401280351e861c6c09a801d000e15942b4855b104200540c8854b0c563e7448383610a062644089833915ea102c1f485a91c9e095400d802706663a54211878d08963cec17482f50bae171c35186cd0d7e156201ac005000e1594019ce0b120e37b2012c0050e3600740038565104200540c8854b0bc600940198f43006a319c6c08cc701f62da43e78059040a381437d81a51a1a0514089894680b300147a180070aca331c4108d81003a319c00a80fb16d21f3c2ad8569026a2edc19c8059081500d60028015000e152c00e8821006a310c2b2802500663d0c60981470f9e178c38d819100c631940d2833d1845018e00280070ab615a409a801d16960ce42058f43002a01660c891970a32028c08985950b12018c11d82a9239a3bf201ac6190b56001c2a588210aca007401280331e863cf400290a71dde32b2019c00518c637fc4508d7c804b00142f1871b000e159400a854b0a2a00940148e950f1a3cec2e08033084a04bc2158cc6806700140038565176e00540148e950f163a8c3c48f99092e04d412d84a5211e38142f98d0d07e244cc0c48cc71c7e026c10d4025800a005438d801d000e15942a58c670b82212c7518025084a03d2012c005003a001c2b28497002a04bc0738c12803b02247608007082615a42b291c109663a5c2ad83f2802b009404680151042039200ac025011a3a5c0198025007e02348ab852b0102001c0cb8fdb002a20842b485970b1228e48e68035003a31f201ac0051ec2317a00ecc7f18f631e464086c3017622a400e40338aca001a012c033002a00940448104806700140128089002a30f461980070a9620842b28c2f187600b410e861b1d1a30d442491cd0f061ef42c5858d0b12078c549800b08e6079a012c4131d2e001c2b285690ab6208401291c1146a00d2012c007082a16248e68c35002b001c2a58015004a00fc04688210aca3a5c0cb85970b2a16248e681e1006608746ca81551b2d00ce475845b11dd009601280070aca00cc4838d648067001c2b28025002a208469b821d0052152c6bb8a451a85009600a8029000e152c7b481550f1a20840128d39244a3512012c821120e34c44838007002a3da43c680290a96489469e4015804a02340028b7516f200a402c80070a96352c4108565120e473487c8d2f1aa635542ba8589087a429c2d584110f1a1e147dd85031e761efc29d85c30b8e18640338ff5250a35446a7840d168e) (ReplayFast.packedGroup 6 0x340098b9306ca065457a81910012044c29b85171346268438e89a48027064400481130072006c80189510a6e004c10e8e751b35035606a831b021102ee0038dd51f06006c6d181ff1cc638f45fc845e806f006c0c883af01b237545fc80bb006e368c0ff8e6308be38f205dc07b005605640a08e5701ca34aa00ec00703223b0475a8103003a092c0a08103003602ec1d78e571b4601ec0e38d2a8177064475a8ec1017604160c880090226077a081c1911d6a3b0405d800902b20184089810100360e9c46140fd94e61cec54a406380c62f8c50e403b807e22dc01d88d281f3001c000406f85ce0b9403740f581f2000200ec0d90039003610e800c81e7002416940d181a2006a00ac0150035013e004804e81df002408140d781ae0592076cf4719e503a6077841e81cb03f40e040df863a07b2066c03f0305032e056854c817347dc47840ab8e8e1ff2054c34b01e5003e007801a814b3d1c06f40a39dea006a002c005003502760bc833481370024672408b801232ea043c00919cd01fe0048ce080fb002460b407b801233a2035c0091945019e0048cd480cb0024658402d80120272012c4e709de403a00dc281000e022c032807b007e0094035802d015601f404d90d5003623cc0bf402d800e01fc003806500f60094035803f21aa02a403385bd050202940164025800e009403fc0670001009600380250156001c0458281111600b2012c00700ca01ec1108025000e019c05185ab0b7a019403d803f00fe1034004808713663bbc0b3878d005a1d644da825d0172013430b926d2399019e003806680fb001c004808700ca01ec01f807f00fa137c035407d800e0024043806500f6372c012803f168e01fa032c00700ca019e483802c80cb001c00080070012064408980070012021c033802503220264032807f01f622dc03e834b1dde1e1473f86b700d60514810407d800e06440338099018200b2033c0ad000e00b2032c00700ca02b40164065800e064404c80250012021c033806b005a21f40b3806480cf024c0c490a9000e002404380fb0322083404c8f470072050c6f0921122be02ac7ba93030d762efc14580a904de0e5c1ad85bb05ce07d410789f50a7e04243d384eb00ce02044c0898880cb04040148e950f161ed40ce87891f321184144403b8726032a004c0cd005a019463b80e51abe0264080803b1b1e08740748e351ed200243c481670f06299c03e40e981ca0334016806518ee357c080803b1b1e08e47f1403b9e8600ec066806501ca357c04c802d18ee2f4c11a80011c6a196400483a702ce01842b680c300fa0b441388021008e26c2072c0cd00ca31dc014803f1e86000471a816101e638e407a83fd1a9101964918f43019a3d1c71c8dc50b5a00b46af8bd3000238d45e780610cda363c032821d1c7a0d549098802819b241c06640659e8e0394079862901ce019442880790d2d039e2db823e80cb07cc5d0401d81ce03a200ac029007e03b47a54011851e188a006c033050d001e00680070aca208400a854b002200740148e950f0a1e2c40a87b50202144c03291531c4e04145ca8d951b6631cc48390f91fea36c421e8dab25062d1c67f8aef19690416003854b003a003400a81011c4e00a474a878b0f6a01944108155020a041c4838db51fea36b2083c0070a96007400680150202389c0148e950f161ed403288211b323fd46c94105800e152c00e800d02aa004400a81011c4e208412d8b47084a04bc6578907196d0016002822a8207001418640f9800a06ea07bc005193d03d60028cf881e700142bc40ed800a30a2075c0051de503a600283f681cf001436a40e5800a26da06fc005153103760028648809b001402640d9800a2d6206ac0050bad034e00284f2819f001474140cb800a244a033c00500cd030e0028f8c8183001493440bd800a41ca05dc00522c502660028098815700146fb40a3800a37e204dc0051be5022e0028baa810f00146604081800a191a03fc0051be901ee0028d4c80df0014139406b800a341a031c00507a9017600283da80b300141ee4043800a095a01ec00504a100d60028252805b00146f34027800a08ca012c00518c10076002800d004a08740088497003a001c2b28821002a06440808027005a012c8e6858d0b121044298806f025e09542a280cb12a100b6013801d190200440038565002a0034012821d003a152c4868c7c804f001400880150a260404012800d003a001c2b288210c7e3fd41b08027239a00d4212802d18fa2d3463d8bad048e31b42718c24805b009401391cd1fea004400a800d003a001c2a5802c806b009401391cd1fea0054008800d003a001c2a5812f005b087460a8c7b08560b5a013cff5002a0404006821d0322001c2c5858d004e00d40898961005a119c8ca8958806b0014003858d0b16208431f8361082a3fd400a81010022125c2ad8191007a04bc8ca802d208e26ec0608587019e185403b9062805b256c22d8960804f001c2c6858b10423fd4006821d0022125c2ad90f924ea009c01e80d8804f43e400a81010322001c089849512c20f942338958804b0044006801d000e15944108c4d004a31447fa8c4b08f2009c48391cd189e15d43988c40804f00744108c44804b004400a8821003a04040038565189a125c00685690e360ebc30f86c31472))) (q (q (ReplayFast.packedGroup 6 0x7600680348007003400e8003006b241c71a401d801a000c0258c83001200d47288f690f1a1d640318e5300fe1c6c0408e55139200740304063801a006c1a58e550c3a103437d85f51b99000e00681610005015e00681608007015c004804b006a000c02cc01b190e321462a861f02de2222001c00d00ae012c00480350e363da43c58ea3009e22240018e5880af00240258035002e1b0c04d803d968e396200ec363007a0072025cf47001501060358b471ad500f6006803d0d7e0db449388d325ae1cfc05588d8807b002c0048037006a235c469873911b500de0068b96806b003401f80d6803b006c00e80338146187c012c9071c71007648889270e76247a00bc00d19061b0c643400f801e02bc39d872f1679003e0578b110e422c3a006c007001e0024089802d002e026445d8017001e0264016800d0012044c00d8497003a00cc0ec8043067e0db41b1835906d2233c46188c1117e19cc35381ef0efe21fc36786d10e36187c391873b119623444638081004a14d2019c00d0045007600780170012044c0168099116d005e006800a801f2084003803f001e0014110801b002e01f4032821d1d620974033804b003a43e200bc007007e003c00282210036005c10e8c471b3a3da43c68d8f0eb2012c8e690f9120e15d400e8da104ba10349314017800e00fc00780050442006c00b8c8518ee012c8e690f90aea007412e82830fb2241c40b8c711911007601f8083225e3c140744017802e03fc0158007007e003c002801b1ed21e343c48f490f060a0c02b825d0082020c8978f05035203a44ce892b0b36250200bc0ff0056001c01f800f000a088400d80171ed21e2475787831291005e003803f000a006c6238c7721f221f485c911b04ba0f9c141854b0065003e0068221000e026c6438d9f15a20184007800d000e38e45f889070172255c040400f801a001c04d8221190e367c568806102a200fc72c8e39009a1c6c4838e5f001e081437d8a24801b001c7a380170012044c006802d013218d400e8535118e2e9c6b6850b1ae500767a380170012044c006802d013242a42e588ba802f00340868637002e27e40334017802e00745b690d4803b003431b8f47003a00a468c809f1d2a00d43c48425016d00d67a3801d001a189478f80d11c750076006863718ee005e006810d13f1004e4c3899f04fa2572006c007001a3d1c375801b0696004c00b801d006a398c6ea8f6714b2368a01ac34b003600d4043861d006e03ca01acf470696004c00b801b001200d469f8dd3075e03ec30e80991222035446540359e8e0d2c0098017003a006c01a8d71075e03ec04c8f690f161ed40d0819b0a06143c0b38e5b1f1e2c6c15540358036003400b861d006900de5a2800c806b006c130834b00123d1c04c8763120223ec03780bd049a042416a8d32803b006c0048c8b191201f461b809918aa187413080fb1202232c03780bd0211005e006801d07860d2c01f80130e2e3d1c3758a59006a00dc2b287a7002d007601a8037006a0074009800d0dd6053421684331e4a1a4c3d382e3200100de00686eb00262fec5fc8902806b00340a886eb258e3c9200ec03f00260d2c1024013801a004c0a88aa312a9004e2b28013069600347a38a43003a026400d8009020a040408980c5119609ec45e806f0412009a00ec00d148600746994013801a0f2c009801d168a34ca00ec34b1ae234fc00d8f471ece30da009c00d07963d1c04c80090202044c58c88b6801b00347a385651d260372006c013003a0d2c36f800d1d2201bc36f800d1d220c8400d8277096e445200eca150821004e3af800d800e0d2c00986df001a007429487f901221db200ecf470132003400986df00c200247a3834b003a17742ec8567007900762da85b301820ac404b876f0ace097c2e680df0726018a006c0130dbe00247a3834b007e146c14e800d041a056a009cf470696004c01f90a900ba03642d98099018223dc2e680968027004c2b285a680273d1c749856507ce03742ce84b10416009c174831f011d003636f876d0ff20d2c0488f47007e0262005c00d0016001c7c180a51a7e357c00d8d3303fe35c45bf845e801b002c003809b1ade00fc1898dcb044200c40308d271ca603b443c84d30f41002e003800b0012032c71c400b800e002c00680131f0602a4049802b0202064400d8009022600d401b801d043a33f40728d9a806f00d40738629120e1c140498039006e1dc430984090412075c01380590d420c647608eb5012a1dba02cc07700f214040788210806f16341f54035920e15748e0401d9d3e3d444a84013920e019a006c1011f06001c006800901963712006c007001a004c00d81ff0012032c71d4013803635e46d080650c36098401582830fb61f7474d878309aa2982006c01b043a08c4006400b800e00e400d803701763e0c0808013001608746bc8da124761f6c78b92a5001b366c0568d8e8017006c30f80ef00560d543ed87dd1d361e0c02b800b07d6152c0068d790d3a3682009cf830176001c0c8801d006e0024089801300ba00d44b44013a38206440048113002625a403489348027064400481130036187c009810700b2040c29b80c680b30b8c1768058820f0bac7e686968207064400481130cfa031a009c01b0c3e064401c810d07d6152c2ad85970b2a) (ReplayFast.packedGroup 6 0x35bc5c0801d0126030c36b8d3f04ba10ac23f809f10b248ac83f84a322de02d406d81d0801f015c007800b186d003e0068040800b012c61b4003800e0034001800f0e36015c3794003801a003c35f80030022004c01f808d010a001402c8c82800b00340018013011a00fc00786bf0052005c00289c31b9a004c01f8003011a005c00786bf005200144e18dcf23a63da200bc00d0006004c0468011007e003c35f8e53013639648e98eee8027004c008c00d01f221dc003800d00ca003c001871b00a20d2c01e80850046004409b809d003207ac00189e7002e278c0de872913b10046006806506960144001803d010a008c007871b0012004400f917b136a03d200fc71b003e000c0328051007a02141a58023001e005c1b3836b0362008475f896f15a62adc567872d159a166c02a8a4a80430034001808500460044018800f0d7e1c6c0108f690f1a1e2c79d8f491d46013c0128aab157e25ec3a180b10ad6394c76d8dcc804b006c395872f008a28c42678d9c802f004400d89e7135e2774010872b099e1cbc6ce821d0049004600780030e3606b40d781a30aaa27644ee872f13cd003e0018011001e0c6400b81ad1042009c02482090105005e008800f0632000c38d80b300ba009c0098f4714b218dc04c400f801a001c0b0871b000e005c0078011005602042cd8907006600dc2128035003e01b201ac00d005200fc38d8034806f0044015859707cd00ae008802b0b320f9c00883210e361e9a01ac01900623a543c58ea3009e00d47298df11cb100d6006801b08aa38d2019c05f0065005e00880170b32165c015c02b00e9005e003801b00061c6c75b8017190e026430f8021006a007c59740358e3604b4040402b800e1c6c00f4025905e006a00fc00d0a6e00fc296400f800e00340078011042e002400d80610752007c0b18a0b0d8e1b1403f8c831ca600bc74a834b0069007e006801b00c20ea400480030e3602147a3815f01ee00ac3628e52801f009400f8037001d00d672a878d0c3a2f1a012c00d003e003c001871b011a14c200fc00700a1003e006800f0006007c04480cc803f007c01e400f801a007c008871b001e1fac0038009006601844b589d7007207c479f400f801e004200fc0110e3600fc0bc801f0fd6003e036859b001d007e001808d00c2007c010800300360ea404680090022085c7b4878d1e921ffc13f82870c3e187413c87370b2616642568af7147e282c5858b09069a038434782070dfe19d42a882bd131a0ab44214021801a000c042808d007e32142838c82803f000c00d808d00c20ea40048011140e275c91881e9144d004600680030e360044031803f011a021400d80010a5a3d141a5801f00da01d43018a47120e0084021801982f200fc09b8018804300340008e35001208f40384019813a006200fc00d0006018c0da81ad011a1c6c042800106960024483801f1c6a00841af834f004603d4094856d163d0086006800300c60234000834b007e1c6c7a2852d0522286200fc00d0006018c0da808d007e1c6c7a2852d13b900663f587110e2a04a400f8af8802b012c04c401180061c6c0088019035a005200cc0030022018c0d481af0346006402a89cf138900664a289350e7624ea009c0070069004600380570022004c029871b05b9004e00680650e36001c0018063010a014c008801b01060064010802500d200140d881b7190e026c7298e59005211e42838a0f2226291c00990e500c21ce41b480b115d500860248047063a0e5432b4019801a020c0108019003e26d43f580090d2604342ff85fb0b2a15241f6867b252203d2012c00300c601a40db8067004901a613b801a80cf00340018063010a014c0038067002e321467b8c8280cf0034003801b043a020c010801900a63da43c58ea300ce367c7298e59259615b413b923900c1019e0068007136a1c6c0298f45140638d2032c00d01f1018e003803c80a70044003800d007e034c00480030e3600047e4834b01261c3c385800b02a6030a008c0070022014601f803d80ae00d600580338132000a015c00d0e36057c14880f6802300340038001000e000c1a5800b01321c6c00881b503720c7402881fd0045004600680070e360d2c296800d000e1c6c001800b013200ac00d81c30022064c10e90511b36008c064402b800606c40db801100aa029a00ac31d01d5003e00a800e804b03f454440158c2e1af40574003800e00340b0800d002a394c06780030e3623ec01a8080802b002c00d8015190e026c01280531add009600a809b0016321c01f803c802b002c00d86c3004a01f4873806b002a16b404540258036187c0058025005630dc01781cb1a7d00ae361801b0c3e145487383af01f6068460387b0804b1b0c00d861f001600fc012850708f23a9c02c4025807e32146e7802b1385007600680008007012c00e801b00ae018c00190e700a6026a001c71b00c6000c01988d700ae02047b4878b1d4600a400e802503962e9469f803f1b9d00ce02b80330035018e00d8057190e187c00b801d0006315402c8edb007e3fc44258c371732309a029c51512510076006800300361c6c00e834b1caa187402980610752234c031803f00b9018e0068e550e36394437d871711b9014e006834b1caa006c1268052803b0034001871b1ca6033c00e808111ad)) (q (ReplayFast.packedGroup 3 0x422000c00d02c2000400e8001001e012c643400f8016003c23c80110002006c0258c55191248ec20688110fb500460018001009a18a40258c8a80030034001804d001e00043148016801f000c00680108017003c0c88007002a003400381610016003400780070012064408081130026038c45b4013801a003c0c880070012044c039400f800e003c0098018803b012c6424019801a000c01f80010152322c2f78e3c80270034001800f007e004c00080a9002f01ec5a380a08027000c006803f0023395c0548000801f0034003800f1ada35ac0358057001630dc77787851cfe1e1c3c58ea30f123e643c6877d005e) (q (ReplayFast.packedGroup 2 0xfc00580050096322c04c8010800b04040058001007e0012005c003001a017c000803f001202640058d73017e0574016800e8017000401f802d001a0024000803f00be02640058011817e0574007400b801600340018029000200fc74a878b0f6a016c0d0400f8016234c0008bc3007e002401d88b7078a) (ReplayFast.packedGroup 0 0xe000c00680090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30288 : (runProg 6 (evenMask 217) (s30288,get4 s30288 0) p30288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h14 h22 h36 h38 h44 h68 h71 h85 h98 h102 h103 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u4 Z1827 4) 36) 44)
  have u40 := (R u44 (R u36 (R u4 Z1836 4) 36) 44)
  have u52 := (R u44 (R u36 (R u4 Z1838 4) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s30288 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3604,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R Z5132 u14 14),Z936,Z936⟩,⟨(R u37 Z1882 37),Z6670,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2839,Z7676,Z2839,Z2839⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z3880,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R Z1223 u22 22),Z5387,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u37 Z2291 37),(R Z7008 u35 35),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u44 (R u4 Z583 4) 44),(R Z4822 u8 8),(R u44 (R u4 Z583 4) 44),(R u44 (R u4 Z583 4) 44)⟩,⟨(R u27 Z1395 27),Z5734,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2434 u103 103),(R (R Z7324 u40 40) u85 85),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3239⟩,⟨⟨(R u71 Z759 71),Z4985,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u27 Z1560 27),(R Z6319 u40 40),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2627 116),Z7509,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3743,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z1006 4),(R Z5187 u14 14),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R u121 Z2106 121),Z6917,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2884 u40 40) u52 52),(R Z7709 u40 40),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R u1 Z417 1),Z4271,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1249,(R Z5431 u22 22),Z1249,Z1249⟩,⟨(R (R Z2353 u14 14) u38 38),(R Z7193 u35 35),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,(R u116 Z3096 116)⟩,⟨⟨Z645,(R Z4886 u8 8),Z645,Z645⟩,⟨(R u91 Z1429 91),Z5811,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2470,(R Z7369 u35 35),Z2470,Z2470⟩,Z3267⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z5039,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u91 Z1598 91),(R Z6442 u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z7544 u40 40),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3445⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,⟨Z1133,Z5294,Z1133,Z1133⟩,⟨Z2211,(R Z6946 u85 85),Z2211,Z2211⟩,⟨(R u116 Z2903 116),(R Z7784 u35 35),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z489,(R Z4739 u8 8),Z489,Z489⟩,⟨Z1324,(R Z5474 u22 22),Z1324,Z1324⟩,⟨(R Z2381 u102 102),(R Z7230 u40 40),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3166⟩,⟨⟨Z705,(R Z4917 u14 14),Z705,Z705⟩,⟨Z1501,Z6038,Z1501,Z1501⟩,⟨(R u121 Z2523 121),(R Z7417 u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3283⟩,⟨⟨Z825,(R Z5075 u14 14),Z825,Z825⟩,⟨Z1643,(R Z6501 u40 40),Z1643,Z1643⟩,⟨(R Z2774 u38 38),(R Z7585 u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3496⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3829,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1152,Z5350,Z1152,Z1152⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z6974 u40 40),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2943 121),(R Z7816 u40 40),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4776 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1377 27),Z5568,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2406,(R Z7266 u40 40),Z2406,Z2406⟩,Z3199⟩,⟨⟨Z721,Z4949,Z721,Z721⟩,⟨Z1539,Z6186,Z1539,Z1539⟩,⟨(R u98 Z2577 98),(R Z7455 u35 35),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3304⟩,⟨⟨(R Z905 u22 22),(R (R Z5098 u14 14) u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6598 u35 35),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2805 u102 102),Z7640,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),(R Z5144 u14 14),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1901 101),Z6710,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2847,Z7681,Z2847,Z2847⟩⟩,⟨⟨(R u71 Z383 71),Z3888,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1229,Z5399,Z1229,Z1229⟩,⟨(R u101 Z2311 101),(R Z7014 u40 40),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z612 u68 68),(R Z4842 u8 8),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u27 Z1400 27),Z5741,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2439,Z7337,Z2439,Z2439⟩,Z3247⟩,⟨⟨(R u71 Z765 71),Z5006,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1570 27),Z6340,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2674 116),Z7517,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3749,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u116 Z1022 116),(R Z5191 u14 14),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u44 Z2129 44),Z6927,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u116 Z2890 116),Z7722,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u65 Z443 65),Z4305,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1253,(R Z5441 u22 22),Z1253,Z1253⟩,⟨Z2358,Z7200,Z2358,Z2358⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z665 u69 69),(R Z4904 u14 14),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1455,Z5842,Z1455,Z1455⟩,⟨Z2477,(R Z7375 u40 40),Z2477,Z2477⟩,Z3271⟩,⟨⟨Z808,Z5052,Z808,Z808⟩,⟨Z1621,(R Z6462 u40 40),Z1621,Z1621⟩,⟨Z2700,Z7556,Z2700,Z2700⟩,Z3460⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3813,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1137,(R Z5316 u22 22),Z1137,Z1137⟩,⟨(R Z2220 u108 108),Z6953,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2916 57),(R Z7790 u35 35),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z499,(R Z4745 u8 8),Z499,Z499⟩,⟨Z1344,(R Z5487 u22 22),Z1344,Z1344⟩,⟨Z2389,Z7236,Z2389,Z2389⟩,Z3175⟩,⟨⟨Z709,Z4921,Z709,Z709⟩,⟨(R (R Z1524 u14 14) u22 22),Z6054,(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨(R Z2537 u97 97),Z7423,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3292⟩,⟨⟨Z829,(R Z5082 u14 14),Z829,Z829⟩,⟨Z1647,Z6514,Z1647,Z1647⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7600 u35 35) u85 85),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3519⟩⟩,⟨⟨⟨Z287,Z3837,Z287,Z287⟩,⟨(R u71 Z1182 71),Z5360,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6980,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u57 Z2947 57),Z7848,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4787 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),Z5591,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2412,(R Z7271 u40 40),Z2412,Z2412⟩,Z3203⟩,⟨⟨Z725,(R Z4955 u22 22),Z725,Z725⟩,⟨Z1543,Z6224,Z1543,Z1543⟩,⟨(R u116 (R u98 Z2581 98) 116),(R Z7460 u35 35),(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,Z3309⟩,⟨⟨Z910,(R Z5104 u14 14),Z910,Z910⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z6609 u40 40),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨Z2814,(R Z7654 u35 35),Z2814,Z2814⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z979 91),(R Z5172 u14 14),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2058 u100 100) u102 102) u103 103),(R Z6904 u85 85),(R (R (R Z2058 u100 100) u102 102) u103 103),(R (R (R Z2058 u100 100) u102 102) u103 103)⟩,⟨(R Z2856 u103 103),(R (R Z7697 u35 35) u40 40),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z393,(R Z4063 u22 22),Z393,Z393⟩,⟨Z1235,Z5406,Z1235,Z1235⟩,⟨(R u101 Z2320 101),Z7026,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4855 u8 8),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1421 91),Z5749,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2447 44),Z7342,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3258⟩,⟨⟨Z777,Z5021,Z777,Z777⟩,⟨(R u91 Z1584 91),(R Z6371 u40 40),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2680 116),(R Z7533 u35 35),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3755,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1033 116),(R Z5211 u22 22),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u98 Z2152 98),(R Z6933 u85 85),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2894,Z7731,Z2894,Z2894⟩⟩,⟨⟨Z475,Z4527,Z475,Z475⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5450 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2367,(R Z7207 u40 40),Z2367,Z2367⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z670 u69 69),(R Z4908 u14 14),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1476,Z5849,Z1476,Z1476⟩,⟨(R Z2484 u108 108),(R Z7402 u35 35),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3275⟩,⟨⟨Z814,(R Z5061 u14 14),Z814,Z814⟩,⟨Z1628,Z6475,Z1628,Z1628⟩,⟨(R u101 Z2729 101),Z7564,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3818,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1142 u85 85),(R Z5326 u22 22),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 Z2226 44),Z6958,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2932 121),(R Z7803 u40 40),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z507,(R Z4750 u8 8),Z507,Z507⟩,⟨Z1350,(R Z5492 u22 22),Z1350,Z1350⟩,⟨Z2395,Z7243,Z2395,Z2395⟩,Z3183⟩,⟨⟨Z713,(R Z4937 u22 22),Z713,Z713⟩,⟨Z1529,(R Z6070 u40 40),Z1529,Z1529⟩,⟨(R Z2563 u52 52),Z7429,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3296⟩,⟨⟨(R u1 Z842 1),(R Z5087 u14 14),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1651,(R (R Z6569 u35 35) u40 40),Z1651,Z1651⟩,⟨Z2790,(R (R Z7609 u40 40) u85 85),Z2790,Z2790⟩,Z3525⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z3859,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u71 Z1194 71),Z5366,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 Z2242 44),Z6987,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z558 91),(R (R Z4799 u8 8) u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1385 91),Z5636,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2420,(R Z7294 u85 85),Z2420,Z2420⟩,Z3207⟩,⟨⟨(R Z745 u7 7),(R Z4960 u22 22),(R Z745 u7 7),(R Z745 u7 7)⟩,⟨Z1548,(R Z6264 u40 40),Z1548,Z1548⟩,⟨(R u98 Z2586 98),(R Z7466 u40 40),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3313⟩,⟨⟨Z924,(R Z5116 u14 14),Z924,Z924⟩,⟨Z1811,(R Z6618 u40 40),Z1811,Z1811⟩,⟨Z2828,(R Z7659 u35 35),Z2828,Z2828⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u4 Z992 4),(R Z5176 u14 14),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u121 Z2093 121),Z6911,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2861,(R Z7703 u35 35),Z2861,Z2861⟩⟩,⟨⟨(R Z405 u68 68),(R Z4163 u14 14),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1239,Z5415,Z1239,Z1239⟩,⟨Z2332,Z7035,Z2332,Z2332⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z639 u14 14),(R Z4876 u8 8),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u91 Z1425 91),Z5789,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2463,(R (R Z7362 u35 35) u40 40),Z2463,Z2463⟩,Z3263⟩,⟨⟨Z796,Z5029,Z796,Z796⟩,⟨(R u91 Z1591 91),(R (R Z6414 u35 35) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2688 116),(R Z7538 u35 35),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3418⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3774,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1066 u22 22),(R Z5221 u22 22),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u98 Z2163 98),Z6940,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u116 Z2898 116),(R (R Z7773 u35 35) u40 40),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z483,(R Z4735 u8 8),Z483,Z483⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5460 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2376 u102 102),(R (R Z7218 u35 35) u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u121 Z3149 121)⟩,⟨⟨Z701,(R Z4913 u14 14),Z701,Z701⟩,⟨(R Z1495 u85 85),Z5869,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u57 Z2490 57),Z7409,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3279⟩,⟨⟨Z820,(R Z5070 u14 14),Z820,Z820⟩,⟨Z1635,Z6486,Z1635,Z1635⟩,⟨(R u101 Z2740 101),(R Z7577 u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3475⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3824,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1146 u85 85),Z5340,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2230 44),(R Z6969 u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2937 121),(R Z7809 u40 40),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z511,(R (R Z4765 u8 8) u14 14),Z511,Z511⟩,⟨Z1356,(R Z5507 u22 22),Z1356,Z1356⟩,⟨Z2401,(R Z7260 u35 35),Z2401,Z2401⟩,Z3194⟩,⟨⟨Z717,Z4943,Z717,Z717⟩,⟨Z1534,Z6082,Z1534,Z1534⟩,⟨(R u116 Z2568 116),(R Z7435 u35 35),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3300⟩,⟨⟨Z883,(R (R Z5091 u14 14) u22 22),Z883,Z883⟩,⟨Z1655,(R Z6582 u35 35),Z1655,Z1655⟩,⟨(R Z2800 u102 102),(R Z7634 u35 35),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3545⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3868,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1208,Z5372,Z1208,Z1208⟩,⟨(R u37 Z2278 37),(R Z7003 u35 35),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u44 (R u4 Z574 4) 44),(R (R Z4806 u8 8) u22 22),(R u44 (R u4 Z574 4) 44),(R u44 (R u4 Z574 4) 44)⟩,⟨(R u91 Z1390 91),Z5690,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2429 u103 103),Z7305,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3211⟩,⟨⟨(R u71 Z752 71),(R Z4964 u22 22),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1552,Z6303,Z1552,Z1552⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R Z7493 u40 40) u85 85),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3317⟩,⟨⟨Z932,(R Z5125 u14 14),Z932,Z932⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6626 u40 40),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2832,(R Z7665 u40 40),Z2832,Z2832⟩,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z941 27),(R Z5135 u14 14),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1883 37),Z6678,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2841,Z7677,Z2841,Z2841⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3881,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5389,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z2304 101),(R Z7010 u40 40),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u44 (R u4 Z585 4) 44),(R Z4825 u8 8),(R u44 (R u4 Z585 4) 44),(R u44 (R u4 Z585 4) 44)⟩,⟨(R u27 Z1397 27),Z5735,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2435,Z7332,Z2435,Z2435⟩,Z3240⟩,⟨⟨Z760,Z4989,Z760,Z760⟩,⟨(R u27 Z1564 27),(R Z6320 u40 40),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2630 116),Z7510,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3745,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1011 u52 52),(R Z5188 u14 14),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z2112 u97 97),Z6920,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u116 Z2886 116),(R Z7710 u40 40),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4279,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1250,(R Z5432 u22 22),Z1250,Z1250⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z7194 u40 40),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,(R Z3101 u108 108)⟩,⟨⟨Z647,(R Z4887 u8 8),Z647,Z647⟩,⟨(R u91 Z1430 91),Z5819,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2471,(R Z7371 u40 40),Z2471,Z2471⟩,Z3268⟩,⟨⟨Z805,Z5040,Z805,Z805⟩,⟨Z1606,Z6450,Z1606,Z1606⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7545 u40 40),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3792,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1134,(R Z5313 u22 22),Z1134,Z1134⟩,⟨Z2214,Z6947,Z2214,Z2214⟩,⟨(R u116 Z2904 116),(R Z7785 u35 35),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z492,(R Z4740 u8 8),Z492,Z492⟩,⟨Z1329,(R Z5477 u22 22),Z1329,Z1329⟩,⟨Z2382,Z7232,Z2382,Z2382⟩,Z3172⟩,⟨⟨Z706,(R Z4918 u14 14),Z706,Z706⟩,⟨Z1504,Z6042,Z1504,Z1504⟩,⟨(R u121 Z2525 121),(R Z7420 u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3284⟩,⟨⟨Z826,(R Z5076 u14 14),Z826,Z826⟩,⟨Z1644,(R Z6502 u40 40),Z1644,Z1644⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7587 u85 85),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3508⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3830,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R Z1172 u7 7),Z5351,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨(R u44 Z2235 44),Z6976,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2944 121),(R Z7817 u40 40),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4777 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1378 91),Z5569,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2407,(R Z7267 u40 40),Z2407,Z2407⟩,Z3200⟩,⟨⟨Z722,(R Z4952 u22 22),Z722,Z722⟩,⟨Z1540,(R Z6202 u40 40),Z1540,Z1540⟩,⟨(R u116 Z2578 116),(R Z7456 u35 35),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3305⟩,⟨⟨(R Z906 u22 22),(R (R Z5099 u14 14) u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6600 u35 35),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2806,Z7641,Z2806,Z2806⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3618,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z971 91),(R Z5146 u14 14),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6901,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2850,Z7685,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z387 71),(R (R Z3979 u8 8) u14 14),(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1230,Z5400,Z1230,Z1230⟩,⟨(R u101 Z2313 101),(R Z7015 u40 40),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4845 u8 8),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u27 Z1401 27),Z5745,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2441 44),Z7338,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3251⟩,⟨⟨(R u71 Z768 71),Z5008,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1571 27),Z6354,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2675 116),Z7519,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3750,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1026,(R Z5192 u14 14),Z1026,Z1026⟩,⟨(R u44 Z2130 44),Z6930,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u116 Z2891 116),Z7724,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4323 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5442 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2361,Z7201,Z2361,Z2361⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z666 u69 69),(R Z4905 u14 14),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1461,Z5845,Z1461,Z1461⟩,⟨Z2481,(R Z7376 u40 40),Z2481,Z2481⟩,Z3272⟩,⟨⟨Z809,Z5053,Z809,Z809⟩,⟨Z1622,(R Z6464 u40 40),Z1622,Z1622⟩,⟨(R u37 Z2703 37),Z7558,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3463⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3814,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1138,(R Z5320 u22 22),Z1138,Z1138⟩,⟨(R Z2221 u108 108),Z6954,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2929 57),(R Z7794 u35 35),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z500,(R Z4747 u8 8),Z500,Z500⟩,⟨Z1345,(R Z5489 u22 22),Z1345,Z1345⟩,⟨Z2390,Z7237,Z2390,Z2390⟩,Z3178⟩,⟨⟨Z710,(R Z4922 u22 22),Z710,Z710⟩,⟨(R (R Z1525 u14 14) u22 22),Z6056,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2541,(R Z7425 u35 35),Z2541,Z2541⟩,Z3293⟩,⟨⟨Z830,(R Z5084 u14 14),Z830,Z830⟩,⟨Z1648,Z6516,Z1648,Z1648⟩,⟨Z2783,(R (R Z7602 u35 35) u85 85),Z2783,Z2783⟩,Z3521⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3841,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1183,Z5361,Z1183,Z1183⟩,⟨(R u44 Z2239 44),Z6981,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z554 91),(R Z4791 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1382 91),Z5601,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2414,Z7282,Z2414,Z2414⟩,Z3204⟩,⟨⟨Z727,(R Z4957 u22 22),Z727,Z727⟩,⟨Z1545,Z6246,Z1545,Z1545⟩,⟨(R u116 Z2582 116),(R Z7462 u40 40),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3310⟩,⟨⟨Z914,(R Z5111 u14 14),Z914,Z914⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R Z6610 u40 40),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2816,(R Z7655 u35 35),Z2816,Z2816⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z980 91),(R Z5173 u14 14),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2059 u100 100) u102 102) u103 103),Z6905,(R (R (R Z2059 u100 100) u102 102) u103 103),(R (R (R Z2059 u100 100) u102 102) u103 103)⟩,⟨(R Z2857 u103 103),(R Z7699 u35 35),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z394,Z4095,Z394,Z394⟩,⟨Z1236,Z5412,Z1236,Z1236⟩,⟨(R u101 Z2322 101),Z7028,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z4857 u8 8),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1422 91),Z5750,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2448 44),(R Z7344 u35 35),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3259⟩,⟨⟨Z783,Z5022,Z783,Z783⟩,⟨(R u91 Z1585 91),(R Z6372 u40 40),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2682 116),(R Z7534 u35 35),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1036 u68 68),(R Z5215 u22 22),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u98 Z2160 98),Z6934,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2895,Z7732,Z2895,Z2895⟩⟩,⟨⟨(R Z480 u14 14),Z4671,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5452 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2368,Z7209,Z2368,Z2368⟩,(R u121 Z3142 121)⟩,⟨⟨Z698,(R Z4909 u14 14),Z698,Z698⟩,⟨Z1477,Z5850,Z1477,Z1477⟩,⟨Z2485,(R Z7403 u40 40),Z2485,Z2485⟩,Z3276⟩,⟨⟨Z815,(R Z5062 u14 14),Z815,Z815⟩,⟨Z1629,Z6476,Z1629,Z1629⟩,⟨(R u101 Z2732 101),Z7565,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3471⟩⟩,⟨⟨⟨(R u36 (R u4 Z151 4) 36),Z3820,(R u36 (R u4 Z151 4) 36),(R u36 (R u4 Z151 4) 36)⟩,⟨(R Z1143 u85 85),Z5329,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2227 44),(R (R Z6962 u35 35) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2933 121),(R Z7805 u40 40),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z508,(R (R Z4757 u8 8) u14 14),Z508,Z508⟩,⟨Z1351,(R Z5493 u22 22),Z1351,Z1351⟩,⟨Z2398,Z7245,Z2398,Z2398⟩,Z3187⟩,⟨⟨Z714,Z4939,Z714,Z714⟩,⟨Z1530,(R Z6071 u40 40),Z1530,Z1530⟩,⟨(R (R Z2564 u34 34) u52 52),Z7431,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,Z3297⟩,⟨⟨(R u65 Z859 65),(R (R Z5088 u14 14) u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1652,(R (R Z6570 u35 35) u40 40),Z1652,Z1652⟩,⟨Z2792,(R (R Z7610 u40 40) u85 85),Z2792,Z2792⟩,Z3536⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z3860,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1196 u85 85),Z5369,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6989,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R u57 Z2953 57)⟩,⟨⟨Z560,(R (R Z4800 u8 8) u22 22),Z560,Z560⟩,⟨(R u91 Z1387 91),Z5637,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2421,Z7295,Z2421,Z2421⟩,Z3208⟩,⟨⟨(R Z748 u7 7),(R Z4961 u22 22),(R Z748 u7 7),(R Z748 u7 7)⟩,⟨Z1549,Z6282,Z1549,Z1549⟩,⟨(R u98 Z2587 98),(R Z7467 u40 40),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3314⟩,⟨⟨Z926,(R Z5119 u14 14),Z926,Z926⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R Z6620 u40 40),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨Z2829,(R Z7661 u40 40),Z2829,Z2829⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z995 4),(R Z5177 u14 14),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u121 Z2096 121),Z6914,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2863,(R Z7704 u35 35),Z2863,Z2863⟩⟩,⟨⟨Z406,(R Z4175 u14 14),Z406,Z406⟩,⟨Z1241,Z5416,Z1241,Z1241⟩,⟨Z2341,Z7036,Z2341,Z2341⟩,Z3052⟩,⟨⟨(R Z640 u14 14),(R Z4882 u8 8),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1426 91),Z5793,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2464,(R Z7365 u35 35),Z2464,Z2464⟩,Z3264⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z5032,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u91 Z1592 91),(R (R Z6418 u40 40) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2691 116),(R Z7540 u40 40),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1067 u22 22),Z5228,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z2166 u108 108),Z6943,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2900,(R (R Z7774 u35 35) u40 40),Z2900,Z2900⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4736 u8 8) u22 22),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1307,(R Z5461 u22 22),Z1307,Z1307⟩,⟨(R Z2377 u102 102),(R (R Z7219 u40 40) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u121 Z3150 121)⟩,⟨⟨Z702,(R Z4914 u14 14),Z702,Z702⟩,⟨(R Z1498 u85 85),Z5870,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2511,(R Z7411 u85 85),Z2511,Z2511⟩,Z3280⟩,⟨⟨Z821,(R Z5072 u14 14),Z821,Z821⟩,⟨Z1640,Z6488,Z1640,Z1640⟩,⟨(R Z2748 u85 85),(R (R Z7579 u35 35) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3489⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3825,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1147,Z5341,Z1147,Z1147⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z6970 u85 85),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2940 121),(R Z7810 u40 40),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4766 u8 8) u14 14),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1357,(R Z5508 u22 22),Z1357,Z1357⟩,⟨Z2402,(R Z7262 u35 35),Z2402,Z2402⟩,Z3196⟩,⟨⟨Z718,Z4944,Z718,Z718⟩,⟨Z1535,Z6090,Z1535,Z1535⟩,⟨(R u116 (R u98 Z2570 98) 116),(R Z7436 u40 40),(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,Z3301⟩,⟨⟨Z887,(R (R Z5093 u14 14) u22 22),Z887,Z887⟩,⟨Z1656,(R Z6590 u35 35),Z1656,Z1656⟩,⟨(R Z2802 u102 102),(R Z7635 u40 40),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3546⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z3874,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1210,Z5382,Z1210,Z1210⟩,⟨(R u37 Z2281 37),(R Z7004 u35 35),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u4 Z576 4),(R (R Z4809 u8 8) u22 22),(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u91 Z1391 91),Z5691,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2430 u103 103),(R Z7311 u35 35),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3219⟩,⟨⟨Z754,(R Z4965 u22 22),Z754,Z754⟩,⟨(R u27 Z1554 27),(R Z6314 u35 35),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2621 116),(R Z7504 u40 40),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3321⟩,⟨⟨Z933,(R Z5127 u14 14),Z933,Z933⟩,⟨(R u37 Z1879 37),(R Z6628 u40 40),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2834,(R Z7666 u40 40),Z2834,Z2834⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z945 27),(R Z5136 u14 14),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),Z6702,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2843,Z7679,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z381 71),Z3883,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5390,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z2307 101),(R Z7011 u40 40),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z592,(R Z4831 u8 8),Z592,Z592⟩,⟨(R u27 Z1398 27),Z5736,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2436 44),(R Z7334 u35 35),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3245⟩,⟨⟨(R u71 Z761 71),Z4999,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1565 27),Z6326,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,Z7511,Z2639,Z2639⟩,Z3372⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3746,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1016,(R Z5189 u14 14),Z1016,Z1016⟩,⟨Z2117,(R Z6923 u35 35),Z2117,Z2117⟩,⟨Z2888,(R Z7711 u40 40),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z437 65),Z4301,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1251,(R Z5436 u22 22),Z1251,Z1251⟩,⟨(R (R Z2355 u14 14) u38 38),Z7196,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨Z648,(R Z4888 u8 8),Z648,Z648⟩,⟨Z1446,Z5820,Z1446,Z1446⟩,⟨Z2475,(R Z7372 u40 40),Z2475,Z2475⟩,Z3269⟩,⟨⟨Z806,Z5041,Z806,Z806⟩,⟨Z1614,Z6452,Z1614,Z1614⟩,⟨(R u116 (R Z2698 u100 100) 116),Z7554,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3447⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3810,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,(R Z5314 u22 22),Z1135,Z1135⟩,⟨(R Z2217 u108 108),(R Z6950 u35 35),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2905,(R Z7786 u35 35),Z2905,Z2905⟩⟩,⟨⟨Z495,(R Z4742 u8 8),Z495,Z495⟩,⟨Z1330,(R Z5478 u22 22),Z1330,Z1330⟩,⟨Z2387,Z7233,Z2387,Z2387⟩,Z3173⟩,⟨⟨Z707,(R Z4919 u14 14),Z707,Z707⟩,⟨Z1507,(R Z6050 u85 85),Z1507,Z1507⟩,⟨(R u121 Z2529 121),(R Z7421 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3288⟩,⟨⟨Z827,(R Z5077 u14 14),Z827,Z827⟩,⟨Z1645,(R Z6503 u40 40),Z1645,Z1645⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z7597 u35 35) u40 40) u85 85),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3509⟩⟩,⟨⟨⟨(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),Z3832,(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38)⟩,⟨(R Z1173 u7 7),Z5352,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 Z2236 44),Z6977,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2945 121),Z7836,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4783 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1379 91),Z5570,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2409,(R Z7269 u40 40),Z2409,Z2409⟩,Z3201⟩,⟨⟨Z723,(R Z4953 u22 22),Z723,Z723⟩,⟨Z1541,(R Z6204 u40 40),Z1541,Z1541⟩,⟨(R u116 (R u98 Z2579 98) 116),(R Z7458 u35 35),(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,Z3307⟩,⟨⟨(R Z908 u22 22),(R (R Z5100 u14 14) u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u98 Z1758 98),(R Z6606 u40 40),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2808,Z7642,Z2808,Z2808⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z973 91),(R Z5158 u14 14),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1972 37),Z6902,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2853 u103 103),Z7686,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u71 Z388 71),(R Z4035 u8 8),(R u71 Z388 71),(R u71 Z388 71)⟩,⟨Z1231,Z5401,Z1231,Z1231⟩,⟨(R u101 Z2316 101),Z7024,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z614 u108 108),(R Z4847 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1403 27),Z5747,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2442 44),Z7340,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3252⟩,⟨⟨(R u71 Z770 71),Z5010,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1572 27),(R Z6369 u40 40),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2677 116),Z7521,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3752,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u116 Z1028 116),Z5206,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u98 Z2148 98),Z6931,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u116 Z2892 116),Z7725,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z455,(R Z4343 u22 22),Z455,Z455⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5443 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2362,Z7203,Z2362,Z2362⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z668 u69 69),(R (R Z4906 u14 14) u22 22),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1469,Z5847,Z1469,Z1469⟩,⟨(R Z2482 u108 108),Z7391,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3273⟩,⟨⟨Z811,Z5056,Z811,Z811⟩,⟨Z1625,Z6470,Z1625,Z1625⟩,⟨(R u37 Z2710 37),Z7559,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1139,(R Z5324 u22 22),Z1139,Z1139⟩,⟨Z2222,Z6956,Z2222,Z2222⟩,⟨(R u121 Z2930 121),(R Z7795 u35 35),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z501,(R Z4748 u8 8),Z501,Z501⟩,⟨Z1347,(R Z5490 u22 22),Z1347,Z1347⟩,⟨Z2391,(R Z7239 u35 35),Z2391,Z2391⟩,Z3180⟩,⟨⟨Z711,Z4930,Z711,Z711⟩,⟨(R (R Z1526 u14 14) u22 22),(R Z6066 u35 35),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨Z2548,(R Z7426 u40 40),Z2548,Z2548⟩,Z3294⟩,⟨⟨(R u1 Z836 1),(R Z5085 u14 14),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1649,Z6530,Z1649,Z1649⟩,⟨Z2786,(R (R Z7606 u40 40) u85 85),Z2786,Z2786⟩,Z3522⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z3854,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u71 Z1184 71),Z5362,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z6983 u35 35),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z555 91),(R Z4792 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1383 91),Z5634,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2415,Z7286,Z2415,Z2415⟩,Z3205⟩,⟨⟨Z728,(R Z4958 u22 22),Z728,Z728⟩,⟨Z1546,(R Z6258 u35 35),Z1546,Z1546⟩,⟨(R u116 (R u98 Z2583 98) 116),(R Z7463 u40 40),(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,Z3311⟩,⟨⟨Z920,(R Z5113 u14 14),Z920,Z920⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z6611 u40 40),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2823,(R Z7657 u35 35),Z2823,Z2823⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3666,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z985,(R Z5174 u14 14),Z985,Z985⟩,⟨(R (R (R Z2060 u100 100) u102 102) u103 103),(R Z6908 u35 35),(R (R (R Z2060 u100 100) u102 102) u103 103),(R (R (R Z2060 u100 100) u102 102) u103 103)⟩,⟨(R Z2858 u103 103),(R Z7700 u35 35),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z395,(R (R Z4131 u14 14) u22 22),Z395,Z395⟩,⟨Z1237,Z5413,Z1237,Z1237⟩,⟨Z2325,Z7030,Z2325,Z2325⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z618,(R Z4872 u8 8),Z618,Z618⟩,⟨(R u91 Z1423 91),Z5751,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2451,(R Z7345 u40 40),Z2451,Z2451⟩,Z3260⟩,⟨⟨Z784,Z5025,Z784,Z784⟩,⟨(R u91 Z1586 91),Z6390,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2684 116),(R Z7536 u35 35),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1063 u22 22),(R Z5218 u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u98 Z2161 98),(R Z6937 u35 35),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u116 Z2896 116),(R (R Z7770 u35 35) u40 40),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R Z481 u14 14),Z4731,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5456 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2371,Z7212,Z2371,Z2371⟩,(R u121 Z3143 121)⟩,⟨⟨Z699,(R Z4910 u14 14),Z699,Z699⟩,⟨Z1483,Z5851,Z1483,Z1483⟩,⟨(R Z2486 u108 108),Z7405,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3277⟩,⟨⟨Z817,(R Z5065 u14 14),Z817,Z817⟩,⟨Z1631,Z6482,Z1631,Z1631⟩,⟨(R u101 Z2734 101),Z7566,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3472⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z3822,(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,⟨(R Z1144 u85 85),Z5338,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6963 u40 40) u85 85),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z2934 121),(R Z7806 u40 40),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z509,(R (R Z4761 u8 8) u14 14),Z509,Z509⟩,⟨Z1354,(R Z5503 u22 22),Z1354,Z1354⟩,⟨Z2399,(R (R Z7257 u35 35) u40 40),Z2399,Z2399⟩,Z3188⟩,⟨⟨Z715,Z4940,Z715,Z715⟩,⟨Z1531,(R Z6072 u40 40),Z1531,Z1531⟩,⟨(R (R Z2565 u34 34) u52 52),Z7432,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3298⟩,⟨⟨(R u65 Z866 65),(R (R Z5089 u14 14) u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1653,(R (R Z6571 u35 35) u40 40),Z1653,Z1653⟩,⟨Z2794,(R (R Z7611 u40 40) u85 85),Z2794,Z2794⟩,Z3539⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3861,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1201,Z5370,Z1201,Z1201⟩,⟨(R u44 Z2246 44),Z6991,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u57 Z2955 57)⟩,⟨⟨Z565,(R (R Z4801 u8 8) u22 22),Z565,Z565⟩,⟨(R u91 Z1388 91),Z5656,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2424,(R Z7298 u35 35),Z2424,Z2424⟩,Z3209⟩,⟨⟨(R Z750 u7 7),(R Z4962 u22 22),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1550,Z6301,Z1550,Z1550⟩,⟨Z2594,Z7482,Z2594,Z2594⟩,Z3315⟩,⟨⟨Z930,(R Z5120 u14 14),Z930,Z930⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R Z6622 u40 40),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨Z2830,(R Z7662 u40 40),Z2830,Z2830⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z1001 4),(R Z5181 u14 14),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u121 Z2100 121),Z6915,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2868,(R Z7706 u40 40),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z408 1),Z4261,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1245,Z5417,Z1245,Z1245⟩,⟨(R Z2350 u38 38),(R Z7180 u40 40),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3074 u52 52)⟩,⟨⟨(R Z642 u14 14),(R Z4883 u8 8),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1427 91),Z5798,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2465,(R Z7367 u35 35),Z2465,Z2465⟩,Z3265⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z5033,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u91 Z1596 91),(R (R Z6420 u40 40) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z7541 u40 40),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3441⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3778,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1068,Z5261,Z1068,Z1068⟩,⟨Z2170,Z6944,Z2170,Z2170⟩,⟨Z2901,(R (R Z7775 u35 35) u40 40),Z2901,Z2901⟩⟩,⟨⟨(R Z485 u14 14),(R Z4737 u8 8),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1318,(R Z5462 u22 22),Z1318,Z1318⟩,⟨(R Z2379 u102 102),Z7227,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3155⟩,⟨⟨Z703,(R Z4915 u14 14),Z703,Z703⟩,⟨(R Z1499 u85 85),Z5871,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2516 121),(R (R Z7414 u35 35) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3281⟩,⟨⟨Z823,(R (R Z5073 u14 14) u22 22),Z823,Z823⟩,⟨Z1641,Z6490,Z1641,Z1641⟩,⟨Z2753,(R (R Z7580 u40 40) u85 85),Z2753,Z2753⟩,Z3491⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3826,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1148,Z5345,Z1148,Z1148⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6971,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2941 121),(R Z7811 u40 40),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4767 u8 8) u14 14),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1358,Z5535,Z1358,Z1358⟩,⟨Z2403,(R Z7263 u35 35),Z2403,Z2403⟩,Z3197⟩,⟨⟨Z719,Z4945,Z719,Z719⟩,⟨Z1536,Z6094,Z1536,Z1536⟩,⟨(R u116 Z2571 116),Z7439,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3302⟩,⟨⟨Z898,(R (R Z5095 u14 14) u22 22),Z898,Z898⟩,⟨Z1657,(R Z6592 u35 35),Z1657,Z1657⟩,⟨(R Z2803 u102 102),Z7637,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3547⟩⟩,⟨⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z3875,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨Z1219,Z5383,Z1219,Z1219⟩,⟨(R u37 Z2284 37),(R Z7006 u35 35),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u44 Z578 44),(R (R Z4811 u8 8) u22 22),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1393 91),Z5692,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2432 u103 103),(R Z7312 u40 40),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3233⟩,⟨⟨(R u71 Z755 71),Z4972,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u27 Z1558 27),(R Z6317 u40 40),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2623 116),Z7506,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3326⟩,⟨⟨Z934,(R Z5129 u14 14),Z934,Z934⟩,⟨(R u37 Z1880 37),Z6662,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2836,Z7673,Z2836,Z2836⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z954 27),(R Z5141 u14 14),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6706,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2845,Z7680,Z2845,Z2845⟩⟩,⟨⟨(R u71 Z382 71),Z3884,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5394,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z2310 101),(R Z7013 u40 40),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z603,(R Z4838 u8 8),Z603,Z603⟩,⟨(R u27 Z1399 27),Z5737,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2438,(R Z7335 u40 40),Z2438,Z2438⟩,Z3246⟩,⟨⟨(R u71 Z764 71),Z5005,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1566 27),Z6338,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2646,(R Z7514 u40 40),Z2646,Z2646⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3747,Z35,Z35⟩,⟨(R u116 Z1019 116),(R Z5190 u14 14),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u44 Z2118 44),(R Z6924 u40 40),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2889,Z7718,Z2889,Z2889⟩⟩,⟨⟨(R u65 Z441 65),Z4303,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1252,(R Z5439 u22 22),Z1252,Z1252⟩,⟨Z2356,Z7199,Z2356,Z2356⟩,(R u57 Z3112 57)⟩,⟨⟨Z660,(R Z4899 u8 8),Z660,Z660⟩,⟨Z1447,Z5832,Z1447,Z1447⟩,⟨Z2476,(R Z7374 u40 40),Z2476,Z2476⟩,Z3270⟩,⟨⟨Z807,Z5051,Z807,Z807⟩,⟨Z1620,(R Z6458 u35 35),Z1620,Z1620⟩,⟨(R u116 (R Z2699 u100 100) 116),Z7555,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3811,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1136,(R Z5315 u22 22),Z1136,Z1136⟩,⟨(R Z2219 u108 108),(R Z6951 u40 40),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2909,(R Z7788 u35 35),Z2909,Z2909⟩⟩,⟨⟨Z498,(R Z4744 u8 8),Z498,Z498⟩,⟨Z1331,(R Z5484 u22 22),Z1331,Z1331⟩,⟨Z2388,Z7235,Z2388,Z2388⟩,Z3174⟩,⟨⟨Z708,(R Z4920 u14 14),Z708,Z708⟩,⟨Z1513,(R Z6052 u85 85),Z1513,Z1513⟩,⟨(R u121 Z2532 121),(R Z7422 u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3291⟩,⟨⟨Z828,(R Z5081 u14 14),Z828,Z828⟩,⟨Z1646,(R Z6504 u40 40),Z1646,Z1646⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7599 u35 35) u85 85),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3517⟩⟩,⟨⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),Z3835,(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨(R u71 Z1180 71),Z5356,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6979,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨Z2946,Z7847,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4784 u8 8) u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1380 91),Z5571,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2411,(R Z7270 u40 40),Z2411,Z2411⟩,Z3202⟩,⟨⟨Z724,(R Z4954 u22 22),Z724,Z724⟩,⟨Z1542,Z6222,Z1542,Z1542⟩,⟨(R u116 Z2580 116),(R Z7459 u35 35),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3308⟩,⟨⟨(R Z909 u22 22),(R (R Z5101 u14 14) u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z6608 u40 40),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2811,(R (R Z7652 u35 35) u40 40),Z2811,Z2811⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z977 91),(R Z5166 u14 14),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2057,Z6903,Z2057,Z2057⟩,⟨(R Z2855 u103 103),Z7687,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u71 Z389 71),(R Z4051 u14 14),(R u71 Z389 71),(R u71 Z389 71)⟩,⟨Z1233,Z5402,Z1233,Z1233⟩,⟨(R u101 Z2317 101),Z7025,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4852 u8 8),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u27 Z1404 27),Z5748,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2445,Z7341,Z2445,Z2445⟩,Z3257⟩,⟨⟨Z773,Z5011,Z773,Z773⟩,⟨(R u91 Z1580 91),(R Z6370 u40 40),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2678 116),(R (R Z7531 u35 35) u40 40),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 Z1030 116),(R Z5209 u22 22),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2150,Z6932,Z2150,Z2150⟩,⟨Z2893,Z7730,Z2893,Z2893⟩⟩,⟨⟨Z459,(R Z4355 u22 22),Z459,Z459⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5447 u22 22),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2365,(R Z7206 u35 35),Z2365,Z2365⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z669 u69 69),(R Z4907 u14 14),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1470,Z5848,Z1470,Z1470⟩,⟨(R Z2483 u108 108),Z7399,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3274⟩,⟨⟨Z812,(R (R Z5058 u14 14) u22 22),Z812,Z812⟩,⟨Z1626,Z6473,Z1626,Z1626⟩,⟨(R u37 Z2716 37),Z7560,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,(R Z5325 u22 22),Z1141,Z1141⟩,⟨(R u44 Z2224 44),Z6957,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2931 121),(R Z7796 u35 35),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z506,(R Z4749 u8 8),Z506,Z506⟩,⟨Z1348,(R Z5491 u22 22),Z1348,Z1348⟩,⟨Z2392,(R Z7240 u40 40),Z2392,Z2392⟩,Z3181⟩,⟨⟨Z712,Z4933,Z712,Z712⟩,⟨Z1528,(R Z6069 u40 40),Z1528,Z1528⟩,⟨Z2559,Z7428,Z2559,Z2559⟩,Z3295⟩,⟨⟨(R u1 Z840 1),(R Z5086 u14 14),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1650,Z6532,Z1650,Z1650⟩,⟨Z2788,(R (R Z7607 u40 40) u85 85),Z2788,Z2788⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z3858,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u71 Z1193 71),Z5364,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6984 u40 40),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z557 91),(R Z4796 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1384 91),Z5635,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2418,Z7293,Z2418,Z2418⟩,Z3206⟩,⟨⟨Z737,(R Z4959 u22 22),Z737,Z737⟩,⟨Z1547,(R Z6262 u40 40),Z1547,Z1547⟩,⟨(R u98 Z2584 98),(R Z7465 u40 40),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3312⟩,⟨⟨Z921,(R Z5115 u14 14),Z921,Z921⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6612 u40 40),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2827,(R Z7658 u35 35),Z2827,Z2827⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R Z5175 u14 14),Z989,Z989⟩,⟨(R (R Z2061 u102 102) u103 103),(R Z6909 u40 40),(R (R Z2061 u102 102) u103 103),(R (R Z2061 u102 102) u103 103)⟩,⟨Z2859,(R Z7702 u35 35),Z2859,Z2859⟩⟩,⟨⟨Z399,(R Z4147 u14 14),Z399,Z399⟩,⟨Z1238,Z5414,Z1238,Z1238⟩,⟨Z2329,Z7034,Z2329,Z2329⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z634,(R Z4873 u8 8),Z634,Z634⟩,⟨(R u91 Z1424 91),Z5752,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2454 44),Z7348,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3262⟩,⟨⟨Z787,Z5026,Z787,Z787⟩,⟨(R u91 Z1590 91),(R Z6402 u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2686 116),(R Z7537 u35 35),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1065 u22 22),(R Z5220 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2162,(R Z6938 u40 40),Z2162,Z2162⟩,⟨(R u116 Z2897 116),(R (R Z7771 u35 35) u40 40),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z482 u14 14),(R (R Z4733 u8 8) u14 14),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5457 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2374,Z7213,Z2374,Z2374⟩,(R u121 Z3144 121)⟩,⟨⟨Z700,(R Z4912 u14 14),Z700,Z700⟩,⟨(R Z1494 u85 85),Z5852,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2487 u108 108),Z7408,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3278⟩,⟨⟨Z818,(R Z5066 u14 14),Z818,Z818⟩,⟨Z1634,Z6484,Z1634,Z1634⟩,⟨(R u101 Z2738 101),(R (R Z7570 u40 40) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3473⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3823,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨(R Z1145 u85 85),Z5339,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2229 44),(R Z6965 u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2935 121),(R Z7807 u40 40),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z510,(R (R Z4764 u8 8) u14 14),Z510,Z510⟩,⟨Z1355,(R Z5506 u22 22),Z1355,Z1355⟩,⟨Z2400,(R Z7259 u35 35),Z2400,Z2400⟩,Z3193⟩,⟨⟨Z716,Z4941,Z716,Z716⟩,⟨Z1533,Z6078,Z1533,Z1533⟩,⟨(R (R Z2567 u34 34) u52 52),Z7433,(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,Z3299⟩,⟨⟨(R Z878 u85 85),(R (R Z5090 u14 14) u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1654,(R (R Z6572 u35 35) u40 40),Z1654,Z1654⟩,⟨Z2797,(R Z7626 u85 85),Z2797,Z2797⟩,Z3542⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3866,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1206,Z5371,Z1206,Z1206⟩,⟨Z2276,(R (R Z7001 u35 35) u40 40),Z2276,Z2276⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z570 4),(R (R Z4802 u8 8) u22 22),(R u4 Z570 4),(R u4 Z570 4)⟩,⟨(R u91 Z1389 91),Z5661,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,(R Z7299 u40 40),Z2427,Z2427⟩,Z3210⟩,⟨⟨Z751,(R Z4963 u22 22),Z751,Z751⟩,⟨Z1551,Z6302,Z1551,Z1551⟩,⟨(R Z2616 u52 52),Z7486,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3316⟩,⟨⟨Z931,(R Z5121 u14 14),Z931,Z931⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z6624 u40 40),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨Z2831,(R Z7664 u40 40),Z2831,Z2831⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z1003 4),(R Z5184 u14 14),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u121 Z2102 121),Z6916,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2874,(R Z7707 u40 40),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z411 1),Z4263,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1247,(R Z5424 u22 22),Z1247,Z1247⟩,⟨(R (R Z2351 u14 14) u38 38),Z7190,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,(R u116 Z3089 116)⟩,⟨⟨(R Z643 u14 14),(R Z4885 u8 8),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1428 91),Z5799,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2469,(R Z7368 u35 35),Z2469,Z2469⟩,Z3266⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z5038,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u91 Z1597 91),(R Z6426 u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2695 116),(R Z7543 u40 40),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3443⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3786,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1132,Z5266,Z1132,Z1132⟩,⟨Z2207,Z6945,Z2207,Z2207⟩,⟨(R u116 Z2902 116),(R Z7782 u35 35),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z488,(R Z4738 u8 8),Z488,Z488⟩,⟨Z1321,(R Z5463 u22 22),Z1321,Z1321⟩,⟨(R Z2380 u102 102),(R Z7229 u35 35),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3158⟩,⟨⟨Z704,(R Z4916 u14 14),Z704,Z704⟩,⟨Z1500,Z5872,Z1500,Z1500⟩,⟨(R u121 Z2519 121),(R (R Z7415 u40 40) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3282⟩,⟨⟨Z824,(R Z5074 u14 14),Z824,Z824⟩,⟨Z1642,Z6492,Z1642,Z1642⟩,⟨Z2764,(R Z7583 u85 85),Z2764,Z2764⟩,Z3495⟩⟩,⟨⟨⟨Z247,Z3828,Z247,Z247⟩,⟨Z1149,Z5349,Z1149,Z1149⟩,⟨(R u44 Z2233 44),(R Z6973 u35 35),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2942 121),(R Z7815 u40 40),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4769 u8 8) u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1364 27),Z5541,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2404,(R Z7264 u35 35),Z2404,Z2404⟩,Z3198⟩,⟨⟨Z720,Z4948,Z720,Z720⟩,⟨Z1537,Z6098,Z1537,Z1537⟩,⟨(R u98 Z2573 98),(R (R Z7453 u35 35) u40 40),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3303⟩,⟨⟨(R Z904 u22 22),(R (R Z5096 u14 14) u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1658,(R Z6594 u35 35),Z1658,Z1658⟩,⟨(R Z2804 u102 102),Z7638,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3548⟩⟩,⟨⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z3879,(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5385,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u37 Z2285 37),(R Z7007 u35 35),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u44 (R u4 Z580 4) 44),(R (R Z4812 u8 8) u22 22),(R u44 (R u4 Z580 4) 44),(R u44 (R u4 Z580 4) 44)⟩,⟨Z1394,Z5725,Z1394,Z1394⟩,⟨(R Z2433 u103 103),Z7317,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3234⟩,⟨⟨(R u71 Z758 71),Z4984,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u27 Z1559 27),(R Z6318 u40 40),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2626 116),Z7507,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3339⟩,⟨⟨Z935,(R Z5131 u14 14),Z935,Z935⟩,⟨(R u37 Z1881 37),Z6666,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2837,Z7675,Z2837,Z2837⟩,Z3603⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30288 ok30288)
