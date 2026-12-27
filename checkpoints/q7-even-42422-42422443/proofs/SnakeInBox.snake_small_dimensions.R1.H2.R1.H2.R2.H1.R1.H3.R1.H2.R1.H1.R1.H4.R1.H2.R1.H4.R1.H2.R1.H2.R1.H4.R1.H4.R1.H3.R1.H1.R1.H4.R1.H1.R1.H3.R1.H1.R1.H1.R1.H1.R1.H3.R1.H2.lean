import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 57349) (lf 57349)) (node (lf 88253503491431971867082756) (lf 1144021520621748288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559225) (lf 114360215797796) (lf 12953559225) (lf 12953559225)) (lf 128108474425509)) (node (node (lf 95668115988618) (lf 3342663) (lf 95668115988618) (lf 95668115988618)) (node (lf 1044936280432255140) (lf 8412490002516081475612) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 876611) (lf 6493974567954688507918) (lf 876611) (lf 876611)) (lf 136904835899561)) (node (node (lf 14429642899) (lf 3408255) (lf 14429642899) (lf 14429642899)) (node (lf 105564995961000) (lf 8486529186987256873000) (lf 105564995961000) (lf 105564995961000)) (node (lf 14832804051) (lf 8191237162221244547104) (lf 14832804051) (lf 14832804051)) (lf 7047094321)) (node (node (lf 1302559) (lf 1026913083346157608) (lf 1302559) (lf 1302559)) (node (lf 16778756283) (lf 10737836064) (lf 16778756283) (lf 16778756283)) (lf 9224371956933029675162) (lf 68727731888189))) (node (node (node (lf 1138823) (lf 3195173) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 1026938372113596502) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 103365904662576) (lf 1613893) (lf 1613893)) (lf 8707908163813707907236)) (node (node (lf 1812127763) (lf 3195229) (lf 1812127763) (lf 1812127763)) (node (lf 59927477755949) (lf 864776896805077020) (lf 59927477755949) (lf 59927477755949)) (node (lf 7315529805) (lf 7674737325460087685134) (lf 7315529805) (lf 7315529805)) (lf 16040960235)) (node (node (lf 828750302635278484) (lf 1035935126880305176) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103915996881045) (lf 954857685445673004) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 8781496945983028166692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121131109)) (node (node (lf 720663361889681550) (lf 107213927219244) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 68723839311925) (lf 122055320911886) (lf 68723839311925) (lf 68723839311925)) (lf 1135028616763703500) (lf 16980353213))) (node (node (node (lf 4630683653) (lf 3457327) (lf 4630683653) (lf 4630683653)) (node (lf 3154436103) (lf 1117019164512288870) (lf 3154436103) (lf 3154436103)) (node (lf 127008023060679) (lf 130854501072956) (lf 127008023060679) (lf 127008023060679)) (lf 131407143526599)) (node (node (lf 46732801155093) (lf 3309929) (lf 46732801155093) (lf 46732801155093)) (node (lf 34637770743823) (lf 9150611967044938924060) (lf 34637770743823) (lf 34637770743823)) (node (lf 7449731143) (lf 8560009910810986151962) (lf 7449731143) (lf 7449731143)) (lf 139104127590605)) (node (node (lf 6862900449933387776138) (lf 900805696709787676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12349390998) (lf 9298023806540972556346) (lf 12349390998) (lf 12349390998)) (node (lf 14430150809) (lf 8560226095687728234544) (lf 14430150809) (lf 14430150809)) (lf 16443416757)) (node (node (lf 2214830105) (lf 1116999921649516590) (lf 2214830105) (lf 2214830105)) (node (lf 139100906021021) (lf 129752305074196) (lf 139100906021021) (lf 139100906021021)) (lf 140202699579551) (lf 17114800321))) (node (node (node (lf 335897) (lf 3375425) (lf 335897) (lf 335897)) (node (lf 3825541157) (lf 7379409283991684235292) (lf 3825541157) (lf 3825541157)) (node (lf 114912455614661) (lf 127557308317776) (lf 114912455614661) (lf 114912455614661)) (lf 66527500754985)) (node (node (lf 6641530511650192507012) (lf 3408249) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719401) (lf 7379472340983537303592) (lf 3288719401) (lf 3288719401)) (node (lf 5839151123) (lf 8781587012478017601562) (lf 5839151123) (lf 5839151123)) (lf 140203773485287)) (node (node (lf 10478164998020239958036) (lf 878296495940796446) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12953526425) (lf 1117002666804510792) (lf 12953526425) (lf 12953526425)) (node (lf 6241869907) (lf 8707908145663846449220) (lf 6241869907) (lf 6241869907)) (lf 2056315)) (node (node (lf 105563922088092) (lf 954870335869190202) (lf 105563922088092) (lf 105563922088092)) (node (lf 4362592315) (lf 10737762336) (lf 4362592315) (lf 4362592315)) (lf 15772442787) (lf 3383707)))) (node (node (node (node (lf 286727) (lf 3424537) (lf 286727) (lf 286727)) (node (lf 88255274414894044026257412) (lf 1026930679290298440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115288670369) (lf 129753378816036) (lf 106115288670369) (lf 106115288670369)) (lf 134706081112293)) (node (node (lf 663567) (lf 3260747) (lf 663567) (lf 663567)) (node (lf 90068884532267570048622602) (lf 7822203199355556839452) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1794253) (lf 7231862345302922264590) (lf 1794253) (lf 1794253)) (lf 1117020816129425576)) (node (node (lf 7895918115861830975622) (lf 107212584452107) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417811) (lf 7084360466799689891884) (lf 417811) (lf 417811)) (node (lf 121510330785941) (lf 8560181050895361425440) (lf 121510330785941) (lf 121510330785941)) (lf 1657384043480219696)) (node (node (lf 52229017165851) (lf 1116985075893731368) (lf 52229017165851) (lf 52229017165851)) (node (lf 1548349) (lf 15972810803) (lf 1548349) (lf 1548349)) (lf 53332555767837) (lf 14020088513050675216444))) (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 126456924258400) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 120958090969136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892455)) (node (node (lf 10403094675) (lf 3162463) (lf 10403094675) (lf 10403094675)) (node (lf 130304812916909) (lf 8412616103305648078876) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432133) (lf 6493947549655459119124) (lf 14027432133) (lf 14027432133)) (lf 16846282987)) (node (node (lf 50031738707987) (lf 711654512359882780) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 9298113871936450363438) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12618104422856248672278) (lf 1071986461069115434) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389566549)) (node (node (lf 999886538786652302) (lf 1116987273641484332) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723570745373) (lf 84672327663636) (lf 68723570745373) (lf 68723570745373)) (lf 9298154428528259072156) (lf 139104127525053))) (node (node (node (lf 13221798021) (lf 3408183) (lf 13221798021) (lf 13221798021)) (node (lf 11342766215) (lf 1144050657881211000) (lf 11342766215) (lf 11342766215)) (node (lf 1035937878814244998) (lf 122058944790596) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1071984270166999238)) (node (node (lf 83418980840616371656237074) (lf 3342701) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 91277957943850287122137102) (lf 9298275991627431346204) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731087) (lf 7305703371390492999706) (lf 7449731087) (lf 7449731087)) (lf 1135037413930598604)) (node (node (lf 8043618172539877081226) (lf 963877533110681628) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825639449) (lf 8412670162993851039802) (lf 3825639449) (lf 3825639449)) (node (lf 16711852233) (lf 8707908134668730171440) (lf 16711852233) (lf 16711852233)) (lf 974935)) (node (node (lf 4362346521) (lf 954870335466537012) (lf 4362346521) (lf 4362346521)) (node (lf 106115557073053) (lf 10335109146) (lf 106115557073053) (lf 106115557073053)) (lf 139652943757470) (lf 17047716032))) (node (node (node (lf 122891) (lf 3547567) (lf 122891) (lf 122891)) (node (lf 97318121824421) (lf 7084306414808068325404) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035271) (lf 127558113624156) (lf 128107132035271) (lf 128107132035271)) (lf 66527500738601)) (node (node (lf 7822230220957683957892) (lf 3506553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362477613) (lf 7822257249148155150376) (lf 4362477613) (lf 4362477613)) (node (lf 14698586323) (lf 8707601881097975398432) (lf 14698586323) (lf 14698586323)) (lf 131407344877742)) (node (node (lf 103914386186389) (lf 1026907585788018718) (lf 103914386186389) (lf 103914386186389)) (node (lf 9150449853405299277976) (lf 9150620998433449492552) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6107586587) (lf 8781587036667273412678) (lf 6107586587) (lf 6107586587)) (lf 8523833403)) (node (node (lf 2886000675) (lf 1035935129162006586) (lf 2886000675) (lf 2886000675)) (node (lf 4228341807) (lf 108862389141536) (lf 4228341807) (lf 4228341807)) (lf 55531981545509) (lf 3326217)))) (node (node (node (node (lf 548883) (lf 3244315) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 1144024269602144328) (lf 125905424130211) (lf 125905424130211)) (node (lf 869298094524989600) (lf 13153894442) (lf 869298094524989600) (lf 869298094524989600)) (lf 134705812644005)) (node (node (lf 663585) (lf 3391829) (lf 663585) (lf 663585)) (node (lf 26941055131685) (lf 7379508363183486566428) (lf 26941055131685) (lf 26941055131685)) (node (lf 1925315) (lf 8117360104038119899150) (lf 1925315) (lf 1925315)) (lf 7449976939)) (node (node (lf 10330428900450345598996) (lf 878297595049787416) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661720085) (lf 7379535393577343860780) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832803989) (lf 8707908125872637149216) (lf 14832803989) (lf 14832803989)) (lf 2007267)) (node (node (lf 88521357615247) (lf 878300894926897196) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311931) (lf 90169483231246) (lf 68723839311931) (lf 68723839311931)) (lf 105181121531399715726983244) (lf 139105067180253))) (node (node (node (lf 1597587) (lf 3522857) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 1035953267949748324) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167502018) (lf 130853695766576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 61029808365639)) (node (node (lf 14161240211) (lf 3318163) (lf 14161240211) (lf 14161240211)) (node (lf 129754184655012) (lf 8412670146501176623132) (lf 129754184655012) (lf 129754184655012)) (node (lf 15906480325) (lf 8707583860102396117012) (lf 15906480325) (lf 15906480325)) (lf 8389501029)) (node (node (lf 85232590957988797898440714) (lf 774704907143184412) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1098981675319459988) (lf 837768493180338228) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14967038103) (lf 7674728336952530599984) (lf 14967038103) (lf 14967038103)) (lf 16980582645)) (node (node (lf 35736342749213) (lf 1144008871808360492) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714830349899516968988) (lf 96766955749396) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 69825498701911) (lf 14093884496544902398014))) (node (node (node (lf 4764852231) (lf 3391803) (lf 4764852231) (lf 4764852231)) (node (lf 11745419399) (lf 702645111196188696) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 114362497499206) (lf 44535120453701) (lf 44535120453701)) (lf 1071983720075411622)) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (node (lf 131403384938639) (lf 756691605259616286) (lf 131403384938639) (lf 131403384938639)) (node (lf 663625) (lf 8560081968405024210970) (lf 663625) (lf 663625)) (lf 9298226494919463764140)) (node (node (lf 51129505521691) (lf 1035935127148740636) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120705081) (lf 1135009369001033786) (lf 8120705081) (lf 8120705081)) (node (lf 136353804878024) (lf 8781541995173441486908) (lf 136353804878024) (lf 136353804878024)) (lf 13872496543863466164280)) (node (node (lf 87046201075363972919820312) (lf 1026927929504596020) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 139100905971885) (lf 108861986488346) (lf 139100905971885) (lf 139100905971885)) (lf 53332555735073) (lf 3195139))) (node (node (node (lf 1269899) (lf 3260741) (lf 1269899) (lf 1269899)) (node (lf 128104984289445) (lf 8412471988117571960860) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638077641) (lf 129757271130206) (lf 15638077641) (lf 15638077641)) (lf 7047028777)) (node (node (lf 5838675991) (lf 3375485) (lf 5838675991) (lf 5838675991)) (node (lf 97318524526761) (lf 7379562412976084877352) (lf 97318524526761) (lf 97318524526761)) (node (lf 8043744303020015894674) (lf 7674638256163890004000) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7449976913)) (node (node (lf 121506840682645) (lf 878300894658461736) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064422427) (lf 9298185950421209350228) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832853203) (lf 8781650092559614853200) (lf 14832853203) (lf 14832853203)) (lf 16980598971)) (node (node (lf 124255955353763) (lf 1144021520219095098) (lf 124255955353763) (lf 124255955353763)) (node (lf 1581121) (lf 127554087092256) (lf 1581121) (lf 1581121)) (lf 57731139018789) (lf 3326223)))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 1138821) (lf 1138821)) (node (lf 99517413531813) (lf 1026937276360065108) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 14898937898) (lf 1614019) (lf 1614019)) (lf 130307497435301)) (node (node (lf 1204243) (lf 3408215) (lf 1204243) (lf 1204243)) (node (lf 59926403964965) (lf 7822257242551085383708) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053962173263921290) (lf 7674728318260832927758) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 8255299691)) (node (node (lf 101715631349909) (lf 954870333587488792) (lf 101715631349909) (lf 101715631349909)) (node (lf 93091568007182266614972436) (lf 7379562415175108132908) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134705007206597) (lf 8117360116132747804708) (lf 134705007206597) (lf 134705007206597)) (lf 1859795)) (node (node (lf 122606352326799) (lf 900814488306475052) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064438813) (lf 107761669537806) (lf 33539064438813) (lf 33539064438813)) (lf 105181121531399715324264476) (lf 16980549853))) (node (node (node (lf 172037) (lf 3260715) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 1135032459752079460) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 120958896275516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108608643271)) (node (node (lf 46730922074131) (lf 3539297) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 1026906483659112476) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 8117360107336654782484) (lf 6376005711) (lf 6376005711)) (lf 68726792429613)) (node (node (lf 120407194837147) (lf 878300893853155356) (lf 120407194837147) (lf 120407194837147)) (node (lf 93696104730989123072213014) (lf 900818887963639860) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 122609976533143) (lf 8781532981377116962864) (lf 122609976533143) (lf 122609976533143)) (lf 16980549845)) (node (node (lf 53328528793625) (lf 954870335063883822) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472891) (lf 114359142055956) (lf 139101174472891) (lf 139101174472891)) (lf 105785658228184424664186958) (lf 140204578824415))) (node (node (node (lf 13355901063) (lf 3178813) (lf 13355901063) (lf 13355901063)) (node (lf 1384489) (lf 7379535382582227583000) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 129755660517446) (lf 7047028807) (lf 7047028807)) (lf 57731273498665)) (node (node (lf 99516071190661) (lf 3506547) (lf 99516071190661) (lf 99516071190661)) (node (lf 130853629116558) (lf 1026907583170740254) (lf 130853629116558) (lf 130853629116558)) (node (lf 14027423944) (lf 8560172040397571784730) (lf 14027423944) (lf 14027423944)) (lf 8523735143)) (node (node (lf 33537319477269) (lf 1135014318951071772) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622761) (lf 8412670170690432434248) (lf 12416622761) (lf 12416622761)) (node (lf 136353804779672) (lf 8117504248913009967172) (lf 136353804779672) (lf 136353804779672)) (lf 2040041)) (node (node (lf 106113677893785) (lf 1144021519816441908) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697964) (lf 127553684439066) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 15504023779) (lf 3318163))) (node (node (node (lf 96217938911367) (lf 3211591) (lf 96217938911367) (lf 96217938911367)) (node (lf 8560118009301034123428) (lf 6641602571436743295004) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 630795) (lf 130857722298476) (lf 630795) (lf 630795)) (lf 128108608659625)) (node (node (lf 10671562903) (lf 3506557) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912544936) (lf 9150485872852442087464) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 64327672045637) (lf 7305757417884556427296) (lf 64327672045637) (lf 64327672045637)) (lf 7449747505)) (node (node (lf 990879889489084564) (lf 900827139132686376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 94905178124558541550665770) (lf 1135043453861691488) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16846151899) (lf 8781713156148537688168) (lf 16846151899) (lf 16846151899)) (lf 16846250171)) (node (node (lf 55528357437477) (lf 1026927930309902400) (lf 55528357437477) (lf 55528357437477)) (node (lf 11806208975238511067168) (lf 96768029491236) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 107598678076773038304280612) (lf 3490067))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 155653) (lf 155653)) (node (lf 88255274414894044227608610) (lf 954873085252239432) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557105825) (lf 120957285662756) (lf 106115557105825) (lf 106115557105825)) (lf 130307497681093)) (node (node (lf 783713206178758790) (lf 3162443) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 32438747504683) (lf 9150359765465805717532) (lf 32438747504683) (lf 32438747504683)) (node (lf 876635) (lf 6936696425724523053070) (lf 876635) (lf 876635)) (lf 128108474212521)) (node (node (lf 10671546503) (lf 3441023) (lf 10671546503) (lf 10671546503)) (node (lf 105564995944616) (lf 9150611973642008690728) (lf 105564995944616) (lf 105564995944616)) (node (lf 14295916741) (lf 8560172043696106668064) (lf 14295916741) (lf 14295916741)) (lf 1657385143260479536)) (node (node (lf 18144022454295) (lf 1026927928699289640) (lf 18144022454295) (lf 18144022454295)) (node (lf 137451571470490) (lf 10738393120) (lf 137451571470490) (lf 137451571470490)) (lf 1810525) (lf 68727329235005))) (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 125905424130181) (lf 1035945575126450262) (lf 125905424130181) (lf 125905424130181)) (node (lf 55531042086981) (lf 107763951239216) (lf 55531042086981) (lf 55531042086981)) (lf 9003056068993060733092)) (node (node (lf 5570256915) (lf 3244381) (lf 5570256915) (lf 5570256915)) (node (lf 59927477723173) (lf 8412580074508629049372) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241755205) (lf 8191246159524894654478) (lf 6241755205) (lf 6241755205)) (lf 15906726115)) (node (node (lf 1269787) (lf 1116999920173121560) (lf 1269787) (lf 1269787)) (node (lf 134702859460773) (lf 9298113870836938735660) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 7674728330355460833316) (lf 1761367) (lf 1761367)) (lf 8121131093)) (node (node (lf 999887088878043286) (lf 1026915282369413164) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 68723839311917) (lf 127552879132686) (lf 68723839311917) (lf 68723839311917)) (lf 995415378645057692) (lf 139104664527069))) (node (node (node (lf 4630814725) (lf 3391797) (lf 4630814725) (lf 4630814725)) (node (lf 6912598055) (lf 1135033563021803622) (lf 6912598055) (lf 6912598055)) (node (lf 127007083520135) (lf 108864805060676) (lf 127007083520135) (lf 127007083520135)) (lf 131407143526567)) (node (node (lf 46732801187861) (lf 3178861) (lf 46732801187861) (lf 46732801187861)) (node (lf 61027123585067) (lf 9298185919634883772444) (lf 61027123585067) (lf 61027123585067)) (node (lf 5302181903) (lf 6493992588950267789338) (lf 5302181903) (lf 5302181903)) (lf 139104127590573)) (node (node (lf 8043492070650799079562) (lf 900827138327379996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515577) (lf 900822186498523194) (lf 1515577) (lf 1515577)) (node (lf 16711868617) (lf 8707800048277673082928) (lf 16711868617) (lf 16711868617)) (lf 991351)) (node (node (lf 4362346525) (lf 1135014320159031342) (lf 4362346525) (lf 4362346525)) (node (lf 106115557138605) (lf 130851816718356) (lf 106115557138605) (lf 106115557138605)) (lf 139652943790294) (lf 16980582593))) (node (node (node (lf 598041) (lf 3408193) (lf 598041) (lf 598041)) (node (lf 7046766629) (lf 8412426952121298173980) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 129756331606096) (lf 13490512069) (lf 13490512069)) (lf 8121032805)) (node (node (lf 7822122132367603810436) (lf 3424633) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 401455) (lf 8412490009113151242280) (lf 401455) (lf 401455)) (node (lf 6107586579) (lf 8560280126788628873242) (lf 6107586579) (lf 6107586579)) (lf 131407411994799)) (node (node (lf 88521223397525) (lf 954870333990141982) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416524441) (lf 1135017065582428232) (lf 12416524441) (lf 12416524441)) (node (lf 8255152219) (lf 8117504250012521594950) (lf 8255152219) (lf 8255152219)) (lf 8523849851)) (node (node (lf 105563922088088) (lf 107214866743354) (lf 105563922088088) (lf 105563922088088)) (node (lf 4362592303) (lf 96767761055776) (lf 4362592303) (lf 4362592303)) (lf 8634112179769926238370) (lf 3178761)))) (node (node (node (node (lf 548871) (lf 3490073) (lf 548871) (lf 548871)) (node (lf 88255274414894044227608580) (lf 1035937878545055816) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953526449) (lf 130852890460196) (lf 12953526449) (lf 12953526449)) (lf 130307766132933)) (node (node (lf 5436088335) (lf 3293515) (lf 5436088335) (lf 5436088335)) (node (lf 90068884532266470469812234) (lf 8412499009715336232988) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1925325) (lf 8560027918612425900046) (lf 1925325) (lf 1925325)) (lf 1049465172316979368)) (node (node (lf 1253401) (lf 878287699444989976) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 7379508371979579588652) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 8191291205416773091360) (lf 117112149942421) (lf 117112149942421)) (lf 1007733)) (node (node (lf 52228882915343) (lf 1116999921246863400) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026805) (lf 81373390077966) (lf 35738222026805) (lf 35738222026805)) (lf 68725987057741) (lf 16980599021))) (node (node (node (lf 1335435) (lf 3408169) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 136352529055840) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 122057602613296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 57731273482311)) (node (node (lf 14161191059) (lf 3211615) (lf 14161191059) (lf 14161191059)) (node (lf 130304812884133) (lf 8486403079600620503068) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832771277) (lf 7674539170375017906196) (lf 14832771277) (lf 14832771277)) (lf 1126030764565946594)) (node (node (lf 85231410240267290920763402) (lf 878288799225069596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1098981675520925860) (lf 1135002771931267118) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14967038163) (lf 7305757426680649449520) (lf 14967038163) (lf 14967038163)) (lf 8389566517)) (node (node (lf 1318945) (lf 1116999921515298860) (lf 1318945) (lf 1318945)) (node (lf 95507501207548606221221916) (lf 87970862596116) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1135028616360984732) (lf 9335178535360133824700))) (node (node (node (lf 1105927) (lf 3424567) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 6198808653873847435288) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 127556503011396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1071984270166999206)) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318524477583) (lf 9372062967922403770396) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 7674638252865355120666) (lf 1712209) (lf 1712209)) (lf 1135037413930598572)) (node (node (lf 1286173) (lf 107212853477404) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 8486457139288823463994) (lf 8120639541) (lf 8120639541)) (node (lf 14295834777) (lf 8781695110963702595632) (lf 14295834777) (lf 14295834777)) (lf 2039929)) (node (node (lf 6509830169) (lf 98962489499700) (lf 6509830169) (lf 6509830169)) (node (lf 139101174472877) (lf 96767358402586) (lf 139101174472877) (lf 139101174472877)) (lf 1144036915530088606) (lf 17047683264))) (node (node (node (lf 221195) (lf 3178821) (lf 221195) (lf 221195)) (node (lf 128104447402149) (lf 7379454319987958022172) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012103) (lf 129757136912476) (lf 15638012103) (lf 15638012103)) (lf 57731139051561)) (node (node (lf 7822230220957885309060) (lf 3539321) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 401453) (lf 837761896110571560) (lf 401453) (lf 401453)) (node (lf 14295916691) (lf 792721498568998944) (lf 14295916691) (lf 14295916691)) (lf 139654017663150)) (node (node (lf 121506572230805) (lf 774711497837576203) (lf 121506572230805) (lf 121506572230805)) (node (lf 1531963) (lf 1026937269984690260) (lf 1531963) (lf 1531963)) (node (lf 8255135771) (lf 8781650087062056714310) (lf 8255135771) (lf 8255135771)) (lf 17114833147)) (node (node (lf 6644129827) (lf 1116999922454822970) (lf 6644129827) (lf 6644129827)) (node (lf 4228341791) (lf 114359947362336) (lf 4228341791) (lf 4228341791)) (lf 59930430971973) (lf 3162383)))) (node (node (node (node (lf 548899) (lf 3277083) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 963886881576763476) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 13288128554) (lf 1597507) (lf 1597507)) (lf 128108474179749)) (node (node (lf 663601) (lf 3424597) (lf 663601) (lf 663601)) (node (lf 33538393350187) (lf 810733701276532764) (lf 33538393350187) (lf 33538393350187)) (node (lf 1925339) (lf 8560081961807954444302) (lf 1925339) (lf 1925339)) (lf 8255283307)) (node (node (lf 88520954929301) (lf 878300893584719896) (lf 88520954929301) (lf 88520954929301)) (node (lf 64325524299813) (lf 837764095133827116) (lf 64325524299813) (lf 64325524299813)) (node (lf 16443416773) (lf 936838887815594020) (lf 16443416773) (lf 16443416773)) (lf 2007251)) (node (node (lf 122606352326811) (lf 837764098019508268) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064504365) (lf 9529802766) (lf 33539064504365) (lf 33539064504365)) (lf 105180088500219139439820828) (lf 139105067180221))) (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 1035953271707844708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 107764756545596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61029808136231)) (node (node (lf 945840594210685075) (lf 3342687) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 129754989985965) (lf 9150539909450900865052) (lf 129754989985965) (lf 129754989985965)) (node (lf 15906611405) (lf 6493992585651732906004) (lf 15906611405) (lf 15906611405)) (lf 7315693613)) (node (node (lf 85232590957989897410068490) (lf 878296495806578716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 516153) (lf 9297996781644673400884) (lf 516153) (lf 516153)) (node (lf 14430036119) (lf 8117450194722365145136) (lf 14430036119) (lf 14430036119)) (lf 16712114405)) (node (node (lf 53328528793629) (lf 878300895061114926) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187765) (lf 103364025614356) (lf 106115557187765) (lf 106115557187765)) (lf 53332690001951) (lf 17114816751))) (node (node (node (lf 10134610055) (lf 3440955) (lf 10134610055) (lf 10134610055)) (node (lf 15503581351) (lf 8412417942723020161048) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 120959567364166) (lf 57729259987013) (lf 57729259987013)) (lf 1908841)) (node (node (lf 117108525670547) (lf 3539313) (lf 117108525670547) (lf 117108525670547)) (node (lf 96768768655502) (lf 9150341752166807830558) (lf 96768768655502) (lf 96768768655502)) (node (lf 794705) (lf 8707655920994969059354) (lf 794705) (lf 794705)) (lf 1135037413527748780)) (node (node (lf 33537051025429) (lf 1116978478823964700) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120639529) (lf 9298276008120105762874) (lf 8120639529) (lf 8120639529)) (node (lf 117661972889752) (lf 8560280145480326545468) (lf 117661972889752) (lf 117661972889752)) (lf 1693419988264484920)) (node (node (lf 88521357631641) (lf 1035935128759353396) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905971869) (lf 114359544709146) (lf 139100905971869) (lf 139100905971869)) (lf 1585320401457250336) (lf 3227907))) (node (node (node (lf 1171471) (lf 3293509) (lf 1171471) (lf 1171471)) (node (lf 128105521160357) (lf 8486258964412544385052) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044949476249747652) (lf 130856782774366) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 108807751456828358694338600)) (node (node (lf 5838659603) (lf 3391869) (lf 5838659603) (lf 5838659603)) (node (lf 106114751783085) (lf 900812290893873192) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 8560081971703559094304) (lf 1744981) (lf 1744981)) (lf 7449976881)) (node (node (lf 121508719763613) (lf 878304193193394216) (lf 121508719763613) (lf 121508719763613)) (node (lf 67624059232299) (lf 9298276022413756923988) (lf 67624059232299) (lf 67624059232299)) (node (lf 16846135515) (lf 8707908152260916215888) (lf 16846135515) (lf 16846135515)) (lf 17114816747)) (node (node (lf 1351717) (lf 900827140743299136) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 129753110380576) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 64328745918533) (lf 3522833)))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 1117009268907638868) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 15570108458) (lf 1630403) (lf 1630403)) (lf 134705543946405)) (node (node (lf 1543675923) (lf 3490135) (lf 1543675923) (lf 1543675923)) (node (lf 59927477723179) (lf 837755299040804892) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679437) (lf 8560172033800502018062) (lf 1679437) (lf 1679437)) (lf 7449960491)) (node (node (lf 10805780629) (lf 83572212629528) (lf 10805780629) (lf 10805780629)) (node (lf 103916265447589) (lf 9298023798844391161900) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330671253) (lf 8707655926492527198244) (lf 121510330671253) (lf 121510330671253)) (lf 137455329886418)) (node (node (lf 87421577519247) (lf 900827139401121836) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860077) (lf 108861181181966) (lf 68723570860077) (lf 68723570860077)) (lf 139103053766869) (lf 16980549821))) (node (node (node (lf 303109) (lf 3309867) (lf 303109) (lf 303109)) (node (lf 3154452519) (lf 1135032463510175844) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 122058407919676) (lf 1630279) (lf 1630279)) (lf 131407277777095)) (node (node (lf 46732801122323) (lf 3391845) (lf 46732801122323) (lf 46732801122323)) (node (lf 61026184060971) (lf 1116978477548699676) (lf 61026184060971) (lf 61026184060971)) (node (lf 7449747535) (lf 8560081965106489327636) (lf 7449747535) (lf 7449747535)) (lf 110016824868412175078228012)) (node (node (lf 102814874558611) (lf 837755301926486044) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515687) (lf 1135006070466150452) (lf 1515687) (lf 1515687)) (node (lf 999917328870719638) (lf 7674737344151785357360) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980549813)) (node (node (lf 4362346527) (lf 107214061436974) (lf 4362346527) (lf 4362346527)) (node (lf 103916399665309) (lf 120956211920916) (lf 103916399665309) (lf 103916399665309)) (lf 105784551419033653416149022) (lf 140204511707358))) (node (node (node (lf 13356032135) (lf 3195197) (lf 13356032135) (lf 13356032135)) (node (lf 2751782949) (lf 864774697781821464) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 130855172161606) (lf 5436416069) (lf 5436416069)) (lf 8121032807)) (node (node (lf 117110136316053) (lf 3539315) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 1134993975838244894) (lf 1450033) (lf 1450033)) (node (lf 1712332) (lf 7674737332057157451802) (lf 1712332) (lf 1712332)) (lf 7449927759)) (node (node (lf 51129505521685) (lf 1144021518205829148) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622745) (lf 9298113886230101524552) (lf 12416622745) (lf 12416622745)) (node (lf 136353670561944) (lf 8560226106682844512324) (lf 136353670561944) (lf 136353670561944)) (lf 16712016057)) (node (node (lf 864779649745649816) (lf 878307492936286266) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808194401632412) (lf 129752707727386) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15772459235) (lf 3326211))) (node (node (node (lf 783713206178758790) (lf 3227975) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1044931881915957412) (lf 7084324429206577840156) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 745551) (lf 7674512145478718750734) (lf 745551) (lf 745551)) (lf 136904835915945)) (node (node (lf 10268893319) (lf 3539325) (lf 10268893319) (lf 10268893319)) (node (lf 864788446912544936) (lf 954855486422417448) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 51132995510293) (lf 8191201133424225517600) (lf 51132995510293) (lf 51132995510293)) (lf 7315726417)) (node (node (lf 990895282853224602) (lf 954870334661230632) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 94905178124558541550665754) (lf 9150621013826612281444) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14967070875) (lf 16846119099)) (node (node (lf 29139809902597) (lf 1035935129564659776) (lf 29139809902597) (lf 29139809902597)) (node (lf 11806208974138999439392) (lf 103365099356196) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 107598678058756990325784612) (lf 3178773))))) (node (node (node (node (node (lf 286725) (lf 3326229) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 109964249792584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559217) (lf 122056797306916) (lf 12953559217) (lf 12953559217)) (lf 130307497681061)) (node (node (lf 270351) (lf 3195211) (lf 270351) (lf 270351)) (node (lf 90067113590792198824411146) (lf 9297933718055750565916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385855844362) (lf 7674566188674247294990) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 136904835670185)) (node (node (lf 14429708439) (lf 3473791) (lf 14429708439) (lf 14429708439)) (node (lf 434227) (lf 9150620980841263448104) (lf 434227) (lf 434227)) (node (lf 14295916693) (lf 8707745996286051516448) (lf 14295916693) (lf 14295916693)) (lf 1657385143260282928)) (node (node (lf 18144022454287) (lf 1035920282600914984) (lf 18144022454287) (lf 18144022454287)) (node (lf 137451571470490) (lf 13959299123) (lf 137451571470490) (lf 137451571470490)) (lf 68725718605909) (lf 68726792364093))) (node (node (node (lf 1335431) (lf 3260709) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 125353654517856) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 108863462883376) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 9003074083391570215076)) (node (node (lf 82814444134824463330082835) (lf 3277149) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915728511141) (lf 7822320292945868685340) (lf 103915728511141) (lf 103915728511141)) (node (lf 7315497029) (lf 8781587005880947834894) (lf 7315497029) (lf 7315497029)) (lf 16846266603)) (node (node (lf 32437673631771) (lf 1135014318682636312) (lf 32437673631771) (lf 32437673631771)) (node (lf 134702859460757) (lf 1135001672419639340) (lf 134702859460757) (lf 134702859460757)) (node (lf 52232641470535) (lf 936845484885409834) (lf 52232641470535) (lf 52232641470535)) (lf 8121131061)) (node (node (lf 999887088878043278) (lf 1026927928967725100) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 68723570810925) (lf 129751902421006) (lf 68723570810925) (lf 68723570810925)) (lf 1135028616763703452) (lf 139104664527037))) (node (node (node (lf 11074183301) (lf 3473717) (lf 11074183301) (lf 11074183301)) (node (lf 11342766243) (lf 1144040762276560998) (lf 11342766243) (lf 11342766243)) (node (lf 1035945575462789314) (lf 114362363281476) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 127008828350631)) (node (node (lf 83417800140907063963435012) (lf 3244397) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 61026049810447) (lf 9150620974244193681436) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449862223) (lf 6936714446720102334490) (lf 7449862223) (lf 7449862223)) (lf 130307497500845)) (node (node (lf 8043618172539944263818) (lf 954848892238331932) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543157) (lf 9150485882748046737466) (lf 4362543157) (lf 4362543157)) (node (lf 14430052505) (lf 8781587024572645507120) (lf 14430052505) (lf 14430052505)) (lf 1040503)) (node (node (lf 6509830173) (lf 878307492533633076) (lf 6509830173) (lf 6509830173)) (node (lf 106115557138589) (lf 87971265249306) (lf 106115557138589) (lf 106115557138589)) (lf 122610177982622) (lf 17047716088))) (node (node (node (lf 598057) (lf 3440961) (lf 598057) (lf 598057)) (node (lf 7046832169) (lf 9150296715071022415900) (lf 7046832169) (lf 7046832169)) (node (lf 128106595147973) (lf 130855843250256) (lf 128106595147973) (lf 128106595147973)) (lf 7047258185)) (node (node (lf 7822230220957885309074) (lf 3449251) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3288703017) (lf 6862972514117985091624) (lf 3288703017) (lf 3288703017)) (node (lf 102157552558725185994768402) (lf 7231862355198526914592) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 140203773452463)) (node (node (lf 103914654638235) (lf 86870747512862) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622825) (lf 9150611991234194735176) (lf 16711622825) (lf 16711622825)) (node (lf 6241869851) (lf 8191291226307494019142) (lf 6241869851) (lf 6241869851)) (lf 8389615707)) (node (node (lf 105563922071704) (lf 1026922978950807610) (lf 105563922071704) (lf 105563922071704)) (node (lf 4362592287) (lf 103364830920736) (lf 4362592287) (lf 4362592287)) (lf 1876069) (lf 3211529)))) (node (node (node (node (lf 155659) (lf 3162395) (lf 155659) (lf 155659)) (node (lf 95119098552483) (lf 1117002671837872200) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953526433) (lf 11811553322) (lf 12953526433) (lf 12953526433)) (lf 130307766132901)) (node (node (lf 5436219407) (lf 3342667) (lf 5436219407) (lf 5436219407)) (node (lf 90068884532267569981440010) (lf 9150368772665060474908) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679499) (lf 8707601871202370748430) (lf 1679499) (lf 1679499)) (lf 1117020816129196200)) (node (node (lf 2214797333) (lf 878294296514854936) (lf 2214797333) (lf 2214797333)) (node (lf 33538930286629) (lf 9297969755648862617644) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832804037) (lf 8191345248612301635616) (lf 14832804037) (lf 14832804037)) (lf 111830139851395718072385586)) (node (node (lf 86441664369572614550798358) (lf 1135014319756378152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026797) (lf 84671925010446) (lf 35738222026797) (lf 35738222026797)) (lf 68725987057693) (lf 16980599005))) (node (node (node (lf 1597579) (lf 3424553) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 138551552344160) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 127555160834096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 61029942616135)) (node (node (lf 10403111059) (lf 3244383) (lf 10403111059) (lf 10403111059)) (node (lf 103365905588388) (lf 9298059818845317169180) (lf 103365905588388) (lf 103365905588388)) (node (lf 15906513101) (lf 7231844334202947633172) (lf 15906513101) (lf 15906513101)) (lf 1941613)) (node (node (lf 85232590831888008332066826) (lf 756690508633669660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098981675520925844) (lf 7084387492795500675124) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14430134471) (lf 7674692308155511570480) (lf 14430134471) (lf 14430134471)) (lf 7852564533)) (node (node (lf 18144022470681) (lf 1135001673426501676) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714830349899919622172) (lf 90169885884436) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1826911) (lf 2089087))) (node (node (node (lf 122887) (lf 3522871) (lf 122887) (lf 122887)) (node (lf 11745419427) (lf 6346382606463792283672) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575395639430) (lf 129755526299716) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1044962122311188646)) (node (node (lf 83418980840616371656237060) (lf 3441009) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131403519221927) (lf 6641584558137745408030) (lf 131403519221927) (lf 131403519221927)) (node (lf 663629) (lf 8117360110635189665818) (lf 663629) (lf 663629)) (lf 1067481769849749676)) (node (node (lf 18143888236565) (lf 1026906486276390940) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543145) (lf 9150539925943575281722) (lf 4362543145) (lf 4362543145)) (node (lf 16711852185) (lf 8560172059089269456956) (lf 16711852185) (lf 16711852185)) (lf 1693419988264583272)) (node (node (lf 53330676293657) (lf 107214464090164) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472861) (lf 103364428267546) (lf 139101174472861) (lf 139101174472861)) (lf 53332690051153) (lf 16913465536))) (node (node (node (lf 352267) (lf 3195205) (lf 352267) (lf 352267)) (node (lf 128104984289447) (lf 7822176177757792567324) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027399365) (lf 130856648556636) (lf 14027399365) (lf 14027399365)) (lf 8121032777)) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 401449) (lf 9150422822457658785832) (lf 401449) (lf 401449)) (node (lf 14698602707) (lf 936836688792338464) (lf 14698602707) (lf 14698602707)) (lf 139654017630382)) (node (node (lf 121508719730843) (lf 878296496611885096) (lf 121508719730843) (lf 121508719730843)) (node (lf 34638710399019) (lf 1117009263874277460) (lf 34638710399019) (lf 34638710399019)) (node (lf 104576584825608357357961242) (lf 8560280156475442823248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980599019)) (node (node (lf 11208532131) (lf 1135009370007896122) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 120957017227296) (lf 8523341883) (lf 8523341883)) (lf 59930430971941) (lf 3211535)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 116561319559252) (lf 125905692565667) (lf 125905692565667)) (node (lf 565315) (lf 13959299114) (lf 565315) (lf 565315)) (lf 134706081079493)) (node (node (lf 5436219425) (lf 3490133) (lf 5436219425) (lf 5436219425)) (node (lf 59926672416811) (lf 8412526031313100505116) (lf 59926672416811) (lf 59926672416811)) (node (lf 1794187) (lf 7305757407988951777294) (lf 1794187) (lf 1794187)) (lf 7315742763)) (node (node (lf 10268893333) (lf 878307490654584856) (lf 10268893333) (lf 10268893333)) (node (lf 93091568025198314593337380) (lf 9150422824656682041388) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295802005) (lf 7231916400593078714404) (lf 14295802005) (lf 14295802005)) (lf 2056419)) (node (node (lf 88521357582479) (lf 878304193461829676) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504349) (lf 96766553096206) (lf 33539064504349) (lf 33539064504349)) (lf 105181121531399715726917660) (lf 139105067049149))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 1117018061242564708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 108864268189756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 108203214782563847118798886)) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (node (lf 129754989961380) (lf 9298113862040845713436) (lf 129754989961380) (lf 129754989961380)) (node (lf 1062970472298815684) (lf 7231916391796985692180) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 8389501005)) (node (node (lf 87421711769747) (lf 783712106397941788) (lf 87421711769747) (lf 87421711769747)) (node (lf 516119) (lf 864790090944610356) (lf 516119) (lf 516119)) (node (lf 122609976631495) (lf 8560172052492199690288) (lf 122609976631495) (lf 122609976631495)) (lf 16712114357)) (node (node (lf 2214846489) (lf 878307492130979886) (lf 2214846489) (lf 2214846489)) (node (lf 106115557187757) (lf 107762072190996) (lf 106115557187757) (lf 106115557187757)) (lf 69825498701855) (lf 17114816735))) (node (node (node (lf 11208351879) (lf 3506491) (lf 11208351879) (lf 11208351879)) (node (lf 15503515783) (lf 6641584554839210524696) (lf 15503515783) (lf 15503515783)) (node (lf 4899528773) (lf 122059079008326) (lf 4899528773) (lf 4899528773)) (lf 7047274597)) (node (node (lf 99516339658901) (lf 3391859) (lf 99516339658901) (lf 99516339658901)) (node (lf 130853696299174) (lf 954849988864278558) (lf 130853696299174) (lf 130853696299174)) (node (lf 14027423944) (lf 8117414153830718210074) (lf 14027423944) (lf 14027423944)) (lf 1957999)) (node (node (lf 51129237069845) (lf 1116999920441557020) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120639513) (lf 900825485033406528) (lf 8120639513) (lf 8120639513)) (node (lf 136353804877976) (lf 7674737355146901635140) (lf 136353804877976) (lf 136353804877976)) (lf 16712114409)) (node (node (lf 106113677910173) (lf 1116999922052169780) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905906333) (lf 120956614574106) (lf 139100905906333) (lf 139100905906333)) (lf 1585320401323032608) (lf 3260675))) (node (node (node (lf 3154370575) (lf 3342661) (lf 3154370575) (lf 3154370575)) (node (lf 128105521225897) (lf 9150341751067296202780) (lf 128105521225897) (lf 128105521225897)) (node (lf 745549) (lf 129757942218856) (lf 745549) (lf 745549)) (lf 136904835916005)) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783081) (lf 8412616109902717845544) (lf 106114751783081) (lf 106114751783081)) (node (lf 51132995625029) (lf 8707655924293503942688) (lf 51132995625029) (lf 51132995625029)) (lf 7449944145)) (node (node (lf 121508719730837) (lf 878307491728326696) (lf 121508719730837) (lf 121508719730837)) (node (lf 34638576050203) (lf 1135024762163822678) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853147) (lf 8781695128555888640080) (lf 14832853147) (lf 14832853147)) (lf 17114816731)) (node (node (lf 29139809902627) (lf 107215269396544) (lf 29139809902627) (lf 29139809902627)) (node (lf 11806208975238779568160) (lf 130852622024736) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 59930162274341) (lf 3391763)))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 1135023667417153620) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 15838576682) (lf 1728707) (lf 1728707)) (lf 9003074085041039229124)) (node (node (lf 1812111379) (lf 3490139) (lf 1812111379) (lf 1812111379)) (node (lf 33538393350181) (lf 8412553052910864777244) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436448837) (lf 8707745986390446866446) (lf 5436448837) (lf 5436448837)) (lf 7181459499)) (node (node (lf 12416393365) (lf 107212585041944) (lf 12416393365) (lf 12416393365)) (node (lf 103916265447573) (lf 900814489917128748) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206549) (lf 7305757420083579682852) (lf 134705007206549) (lf 134705007206549)) (lf 2007157)) (node (node (lf 122606218076303) (lf 954870334929666092) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860061) (lf 114358739402766) (lf 68723570860061) (lf 68723570860061)) (lf 139103053717661) (lf 16980484317))) (node (node (node (lf 565253) (lf 3326251) (lf 565253) (lf 565253)) (node (lf 6912548903) (lf 1144039659006836836) (lf 6912548903) (lf 6912548903)) (node (lf 98530627489893313900199942) (lf 127555966140476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407277777063)) (node (node (lf 29139004497941) (lf 3457381) (lf 29139004497941) (lf 29139004497941)) (node (lf 25841409253391) (lf 1134992876326617116) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465167) (lf 8117504222524730900500) (lf 5436465167) (lf 5436465167)) (lf 139104127639781)) (node (node (lf 102815008776339) (lf 878304192388087836) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515671) (lf 7379562422871689527354) (lf 1515671) (lf 1515671)) (node (lf 14430150857) (lf 8560181059691454447664) (lf 14430150857) (lf 14430150857)) (lf 16443547861)) (node (node (lf 6509830175) (lf 1026916381881040942) (lf 6509830175) (lf 6509830175)) (node (lf 103916399599773) (lf 122055723565076) (lf 103916399599773) (lf 103916399599773)) (lf 105785658228184424664121374) (lf 17114833145))) (node (node (node (lf 335879) (lf 3277117) (lf 335879) (lf 335879)) (node (lf 3288670245) (lf 8412580072309605793816) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 120960238452816) (lf 7047028805) (lf 7047028805)) (lf 7047274569)) (node (node (lf 117108525670533) (lf 3252619) (lf 117108525670533) (lf 117108525670533)) (node (lf 3288719405) (lf 6641602578033813061672) (lf 3288719405) (lf 3288719405)) (node (lf 1712328) (lf 8117504225823265783834) (lf 1712328) (lf 1712328)) (lf 7449927727)) (node (node (lf 51131384602653) (lf 878294296917508126) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711622837) (lf 1026930672914923592) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 8707800059272789360708) (lf 1794139) (lf 1794139)) (lf 2039993)) (node (node (lf 88521290514584) (lf 900827140340645946) (lf 88521290514584) (lf 88521290514584)) (node (lf 9298010295745849426076) (lf 130852219371546) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 15772475619) (lf 3514795))) (node (node (node (lf 86871016292486) (lf 3260743) (lf 86871016292486) (lf 86871016292486)) (node (lf 1044936279962468516) (lf 7822194192156302082076) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 876623) (lf 5903651735997144842254) (lf 876623) (lf 876623)) (lf 128108608430249)) (node (node (lf 14429659287) (lf 3359103) (lf 14429659287) (lf 14429659287)) (node (lf 97318457409704) (lf 9298113868637915480104) (lf 97318457409704) (lf 97318457409704)) (node (lf 64327135043605) (lf 8560136014899087638560) (lf 64327135043605) (lf 64327135043605)) (lf 7315726385)) (node (node (lf 990895282651873428) (lf 963877533915988008) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 138001394393243) (lf 9529876494) (lf 138001394393243) (lf 138001394393243)) (lf 14698569883) (lf 9372081034554964132026)) (node (node (lf 55528894308389) (lf 1116999922857476160) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171377) (lf 107763145932836) (lf 106115557171377) (lf 106115557171377)) (lf 130307766132963) (lf 3195157))))) (node (node (node (node (node (lf 155655) (lf 3375385) (lf 155655) (lf 155655)) (node (lf 88255274414891845003001860) (lf 1026930675532202056) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559201) (lf 127554355527716) (lf 12953559201) (lf 12953559201)) (lf 125909316706469)) (node (node (lf 401423) (lf 3244363) (lf 401423) (lf 401423)) (node (lf 90068884478223274941366282) (lf 7379481341585722294300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679555) (lf 8781370833098833657870) (lf 1679555) (lf 1679555)) (lf 1117020816129425608)) (node (node (lf 14429642887) (lf 3506559) (lf 14429642887) (lf 14429642887)) (node (lf 483379) (lf 6862999537914772619308) (lf 483379) (lf 483379)) (node (lf 121510330785989) (lf 7674737335355692335136) (lf 121510330785989) (lf 121510330785989)) (lf 1657385142991847472)) (node (node (lf 34636831121435) (lf 1035935127954047016) (lf 34636831121435) (lf 34636831121435)) (node (lf 16778748058) (lf 13959618640) (lf 16778748058) (lf 16778748058)) (lf 68725987057749) (lf 14020088513050675347516))) (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 125357412614240) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 114361021104176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9003074085041038983332)) (node (node (lf 10134659219) (lf 3342685) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577765) (lf 900805693824106524) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315628109) (lf 8707908115977032499214) (lf 7315628109) (lf 7315628109)) (lf 16040943843)) (node (node (lf 50029859659795) (lf 1144021517937393688) (lf 50029859659795) (lf 50029859659795)) (node (lf 134702322458773) (lf 954858784957300782) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232641372183) (lf 1044942872669356074) (lf 52232641372183) (lf 52232641372183)) (lf 8389566565)) (node (node (lf 999887088878010510) (lf 1035935128222482476) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 68723570810909) (lf 130851414065166) (lf 68723570810909) (lf 68723570810909)) (lf 1135028616763637916) (lf 139104664395965))) (node (node (node (lf 13221666949) (lf 3359031) (lf 13221666949) (lf 13221666949)) (node (lf 11745435815) (lf 1135043458626453624) (lf 11745435815) (lf 11745435815)) (node (lf 963880284776317062) (lf 120959433146436) (lf 963880284776317062) (lf 963880284776317062)) (lf 131407143297191)) (node (node (lf 83418980732527781374738436) (lf 3260781) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91277957943850287122169894) (lf 9298194926834138529820) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6375989263) (lf 792718200034115610) (lf 6375989263) (lf 6375989263)) (lf 139104127393965)) (node (node (lf 8043618171440365453450) (lf 954870333855924252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825639465) (lf 954865382027067450) (lf 3825639465) (lf 3825639465)) (node (lf 16711868569) (lf 8560280138883256778800) (lf 16711868569) (lf 16711868569)) (lf 974951)) (node (node (lf 53330676293661) (lf 900827139937992756) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472885) (lf 90170288537626) (lf 139101174472885) (lf 139101174472885)) (lf 139652943790238) (lf 139654890193088))) (node (node (node (lf 9740205152083657146372) (lf 3522881) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 89464347826477860678582308) (lf 9297870667660967264284) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14027399367) (lf 122060555403356) (lf 14027399367) (lf 14027399367)) (lf 7047258153)) (node (node (lf 7822230218758660702340) (lf 3473785) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362477613) (lf 7379535391378320605224) (lf 4362477613) (lf 4362477613)) (node (lf 14430150867) (lf 8560027928508030550048) (lf 14430150867) (lf 14430150867)) (lf 139654017663206)) (node (node (lf 121506840682651) (lf 107212987695134) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622809) (lf 9298185943824139583560) (lf 16711622809) (lf 16711622809)) (node (lf 6376087579) (lf 8560226107782356140102) (lf 6376087579) (lf 6376087579)) (lf 8389615675)) (node (node (lf 2885984291) (lf 1026927929907249210) (lf 2885984291) (lf 2885984291)) (node (lf 8523358271) (lf 107762877497376) (lf 8523358271) (lf 8523358271)) (lf 57731139264549) (lf 3293449)))) (node (node (node (node (lf 286739) (lf 3195163) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 1135017070347386952) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953460897) (lf 12616957994) (lf 12953460897) (lf 12953460897)) (lf 134705812644037)) (node (node (lf 401441) (lf 3342675) (lf 401441) (lf 401441)) (node (lf 1417261) (lf 9297942725255005323292) (lf 1417261) (lf 1417261)) (node (lf 1794243) (lf 7674638246268285353998) (lf 1794243) (lf 1794243)) (lf 1117020815994978472)) (node (node (lf 3825410069) (lf 878296495538143256) (lf 3825410069) (lf 3825410069)) (node (lf 33538930286613) (lf 7084387488397454164012) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482325) (lf 8560280130087163756576) (lf 16443482325) (lf 16443482325)) (lf 2056437)) (node (node (lf 88521357615255) (lf 1144021519011135528) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026781) (lf 87970459942926) (lf 35738222026781) (lf 35738222026781)) (lf 68725718556701) (lf 16980598973))) (node (node (node (lf 1335443) (lf 3457321) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 139651063988320) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125907571875973) (lf 129754184122416) (lf 125907571875973) (lf 125907571875973)) (lf 57731273252903)) (node (node (lf 14161207443) (lf 3277151) (lf 14161207443) (lf 14161207443)) (node (lf 1062952877965025444) (lf 954848889352650780) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14832738501) (lf 7674566191972782178324) (lf 14832738501) (lf 14832738501)) (lf 8389501035)) (node (node (lf 85232590957989897477251082) (lf 878294296783290396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1098979476296204436) (lf 7379535397975390371892) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967038151) (lf 7305793455477668479024) (lf 14967038151) (lf 14967038151)) (lf 7852433461)) (node (node (lf 2214846493) (lf 1135014320024813612) (lf 2214846493) (lf 2214846493)) (node (lf 95509714816837451367415836) (lf 9932455956) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 53332690034775) (lf 14093884496544902529086))) (node (node (node (lf 581639) (lf 3359035) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 7084252369413516525592) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 130855037943876) (lf 1646665) (lf 1646665)) (lf 1071984270166769830)) (node (node (lf 99516071190675) (lf 3457393) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403519221903) (lf 7822176178857304195102) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510223433) (lf 8191147086930162090010) (lf 6510223433) (lf 6510223433)) (lf 1135037413930401964)) (node (node (lf 33537319477275) (lf 1026927927893983260) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543129) (lf 9298113878533520130106) (lf 4362543129) (lf 4362543129)) (node (lf 16711753881) (lf 8191246184813662093372) (lf 16711753881) (lf 16711753881)) (lf 1693419988264583224)) (node (node (lf 6510092321) (lf 1026919680415924276) (lf 6510092321) (lf 6510092321)) (node (lf 103915996946589) (lf 107762474844186) (lf 103915996946589) (lf 103915996946589)) (lf 53332690051105) (lf 3162371))) (node (node (node (lf 1171595) (lf 3227973) (lf 1171595) (lf 1171595)) (node (lf 101716705222821) (lf 756690505747988508) (lf 101716705222821) (lf 101716705222821)) (node (lf 15638012101) (lf 127558247841886) (lf 15638012101) (lf 15638012101)) (lf 8121032745)) (node (node (lf 2080579607) (lf 3219847) (lf 2080579607) (lf 2080579607)) (node (lf 532529) (lf 9297996775047603634216) (lf 532529) (lf 532529)) (node (lf 14430134419) (lf 7305703374689027883040) (lf 14430134419) (lf 14430134419)) (lf 7449976937)) (node (node (lf 103914654638229) (lf 878297596123529256) (lf 103914654638229) (lf 103914654638229)) (node (lf 34638710399003) (lf 1135023662652194900) (lf 34638710399003) (lf 34638710399003)) (node (lf 14967087323) (lf 8560289163674697580624) (lf 14967087323) (lf 14967087323)) (lf 16980599003)) (node (node (lf 15235063971) (lf 1135014320964337722) (lf 15235063971) (lf 15235063971)) (node (lf 8523341871) (lf 122056528871456) (lf 8523341871) (lf 8523341871)) (lf 64328477483045) (lf 3260687)))) (node (node (node (node (lf 1106053) (lf 3326235) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 1026937272601968724) (lf 125906229436579) (lf 125906229436579)) (node (lf 581699) (lf 14764703786) (lf 581699) (lf 581699)) (lf 134706081079461)) (node (node (lf 1225023082331373582) (lf 3359063) (lf 1225023082331373582) (lf 1225023082331373582)) (node (lf 33538124898341) (lf 9150395794262824747036) (lf 33538124898341) (lf 33538124898341)) (node (lf 1925259) (lf 8191201123528620867598) (lf 1925259) (lf 1925259)) (lf 7449960547)) (node (node (lf 10805780631) (lf 900827138058944536) (lf 10805780631) (lf 10805780631)) (node (lf 93091568025198314593337364) (lf 9297996777246626889772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416725) (lf 7674638258362913259556) (lf 16443416725) (lf 16443416725)) (lf 2056403)) (node (node (lf 122606352326807) (lf 878307491996762156) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860085) (lf 103363622961166) (lf 68723570860085) (lf 68723570860085)) (lf 105181121517887267174711324) (lf 16980549869))) (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 1117018065000661092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670170696942895236) (lf 114361826410556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407277777123)) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 1062952877965025444) (lf 9150548916650155622428) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465223) (lf 7674638249566820237332) (lf 5436465223) (lf 5436465223)) (lf 8389500973)) (node (node (lf 102815008792731) (lf 878297595318222876) (lf 102815008792731) (lf 102815008792731)) (node (lf 319511) (lf 9298023803242437673012) (lf 319511) (lf 319511)) (node (lf 118211661586583) (lf 8707746005082144538672) (lf 118211661586583) (lf 118211661586583)) (lf 16980549861)) (node (node (lf 35736342749209) (lf 900827139535339566) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187741) (lf 108861583835156) (lf 106115557187741) (lf 106115557187741)) (lf 52232909938719) (lf 17114718431))) (node (node (node (lf 13355835527) (lf 3522875) (lf 13355835527) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 9150395792063801491480) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 127556637229126) (lf 5436416071) (lf 5436416071)) (lf 66527500755045)) (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (node (lf 130853696299150) (lf 9150539910550412492830) (lf 130853696299150) (lf 130853696299150)) (node (lf 14027423944) (lf 8560136011600552755226) (lf 14027423944) (lf 14027423944)) (lf 7449960551)) (node (node (lf 51131384569883) (lf 1134992877333479452) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526453) (lf 1135012667535917120) (lf 12953526453) (lf 12953526453)) (node (lf 1117010369560772760) (lf 8560181070686570725444) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 2040053)) (node (node (lf 106113677910169) (lf 1135014320561684532) (lf 106113677910169) (lf 106113677910169)) (node (lf 7084401006900703232156) (lf 122056126218266) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 6913040483) (lf 3293443))) (node (node (node (lf 81605370723245044522893318) (lf 3162439) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 828759099802173604) (lf 9297915703657241051164) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 876621) (lf 130857453863016) (lf 876621) (lf 876621)) (lf 128108608659657)) (node (node (lf 10268893331) (lf 3441021) (lf 10268893331) (lf 10268893331)) (node (lf 106114751766697) (lf 8486403086197690269736) (lf 106114751766697) (lf 106114751766697)) (node (lf 51132995624981) (lf 8781442900588476366880) (lf 51132995624981) (lf 51132995624981)) (lf 7449944113)) (node (node (lf 846764701413228692) (lf 900812289283219496) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 67623924883483) (lf 1135032458745249888) (lf 67623924883483) (lf 67623924883483)) (node (lf 14967070931) (lf 8781713150650979549278) (lf 14967070931) (lf 14967070931)) (lf 17114816699)) (node (node (lf 29140078370853) (lf 1026926277485690944) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806208975238779502624) (lf 11006197796) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 64328208785445) (lf 3424531)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 99517145063557) (lf 1144030866671910996) (lf 99517145063557) (lf 99517145063557)) (node (lf 1859779) (lf 15972810794) (lf 1859779) (lf 1859779)) (lf 9003074085041039229092)) (node (node (lf 5570207763) (lf 3178845) (lf 5570207763) (lf 5570207763)) (node (lf 59926672416805) (lf 9150422815860589019164) (lf 59926672416805) (lf 59926672416805)) (node (lf 6241787981) (lf 8781532962685419290638) (lf 6241787981) (lf 6241787981)) (lf 8255266859)) (node (node (lf 12416458905) (lf 1026904287253135384) (lf 12416458905) (lf 12416458905)) (node (lf 101716973625493) (lf 9150485875051465343020) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 8117414159328276348964) (lf 134704470204565) (lf 134704470204565)) (lf 8389599349)) (node (node (lf 122606218043535) (lf 94564442988588) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221977645) (lf 120955809267726) (lf 35738221977645) (lf 35738221977645)) (lf 139103053652125) (lf 16980484285))) (node (node (node (lf 2483200005) (lf 3440943) (lf 2483200005) (lf 2483200005)) (node (lf 3154436131) (lf 1117019160754192486) (lf 3154436131) (lf 3154436131)) (node (lf 98531217785703672605851654) (lf 129754989428796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108608413863)) (node (node (lf 46731190542357) (lf 3408231) (lf 46731190542357) (lf 46731190542357)) (node (lf 61026049810471) (lf 8486529180390187106332) (lf 61026049810471) (lf 61026049810471)) (node (lf 6375989319) (lf 6936696432321592819738) (lf 6375989319) (lf 6375989319)) (lf 130307900350637)) (node (node (lf 120409073901723) (lf 878307490923020316) (lf 120409073901723) (lf 120409073901723)) (node (lf 1368215) (lf 864793389479493690) (lf 1368215) (lf 1368215)) (node (lf 16711868629) (lf 8117504237917893689392) (lf 16711868629) (lf 16711868629)) (lf 16443547829)) (node (node (lf 53330676293663) (lf 1026927929101942830) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021037) (lf 127553281785876) (lf 139100906021037) (lf 139100906021037)) (lf 140202699612319) (lf 17114833089))) (node (node (node (lf 2751668231) (lf 3350935) (lf 2751668231) (lf 2751668231)) (node (lf 57727649128485) (lf 6862900449926877265948) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047094345) (lf 122059750096976) (lf 7047094345) (lf 7047094345)) (lf 7047274537)) (node (node (lf 117110136348821) (lf 3375481) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719401) (lf 6862963506918730334248) (lf 3288719401) (lf 3288719401)) (node (lf 5839167571) (lf 8191291202118238208026) (lf 5839167571) (lf 5839167571)) (lf 8523735087)) (node (node (lf 51131384569877) (lf 774706001822973982) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953526441) (lf 1035937872303882312) (lf 12953526441) (lf 12953526441)) (node (lf 6376104027) (lf 8781587035567761784900) (lf 6376104027) (lf 6376104027)) (lf 16712016057)) (node (node (lf 864779649745649816) (lf 954865384912748602) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808193998979228) (lf 90170691190816) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15504007331) (lf 3547567))) (node (node (node (lf 95667109314694) (lf 3293511) (lf 95667109314694) (lf 95667109314694)) (node (lf 1044936280432255142) (lf 774704904257503260) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 745539) (lf 720654008523685902) (lf 745539) (lf 745539)) (lf 136904835899593)) (node (node (lf 10671546515) (lf 3383707) (lf 10671546515) (lf 10671546515)) (node (lf 105564995961004) (lf 1134999473396383784) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544308438262509879316) (lf 7674728328156437577760) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 7315529777)) (node (node (lf 990895282853224596) (lf 107213658783784) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12617998490) (lf 9530433550) (lf 12617998490) (lf 12617998490)) (lf 16846119067) (lf 2072701)) (node (node (lf 55528894341157) (lf 1135014321366990912) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557171361) (lf 108862657576996) (lf 106115557171361) (lf 106115557171361)) (lf 128108474425541) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p30414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78401180ad081201ec775c2cb06813ba62ff860f0e353b9e25784190a1a10e2724c56f1c913b9616786e89dc7011411847e990be1fa2770c419095e143402484329dbf1e142ca4da586721c346d28848846f09cc1a0422f846e0074117407f80de0154168807e9dbb1cdc3d54edb83360d0276cc5710e353a4e74984bf098235c276bcd870d113aae7558bea9dab20ec40a484d867221a44264e898f923a243e54ed38eb2156a407c8ef101d3b461af84109b87156c3478dc30d0d3b3e347868d0bb21942766c6890a861a2a3aac7550f993b2e20c84a908653ab6037857b033a3ab2764cbe5179a054461c4ec7843a09ea762c41d09313b0e20c804908693b0614a8c0e9cc701c473148a5914a232c4384ebf8ade168a737c4ab1cdd3ab675681429d4711c426e48339d4620ca75ec48909b53aee073817c9d733ae40a7815d17a93ae65f6815717893ade1498c1c9d6b0c2c073480d901a031c47687fa9d6706647344e6f8ade39ba734c06f00fa014c02a8e5300de01f402980551cd13ac6273871a91ab23543864eaf804a08c2756c02300f9206e45b881a9d57053c5e94ea986e230523fec8ef0ff93a9e08581e28fff23743ff4ea5901a3a8e476886a9d431d643e24e9f8ade169a74ec4991d371aa4353871a810301bc0404e999ca60d043ad87cc9d2f08cc74ac31f06813a4e6b58d69098a35926b5c4bb097235aa748c1710b453a3e25584d69d1b1c4438a87aa9d171edc3754e898e621eaa6e6c4af1b993a1e3b883809d0b1264741c41f0e35216e477885a9d030d842084e7f8956136a73ec51b01c539ee3bb83809cf30c7c0734e779ca6078a73acdc1118539ce279859690bb232c42e4e718a1a168a737c5110b4539b63d986ea903b232c40e48a191de2282735c7590f9539a60f1811f0681399e2b78e5c9ccb01c40548dce9cc702a42bd81429cc318ec3744e5f82e60792409c8cb102539763db85c69cb71e3c3cd871a9cb31d742ac4e578236145407142f9854a0be272ac7590f99394e20683409ca318ec23284489c9f14442aa4e4d868223043ae87cc9c971d742aa4e4983321712723c047095e146c2194e45832a0d02721c049086d390624985c49c7f0d9413f47638ec638f63a286df0f5d38ee06a8e3986b60cb271bc11b03c938d6038806f1c670cf40d4488d911a1212718c06f1c3d38be0388c0d06e22f2a4c9cde3091a136a49dc99312760e6c4984993873a0ea44c94929925201d449a4e2d85a6094c3734e2b80e201bc08281a09c531254038806f0b8e170c29881a09b931b24158437b860e04941bd48ff860e0dea47ec8ff11f925962b3818b025921b6477886c923706ac038802d00560064010806f12ca06942e081a11b9207240e7891a92cb06ec0e78964909f23fc4274e2784961932712c0290032046c0714e238bfa1c6a710cdfd062d387e12382f505a5387629785c49c1f140438d48978e861c8c6c887511c1e225a70dc15f17a90c5e1828316912323d44484df58b5237d270ccc5d1c2f02245cf4e15971a02245e94df580e237d4038814d02b62f52709c3c706ae384639d832c9c1f23fc46f482f91a220ba706c0711c171ddc1c34e0990ca238e47288e29c0f14ac2e24e058dca0b62701c07106fd380641788d111cd37fe1ab832c9bfb210c4704dfb8a2203a26fcc0f9034137de24a848d0b4537d65f6886782aa2f123efc7df10cd37ce5dc8bab01162e2a6f8c5d90c3920264728808908f1764326484391ea210a3f0c7e1108e0ce2416c86511ca20b2467c8d1119d37be3b5871a9bdb1254038806f005a00ac01080190b8a37240eb81a09bd70b341a0480b88e213623eec7dd101537a63bb871a9bcf2fe46068de5853230ba6f1c06f1097212c6f0c0891bbf021c6134ddd9722376e0448c009bb323fc44b4dd7823605c40f24dd59ba2031a6e9c1ed04ad37464388801919620026e7c57502850e163b883849b3f1ce43d54c85971e02445ce43e387c60fe419c8d9f10c1189e12785df0c95188631087110c4d32066e78c85012632026e7c08f0122323a6e6c1710a36168a6e5c73d0c3923161b1827e9183102c1a0486f8a5e111a3ecc7d91181212e5ce809317292106462883f91ba21ba164c2c9067220fc472884a8893106c224428191a2210213dc27b06760a026e4c0f901ee171424a80349b8f01bc03f4dc584a617643254dc386c6363a143c06d050d370647688329b7f105425285eb007a10a26dec8cb114936ee20a85f5085136e620a84a50bea010c2144db7849e09343744db58e6e1c6a41dc7d9107536ce35084989b63010c20a8429041222c643988279162209a6d7c5770e3536b635086cc906b23bc41a4dab8fd6207a6cacd95106936a62bd84989b4f14a438688991b4b23d446a4da3903e21de47688769b43208447787e49b3f23fc4234d9d895a13626cdc2a70d991fae47687ea9b3323b44064d97901e365647787ec904723744114d938b0e1ca43c448b5916e22d21bcc3e1060e0a0c1c683789b23137c2944d8f84960d026c6c7770705362e1088223006936263728d8784a619426c2c6550cce2c126c1c24b0c95360629d80fd0ab535fe32a85d70bf135f61a2830503fe0e7c18a4d7b84ea09b41a04635868a0e2c1f9421b8bae18d2106c20d043600d23a6c7430e99295e1a2834f14ad) (ReplayFast.packedGroup 6 0x7dc0624fe1894a109a7efc889113d3f7623588d09fb7106c235886e9cf3027473c4f6580823d926cac2c51b293f662bf857d1fad3f0e0ce857b00fa12640118fc302913f5e30186150e353f562868fd388c610ca742c7911f3a3a12789c5651cf2173c6cc8f129fa31cdc30f4fcf898a1fda775ceeb1b8d0b4616883409f9b020c7e5c19f06813f262e78f469f8f05ac05481469f8b051c7e1c77907013f062b785a09f7f10cc21a85ff1e913ef610b80349cf306242b3812c823b047473c4fbb8d360a1a7dcc05300aa0d027d2c4b11f493ede02484890afe15f477b84389ad713046b548958ad215ac27f8895110d3ed6153822e9123137c29484ff112222627d9c0471f6312c428a84329f5f00941194115823a04541a04fad883636ca46ac16b11a93eae02d8340963f2b843378b1e9f5314ac278451d89661e8c28e85a89f4f1a846d4c0711b513e9630c8d9a86ef091c16a437586ea0ddc6d24fa38c761a2a225c63f08953e86070874101c53e7e28880e49f3b1a947cdc6a30e353e6639f83309f2f0ae431486e89f2b1dfc2c84f078d36079c7834f939db21c6c35284989efb01bc350860d1ef93e4634d88489f1f17942144f8d909222aa7c5c4190962126279ec4c11e793e2642386e89f0f1fa40334f85808a038a7c1c52d09e13b0e2588ec29cc31a847304f818a9a07927bfc52d015613c2771c02f04613b0e30c8ec281d73b8c19640e581d6006c0724f7d91b63dd27bdc11f03c93de62be871a9eef2364167807f032a39146bd840906013dd625986c91d8b1e8c3c88ed91d8a1c6a784c1911e113dce25986090bfa3b642d385a30f22383a7b8c6a111b20b3c03f819903221ba4375864d0eea1c642c04d9b8d42366a72bc0471cad200e41d88029ecb128c7b24f6f89f6031a7b6c7970e353dae2598f698f3a1b227b3c5f108513d9627d84269ec7012430c84389ec31f343e58f5f8ed61eea7aec7770f75388e3048e228bf317e445488849eb706440be4f5980fa014c1a04f578a2a10e27aac0b700cd3d4e3bf85969e6f12c479b4f51902612127a7c26f06053d362b3888d102e04b27a5c6a50d463d2628185130e353d1e2af85929e8b14e40844f3d8be2114c79e4f4390ee21aa7a0c53302113cfe2f8845d08513cf6214862d10d621dc18a4f3b846207b416c4f398c1a1b3279bc6190d993cd643b87e29e6712c430586cc9e433c8479647db8fb621d2786ce5d0f6e3c32798c7b70b853cbe08d8ed29e5b02740aa812c9e571dec1c14f2986823c9e07f810300693c9604e812c9e47051c74385a69b2b01dc6ca82869e433a9427b4f1f83ce0a1a222c63b08893c7643585650fed3c6e2a084469e3314bc2224f178d2a3c560f387db11193c4678882869e27227c2c94f11907a2232787c46b08913c3624986e691b707bc46d4f0b881e078a784c16312c93c1e16282869e0b157c4464f0383da00d2780c565025d3bfe285871a9dfb103c1804efb808e10e277cc16311a93bde303861b0e353bce2bd8e5c89ef13ec21644e589ee149404f84e48ceb1ccc33a85d90c3d3bbe3db87c89d2701147794e6d9b32159409880110fed37962b28d91813a04c26b5c62d06292596054814291eb12bc023851b087123ce1678dc691df35ec18048ed832e0d02472c4651195237608981190681236e30086370bc52366167808091af015c04148d58152038a468c63b089122f602b8e509177015c03e48b784e20c0a449c6a91cd91ec603589648e8f0a446f2428580da0a12145c06d0515086e3a3821a884f1054213428d80da0a32144c06d051110ae20a842a885b10542164425882a1092214c415085114a63a485288f5f1d246c8474f8e861d3a3a9c7430ea51d463a187508e8b1d143d8443f8e8a1eba099c06b026504ae035812a826301ac098412f80d604ba18ac417087d04b6035812c860b0c1418a4319860a0c6203bc06900ed10f620b843c8c6b0f8431a48699d2612dc6b5485790d2215a418c8691061206643488188fe721a43f940a591ca029242fc8e511251f6e42f87da907b217c41e482990be20a240bc85f102d201642f88048fe3217c3f8484991de21223e8c8ef0fa1208647788208adb22dc2b647f5916e1fd244dc8b71135225645b88949153234445e489d91ea23523eac8f50fa9223e47a88f2911723d445d485191ea21423e9c8dd0fa521ee46e887a8fef23b43fb47cf91da1f3a444c8ed11511c3646d870c910f2364386488591ae1c322b6c89d0ad9139644784e4890b22242424883910e1212424c88509091fe644584848fef220c242433990920ce2052c7f701491fd63fc80a48fab1fd405240158faa00523e8c7d100291f6e3ed80148faf1f5c00a47d38fa600523e7c7cf00291d8e1f787629c8710647214dcf80e2373a0a2c071028905060388140828f01c40a3414980e205226dfc45d1b7d113620d844c888b106c222408380de020a52bc35114ad050e038814289e310742784433883210ca6bec72d1af9112e20d844a888f106c22345e3883e178a218c419086110e620c8438886f106421b4435883210d203ec06f00f9391e20c8eee9197106472348af919622ba77ac64704ad3bce1a08119063e0382778c6390e353bbe02484af0a32186c21c4ed98ae63b62776c41b08c6391a738c4af1ce101ee03781911b9e)) (q (ReplayFast.packedGroup 6 0x3cd679a80669cbf042c0ed44818806397a23fc47f0022120487b837121f7205487cc83b051543de1b88157026143d6056818f028543ce190822ca1e305a473150ef82de101c1ef50ed8c2e181438d502f891240ba34cc641089117e634886990bf10c8e118822f03de0c8c38d50eb80d61a5414d8371090a1fe4409883b0262003c8304edf82ba173c2af84a71dbd43a60c09018a0cb00f422d9064991b11bc2868c8ca10b148c84250e7809e0c52872ced90b41438e81281e2a1c31c4429050df8c1a1b2a86ec1911175436e05884f0a1b3119c26b50d7833222ea86ac41b08c621ba869c79f0d9543461fe8f4ea19f15bc80a42c985920a2a80ac4b320291ebe07a87aea19b0d2c3a7444b80b6112a865c7590ab13eae02c8faaa19315bc2e150c795362a841c58a929b0336042a850c5805e007407350c384ce13fe700875089bf137c27f50c180ae111a85fc88b11c13ebe00b8faea17b37f418c50bb895e10e285cc381028d42de02280e7005e08ca653c4c30879327604e87b0991b12bc2184c8b8f521e9c30e4c898e461d3a5b4cb691912322c2f58c8c96d32da42f885f5194d2da664e85ed19352be677b804908712bde5b48af90cb62bda85ac2a7207942ce252849d18c542c65e4829b17b52c6e6108b1785363032586c4d309a22c723aac7990ea92c265848b1b161a0e2c58b4b09a1622c3c1cb8b08a1630e441d08b06a14b03e40d440fb81b6429207bc0fb01ee00d257ac45f15e942be0b987a10b4942b64138200a15710a4458c8b1041542a62fe8ed8a14f040401a50a58e820cba846d08d1841428e6178ba5011a318a850c29d1811427e60385f518e9427676c87990a1e169284dcc61093a312a84cc50f1db1425e2d887ae9aab0144261807695eb117422c8d548ccb199457a5095853e0a845fd5093892612243644fe78e4a3f9a848c8e31199423e42788f096d319bc32f8b68960b19743368671160942361518bf8a11701642245089808a0382843c0a701c1401e33b884696cb011480380e28ccb19b4338866516052bd657a86670cde2d9257acaf90cc62bd2220c53b0882156a842c1810b89420e02b886ea10321b47b2507f8abe12e44244fef80da3fba2d5c051062916962d284890b5516666de85989f8706747e1802700f941f67438146a0f70d8c13e507988060bfa21ec051087941de2bd81930b8941d66f280cb072e165a839c7850b2d3cb62b28f2ca0e322942cb506f880e0792836c371111a20f4144506b823210240f25069884e22942c95067832201f2832c49d084d418e18e80e0a0c31a54145505f809e10f282ec5671e49221641788848da71c843a646cb8d96122c369505b84a6192a82cc57b028920b601a824d06811dbe41683f88edb1db43b784989f63011c2318fb0a0af0fbc21f5055802e009411a505385760a22828c55f093e1fe2827c419095e1262826c76911fd412e0d4904980ae371a823c3d31c75411639d8e3a81df03bc0608110a08704dc1c1504186a21d3c70483f4a07f1d642aa503d8d421b3a7c4c0491f113ad620b8eb4992b1edc3764037986e00dc2108c9508e540ee2788f9a9e8f17347a3503989e23e72819c1e904860a1a64ac091184232548198c34a06b06640f15033889e013c81a8089172e303c5f28c3920722ecc08d90331eee30fc20787590f9a078c3e5878b03321eea81cc06d093a10547b2886b10ee10f42918f7718821a6c3fb855d0aca157c5e68c3b206f06742e2503581122e5c81a8be480f7059c03d5035a06640ac61f50338de23ddc62050318ade1712817c4930d9940b60b385750b4540ae20787590f3a1f32814c4930b45409e02988c09dff14042878f9c8a3f147c77f5025823e045c1a05023890a36f42c8502182c6064c4b2501f832207727cdc6d30d9a1db47cd501d8c1636b280dc19900f900de01b846f1865406615c8080a02f103c0f245078d4a1a8c28c85070e35403e20783029e9b02742b28f16919320a44644eb59ad61a447fa4d4f8faa0ce2217c7b70b9100de239844f186e353c00b8037008e01242178c211766303c5fd81e7187a098c0368c35009e105c75a8089172e23cc7a64eb5987a0a3c14c8c3f1b5a1bd4620482190421f4410380991d69353e8078d4ea02b1e742d04fb58c323ed27c4c6191dcd353e6a78c3c9ee33a1c0a44f558c320a9c21c8f4b0d99353e61b900d08e62f946108c3f0dea31040448d4f172d3d366208d6b10f2220441087d10fd23d541004d4f80de353a64ac4bd192935460f382049a9f1a846a78f8b1dce3dc26a7c6a1059e01fc7c44d2b8aca212267cc09d1e99325625b84b9097633e46a88d2b192a353c809c19911b140460cc85c6a01f024461b500d986e1bec61e4e9d88363a726ddc043106636ea805c57b034d36ee2528dba9f8b3f1424c50098d421baa731c19d1cc53fc639f8ff0a00f029c1a050059ea204c2801cf8d0b75400628a846f08653fae0358695111a205c41e8fea9fff22c410243e9806a034411a42c987d20b227c8c4c11f213ff67a184289ff73bac0cfc19f00f93fae7f5812c9ff315e42bb8fd69fef1a543fb4ff590f6220a7f9c533088d3fc6113832a9fdf1a544244fd38a2a3f4a7f6c695050d3fae00782869fd3128c27d8f65114a3f227f3c34b0ea13f9641984289fc71f3c3f187fb00ce) (ReplayFast.packedGroup 6 0x1da51ec4511b7128e64118836946b12b426d4a31819e00d2512c52f1c911116297846b0889288602b8fdc942f187c74a4a078abe16524fbc0571fb5279620e8e82939f053473c49bd9b5635424d1c05721a9118623084d89303105c2af84bf0fed25a622c8eb4929b011c7ab491f8af6408248dc60b191924062ba81671ce1223e2588f6290cb12bc7ea413f827e3caa431cfff085110f622a843c90bf14bc2a94851895211b426c47af8abe3f3a3c4c4591ad51e1e1df8e868ec744ec6fe8fe68e9f01ac1b8869b20091c2e05481408c3f106c02d8f0289bf188c258861e89ab32fc0c58cfa899f1d9c3c443f580e20fce75c8ec886f316cc3d743558e82036c71c42e781aa4452163c7210cd20a061a98750838f01c41408a39038e0e241c289e505ce268c1c68393073227dc4e7894d0f860b1c88e9045146a240c50b891f11c60d5464442e7838e0e241408a3905ce27dc3e18a35058e240c47182e91302447c89e89ce85d30d4c3378752858f01c41408a39038e0e241c289e5099e103c16342e7850228e40e3838900e20e144f2838b139e0e3c4a69045123e447c89c41c7850228e403782e713ee0ba41f98a3d1c1a1ef44f28a35038e0d44432886111c6213c3a787530e161c94337865b139e260451883d10496268c1bc8e0513790fce1408a3905d21e3c03883f3070e27921f9c2e713ee0f9c174807100de071c3b4886111fa44ac21f85ad0daa0fcc4de83f512d244bc0d443f58b6a28921f9c76905ce27dc1f382e9038e218447e8e3c85d30a0451c8071070a27941748d2c87a71b5421f42e985ce27dc038828114720e144f283e100de0b6c1f9886510c2238c47e8a2505d228f489585ad0b6a16c44b4914714410ba61408a39092e12343de876b146a0d443a787530e3a1c94391866f139e285c4c08359065a447c28886cd1b3d0b9e1408a3900de1efc5128a3d05d227941f682e707a6103c2678e2b1c5224044b488510b6a413464b818519f50f4e173828114720ba469689e485cf0a0451c840507961e7c1e382e685d301c41dc8384858f0a0451c87bf147a0fb43b4843f058e1b7c4de41c787c228941408a39038e2f1c1fa8345139e0f4417489a2838f0a0451c83e10c6a0fdc4e78a2507a6071c4a643f380e20a0451c838513ca0f841f98351069e28d43b1891e899f0a0451c87bf1c56289451e896907da449a140c281099e27dc3e08a35144a1c7c3c384d511ee238c42f874f0e9a43341a1835506a6194c32d866d139e247c4c08a31140e092c2a58545118a409450b8a21080a31fc2c384de8f0f125c3bf848d0502133c4fb86c91c1a27941c4839b072e0e744d189cf129a0acc207912c89ab0a0426789f70f8228d438f84970efe12343648a251c1a27943b380710f121e1c2c1858d0d6e25344d183c90566103c0bd44cf944a1dfc24a848d0032008448d8863123e15342a3854f0872285c2d08447140e13542c384cf1ab211546b14863944a2f1c140891b1c1a27941f083910ece0d3c1fa8863111e364c50b854900c6281a5e3c1ab039a06fc48f914112d1246e1408e0d13ca0f841c88a35123641024c9c8e30e9d1d8e512848d0a9e281c26a84cf186d0a06140877f0f910a063b1828113791d8e3bf8e31092e123436482c705e6103c5e342c7892e01bc71682d6850328f43bf8497091a0ae41f786eb0d921b7c3b1890505020b1c4c982f7080a268c70186b713ca0a0c69442c793020b8411d8993058e10142078e0313ca0a0c63e89a2a28f04140d45137904e1f5a717c71f0cde1d42696d137091a289426d84d31c5e34b289dc7250609446e1ab8df98e760caa173c02b0032268c11a82e71bcd37d606a817698ff12542468071016a05dc196894d0e761d046fa4c7d930201c4015801900de44ec11983c305660bcc4de8c7d1bf225a263ed11b13ca01d48a3807100de31fc641837118f944ee038806f05620ad417983b5079226f44f2894d227625a403a81af024a31f289dc07100de37e60d080f900c2247a5e3c07100560064037823122762f1c6fc8968978f01c4037914917be2e440c28bc6a293268c8a29147837a28928a2cbe122870a645f9514180e201bc6fc513f81122e5a89ec725219944ee48f913980c2260289bc2e305de0bb489b42e785ba0b9c1729137937a27dc7188980a26b23f421f4f4d807e3d32899cdc11b320a241428483001e04c2820c71f208138ae038806f034a125471587bf0b8544c63d085a69cfb00640148e7ca25f0cfc16c512d892a1234038817702f6037c2d0512b8ed21d12894c3590e7e088419751278ed216d43a2476f869a1dbc133512586ba0cb2891c35d0e6a0caa890c497091a0a9c367511f892e12341ac8219056a0cac39f873b0d9144763a080df1bfd446e1d98e02a2331e7c367511580e205dc88a817ca22f1ea4367511581aa1254246835b02e60cb482287410b41444e41f8882a223119c26e4d9783161ec46cb8d54a1ef15941b890f71daa414a887c52f0b8544363d3871aa21714cc3238340a107106c84150538d36414a884c78d0e35441e0c08080a20b015c45d84470302148c2dd510386b60ca2864c0951a0941fe29790c89cdb127c83f485b80d60dc434d8e6c875702743fe880f10b6031409581b70755440616790489d5f005c75750ff8982439a87ec5d90c91))) (q (q (ReplayFast.packedGroup 6 0xdd462f84bf007a1054040819117a6149460085f523163052292ca2522f202040c88bd318a242cc6318c27026600941ba8c5f097e01fc7ac9201007a09cc63190b3082a305434a913910d610a42f2823323ca08c21bad17900fe3d6419e9025033239da099c07f1eb20d0c01e8b85170e105480d807d1b8e317c60a818103220ae425f806d0d2a0a545e9856722723fbc788888d10d621e400781eb03d2205c214905f026617cc2928374a40328946138c6323ff1bf463051fd8dca1a228fdcf65114a47aa8fcc52310f645028fbc54b03c947b603e802301c20d5c0ed51eb8aca13ec0aa8592a29b0c7c0724fdf85761a6c0f38f109e1b17c4148914c944b024c6179179144a30a478684bb096e12e46188c251856015c8f64f0d893a1bec3788c2d18621d647868c2b0b9a157c03f90251eb20cf42068e9903c607943e5877f0302052c3d685951fbe16f2786c75903321edc78685c90f9618f48f54a25985e127420a8a250df61bc46168c3123f230ac03f91151eb240945e5833d081a159c74c81e50f42052c8fb8c209fef01b47fb51f98332399a512c4b7097230945128c2aa3ef43ac60651f582e2038a8f9c11b23e305bc19080e4a3df1e140ab8594a3db14bc0cc85c9089a1b9404151eb8a62394a8f4c75f0681479e2798523207d479618d82b286eb149c1ba51e386aa0cb439d85a4a3c31e843e651df82de47761ff81e4a3b73d945df51d99bf203928eac03d021a0c440ac91d51b612106252842910821aea8ebc3610241475600780c4a3a7056406351d1805e42228e7c69109821fda6d3c4f909ea369a6e8cf651ba23dba8bcd1b722f147362359104a38714148e14a17808a285a8e5c2b90dd916662cc8870a393191c22651c7829e0dc489351c58152068a8e1c0ab1d9147063ac86889f9f01b47e751bf8a563cc28c3c77f230d46f602b852f089946ee07491b9805e08d28dbc09301222f8a89dc06b227546d624485c29b7736ec8ce51b3833a22ea0c4c06b0ace3e340c451b180d633e28d7c5f510c5339e2fa85eb19cd46b62b3874ea3570e843b14a5d839e072c52e51a984320d641e78328a34f1edc3e54f6780863d9a8d2c3f107b5468e0b48146a34303e41a0517381fe45ca8cfc1750b45467634a82991e3d466e76d8d2ca33315940ab90ea9a971bec3788d4a9af315948c046f98df21c046bc5197805e08b250bc06f02d634b405480e90336285a7b7c151007a043404e8f6ea1ef067487b81489e4b053479248c98d2a354446486baa32b39ec2e3519380da1a540f387f7103e08228c8c32107b1463e22a8c50a3170a7c2b3806b0d2a079c89c918aa31b260444f8edea317207c78882e11aa1462618580cca30f1edc750423784d608da8c2c0ad0291273e2ba85a8901b18f46e945bb821a273c0a6809d101906260c485670b75460e03585671ea2273a8c0c14f21d545f60ad917ca2ff02a40b49088a2fb13ec7e4517b8aea0512801c55f0b9e400a8bccbeb011e309a89cc06b227141162bd9044a2ef0b548245175857241228b9c13d034545c622d8c6108a631428b7c45d18c11e9e84c85a30f4e3b6284cc5a7213216927e3c5751f8d3ef61158fbca2db08bc70983029dc7006c771516b84de0c7c117516982fe41140bd419f80a6067a8b3c083004605228b2c40307bd458e24484930d9d458602a8eeaa2bf015c45d81951dd5456615391589627134c589515d9eca3a947965159a2b20b2c7ac915b881209d418151599b8e0bf48abc0531af5455615491538f521b2a8a8c5c10aa9453e2f8914d83ce218a8a5c2a91c793eee0f38fba9f2712cc7c9514989661b2424985a0a283130482f513b897244e62b387f69f9f157c34d8fcea25f013c718512d84de411a895c5650abe337a893c567031204ba88ec0ff01f2422288dc07d03363baa88bc19d00f944560b381911b9e43de011807ca1e702a40b48045064203a27bcc57f1ef1433624484930da11f6e02787da9f0b046c7c2505183320202826c01f006608b2823c31b045d41160548148a0831cfc195502187b240160b28386a0031c3c38a86229eb339147ac4103859e1a8477288f305fa0bfc040810306be363a7ffc10506813fa651c82009fab066c6bd4fd385fa0bfc1af827c9f7f12cc3d481731d3d3ea620483029f231cdc3114f6381f23baa7abc321045d218e021886290b7055c42d4f4588de3efa790c0411e413cfe14990f681df0d240774f3d8972414279cc06d1f213c4e0218f3c960b054478944e5882e139221ec4c308791d8e1a5876288ff004c23f4af7960a2bda795c03b1e7d381602c8f4486130a9c79c40a5861202923fac3090fe91f5618487d489ef010427b45e18bc23812230c4a908c116ae26185aa9e070fb48954ef3808e4002764c5771f513ad60238fd29d2b064c7794de582aa3792741c3c5223939e61e3911a81f70d6c07d4e658e76411a46dc6a711b5392634d828a9c7b12cc88b40eb81d608ba71cc44f09b938c62298d6a9c5b11542144e2b8aea059c2d34e2991861aea706c55f0b7538163bc86aa9bfb1cfc30e486f883621ba6d5c86b0851360e2ec86791b05364e46e90629ac701148794d5990020052696c16b1cc934a62b98fd699f712dc22b90e6997f15d40b685a8992f056c7f44c7f832615ec0b2814298fb12ac86c4bc78572) (ReplayFast.packedGroup 6 0x2743e98811106e3c948748fba88471ea425983738a0232fa1b6c04f08aa105c214886b10ee1f3c8a080990a464a621a1cbeb186e013c22a80430982105c60a806d03ce0a5c5dc8b85170e04340ac83111ad6318452a809d17a615d46d884230412207c4128dc110ee20049678fbb21ce03341b5836d06e60afc31884fd0685108e18880430bee17a42118d59100603326d8cc151772105c021804f186e01b40f3810d14aa02745e985751ad631841888159170e2e1414b84551b6217dc2f48d59106e1ffc06692d189e640526acc311052e4b3c7dd836b06da0dcc15f834294ab356496843438132027c04d8149113a066c19c8d7b06860984194812114a93f5617e8fd501054bae1b592c3833a411279acf3525864bac60052e99d46301a961cf3509824b0c22a92ed25d236e2978c371259d4b0e79a84c108aa36e4435887721ce1b749614969809e13044b452ef9d462fc2976cdbf1e8644ba975c04f1d46301c7188f431b7d4ba6435887721ce1b746dd92e79d46306a972c00f05194b8e20287cc9e6b4b846224d6b88b2013c1318f351ad54b8675192df8dde312a53cca4d220629e27a6c4a700da3d3296ec35304cd47566dc8871100217d425282a323a9281e7e7889f140d4b6e02a9026a5b3214c47f52d79daa364296ac4a1188922ce40b88b2a5a726440fe89a4a5a300fc0ac831101894b3e0f38e48a1f7159c0a9837103ce1a6c14b90fb1b214b361888208976b2ed401f8bfca5970a646a852c980de20b292ec29b24b94b1e34a8c1ea58b36ec60f52c39b763052960c29918294afe20f848709221b3c7c886cca57b304c14b8c34a577305414b8c369fcb010c7f28fbaa5732fbc2af8beca56f17442e68beea56b2fac5dc8c5f192e3172959c49d09463172958c4bb097231ca957cc3d029e2fc2458cf670be222c20edc19103b54ab61888db08a3b0aa40ba851ca55741046fc86caa5530aa493a5257a4ae3d9a953c3bf028d44363ca910ca54b05240a183b7077a0c0a951c2b505f94a860a4817ca53f05bc19083d6a53b142405580e2a3770c8402291baa53704ac097800f09060a2a780c0751e01402e8058146879f0f3c0734e3782de38da94cc50109e14a5e2b78e1ca52b09bc1348340a37710a421385e509e646ea949c46710bd49fe7b28871100213ec8ae809d03023a9c0634b1386e22c4a93bc79f24ed45b6153916c80bf20b41288340800f0804003805f018945b6138860d22da437a8aac0a902c6051a81dcf9b015640ea23ec4b3055205d43d49155229614748b186a524fe43b223dc47b08fa04c6098800f05154a4615486cb0f4a3e6a748c56f1d214a3e2388d9ca51b05bc20181e4a51712cc7e3915507023a1c35286c8a5131e743e452878552434a942c50509e114763d491552296458c351851d0c4549360b7924ca07740bc81d52838c1a3d5a940d02f0afa388a93fc5090b5149f670483faa4f7230418151cb8c52472a93cc16912c949de2028e54a4eb101418148b7880a22da939c19d232a43da938c05324c93d8e7b1807ca4df10a421385e509e60114152832102ea46ea936cd7b05f949ae1318d509d2f011401280531d2d49a61fe8300a4cf12ac40549cf9f8e3a1c4e75265a40208ca442c88504cd498e02283211eae358c01781ef1b9603a26e7c2a502da3b8c6e7526191823d8292fc3e30761203602a880ca4bb0dc4830800f0255496e20282faa4b30f5415a41db82ca076a92bc8331f75495620782fea483058c920512d854a44b281ad01b00aa40d27c2c16301523e12861c353218540d68128f59081240d2929c5f51081494620182f8a49f064c70e524d880638da925c2712459492643888010199491e2428dbd0b2d491615c8d549e3b3c747b2524382e248628e8c32123a1476608d81710a22476490c524181523a4a8e8d1d11ac53e8e2358fa2a47f0c7c7d5523d821612027abc2a51ead48b6201922ca4771f343ae910b9f56111c8858448a46b48d40f252399f5621ba91bc74b0f9948d607c81e0a1170dc478048d18c7623448458d7aa4673de40a452318eb23d82917ce871cf61f22916c2a5060548a691487370d1d48ae308873b045d234631d88d10d1a422c02d91e8a4531a3c34685d90c49489e6bd868c85b3094c16c52258216019a911c48709b5383e2878e0ea4431d64347517f864245fa4e7c16b139d487e0c881e0940f173c503521d86e244ca44ac5651129486e0178e92a2f7059c8bd507389f6157c83951c5814e471290cc5110b49485e0f083b987723a1a90ac1710b49484e00b80e6a423046c0b885a503be39e4072520f8ebe0da28fac11b0a2247d208ec0450239483676d88d6a4171bcc37e8d74a413094c32752078e6e1892902c759234d480e3148cfa8d2f05cc2d245f98d2e17e2900c357068147962f888629aef12e46bb518f8ebe1562790c5651e41462e02b844922df41241299176944b018c063431d863a039203cca2518c601e42928c2680f3289403c916f1442463a72fce5f00cd39de262913882670dc48294079944a45e48598c63184e04cc03c45f3a32a0522099c525002e1bf46308a210266314203cca25184e318c03c85258de631921bacfcf182901e69008a21144a45e46318c2700fe3d6419e902521663144099837500f239da1baca2518a245e48598c63184e)) (q (ReplayFast.packedGroup 6 0x21cc41d886b0d22105c036829b239e210436e85af0b6e0a241c881d083d310a4438880110e620ec348828f054a210436e8c37182a3fb4144800f072e03120c1cd4f01763f8c5dc8beb030605640a68c3717a60a946e741838daa10ec05d8fe31dae353c44c8c45216611546318271177200e40278beb021a2e1c5c284c1082e17cc14782a5186e3054526856f24e62f4c8c0856b0ad2060c43c90e7030f18a48e0418386e2027403687fd101e0eac3e891d302561cbc18781e903d6061c0c18da4949b02ec2f982710daa1d64526830125b6371a526c2f31ec117ce36a843b01763f8c76b8d4f11323114859845518c609c45dc8beb021a08bc7718fd50ade30547f28c37053629340bb819d0be529365268ffb86b6478a7f2c2711d5e44b47fd4fd584e208bc1858eaf0daa10ec76b8c630d222ee408684c1082e317c8c18bd3182a373c61b829b0072470431490ff10f21ff441a80c5001e0a1c15c8fd49b9f15d41388ee3045e05b46e7814705960ecc17d4885868e22127f1c0bb04e2353c5dc8beb18ba3f8c6228455256a37445e9857b1d5a445c87b817f002e00941dd83bd04593f8e05d8fc98c2609c47aa4ee780923b9a76bc271054e183486f84b322a608bc366873b1c260cb435182fb06ba3b5a7aac46f24413cce02484af0869398e27991889a9f353c04888869b9f44b476d8dce9a9f02446a74db18efe1eb43e24d4f9a9e200a6acc57b206d353e8b680ba9a5321dc9018688997f01242588f549133184c646487f8c2611bc34740bb913202ec210887f057d2a5e40080c490ff024443f4a558eb2295243fc0bb152e451454b849d009e3c4c5f8875910fe1e7c9714a97893a2eac22886f117e62a4465f8bed14f22a5c2f292ad17c932fe3788bf3093a010c27d8f6510e621c44138801152e2f94188815f019a01841004a97a50e4aa42f2825910c52a460f38be094f31e7425991491dfe1b2252ac40523c102ee05d8899980202445ef47898c5a3d2c79940bb89c602ec0488789110f1bd45f8487f97ca0a5c5f04789812210ec36a878910071bc45f947d586a249f43a94789975618b43c0850d17ca05fc5f6831102be200a345c46f0d151b4e286879d202a45242b88d2888671d6434343758f3a1b2a05dc0bb17d50ca60278788817700ec02784e308762ee40868d6b18c210cc62e83290f02318c960878118c6129c23784050eb202ec279850306ea17fc3ea43758eb21a3c136827506ea317c7e5915700f90dd60ad84171f920dd444f40bb8eb210143c08c63094e1a4423784c1082e1b4c2f285ff0176317c3fa87cd0aa213bc72d40bb982a157c253815b0982105c0368fcf23263c5c44f80bb1f911b4e21b868f002e09b413a807d1f963b6c62f918317a50ca695d8bb9186e0c440bf8c5d02b629e45dc8c37062205fc62e815b18c21b5416d875906522a5c43f8c630e12182c4668a9511c61b4a43fc6ad056910ce23786d5095e143464684330c1e17fc00d8ed90eb216842ad85510f1a03f438d81211d920d847b0432986621cfc194480388de182c19484d115210ca6891833106520d643448711067619423facec90fab396c3e647818962182c3168503252118b6258846f0a53182c218451d83ce467483082b906d6459a27ec09117cd138e5f38091188911e604e83710fa620dc9674343852e4bc215fcc451e6a0d0c15f8c6306e630549598c5d08aa010c260841700da1a6c23c856508eb1fdc23a4479a566317422a8043082e2f4c0b48e6318be3f3c23ac86b085217949434373986e31749598beb016a130420b8c15257601b434d833910d60dcc2b28371111a20f4967437388aa010c21384f5085217a42fb81e70d3601b45c38b850982105c5e98373106e220c967855d0abe317c1b590f686e701b40ae804f082e21ec3e9914101e61f543fa8899110e14a43c08a068673305434d806d257630dc62e84c1082e37047e787f710b64b3c62f855d17a60c4e1b5819d22d2398a15fc343188a3cd4037825b18c60db428e425b98c62fac22a80430876096c2398c610be218b4131912f1ad621fc08587d90ce614443a5855a84b730dc60a81e725760afc23c8475170e2e14259804f08aa010c260841706e617942fe86091db2108c5e98eab06e24b3c41b8839104620fc43d87d310260824102842b21ce450404c80f3014604bc189830d04b613cc3188523030e0ce4278889d0ec21c6a211c511139d0dce95d8c15186e4a2c5e98eab06e24b3c41b883910f6204c8a0812f224e148c0c0903118bd0afe05a8c37170e2e1402784550086130420b8c15257601b434d81e706e610a47f2886310e621ac16182bf04c220ec43b87cf0fee4b3c8a0812909c603cc6a743738d3601b405a8b87170a115402184c1082e17942fb85e925162f4c1b892cf106e20ec41f87f9112a109a1b6c7a902ea0aa425991532296458c2fe8609092216a42848f92868731141a18beb06da013c22a8bb92566317495a8dd11e262f4c630857b033a3ab40cf90f7027635ec952436d97d630dc22a8043177231740868159062213ec9248f648687311479a8c6306862fac3d482a90966013c22a8043082e01bc60a806d03ce2ee40868d6b18c2454c8a591630bca17f430484911f260db423a842306e62f4c04e814d1fc5108e0f3806d009e010c20b842317a6) (ReplayFast.packedGroup 6 0xdb41898be086db2fb495c856521e22f12189c69b00da1274260841708e90a2618980a517ca2f8416180a517ce127412d830917e60a3c05d8417052e2f7c022860d04e208c423e80331e720a2495c4313814a2f8418480a5017602d41618bf30876096c5f6836d17be2a445f3849d007a2e045c18be508ae013c26084170a1641942148509085613cc2f28bc501520c4c3f2847d04b209b413a80671db64aac085921300f9142e439886b1076216c7e78e49178a4bac5f745098612029405d80b505862fcc21d825b06da2f7c5488be7093a00f45c08b8317ca115c2608417085210ac2f28bc5062611f4136827505e2121676d80808627105c41a8f391c92157418992b888fb21e40c38cfa86db1b5402282a70c1a09c411881ef03da19448e0425b8612029405d806f04b60db45f9425b86120b0c05280bb00de10ec36a847d17ca2fcc5f0825b052e2f7a23ec457016a130420b843b0daa2f945c18b8117e62f9c5f084b304b62f7c23e842b178911f67e389cf06d613cc967883320c90ce67fe905e86131bc4161c0a517d50afe30490a884b712cc0228271054e0c2430690df0922124c35182311dc648ac7c981ed0a1213c43288ecc814b02440524183852e3c7a052cc15014a096c05d82bf030612c4023806d009e105c600803b03ce0b0c19c8c61129a098c1948d6b0bca21e4085851510410ce625880470c1610e42859290858702ec12d80a5057e30040c184b12576253401d85e50c1631841948da324d50afe62281758c3212c44a640a584b602ec15f81750306318c60086ef18c20dcc62e84a70dde31840f3803b008e01b40278417014a113c0328515086e17942ff92cb103e3f3c3e78c5f013210143ac87f4814b013c01d8299094e0ce443c81e707121a6c03680b50982105c8a0847d1b821fdc3e78fbb259e15842b1856501e6029416192d888fb013c01d8299094e0ce443c84c1062a18a43778c61103e011c28a846f0eb210dc34685e504b24b2a19cc1e700da105c41a8f390fa24b3c2ae856501320dac8d18bd282eb01b46228c6302ea3174253833918c225a42af856518be43c45e9433984e2184c7ab417582ea146c47a84af0c0e1e9a15fc0bb04b60afc0c18047186e1a6c6318c01053611f422788cb18ba14543c284a7086e0ce42f28e2888fb1bbc6308c37053602ec260841708fa31740ae8785094e281c6bc8c5f17a606742bd90450a3a39ec41b91f90b9511f605d837388de232a15fc25b01760afc61b84c1082e318c62e84a71af21e140ae8bd3140e17cc62f42bf988a318c47a861303d1096e0488c150122096c21080bb06e60afc60043738d3601b41b9847d256612141528c5d007a1154260841718c20ca443c886d109246ec2b2816917a51216138928288fb318c15292ed116e31821b9c2a508420dcc3d490df08f90dce01e8455216649bc4358877225e05d419082a5008a31841388d63005e37ea144c19f0511096e05d825b090a02441b9442b852e127434d806d007a10aa1b9c373180112160488c370176096c34d806d0982105c9598c5d02ba15a42b585e118be17cc5e983710aca1fe4242874f1076204c007812f21d20a322f9c19d0bd315ec8ca90448bc3105c2af8a071e721dfc43c90df225e31822b5cc5d02ba4acc022869b007a115421084c1082e1b540378c63096a4bb414d87851af23184503884117a609c462f85e5033a15ec11890450066178424c4569986e31740ae92b30842130420b806f054e318c25a8785140e317c6bc8fc317a5096e048825a88570dc49678837107620fc3fc9065085610a2144c04522d608c47578ee303da4b247e6425b8512108405d8c011e6a096a144cc370ad602ec0378289093642cc2118bd31d560dc42f990b3093611542109127102221ec89791412136148c13890df0c1a48ac288903a85130a2461b80bb0ad23aac2b48c370d3601b4260841700de318c5e983710bd217ce62f856f096614448e18fc10f463a12144cc3705360a222b5c0910ad517a62b38f51224d15ae2b58c63054e300421082be8ad70a3c35682b501220a2697684a50176130420b8c3718c209c42b48bd31d5646042b38c5f033e0a2415c8dc700aa0d04205830085130dc422a92ed18c2129434d803d09820a24899883710d621ec21490e70bca061a2b4c045015234b40b5819b0a2203a418f9161233511e64358f8e885717dc2f4889483d7102c3e641d183ce01b423c4183857e348a0b6d249084d02ee05d8d4f17d62ee4086804f007205b46308459065221e444087fd10da1fa40338259030631740ad8f65188a07444478e631f69060e6a7816d177200e405d8c61065221e44368459030617940f48c630c32185c3028c451db24b4421541e98dde31820e8c6ef18c5060e6308ee7188a4bb453c8c6282db353c5dc8beb017610ec36a86531fc63b5c6318899188a42cc0c185e50c0218440b68159186e0a9445b416d88aa00e4214886b10ee450429184c121ce18c4319810d009e21d43f4806710e220046cc8b87170a07cc16d816d18be40c40c0819d17a6027479280c5018e15ac2b4872f110905b6086803908aa1304214886b10ee439c0f491410a4621c440e8ed90d22105c8c18bd307561c6c60a806d03d6473c61b85af0b6e05b4886837d234a07421d5c0b1253107ae2148871103a)))) (q (q (q (ReplayFast.packedGroup 6 0xd6c82081c72246363c06a844302360fd2221c9530cd224b20f8ccc506b6194c13e910306b60cac38891232082194c581864d0836199422181f1146133161ad910301aa033c06c8e792246410409e8355198a09144b28b028cb32b1432c8a749f9b402c0a04d8595862a741cd8a8092cb093c4b24cc5804e121c24784910b52051c6c282f505ee363c36486e91dd6046c0d08cc513ce26944a783991f99331620c841b0ca633145b48eb9125601d449b4d859606094c24884870d924a8a5bdc98b0cce28da09ec35b027a46041954b03960236145818b7a9c070d6c20d8fab1461259612a8a3084af02145f3413f810a2fc2045c08b18c104f6701835b2326259409f8e871cf60d0409e802704ae44da897cbf11d4302446304e018f0a40323bcd2dd0e3e380212bc7c50a8e170a09ed1951c060d6c1c08341230610448c9896506fe04f4387832d01b2187c94a87790e2a39ec743912f04ae1bac75086489c0338043a6519586b60e041a0870f065a460c20892950ef21c5473d8e87225e380c179825101d628c420c84870d9e3a8430e5193a30238ea4b2c35b07020dfc38789650659460e08d9182a323021c615496592ca123c2448f56a31f015403e518980aa0b2c041518386b60cb48c0c70f070145f6614808d173d45ce6118087173134e68b98d390de234c28b9c6ff0de6357a8b3c0550105455e2538c46a2a730bc0438ba4950b29fc542858714f945262a284490a7545161ad8120a26f44bc0eb81a722e6015401a8045024144be0f68340a24f3ef48204a3181b228c2122c249048943fe29188b29bf737ec3eb50f783ce44dc6a845918abe173425184fb1eca21ac43889811b7a1abc2c850f18d521262874c5f104c6218a868c52f089621ba36bc6d721cd112e2258fab204a463a814c40f24090fee10c83fa848b091401a4e858e42198c3a84db38d2a43e26cac41509463f3a693c4ad0d9d34860378db29a3f0554742420b8f3a1692101c48b2051001610580050405347634d8d94998b30fc2f68d1f198a348468e84a70aca01ac4b44ce59a4e0dc466c4b5799ca340a59dcb3b07162d5a854c7190e2a160273ac03b24d5344634a81e70d7639d41454ce78842339c6728d10a13f010c9294fdf8e1e1c543124b038cbe2c0a682c66319d33f7c3a84b018cde196c3318b0084db09b43284ce599ca33a42f88d049907195484844d589aa320a672c5eb0bda339233dc67b1c4d424636c8904a11f241436a8d86a10b1b7c3378fdf1129411636f8905887e1c1c467890483e3093c2ef81f08cd719ac0fe8c069eaf0dfc1c080a90afe3d5a81dc52f023611ac7ed85590ebe3eaa81bc6a11f15002602380089c3b15ec70e4e0d8af6493a459cf2d11663832818c2991e0d409e31c88329ffb143c7e04ff580a23d327f6c0631ec93f9627584e9028d3f8e25291ae9fbf42443834fd5a11e23fa1fdc3591bf10fde1ac834086670fec19983f6965b0e941cd8b2c9c431c947108fe696670e341d1839f16653f3661f8bfb0532303a548c4af15213f1612e8265180d3f0e20c92be901b09ac4064fbb894647aa7dac6ff24153e7e25191fa9f2b144490846f98dfe1be26a5c6ff1a9516ee01c85ba9e730a948684f21882e3ce276bc4a31e4113962af84e4910b181476b472f8e5e22121d5c5710755096e2be825a9e1f015c7874f8f854e437a717c3531c5d13de25184f69eaf01c47e24f1780da3c5a788c06d1e210fa602283e89b631a6c7fa83288b7336c42dc4d6b807635aa72ec57b033a39727a8c0470236145477c446988d2137279ac07f1eb13cce2068f7a9e4b105c8e74f0d88ce420a780c40f0f9114262fe85089daf07bc32088329d9b1d64237868c91a311ac4684ecb91e6014c167926c9d5723cc03f90269d23024c61b4e519ca2005c004425f84be128c7864da180ce36849354da3808e368a742c04124fd398e1ef8771070d39262448d55210a329a6fdc8270409373e6e7909e9baf17b45fe4dcf8bd617c46044da388da14547654d79894645f26a7c5110dc715d40b585a286271b8c129831288eb15fc23a468b9bae05c43458e79243134b62798f949a470b3c77e4bcd8bb21122550d16920b1141e283904e9523146c7484a5ba22e0674527c05505aa0202526c19d0b8d273e3cf903c91eb093c2ef864c916f0a447ef48958cde3f9a442c34901820c6242dc045064208d2424cc39176605545e648338d46178a410c53f0a92111a40ec4b30f3a40f2080c4ef020202ca098c817107a04c2401c4f31c851fd602b84488d1705c408d8f9e8c67366478091328c6321dc2d545f78f521a5a2f9c25f1e190026258860b08ca10d2003c009000d1786305868a836712c430586c8835b06cc0dc81ad154106ce52d81b3149d172e0f3803f259915ae1888297161514a625884650a5115a62598fac8ac30b3c35086e88a1715ec87b45098c123e4a23ecdbf18d110ae02b826904de10aa23ac0a906fa468a215cfcb00f90db615291908613119418443138bba192a184c6131e6507a63ad8f60817702440f480a518a2015c787846b13ee18fc860853306821d7c05d42c3894a4b5212dc52d075502ee36a9260814b029405d8bf10dea2faa05dc0a517d6096c05d8803051312c4779425b814a0b0c44382c3014a02ec184825b0512115c5f98be7007a) (ReplayFast.packedGroup 6 0x1922221c3791cf2448c0a787c50a8a0d6c19588c10e1e410480586710c0207c416d83551af6470431e87bb1bda2594248894f12aa13fc49786c903f20ad4499437983e619c4300814f03e20b6c1aa837909b6110c20d841909fe09c423944438886402c08d813d019e19c40d0806f112228c40f688c088872244805811b029e0de43a581f3019e19c4173860103e20b6c09e8355125a13fc22184710d1a46543448fbd00de2a62221d00b023624d433882e70c0207c409e8bf124020b2c221493586aa0b6c0f886010ce207cc1bc813d05ce402c08d8891125a13fc3a5868d8d1a28c40f69200925b0bd413880831259224689b88908887110c61e4891804a402c08d83790e96033c06c8671027a224449a81a100aa499249ad00b023619c4173860103e204f4900805504aa1a24496cc3d1137110c5f8489186b63fc4448825124f522461ad8ff105f913fe497894709fe1c8c8ca90c3047a254227fc937125e13fc4a34379a0164804300813d0ce2053c2a78a9f12aa254c1aa8ab30a8a2adc55d811b019e02d40f68a3100aa068453280f506f216cc44d89071e062b2c3df8ac90e52161c448468d928a254c49684ff126919c617381d91be90b9e038814f027a0d541ad900b019e0354385814703ae068424784890afa15fc2a282e709b619c44608d7b00aa259489391c08ce311cc77d8af920810b9e02b82e70899022e0458bf08c0304f41ad814b127618043469103065a261439f92950ce11a3634686018c0207c4543811b153b052c7fd88488ce31c2c0a08ee3220518061ad8d7b153a1cfc19690410c02085c49d8ac502960d543388ed905fa48041288a31090e168a338c35b1af62a7439f832d019e052c09e835b2402046c3384a9d829e2a742a78688953b24ec54e4cc18236440a49dc40f1275326e08d8849998a212249dc14b027a0d6c49d84891936051c067812099370fcc49d848705ee2b140a5814f03e20d541ad8a870b4a3fec6fc80d9044e084c2a7868912ca499249dcc9b07e624ec0a583550b49326e1ad81210d1b052c09e835b019e1a34900493b829604f41ad873b1bf2384c15380cf12763f1c0a3857f0f5524ee0a5835b1bf2084c1138e130e762b141aa83f30b46080c2478ed90bc60b9e4b288c0829f053c173848d03e204f41ad8c9b1282136449d911f198124ee2688c37127637e4032892d04e23182660c0651259326e0a78ac585ce0d5424a848d00e2168c20783f289ff08ec96e83530e4613fa556ca9920922a940488a9918c602ec6324aa597ea02945f44a99990a2a06044808517d5110e5d18bd90886306a346c70b07eb075c8b081a0829f0d541fa873b0d1a440c06a85a5029d29f653e8a9907362ad2465cdcf1895053e34691030236053a0c2cd7b0d1d053e346910301aa033c1fa873f0e6a1cec38781f1027a0d543e28dc3030a053c7e692c31d561eea0c2c3f50e7e1cd41aa813d03e21cec346910301b2033c06a8dc31182137421b88cb14be380c12784dd1196297c0c287f51f99232e26e8aa71502134c6b6418594be1fd40c2468d86b6460c1fac35b065a046c1ad832b07ea1a342a388ca8d1b09c4347868d044e2a72465c3550eb215421face3b07ea0d6c747832d119604f47e380cf01b207c45528a5f08362ab4824805725912ab6543818583420614555c45b18c12a967e38a87154e134c630418599b235346818c9b19ca061254ed19505f92a1e9578bd895032a945568587154d053e0a78cfd19ae05446a9414f829e33040ab8d0e94c30dc460d43f586b60cac94a88c107ea197616580551b8d0fd609e835b065a033c71d81a107ea0cac06c88c10c3e07c41aa865d044e0bcc721922109ba297c5438a6100ea2e8a52fd1711aae115c6ad465d83da0bf41188251224e250c032892e88870dc40c2c18514bd0fd61ad88c1065a033c71d813d0ce1053e0ae814f19c507c609e835506b607c422187350a9e0cb471d840f11821f0c2d280cf252a0fd432e867187e645847e6465d8cba29ac4a1865f12ca2aaa32ec6710cba24bc4b28a7287eb0fd44a08671125927b61968e130e7e1b2a4d6c9ad0cde196c53949ad94ea197c56249898d9e458c81c493b927626b44f6839912ad26160eb914485072a745408a8b1b0a0a0c6074443888644fc4c481f1130a0bf4113835b1606084c0e3920104aa466c51891930659466e3378982a32707c41ad9183864e460a4c2c989227e0d6c8ca8b030e7e0cb40678a3f0cde196c4c38985224d262689f9193232a2624581519584a648024c4c1f1232644fc329835b0e7e0cb40679195131228fe1289200931328fc32f898913163ef251fca3f14823ef28cacdeb1b89464e89f919305f906867e681a0a32744fc22181f106b6089c0e38a371606402c4b28340a307103c090518182360cb2221c443227f07c489bc26907ed110e22185e516062dec805896524012dee2f2866316f5402e20791449c3730cc14d8c10998b33145d48157177533160a98e1a96d344fc61b4929865a1c4c059444386aa123424a82e7088624a470985a9081e0fd2494c2e7092a12341aa811b0b460fd20f8c35b2082448c6628b0306aa39e40f8848d2206035424a85a906b6410477d81c700de194c17a82f725562da408d807100de0fd40d08928998b0d5473c81f1091a440c06a84950b52)) (q (ReplayFast.packedGroup 6 0xf0c1e283c71852094409e86b3185d0b9e03c884a827b1c4409e4251950a0b9c1288b2485cf163c2c68b2085070b9c141858d0b0e29b2173cafd15fe162453b42df852a2fda141c2e714dd09462c48b22848b12542478034843f450c5ef40b3824a0f141d983c706b6169407d80db024214042a581d722f602cc128820f043e363c90082df048a178c84c425187863abc201807d1d1e212a126cbd9049a31a2080c101016613ac2a8424d82a22fc2124c125078e0f0c365414f80aa053a0b0cc2d04c62fe20a7c06f105a371a0a2c4b1087104f65618ab10b0e2ae2092c35b06aa04f40a792010822075c0ec8125048e092c8b381610236440c196912904d6086439a824d050605144f68a85125225442218a7d128a161c32b8ac6828b053c1ad92010822075c0ec8125048e459c0b0811b2252440c10c821f049a0d542d2814509fe094416f82450da20922122c48d090e091216fc49709220912128c93112660912124c95118520a848a94145827a053c1ad92010822075c0ec81250236440c19687350e2609ac1aa824b0492051482c8fb7229215442268ebd08e509361aa85a506f105861ad814f125a1042092c35b029e1044496835b029e10444a1835b029e10440ec83550b4a09340d5813d024a05841288b5116a62bbc2c482de84a309340a7813d0b1e0c1c1288aec860f1ca4126858f06b6053c20881ab027a0c1c5758c2909a60b8c17585d515ca2b7c45a91951fe223a4580874c860f163c0a7825085bf255c49b4161824a0d6c0a78411049a075c16f858f0e520e743b384cf184223dc47888fb11f2238c4278819116a0584196873f06f619841838ad1058e2b62330c14f18420d6c20881d705da2b4a1bdc3eb06f50c1e0d580930ba905860d580b502c10b7e183835b029e480420881d704720b7c5bc8aff15b60fac08d83530e860d6c196873f16ee0b1c46f87e101ea2dd4032854516c50b7e1268125029e0d6c208811b027a053c1ad841103ae07641aa85a5153a16240a081450046122403e84db0ce10496126835b029e480411c813d06aa04945b78b73169e2bf41a982df07322c8c7f88b710cd20b1c473882f119e134c17682670e1207cc35682b685bf0bb4610412586b6053c20881d906aa169412681d7027a0b7c57d8b6d15aa2d1c38f83eb024a0e743b388ff1842214c42b82e511c623ec59082c7099e3fc438842df849a0d6c0a7841103b2075c09e83550b1a0b7c56b8b4d07d604941ce876711fe335442b870b11f60cb438e84ce85bf09342c6835b029e480420881d7027a0d5438f82df06a6224433486611276133c4c988f692770d541ad89e113be2d245a5873f12ca0cb2448c58d14cd133e1ce84ce85bf2b3c57483eb024a0e743b38fd5099d09361ad814f0822076409e83551122298c126877f05be2abc5598a6d0e3e0a0447388cf05da134c610870914fa1ac47f88ab085bf0d6c0a79201082207641aa824d0efe16945318891035624ec16f8587146229d4533c2ed09a6351c7518d3e9463161c3a6895791d222d426985d485bf08e455d8a6f126a0bb4473882f25ba07cc660425185da30a2126ca6311220d6c0a792010822076416f892d04720d544ac8a8f156a255c5648a7704a2093449d8a3105da440c0f990c285bf0d6c20881d903ae0ae48b3892d14ce29dc55e807505be134c6498ea3191d298e1ad814f12861042448c35b029e104444889438e6a4602448c94306b6053c900841103b2075c1aa8659232a459c448892d8236384a448c8910b4a24b4531866314e1250e1ad814f08221cfc8c041c7929e071c01a49419282250c01a4a638cd22b0c5458a631562161c03a8a72925b2acc5648a8d125a29d42c38a7385be324232cca730cb22b02539ca7f14e2195c5394a7f8cc219a455f4a6585663aba51fc6df20ad26165f1809317d5254e2588efa92a330847608c3e928b2a7c564839b150524ee3918729159124de1a98c88926b19bc14044439536110c55e492d94ca01d4546492998ea30b41508c3c913730fc75b8c2e91232aec55c866914dd1c4638885890b1a2dc2388cb6b0b1e2dda338d17d18b90de63388711010e0de40af8b8a8e2330840af8bb08ce330a40438081173d18067488c2086f3021c0408b96865730840ab8bca85cf2bec2c78afe83e312242e341a180fa0b4a0a7d201029e0de40f88487091a09342078710829f0de4244814f0a8a04f433882e709fe18040d085c5090e12341ad81f10a9e122c900889122060cac73c8a310e1e1f146db87ba912348041bc82e709fe07c4243848d03da09a401a822505f91c461ad8a310241177e2ef862708d61942300c1f11b8e0b2c90041f183e2015490044b583ae068a0f8c14f03e218043388711027a0b9c27f81a106f20d5425a8471187a103c44d44b5912211bc25a8e1302362a6225ac5a51f1e12d2448c40f225d1c461ad832b147e1c3c73c814f0a9e151417384ff06f2122c2448671027a480412a80550dd206843e285c50f7513fe1ad80cf125106860eb81a088870e6c53f437986b60de419588c10e1e402c1aa90411df639e4891814f0a8a1f1422184ff0f762244346c05b239113fe805835b06f20cac38888c1088639e4891814f0f8a1edc2a28ded09fe0d548208efb0d1a380c448c4db08e51a3601284db089a11ca27fc24f1c06) (ReplayFast.packedGroup 6 0x312c0208aab08512b2e3068aca959f168406f85a6958718345618acb97e228d4750433998ae1304036869b18ae312c01e8415094610a419c886b0a4626043fb8c6f0aca35645ec4ac9895a4362563c09318592b160438c2c9587046c306804512522b0c87680ab0a0a039c08e8ff10442403c5628c2c958718345618c6f0c32312c01e84150bca1e2c9218c6909462b1c6168a351e022aac3d9842918ee21ac7e78c1a958f1834562c093146a3182561c9290c2e470c48f8f9d21da15e43c587b506fe1df255fcd9518352af605890ec9577063c8c24a7f810e30c24b2c0871851056653f896502ba05645dd4ab79326211c3734ab589ba3182559c08901222e8c80d8bf09563128c83884f6955f005c2968446955315dc8764a9f9c1e3b2254ecc61153702245d14a8f88aa315a19ccc570672312a546c30310952a2e42b84b108690f3e07383cf22452a2631182a70c392a1e26e84db0a8646d2120c03909f6128c22e9068847f090411f87d2950b105424e888c91ff0d8c47f4283850630a21f7c3ef05c64112541c34b1d0929fe4b28bab02be2fb253ec7710f5529de5f0829517c525965f28965187129362bd8a4c94e719dc87e47e185ea1f82267c305099e35fa537cf8d0b79110e3618edc87f704dc22143d187a20fea536c3bd09fd29a60ec8e8094cf0d7c17b841094c70d5c1e1841087970f2c179841094bf0d441fc8e091d0928c628685a493db3eac22649df9f72020a05fc0c3017e244a4c9c6e704a61baa4c4caf30cbe2d7a4b2c15b02ba2eca4abc7b71e62150c3e5495191ea193420f8034928b0d0494a8dd3049e08b225ac0f90969250e3c586c892771e7425982a714f21b3c8b186171f3a140480a48ad80e205240a184991cf60ef47e147478086354216fc2df183a1d1c60443158b9a157c25c82cf062a441c2de4315897222b443d8315009623ca49bc4b313ca3b6469049318a123482496c085178924a63cf8321055643ba47fc247234123ee2b9876d0b51049608d851502491a5e286869691f3101c77748f79eb240948ee47a7a1321e9c280910c91e3101c3cf8e5491233ba46464519895e15c42b98ee9086214642498ed90c72178c012844890cf0cf40d346bd8d7a1b0424c43cf879e038a284c571092a142242bcff9206d21561ab835f0465214e1a58e20909f1e2c3cb89e4908b02742b284fb1eca21ac4388d99100236f483a481b8be23542170c23b05c24b721f5c0d5220506361f588ff031a206c42a482d8abe13148114819910a3dfc38d480d9d363b92403d29506011f861af824704ed1d9e4c28091184d087e10f8be08e8b184c2378e428e8715e43da85c68e6b379475284f68e5315dc24c471180b6191c2244671843a1a1a330c6a12295195e167880d04e223cc1808017004a49c22eacdc700a64a5417e459185da0bbc534458f8e560e84182458d8af2170a0e6c1cd07ce04443a288fd100d151e39a912489ff04dc1bf432f8e6a0d741974107820e429a267c8a91089110e1e0838487eb12f425d8ba6878f115487343c580da1a6c260888c86f71a8437343798d221324446435588a21642128c7b71d1104a63bf8e72824b11bc76941018a921f3206dc41709863fd2067c12920c102ce09280b306b604040908321019e0fd46d18a351d461882067c12507860f141ad810102420c8406d80cf078e053c12882eb17c6379c0488a35184d053e1aa8c288203101c09240cf819e02cc39f8125078a0ecc1e3835b0b4a03ec06d8217045604842a5840303ae45ec080837b048a053c1bc437b9d1e480402a884a86f3169c2468fbc860f308c14a8c1085cb107c24880d8829f107420c84870b4e148206cc419090e1b3c31240cf824a153c067840509ba212a067d201024a0f1c17280db01660f0c39f80cf0642151c18380d906b6053a183c419083e121c4c4862485cb0d6c1728120827b04f45ea8bbb029a2fb2172c54f024a075c90084dd0806463c42540b38166036c092835b080e0482124caf514bd02ce1bc837b05ca02cc06c8307086e09241fa84431846025604a8c4488872a641fa807886f30dec17280b301b204941e28443060e10dc1908249078e2f9c1bc8beb08b62aa45ac858f16cd0dee08d80b286f32fcc5f385f517bd0b9618384dc85bb02445f640b386b602cc090413d827a219c5d5413d82b605445d440b386f20c1c124812507860f141e3835b080602cc27f813c850705545e5413d84a204f435c82df0506308c5d885eb09f630b45ad8237099d0a0e14a82e505ba2ebc6088341050613ec1238b2885bf379c14f82de816704940eb840301660dec61443798166092409283c3078a0f1c8a2840309fe0de41288c6a86f3100c1e283c718d631345e08c2f240213ec17282dd0506091c1bc8a888b13053466644ff860e0d6c21b8431002e03642548121109613ae0eb807c899f01941414307849204941e283c706b60c1c2018443027a048419083f508e211b424bcdcf1196375c62643f5824a100c1ad8121019e0f141d98a9924020fd48c44443860e04941e2840301660ecc1ad8121019e48041fa918917da02145cf4307824a101c183437ba402021c8c78b9e86f30de4595858916510de62c7858d164d0c1e18380b3024a0f0c1e283c706aa0bac1284355811e2fb2196c07921450c1e0598249024a))) (q (q (ReplayFast.packedGroup 6 0x18842d08e7b115a2da48b48eb90cde2552059c0b3148e26345a9854f160103ee36e8c768167263416d8491004e02cc07d8dc7138608ec18082fd0cde1014205840f1fe2275c44a88e7105e233c96e806503e6283c0fb86770dd2290c36e87070112024464341f78832106c3108a3508e503ee3a58b79131a19bc05982db0922121c20f8419135e1b3c07d81f701b2188438e81f883ef0c0c202898d090e124436789af01f602cc3a582db209a1cfc0fb87c483f30a044738065105e283c96e8677047a290a0fbc66f06a6107c20e841b1b1237a49118a2d148627bc269823d186e4b741cc883112b223ac7418c89143903ee0f981f6816726340fc89c3047628ec33482db058e239c41792dd03e607f403089d7124a0c0407d848f090e00c4202840f01660fac07c85a902860fcc4ac41f9931a28ec334874b05b6107c20d82c711ce233c0fc8239047a290c3288d890daa1f1c38182f30d6626ba0fcca3b131a1d2c33482c711ce20bc16d92dd03f226bc5bcc2f30f992d8e0af8b62964f1ccc59349438d4a250a099c29302652d7e0b9913085c319bc1704b2d855244621e2c41707890a861508ec087470e8c59645df8ade2d7a127c24f0bbd2dde252915696eb12c480e4b7382aa49fa003c06d1b610006000800683a30a5c0e84b7189463c7228ec2990a392dbe08c91ec96db13148d648b780da22da0b6c04102d922c602188b096d7128c8344b6780aa3a5a5b1c4a720e52d7e255919e817706ac05d4b5b8236477a5acc08917492d4e5a9898c8cf7107c20d867a96a7019450742438486248a5a7c97f00c224725a6c07905a5260e01383611ec50ea60428bf2873b0184032891683ff2bbc4c1897103fe25b21cdc39b12660e744ca439b87520e6c49e4927843209da404c92700c2263a121c0611315086e121821a822320240884b4b939a030c50a40bf817e272405e89189693107c20c8dfc968f0bbc3b341f7883e10640fb81f913ae28ec595c73f0c492ca620f84190e661892593c41f08321874312868120990c1e1838c4c9647121c4058a98953f00cc00f8737153d2c8656c8a98960301844924aff804e23cc54c4afd8d62269257dcdc715312bd670d8c4c8cd726345078a3b0cd6275a464cb7b11912bbe96981f703f22742576c033003e18341194aeb9b8e212a4f2ca410cc628ca2c7c76b13c90d161a2858e95d31ccc311497988e625e2572ca0d0cde25e256dc08917312b6601382f31b8d2b5e247803103a64a8256ac80f106a4972568c37125352b2e24785c69513194c20f84191596261c333866f14662a245204acb883e106432d865f0caa262c54489829587196c32f898a95131ccc5444aab8496194254fc73b04652986243880a9193260c3378a368ef70e341c589908e9b1d344ca83a513dd1d361c98397135d1d0e812920e8e6b1c8c3a6472982a6128c02088448b1b01bc2bc90f08a570a64464422585420a6c69242138426089401a442d97a62ee40aa8c5c867312bc2868463086104fe03885750ad104ae306813f18de186462584150bca2b0c5df833918d213dc43584a30a56306c7e78c7709f621c46de879f1af22fc42af86170c0a04ac155903d091212b463085cd1f76164c5ec814b157a050c0c88a9a8673186429586050c1a322c30b8ed909661794561812b1c1e168209fc60d0bca186430b8605158614ac09590ed085a2f6455e813f153e31a209fc60d085a2f6429585e50c32185c3028ac302562af463f89e521da306c5f8813f189601c40ce8ea1095a1ca47d3858d18ee315c22a8338885b18342f286190c2e1814561852b025643b42bb842d0302381a2c6c5351c8110b630685e50c32185c3028ac30a5604ac8768bbf18963b5c63484b3191614047e0413f827e2e8a095c2ab18962efc3528793183604ac2168c6909ee21ac2c68c6f0af22b5a38bc165032641622c6c6a51b2a31dc3d9877d091240f2216c6a5055638f2095c793177e312c1b5877b0eee0df45ec873518d212cc38b8bf10e8631bc5308fc10256163429e84d68257053404e8c4b0082426c216886b10e23664400812b036a031a530c4f31f811d0e259874309e643923a1c5bb17e11c5e0b98aaa8a5718345618bbf0c32312c30b85e5187a2b2c2958c6909ee21ac5308bd900e22b4438b86a50afe2b5473d8c1b15b231bc6ca874318ee1b1474e8ab695b3064c2e34ad58c1a179430c8c4b15862efc61e852b18d229845ec8ad10afe1a940388acb0c0a185c56a8c6f032648cc01886bd15af1ed43be4ad58c1a306c2f2861918962b0c5df8c3d0a5631a45308bd915a215fc35284f710d636543a18c770d862b4e3d9877c95a318342f2861918962b0c5df8c3d0a5631a45308bd9157a13dc4388dbd02be13ec2518acb0c0a185c51a8c61070248cc0c98f4718dd298653087348e8713dc4388dbd02be13ec251855f0b262ac42e6877f1a4e3182295cacb0c0a185c76c852b02ce1d0c555c4b30f22169a3a1cabd217114ae29587910c1a30f45ec8a6115862efc0a9809d0c0a185c76c84b30c32312c2f28e7f21362aac4358d991b2204ac2b381810e8631ba555c041085a13cc2d0452b8c1a30f45ec8a6115862efc0a986050c3217948768a35177e0274555886b1b3236440958567030231bc2598e0f252e14ac7e085c90f7a11cc2a84aaba136) (ReplayFast.packedGroup 6 0x260c12384d101f6036413c81f306ee094c10e81c70bf619ec3e086e705a9071e358802713a20e9c1cb81c713ce29b40d045fb883e106c3588a3713a21d8c3298e270bad094e4c1837706be09e406c80fb24461344059839b04a61f141cd81f3090e107c20e841b1b1217ec1c4878508221adc4d089a713561d34269865b1bd23634308873d205a35b22fdc5fb0d6e26443b189aa8bf71adc4d3865b13550dde13c81f301b203ec2688983083e106c1bb839b04a61f1c6c486b71322269c4d586710cb61d8a1bbc279043a260c07d86ad2446091c059841905a601e41bb89bf18890dde4c184d101f609e41bb824701661a1471f4377883e106c3e38d890bae17ea13cc9830fc2260c12380b30f9a0d943ac827881b303ec4c1824701660d6449380d8838f00cc00f802700621ac40e34219883e106459540d98922107c1cd82210e7e036207dc98301f6124424382190d92094c3e386cf01660ddc3d9841d1c463b1a340c0b3056119c64cb83a1132103ee07d87e11305133e61f90a1185d03ee243849101f608743678219a44602cc8518079111503ee2688681099e124424386c903e6488c4c1824701661a0c10c80fb06ca19c416940fb883e106c3e38d890bae03ea341c033003e08d485183590ce11a061af8491090e1b249118983048e02cc70f86718832009c03e80791c8a34dc8648d5c899f488c24884870d92260c059802711fe01f485140fb81f61c9c26789fb13fa27146bf90bf1505133e3938a570ce229044ea83a1099d19c639387512356239c4e988a91afd17ee0f9839b04321ac407d45d793ca195432d8a3689a3488c338841b083e260c3408d891486134417789ff05d626bc12380b30922121c20c8757148e196c23987e10d0607cc10c86c91476275c7f385d70e42239c4548b4d0bf51d5e20c841b0d0a11ca338c41b083e260c3408d8909a20bbc4ff82eb135e121c26c8a0f0f82106420d82490ce21f82340c4910d021b9c33d87c489a31a044c182470166124420c841b24461d5c373899b09a11d5e91180b30832106c3ab84d1941e134469d84551a611d5e91180b30832124434086d5090e1d5c32986830d0a1b2451d8a470e4228b42698d43115a33a41cd8d170696270a3abc41b083e260c6c48a43244602cc340841f083a1ecc38d8757148e196c4bc8d409337107c20d899a93df01e469c8d36938708644eb46819306091c05982d484a71a0412949bf89a2134c50241a79b8e069a4dbc41f08362aaa4cdc67d0c99260e0138dc72446069a4bcc4d3145925662698c268e570cf43954925869642f489e474d8e9a264248ac41d0836041429d472b867e09fa38fc72b0e3e27520e4c9150392072c4fa4915922a073c48e48c986ee371a456cd310bea350a0d3c0b3109503ee51d89f9146e46ac4e840b38166107c20d80fb0ca6389c0d388ad0ca623242d4865b04762832464c48708362322456c1a70836107c05980fb0ca6389c2438253115a232622784d922e122b632985a90caa08ec50445a98476282a17bc6530832106c11d92230492282c32a8a0884a71244243841f083207dc399821d04a5069e20d841f016603ec3298e270922121c20c823b09b20924505865b0caa283450481a70e660bc4129c6cf0c39069e505848709b2124420c80271b8e1ba44db86dd034e357a11dc419083608ea0d3c089193d03ee0d38253073603ec05982f71ca9094e05980fb0922121c0d386c9004e16a417a8dc714c2094a445c419189916a672a80fb8922121c0d386c918ea124420d841f0166389c2d482f10dd2069c4458a3301f626fa445c41b083e02cc71386b1148603ec4e145a9834e124424386c918ea0e6e1cd8afd135d0e6e35b86b31475069e01381a70b520d341cd8dc7164516a624884870b521b3c63a45a98166087417b81f70f99069e05984190836488c0d382f1073611cc1248a0f0d6e266a1cdc0b305ea1a043e641a7a4461ab405980271b8e069c591834d881e39520d3c4190c42087492a912e8167121c05981a70b521014205840f0eb2202c1a6839b02ef009c54c8dc700fa0b2c88d8fff02ee393c0bd439b85b6103c2058405090e009c20d8a991b8e0b3c1658ad922360dfc767839b006d0d360d38487101616a44c1834c8e9724446c389208cd30bcc4dd462383e61ab431245a98f9a1d640d3434d881e2a620d3c1a7068b488c0fcc419083609244bc41a785b61244243841f0832009c20d81f903e60d1435681a70d92188c80081f70e3a488c1248473141a0a0447388cf0e121c0c36a864914161b645088ab30f750d160fc81f30166069c911841903e6188420d824908e628243588dcf1ac108ee911847283f312442438033003e07e411d8231045a1b3c5a4423ba44608ea163cc330f0a311a11dc1f901660b6c20f8419004e106c11d8dc7059e2b6412484731b0e27cc5058a89069a08f4133882b1086222c1a289c7044e282439386b11afd08ee15382a5016608ec70c8e0104a508ee2478487083e1064019801f0476169c6e58233159e3a0c2a387cc84a72e940448c628477123c24385a083f3301c0d3c6670922121c20c81a703f2188454486ce83f3197c51941f7883e106457441a78922123c243841f08321074018841b0c9a192419f825300fe1bac7458efd034e0c043d984050f82488c38d88c90e7a)) (q (ReplayFast.packedGroup 6 0x30c0da872300ba0bb420c81a70f7e24d447388cf105e237c47e83530cde096420f8a2f038e07d40fb81f9145208f436c82670c461c0a0fcc41f083a106c5398d870e3626fc4dd876107dd07de24886d50dce1c1c33b89be83eb107c20e841b0d121c6c3b08771147e278c4dd83ed07a6361a0e3c0c3036a1c8c02e9223034e24d4470884311ce20bc1a9825909e6107c20d879b0e6e1cec5138689139a07f4397831905c224745a589bb1296361c0ec8aff14d106d602e87bf034e28ac26980c305da488c12c805d083e107452481b5005a194c0fa81c71b6a1a3a016c41f083600b432441f581860bb491181a71456292402e825909a606d420f841d0ca619dc51b81c70e361cec54f89d503fa30020e3c41f08361d843b883ef13d627041f6908e836b292424886e7036a29020d3c7c300b9049e6208c0b052e307a061c05d0f7e1f0c0618653034e263c4bf898b09a61cd447488b5024e06ac2e980b3816616d44ae412780ba030c0d3897f0ca6134c3df898f2446124409386e7130e06d636c8c64824f25fc3e1898b0e6a239c46784d30f7e263c20f841b024e0b6c38386d50dbe361c4b7412792fe134c3df898f083e106c0938d8712de0b8c36f8d44824f25fc3e1898b0e6a239c46784d30f7e13cc248801f00621b54375870705d625b41e58a6306c2049c48680e70396030465741a780ba1f0c3df8491083e10741af81a7036a092c4db867d0dd6071c72d8410838f009c169807d2036075c48a8558836b069c91184f3036a212c013807d2036075c48a903e836b01743df84910dce069c0da8027119106d69118a98834f488c013840f0369030e02e92230f861efc01380c3081e069c0dac2f515f5069e20d841f005a19244c7897f04f2261c36c84d31ae9030e02e87c30f7e106c20f802d0c92488c06185d701b2069c6a08fb51ae5069e37c8d4b1a910366427805c8187017420f84190e6e213c30e40b38b5a16c448a897c80bb017406c80b30f9a1d6412940b3a446017406180b3091e121c20c841b0f9a1d642a7854d049226fc50285a1141e280c2c38d3e81f7089c10c405da446017420380b301861d9a02ed223004e069c02e8357036a030c05984112446212c20c802700fa065407d41b58922121c3648ff10d9d03ee16889ee81df0cb469b40c380ba03640598491090e07e41ab82ed05d625b41e18ff10d920aca02ec05d05da036402e8377024e030c1d38345072e0e941c480b30922009c4b6897301de0b8a061c0d900ba071c32980fb036a07e4059812701861d8c0f982eb05da0ab44b6412785da25c2061c8530ec607cc09383b5076e07fc17283450e7a030c175899c824f1d8c0f984070922121c09383c90d9e0b7c176896c824f049c1a241b585da262a093c031091e051c2438853016a169c09e40ef9cf629b403e81a113260b5a02ec30503e607dc0e3865301f60364059805d131a25c44c5871f06961d4447388e9119e1f7409381f507120e9c1cb892f12e629a448680ef036a13fc4ae40ef883e10641a387090d5a18947ef873d208625ec077895c83f7132c42541f58166308420380b30bf5049e07d87cc80bb03ec3e680fb00ba02cc911806109a2248a02ec061038e194c05980fb03ee01941ce871f0502239c46788e906a60c140f9841f0832104c20d92230f9a1f1426c89131212245c48e81f503f619dc26989211a621c246748d3b00ba1ab435786b51b721b5436d86dd0c4a3f7c03c886b0e7a1eec64787eb10ee1f3c3fb89190b5a35548a084e1024e1d942c2856c89b3488c05984d1804e212c2758766873b02cc0e386530832275c44a88e7119e488c51684d31a620e74384430583ee071c32980fb01b20c144c689d7148e01945078677148608f496e883111d63f9a182c1f7038e03ec06c84d909a2071c32980fb01b20c144c58fe711ce233c384834789a625fa182c0fb0e3e13440fb81c700ca18441a38653141a19dc520823d04ce20ac418884311a60c143818389072e1b644f58e7b149118463298fe70ef2239c11c823d119e194c20f841b0e121c0c26986d50ca228a22fdd2230ecd1366329897113ae27540328e2f138e239c33b882f13a608f496e44d1890e071c40586ad01661064425807918450e7635682e687371bc461842af8e4a24920fbc0b301b20abc019801f0466124424386c903ed0abe019801f046612442438dc8838f03640e382ae86ef0364176898c85c70bb4171896e868b0bb449742af81f6036405984190836308c6128c2d08a608ec57242799586261c3378a4084a708ec1ce834481f703ec06c8759038f0bb41a240fb838e1ccc20f8419083a1c6c3ac90010c3a07cc07d9223071202cc20c8033003e009c018841b04a611cc1248a0f138e212c1d3839700fa250427f89dc84a703640598aed17f107de1cd81ff1a35071e06c8033003e08cc24884870d9203ec1c480b3055e0364019801f0466124424386c9073607fc60440fb81b203ec8269223038d03ee248848701f6071c26c81f70d921a02016c491003e00b401380310836264c4a886e683ef19fc0fb41f985da0bbc4ba41c78922121c0e386c90eb207da0e3c0d90166106420d8b290eb211cc12481f90cd628244e382ed03fa1ac468d40fb81b200cc00f82330e6602cc20f84190eb218741558c2124463a4206cc0b30922) (q (ReplayFast.packedGroup 6 0x1cec39b841d083e396c06c876b1b3e1ef40e780c30182286c4e48a1909a6297c61b83e1073e02fc4f040c38166073c061841d2446017420f80651cb603bc0f1811b1cf62b5a077c02703f1030e013807d0166017404a82db2446163c39d8737083a107c0328e5b01b21dac6cf87bd091e007c01880e903c2050c0ac8b691b1a2f144aa894f127a0dbc52f40c18166073c02e809505b6488c2c7873b0e6e1c7420e841f1cb603643b58d9f0f7a007c013803101821eec36a88f3018603a4077815916d237cc4aa894f12720c3c2698d0481df009c02e876b0f7623cc20e841f00ca396c2478031246a41f40d440c3922a2a640e98554818302cc02e809505b6488c2c7873b0e6e107420f8e5b01b21dac6cf87bd0b82030407780c302f503be00f803103a6064c75d40c18b5a007c01880e9018205640c98848818325544a7894906a2198c52f8335112d02ce02e809505b6488c2c7873b0e6e1c74032876b0f7a27d44fe89f9138a134c331834b150633a447388e90daa233c45a87090f7616b42e981ab01762a6204ac05d109e01940598095244627d415980ee81670174427805d016603041ea82b28183019491180c10166017420f841d05de396c4278c2102ee1cec2c78a7d0f96151c0b181a7134226542698ccb06e234920d3cc2124460e344ac89e282ef0bbc20e805d083e396c610884f018206ac0598033003e1dec0bb8731164e29f411a81af132905de177841d00ca017420f8e5b18421dec4278033003e1f2c2c78737046a05dc0d789a5034e0f9452f41af873e133c35989d0834f26541fd896082ef27541cf89aa81e30f9c1f089f08183017420f841d1cb6030402e9223109e03c407782ef039e05da077c0650832265c26982eb186e089407740f180ba213c15940d79b0e27ea060c06513ea488c5a340b380ca017420c801f006202cc0e481e501ae1c7439c879b0e6e1cc439d8fa10f2e05644858947129e255449c80c1195a32c42fa892481af069c03280b30392079402e858f091e107c20e803101ae24fc485895b1cb6213c38d8a7d0ec2051c49e8bc501e206bc2d68f03120e22d42e984cb130906be5e28065127e0d3c20c841d004e106c48a853b00fa24ac07684d50b6a06bc0e640f1869e256c24784190b86252407885b1039a30ec0d7cd0100c61ca468640d780ca02cc0f2805d083e107406b41a780ca02cc0f2805d083e10744a580d7812a06bc38d40b3812a02ca05fc787133902ce059803100ba123c83e40b380ca02cc1f9893f1296073c91189848167326c02e8065070a24fc49e82ef00ca24fc02e8c210716046c08f8e111271025602e841f083a396a032c0d700ba1064032884f24461d9c4c282e701290196059806500ba06d450a89470382287c91184d3017e075c56581a6817f007c01880e31c2602fc5dc41c18f7e01720dac05d0e72163c01381b509d6009c0e081b51b8e01740598491003e00c407081dd032a4654373884f01ae488c20c80791a72222a0dad2230369070620c841d00ba1ce4290805d0e72107c20e9108836b035c42541af891e00c43b8878d028e0fca06bd223081e2c8402e8405081e1efc0598065091e00c406b894b142a268439c81c5038206bc48e81b512cd071620f841d17ca0e6438d877113c5035e911840f01ae07d403280b3128e101402e87bf091e00c40e581bd121624ac0dac5410b8641f425a40d7838a07d2061c19d153102ce0da80b300ba0f3403287bf0f8628bc50a8a2b1d061ce406180d7139a02d448e8349227a1c9446f88e111fa210c18b81c71d0e278a0e3c769072628fc33489a0836b02cc0da805d079a019450a80d7123a0184768897e82ef134c67840b3838e06d402e83cd0f86488c059840b02ed02ce02e81b503ee0f340fe878b016600cc9118e83038e007c208835f045a0b7c48781cb130907f602e81f70b3a0f344278d9e83f301f454c41f780ca071c48c81cb036a488c0fac4d317d5071e0da805d00ca399406b89c90f7e287c3e192231436134c89e81f711be23f40fa40b3836a017403281fd01660d8473283cb0f7e1f0c06b84d305c607e450f40d781ae071a0fcc97b139226e48428a1a816706d49118b2100ba0f340da81fd03f2107c20e8a63109e0adc54f871b0ee202ca0fec3cd14cd07e602e87bf101102ce02e92230f8607e448188cd048607f44b980b31e0507f6269841f08360bb433787070daa1b6436f81fd03961d2a0feccf100c20bcc48841f991c6090c89e82e912e107de3d6848f12c6171c0de85b51a1507d61fd89e11e0616b42d889151425071e39c80c2836b0754013807d2446103c42541a792c6134c2da8c5e8187106420e859d0a41019606182ed00ba06d433787230f7e24d4473882f034e00b40e392dd00ca08f42d441c780ba030c20c81a7083e07cc73c8f9100ca08ec50481fd138d069e06181b50e4601741768419034e1efc49a88e7119e19bc20f81c709a61c2435681f503e6481c20c81a700ba030c0da866f05da488c3df8723126a239c46781c709a61c24356825903ea07cc914844f1cf20d4c67486910daa1dfc20f802708361a245778d87051e371c84f8d391932103c0428cfe83eb0bb4337872306a6134c67486d5126a239c41788df1bb2096420f841b25ba018411c8337047a19447678a451242425c2a28a22838f) (ReplayFast.packedGroup 6 0x1bd43808c3088331e8451844138c1612c42378435003a006431685130d420c5c19681b287df4a1c61c43e187de2e621e6c6a107c212cc0b38575205a3dcc2d385010a1e0f321fdc46f0ab50fe62b9823c87df3ddc62743ed923e2efa1f5c2a920f10f4e2e6855f07a50fa6207923087cf1b8482743e5882e1fdc43b86d687c312cc3d481731ee61b221e9c4b10c1606cc696843087a33d2431643cd8f2241f438d802f062d0f2e29d90ca8793054c87543c380a20f0a128c37704a10f0e1d283b58fae120c87c43a78ba203ea1d2c153013a01ac0f383710fa620446c8439f881e347a1cecf951c6647621cdd14d16c90e660ab921c871f43d4920438d8af208f20dfc157037d0e162bd8f3086ef15e4354823c85ef0aac86942198e26143c6c0417789661a840bb82c904320afc17b436f901e20d494d43538d423da21a5ca79057e40521a4c56f04790d1e77f85a083a300fc0e843458f463ff219bc6ff07350cd623a8ee8865b098418a43198622000a18bc63710650c566d7823c860b01ac69542f78f521b22176c2a90f2640f2109c6571531007e00f821285d7007c2c642e9803e1af2172c01f11f50b8e00f8f2685c3007c7944107803e041a07bc01f01ed0b5e00f91268593007c6904281803e3d5a13cc01f1f79099e00f8f9284c3007c3b64253803e0fa2123c01f1b51090e00f8d8a847b007c24c420d803e083201ac01f006908ee00f86d10eda03c211cc2ab21bd089e05790ec844b40bc83e421f852e3c1a10cc01f0966348428482ad205d07fe0408053034507f67b391e510d6197c31841f99b8221dc78f91cb0b55032602180c883ef41c421241f582622a120ebd099213a1e3470785a2839b0cc489183eb0a1e156a0e4c4511f3d071e27d8592838b159423f800f1e21070e2af85cd0b2906de23f9198834f207c6e0828a81f7132c0db86ad130a2a64552807f059e23cc02980fb0df62fc476582b5068209d493440fb81f6132c4c28a99154a06dc0d381ad8df62fc20d3c6130cad03ee265898515322a9407d8b81170606dc356808901262fa402784b708ae105c5f381a703862f7c51e85f510e621ac413883b10ee33ec82f8be1043e01b434a81e7259640cc3e7826101e606b20e1c4cb130a2a6416786fb17e209c40e0ceab060106de5f48457099607044c28a9917e62fc4552856100fe0b3c3508629108e020467d887910da070c5ef8f6b059e40243d685610c521a8403781b717da3d9c18a8be717de16fc7c541c3854e17520e0cbe908ae132c4c28a9917e62a940bb8561059e3b2c5f68629201202041548cfb0f5a06045f08be510f20c544078bef033a2f1475c908a837f1a6c2b2837102620f120bbc5610c6e05da0ddc2970b9506de24f8bec836b1edc55b41b19f96277a07cc0f91f1d06be2b78f30835b079c14c8695059246720d3c03d17cd05de00f86a100de12cc4988f7482871e2c7b640cd8ab603342ac40fb8daa132c55240f98d420b3c15382710dd61efc17d40f1846208bc0f787410e3503be0b1870a81b3092c33c8846819f06b40df81b703622942066c73d1d610326252869503ce36e4439886b10761fdc06787ce8007033400180c881af0d64110904081870cec1ab835f1f5e068202fc01f00bd03064258f590ecd02fe332884715ed02ce22790c0812b068c4ef406588ce430202ec4070f9900ce074854b01c100c612386e8805b116c22a8d64804f2f045d782951761007e00f805d083e10743cc9108803f025416d806500ba123c20f841d2446036472d80b31d121d843b8801f004e27d451789e312ce03c406181bb139a03041c7802d1295009e2698026805b45a473281e2804f00c4247805d2446019406c841d083e396c0598e890ee2007c0a4802707e645a44958beb037624fa013c06503c2078c08d8ad6803f017404a82db00ca036420e841f1cb602cc74487710ec21f2c398841b017e007c50089db09a60fb4013865307de241484889b50daa035a013ca01083e1064016861d13f6320c4fc401f812a02cc16d841900ca036420e805d083e396c74487610ee202fc3e5873101e2007c4f884d30eb200b430e89e91906279a00fc0b32446019406c841d00ba107c72d87cb003e30fc3ac900c803f0e3c1c5838d012a02cc16d922300ca036420e805d083e396c74487610ee202fc0e780f10f96007c49c802712260d3c1fc886111fa276420f841b147e10fc4d986d50db2361c4e94027804e0d9c07c81d31dd62a6200fc09501660b6c03280d9083a017420f8e5b1d121d843b880bf039e03c43e5835d224607cc00f8e6512660f4407d892f129e468433382390edd007e04a84192446019405987cb083a017420f8e5b0a8e036474487610ee202fc2698033003e009c018841b028603bc06f87590a9209244a0414380ba01943e58731083e10642a18759005a187417b8ab481df106420d85530eb211ca05fc05d05b6488c03287cb083a107c72d80d913ea28bc4f180f1017e030c4e680c1071e0e344a589a11cca0f445a740c1986e030419940c3871618d461b80c1987e21843789134817f01944fa805d004e07240e1836701f2252c7758e6516d20e2c4e640b3812a0b6c02e87bd0b1e1cdc39d80b3017e28ac4e68a271506238447588430fbe35f431a89a10f0e278a05fc0b300ba025416d92230b1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ac20b8ddd170e2e146308bb9182a2e742ce804f04c600ec188806d052e079c26182471202080462f8c5d103e209441388290abe13940af8dc110ee22243e7885d1b7a1f9c82f90e70136019c315862f021e02e41e6847703f2060c3d680750b7a162c92f43cd8fd6157c261806d1302164c2cb869f0b661e0c03b870d058221321e1c457018612c420b86a11bba02245cb8b8b17462e4c027826300760c44036829703ce0ed41008b8d103e2094413824712021f3c6de87e717422e7c033855f0b9a127c0af80b90b250c5e1e7855484730a5c8a7421b97a6311462e84531a3d084e0b385d083eb01d494d41c18f3e23e20b6c25f1829030e0b6860d0186084c8bc40c382da18340e0915900fe3d642d4833d04e610fc0fa80c308ae024c6118c29043649040c8863100fa3d947d7886b0a8e34a210dcc211eb209cc19e8bcb0e522ec4022831f16ce1d0c119807d03aa486a061c16d087e31140b681c122b216a403f860d1eb209cc10d8191010201f40618faf06b6078a10dc60d1eb209cc0fa821b008a046418f8b67046601f4017908903aa1d0a10dcc5d10922f4c11c8bb883eb0aac82341c182da1844425416d82da0f4c54c82cf11e6014c6bd81c082db0f4c7bb83c30bc637740b682a907d6456c01d8deb03ea2e340b2860483eb0fac154915b0d423ddc6f5914b173e1b545ba83e1080611445c5816f246905b61e981f504360c5c10d81f50bc60f4c7bb83c30daa115c6ee8487172e0f845cf8b9303ce0a5c0b685fb171505b601d831102d9086e1e681f58bc60f4c7bb83c3082e18740fa804f1bba2e4c5cb8b8d00da0ed41448b8a83eb3ddc36a84571bba2e4c2438b97171a0f845cf803b052e07d48148ba083eb0dc40ab806d096e15940fa869d0d3e2dfc5be86530b9a2dac27c84f5113a22fc10d85950efe0d3210dc89f114621dc90e883f19f6086c214461d87a63ddc1e18417009e37745c98b97171a01b41da868b1715178e1e98f7707862e721e9c3d322f115ae04880fa87a70f4c425807f11ba3d648ef884b07a615ac24cc499070203ba2b5c84b00fe3d641bf82ad0ad6024c6108bcb17f2303414b8b128ad70ab461b8c270a8a2f4c6008c1504ba0dc456f835f05de2c3a1e9c3d3109601fc7ac862307a6212c0c8807d004618941568e7b0702178c1bd870f0cee0cc430e86310126308422b8bf90ad63032318c093176118960a0814902ca15fc2be82ad1c46178a30ec84b07a6064403f8f590c3a188e1ff811f03b518765dc884b00fa008c1568c3716ea178c30485fd066248cc73d837b0cee300460a8c4508aa15aa2f1c6cb205e3dc20b6c15f09f605b2209c06d07690f4e42586a1082e16a430e80931762188c5fc8bcb181a30a401f804f00d602740f3849f0bc61f3c611889f08de104c1e98c2a8c472ec461082ad16ea308c5e58c2908ae1ca2228c45116e51876613884b00fe3d642d484170c3a0ffc5dc8bd31802305462e804f007601ac04e81e70fa62044796818121c518760be8849186e0ab42a282ef081a29ea1e1c3c300e6212c54c8611854e09c480743c381120f0a1dac03f03ce0dc414b83a5013a0ed22f1c451080e347a1e1ca8107861a846f0914b0552100c1f58b7522b6311430885e3177205bc91a8dea8c230aa48ad83eb02ca37ac302d0f50afe4a022f1cbd318ba115468f45e19052229a0b6cf6502da21cc03090ac8ba315d479143c380e62a642e88de100e617846228289186e0f0c18b8bd28bc3174462e8c371bc24acc2f08c010bc617ee0b1811b202d178e22a8043186e01cc5e98c1502ae0dc414b863310d6109c279811b2052103c81f914703c5178660080431772057c27d831108aa3d940b6887310e2018441388010196003c1008297182917460398a990d1617422ebcea917a5174603983cd186e16761e18bd2862f1a840d9860b08de0c5c2e8818f1af606142ce85e0862f1a840d9860b09623bcc316846f02fe10d400d801d20fa0c5c2bf8f488ba3182c258862d08de10d400d801d062e1ce47a4877124650f0e035841718022ee460a8b9d007e02741b881e7052e0f0a04ac09506a5172e2b0807f108e0d4a2e3c15717a516c6407883515a116a67be81768b4712cc164857306a6181430b893681df06440774377849609da18ac3770629167631e91e8867f157c5b585b3194d08e62b28039094613ec22a88451eca30dc43882391b7a3d4a04ac2cf0d4212c42b0806f10ae161c06c8847067e0cec69180948b1f1ef45814581815602a42c0458d85a61ba22c3c0711fb208f22c2c4a323c915b60558fd6847729c43318a74846b01bc3508f8b111e13a4024861909621b4411d82610e5608d47a4454585260a7468945439f8a35041318d168a433f140b042eb85920bac554450f89620a3c81e850f053a0a443cf8c0e8a1f2fdc149879f17f508d60f785e30c860fdc11a450982e2046c02484af0a364a7473e82e515f112d608d84b48a031a9470744eb854a498a270c78d0b41136628090ce89ab103c0d78e67234e065c3ad8deb1ffe18f464a44d180fe2364691826f1c890d4e2598352896b14548f844998afe3c22248c4f30aa5123e2b291ee87db0fb45ec4487893a127c6234483a10221e21c6c6a5071911d643c90e6887f11bc7614425893a3caa20fcfd708611076147881a8837) (ReplayFast.packedGroup 6 0x147c320858f06f505160238e510d421ba43758efd0c8e19043d9827d20f60d6428f80e70ada0512081c015040a040c109c0931849040e00a8c5302063154809856a8207157c2e684b90d420b3c37587ad0122020407d81810322040c1f585bd18262f441478c351156055c2d84205802a07e60448b9a8347068c03e4161894605820e3d2bd17fd058627b88a5038d044e27d8ab08187065c702409b8d1a0d02046cc51173602346124075897212f46514015802a026c03a828122f101d600a917900ea026c03f80c308760b3c2b088f3108e014c1a08113049207e41a9816083f30aa41fe82fe82c330dc0accc0118c2305462e8c4504c6079c14b85848227030c04d807f08761584326871911e6005c42382cf20120204350807500de00542588f8b129a10d40a286c9252216fc2cd854b02b205fc5f58bb918be317408685cf14a101d600a807481df377c640409b802a2a6203ac43b0ad5005600a80750b4601d400a828100fe3d6419e81610186026c6138c6104ca03bc08982ab07fe0c6c0fc83b5177107e6622803d009e31747b2821b10ea076c3f492248227058400a80ef018610ec2398c6100ea0a046138265013601fc7ac833d03e630dc11c80b5063e49045e9837f1d522b9c5978e3f055e2d12077c0c3002a08d403ac015109607e4061843b002a212c7d2824902c22e74630805100ea3ce420183eb245a37ac12c80ef17720446022832102de044c84340ef988a00f462e8f650436081443a40ed88064a1c110833e80eb058400a8fa5188a00f415380c3087611cc1248c3700ea02d461b82db054e06ac35686d5081e403c07782ff04de09a45e98deb1d5223741bf80ed14b22cf4382834f0222233203ad2b318ba2ee47b2815f09f621144358bd30fd621dc02884c3081e3a5417f807518bd05860b080150b46030c00a816100fe3d6421d8247049211cc10983ff06360cfa1dac16f253e4904731433f85561a8417b879f156e0f7c1ec87b32009084e140807f1eb20cf40f98239016a490418f837f0426024c6068bcb06e22cbc3ae84d3055e2d82177c09318450a061538102848f058400a80c3046b3e940ba8235055608e603f8f591cd23d6c799416182c2005442581f9854e20720b0c0c3087600544258fa50492058479c840307d648b4166825901122e645cf8deb047207e45c54239807a013c7b2845110ea2e34102c7e902ca063c72f41f9808a0c840b788dd210d058600a884b1f4a030c21d847304920a9c0448ba317322e7c5c98b9702c22e2c0778b8d06e20dfc2698b4282c31ca40af8b8d1d2a2e842e6855f048103be0b1900f04d2237480b4075867e2f1a01bc4fb00822daa00ac0c3087600dc03f8075002a03bc13d824908e63d641ff81610a862bc41778c2682c3024c03a80ef018600dc03f80151eb207e43188623184605845fc41f987fe05bc46e81e482c300fc20b8bcb181a30b4035809d03ce1f6c21240ef802a01d4061843b08e6092413d82ad01de30dc2a18ae10a8a309a077c093055a084c13d8bf902c2303414b8ae0817b084c0b08bf9185a303461184870471005601b807f01de00540b78f5911ba477200ac03701de1a840378f8b0aba01d403f80c3082e08142a18f5903f20ffc6138bb917a63054600809b0a1e01ac04e804f0072079c3eb87cf002a209c3f188130402019c05e810b025a06040f1420580ea03bc01b8631040a024c350806f1f16157420b804f00722f2c5fc8c0d00d602740f380151026091c3d48696848f2f2c04e8283025a0604734420581de00dc03f86a103f3064403e801709623d642c383ff086a05142a581da81df12c403a8037018607e415680ef06fe081461b827b0a86309c2a285d715bd081603a8213006e12c40fc80ef06fe01d415680c304f6024c2908bf9181a2f2c14b837115bd03be0b1828101dd07e603a80c3006e08146008c370186150c02782ad04f61a840378f8b082e309c2878bb9182a25ac18883b515ba07e45e94205840a084e0498c20840b18c4156827b0d4201bc7c5855d082e013c049803917f205846068311074a0a5c5e58add03f33f64198873b219901d601b807f018610ec16785610206404c46c85cb0c9a06447ac90a908120b2418086c706ca1f3201bc84b018600dc0fc8075006e030c1028c371bba10ec1248c4518c230542f88263052e079c431868b25650816061803700ea1a2c21d8249011237745cc8ba317262e5c2438263047101d6061803700ea07e6154840307d62a34166827d06b2043e20182a9250e1e7c80080d7a042459203ac0c3087600dc124841700ea30dc5ce806900a231145dc80411bba318460a859d062217c41318297215643dc24d92b30132084a03ac0c3087600dc12484cd1bba02245cc8b9717162e8c5c9831104c60a5c4584037818612c403a894d0c0600dc154840307d605bc1768a8d059a09f483d83590a3e039201bc0c3096201d44a685e5008e00dc61b868b0a2a046c77c80b99bba318460a8b9d18ba2f4c01d8263052e079c1b88157040a18cc40f4037818612c421d8075129a0b6c7d980370236011c28a8ef90d16179420b8ddd0112013c01d8ba317262e7c5c6826300da0a5c0f38157040a43dc40f8099243a039c20782b901ae0c0203ac4b10d422cb425880c305b61a841e18075013711646304075986e)) (q (ReplayFast.packedGroup 6 0x8cc0f2840d1ca600c66c7803084871ce46f7423b80b245e211acc5d02be2ee2107c1d50605030e2e38c5c80b3025402c80c30c2e083c0be8045046a034406f8217063e3eac16b824522421e2c40c4235812a0164107817d008a043c15381c3046a10240ea81d91f563d046f58944846b02541538059041e05f40e180450186043c1818269040e237489080e70f16089628290ec841f02540879101081e083c1538a8c81e301140e180e100661c4446e40c3821e016404a82a71b361234078822502fa01148b581c30c3e0d0446e80c2844b03c404a82a70d96366c246810f044a1cec11a8dff1e9e384211ac04522d6070c30f81c1032e3a4a112c0f1012a0a9c817810f045e4a5429c81970b8903c604a82a70d96440407882250e7637fc708826f1519089602c80f102fa0254153810f045e083e94a840f246903c60788095054e45ac0228d9b091a043c02c910103863eac30f8253068223747a088dd1f560a9c0ea914702520c0c17f844d041e1b9486285490f9503c604a82a702ee45ac02280590d96366c246910103863eac0e080350c3e4294107839b0a0a1e2c078421b847619bc3338ac082ef01148dc817683870114011802f014e4a54116831f068237ac77a41c1808a187c0d3c3411f5614cc08a810882ef0114844905501d21504019844682db05b458483a3166e0e4c5a04059812a043c02c8177034e0a9c365902f1c2607041814177812a043c0e180ad00e205dc103c26f1f56090a0bbc095021e02b40bb82a706060bf420481d503b20b347d58f410681070e15386cb205e08bc0e0d2951d0e2aea056c2a7003600bc056815882ef043c04a86a1054e22140bb86171ef243d40a38e7b13260d0494a8fa880b30254442816300b1069e1538617044237fc1814177844a1b2a0b6c3f116662c22087d101153101660548045054e043c07480e100661504223802500b2056694a822c827f48fc13c41299ffe3eac223410f815201c4193831f1ef241f47d582790d9502f61408094816f14f42264001904e1ffc000403782be00da050c49f0385025604a8c010142025400a8c50814302dc42588d1014102de51080a081473de47d640a1812a028405b86d318890286050884b014202542a1827b016e311405184b1184e1a8416480bd22f201fc60a8f5907fe22ec0c0904905722f4c2ae8c5d021e3ec4216410f852200ec2c8816f17723cb440a8d99104e20ec44f8d511e3e179423b810e814702546138c37053a212c8bc88bb032230540518bd2817305bc6c940a386e20ab41bf8ade814302dc04a8c4501420a3c11a80950d4212c46d6858717a6179462e8c5f22022e7402684c703162a6405c8c3705da0fac201838705720b34546807704fa0d643f683d7101e05bc7968bb8814302dc04a8c45046a02dc04a8c4509623184131803b18ba317c2af9101173a01342638a99017a2f4c0c580a105520fac6d682b90bca30544de8076814302545e98b9d009a01a4630826300762e145c38c5d186e055c60a80b903ce0dc423f85ef0bce18cc097836f103e205440887ed040220ec3e98077061a0a2c05080a3057a0b0434f8da4821f118c08740bd88c602f2087c4b10d9204a421840bd89621a8403885871f161b2421a8431002e1ce422486411ef102de04a80b7027e31845e9845d017a309c4258c150be60a4423b85f11cea207c6e091751e3d02f61318661186e305414b810f08ee02f2087c04303ce206c1b881a6816f025462e8c6108ba02dc0b68c26816f4acc04a8c611e5621d43f4886b10e6209c22e82630be2010c210841522022e74034804d00ce2a640858c1502b2079c61b82070f9e02dc9468bb8817b3cac43988270be239d460a4095802a02545ff8095021e02548808ddc812b02f400a81c1012a05dc0fc4095838200540fc81c1002a02f462b821b18860254109421b84c600ec2128873104e2074147881b1825070605e821b038200847ee40198c2a180c00c8aaf04cd086e123821b017a02243698b98848f086c05e84b3059244042b9857105de3f5c19c421b817a086c01d80bd22021484563842510e6209c0498c0d083a207210dc84b0076198454d8263084a21cc0448827172e2e4c14b881a83831a84259823d057e0d4a05ec0bd1bba02f400a8bff2202043e0498bf882070b3c16488d70b7e4022060c1811d4d02f605e8e17017a040c8808093185102f6081810f00ae01fc47980bd14422b1a05ec0930122261445d8191179603040c0865308be070461180bd22ba2d6c31841c18126435c61585cd097222ec0c88bcb030212c42318eb5218243fc5d8414582de0c72087c84b021e040c0448ba1028a11145d14145821e02245d08a99028a2b6c13184250be221cc41381c117262e5c14b8746821f040c0a28adb15320224087820591a22e8a087c03b0ca6098c21285f110e621c4413883b1b7a2e4c0f3821b040e2e5c185810e828b040c0a28089046a2e820a2c1031ca2051422f8a9a828b2a640818e5101122e8c13185cd09621a845968b9717260a5c0a28b8b0622057c2318b0d15e62ce48d48aa6828b2e4c25886a1165a2e5c14b8e511746051415c82050bca161c73a8b8d0732207a11ad0d508c6005c0108a8a8437079c24f82971aa2082412c8efd05720a141cb83950385081625886a11b5a1b244a982f10f16) (ReplayFast.packedGroup 6 0x101c8bc40d781a245e404a8015003e034406b831b1e6a023206bc095003e0cfa06ac3db06da05e2068c6cb01a203541818eab1531035600f80d90ac22a62068c095003e1b2c05580150502103c0688e7b151a30d4110816c81a3007c04a8281081e03b454640af986a30941498c12815b1dd438d84ed09d2155a055c6a1156d026e00a805984263142015c44f1d860922014cd67012634f2010c1070a75007e04a801f004218ec1bd860d1cc222143de87bf23fa091c13982370a6e27b2010c01f0d4202543068f8f0c7628842c6826b1f45007e0108353003d008600f8021012a185c4428ed91bc615a2010c0950c2e12cc44286a1216a1e447628ed921da383c0148f82803f025400f82ab0d420164366809500b2008401582eb109501660109179012a007c02c80210056122415588850d961e943c9871b0a6a026a02cc02122f20254015802100b21ee487685350912026e13385c480b3122435089930dd640441694021803e00ac3508095110a026c1768d9b216a040c876861700b214d42bb83150b8600a401084f104662a642018197252a0be204dc0950056007c08784890556221404d86cb225a1e943c9871b0a6a1a3447685c481371a8415588850c2e1b0404d871718fe0df455e409b8912026c4c981f10b863ce47ff409b88061ee405e83870e3608841ed8535041e1712015c0950056007c15589ce8057007c3cf8489091a025400f82ab0d9600ac18d8217045602ac1d98fab006a026c35089930efa089c1a040ab812a007c15586cb005608ac10b831b091a1f2404dc7b321da3eac01a80af09de026a015c02b22f2007c01580ab07fe0702055c01f012a0aac1ef816507b2382c3e4402b812a007c15586cb0d4200ac24680ab04de034410392951f5602b405780ff02f243b403e83dd07be1ddc0f640d1812a02ac134826f003e0aac365821104461a842468403017a1bac6f582e101ee078a05ec40307b21ddc20180d68157025400f82ab24e900ce7d58ff3068100ae00f809509120aac442802b0f4a1e4c360885b005e1c6c29692848057007c015816f22f202ac04a801f05561b2c350802b02de12342448033064201140e1861f040e04546b18303218a00941db83fd044a14f41a0877d13da042437285d5034902ae00f802b02de025415586cb22f21c4404a848d0556070c1038d63004a111c18183fd02520d0407e8f408057025400f82ab064202f41ee848d091200cc02288850d421b2c01586171326187c0558de8817b007c04a832105561b040bb402b8d42007c04a832105560f7c05e8031005502f600f809505560c841ef80f103860ff405e81a5034d00ce190804522fe02a40b4927921e6187c019911d0a8204a474990c110cd028e58c8b0b07162c4202cc617110a1a8418a849501a243b2015c285008a03a401990890e22231411680251e35007e02c82450146007c01540d18a6a1712015c1d502fd007e02c824501461a845348215003e0254022803101a20ee4129822d005608a2068c095048a08543508059014600c4068801f207a123409f8095048a085435080590146011401880d1207a123430f916314d2007c11680e7004a089406a87b30dd61df409b81a081ab07540bd40d181a20a12051c24500b2028c0be8139026a035209cc059012a007c13f8de3027209e213fc28b003e01640518de3012a221430b824502fa3de4174821504fd0406080923a814708541228095003e185c02c8885053a0c7c15686c1014607040bd42ad81a2025418f801f207a12347d58278853b016404a8245003e185c442829d0d82028c0bd884b1bc6015c03e81d304510a7610a8059051609fe13f816c8453025402286a10c2e221436082e9065a09842c0822501cd08561228095003e185c02c88850d8a028c0bd81d5012a221400f86170d8a028c122817d02f61b0c114821500b2212c6f1805721ae0b2401a85810eea1f22145c0590c010a1600d919684ff212c8bc805700fa06441bf4253863e1a842088f3504a608363df820c84a740f48b1848d063e1a847d5827901562b4c876403186be00c2122c05922f2212c7998f34814701c40514235846a30da11dc9930681007e02c884b003e016411c917883db387c37541d583aa0352094c7110251070679a884a8273015c42540e58a2e039206fc0df16762d4206fc0df07420e5c59f40df96620e4459a401f80b2007c06ac8bb1095007e04a805903821a840f68327063e037c06a801f02f63cd409c868d0aaa0b4c80487b30f7a424c40c41399ffe451c2e08992803f025418f8fab01be0344193804500e204e430f801f1db61b2c16988190ed640220f6c23b0236016404a825303da14fc346824483db08ec02c81ed04cf0664425420d93260b4c37541ed8382094c069809500b208ec0ea81630d4222140f6872b006206a48258e3500ae083436587cb04671b9412184e7089907b604a804504660da40f68e451095094e04a8059038208ec0b180450d42039c85b80a7015600c419d836504a60b4c0d491512011094e0ea90d704a611042aa42538d42025444286e7048f1f343d98f6c848b38fc7d788208187030c61b41c180b2091404a831f0476212c35080950382029c1a082d10c8e1ba20e0c06f008a187c72281c080631cac018827e848b08ec04a86a1008a046c844802f014e))) (q (q (ReplayFast.packedGroup 6 0x48b41388c7684530644114428188ae17342c18c0b053a2f741408c4102ae1bec63b846f024a05f455342818972127c60f803b009e105c2af8f171e9a0a0214ec4170516302c62082a30abe12e4356849f183e0ad434a81e71e220ae492a428b83224624201902503b5049e09390d718e622ec0c090dd18f22f741428fb117850a162e684b91166148c13fc4632181049e0938cbf18f1049e0938279a06a31ca093c2730abe173425c8c5b009e115c20b849f18f212c46058bdd183e00ec03581e704f231dc131827f1882049c0ab84131786103c023894d0bca39d46fd881f104a209c04c8877243a36f43f3905f0572164c033852305fe13cc085831684ff302c0f3803b0abe173425c804f082e09fc0c08285115616f43d682878f3e3c02142c06b101e1f447968281813207645e1427f880646248714279809e105c30592871882104c1448bc284e706448c490251e15099e479805304ce4a546914267859e132c00a8f3508121d7479982ff24b21f320f6c08904cd0336207846f0eb239ac3d981ed0bfe033408b90251af618f476641ed881e39ac3d9875908de061434381170c6e07b2135c26b0f1e1e6c3038ef71ef23d2429690da84d7118c896910a84cf04241338095099609cc5d085cd04d62e8c00a8ba5035623442378b9b08ae3f246ee840f0eb22d545b083510ea623ac3ef833307120a8c15a8b1c84e709ac8148ba284d7132c00a86fb174909a615291d084cf132c54c425590ba0eba123c5650d3601b41a18297107611fc3fc424580ae14cc29781a282070a6c081410984aa099c56d809117ce09145fe82471886115c24f86f51896105c2af84bb0de2313460881e702120a5c93b8c32848f157c0488be709762ff424f8c110d36079c12e824721ba2f3c60890490572457c083915b18660a3c23f8f1084cf313c56d8239812208e45f3425595b602445f38239189e09548ac825d8dea312a12ac23904a7313c123c6f11899091681a8c488473132c00a8f77189a1bec62541b98a5e0e120b0c09d008215940a8816109ee3b5c0dc8dd4844b15ec550413382a604cc2b3822481d317d40744237897a12e45d042339eda1b22116c3ff068108ae0c9822982ca0782113c493237e3a6a072c32501c9071634d82bb038a3cfa112c37125ad088e6348bd922ba2efa110cbb7186a2f4404e815316da304a10ac7f11aa903c60d380f1185d06967fb886a81e345e411081a5042a12e407881a700ba30a42e682e71846118c1118bb1109622ec86081810322148c4598bca8447118c0b78047023612d428a8e57086e156c01186750891088610a81a501e2069c612845705ce308c203838900ba06ac61485cd0df630b4237875916aa1f545b042198296487c1414215834e309a078c1a705ce45e461382151846308458b8901095e14340788bcb18420e0c1598b131819085610a9178842f3fdc6064215984e0854611884b024a08e419b4215984e084637d8c2c841f116482f40218ab600842ac420796c622947b2402189ce00820d3c207034e0b9c1774207834e0b9c62241f188ca2194557850d095e03c444841a78126069a0ecc16f1cad01760b9840700ba3e0485741a798c6069c8ff405d8f4201720ebc4a718b902b602b90c10fea20842a085d9015a03320d3c1a708ca212c45e918a834f45e4092846f22f2069c3a2850310961d640fb887f04d63d620d3c46f22f206944258759034e12bc2868c8d04323b4c2ff811f1db2075c79a85a103b23d7c73541a78eb211bc0f884f30a0607dc62e855f034e1a1c1bb868e83ef0cf408f83ca83e3212c769811f1e6a14920d3c5e50bfe069a0f6cf491da5069e25381ed18022ee40d3825d186e08d43c283110b2e178400241ed853e30020eacdc1050d070e2319049067237143fa41a5834a30aa0e0c4652315069e20381a6836f11ac79741a9880e0f5472a41a79cb639520d2c09318bd02b613087c50ee602b411e41a18f56367c30d843882ef1a8c35283d082db03442838528827f024c6184139a09215aa09bc03b000104d625987a90552452c8b183468253144450b4115a38e3b541a1410f81222fd2084c69b1e223c8436e8474820f457c154915a80030c4414b8567074a0dc40a98d91102a000440840f98d36303204ac089174d00c626481e70d360b1414b8f10805311ac019401fa566121c6224015812a00a4018801f002a03e402c4103894e06da07fc4a72331001e260800681b301ac06c40f7894e123a078c57309c103b6259834481d71d246d340e9808642aa073c46b21a1001e20b800681b310545b840d785323442068c4650a3102fe0348378815f117487440ab99ce2d5a051c4c91a3901d603a8d65098e328204dc2e3035100a600f80290135023625181f680530254153801f00521e5c3cf86a1011a1efc20580a30dce402447a82f501d5028e046801f00521efc055408d812a0a9c01882cf05fd00c600a801f03f23142015c0fb1a0d00a60148015003e025415380588053034400f86cb01561a8404a8f37002a00ac239802901ae02343e08031015e2c7a046c0d7003e034436580950156028c110808d22f1028e3008e7b02d9023606b8015003e034436586a1012a3cdc0148473005602ac04680bf15ee09543728aea811b007c00a808d0c023cd40578e7b06ba028a06bc0d101ae) (ReplayFast.packedGroup 6 0x422d801900b207e404880fb0de231b462d8279096e0a7c60f8c410206081c5ee8499178503de213905f0236479a02cc019000210540fc86f118da043c60f90d721ba457c9588bdd04de03fc9168c408067435c4fb8bf08033000422d801903f2024407d86f118da302c62d82791b72173414e887117ba36f40e480f7081e2f0c71b8c408033000422d81f920920ae437892c5181500060008c23000207ec019801909960054617917900fe3cd4286902504221d7c1fd40198066000400c813f0de23e246174019806607ec00084cb066e00648bc813f00b22fe46178417009e041c31881d11856143448085f71796308487d8c0c83a33efc88a8c21181a07445e54019866e00646174033800200cc61441fb800207ea0f4c1731d7d02b61a58609015903360b3819320b2485c74f4001800200cc0668239000200cc56d80cd819a07a4880856b09960054479801700fe3ddc257850d2176211c77284930d4e16842688fd083d30b74265801518d63ddc37d8c68819b132c54c84cb002a2d6404480cd038f1bec5d141078a121a2a000c0330002041a0e1c17311ed03b6259806f0ade03b411e84d91f39041e62384fd189e0974815825281a3103c86b81e922bd0006019821301a2041c0e1856b1f12071c62d8c0b082e00ec81a850d0d16240463985f717862f746208001183d071e7c481c7082e013c286891b0d1624042fb81cd8dea301c5df8c1b17b2074461e41c79f122ffc01d891b18ae098c286868b120217dc5db8bd1186a0c4460981c703ce3fa41a141c38ad6070c0e68c790df631da0e6c1c30de20b4a0e1c1070386073444c8c0a839b316c02784b7082e31e42508107007640d41b9890118e62f0c5ee809d0ace3c5c60f41c391321bc462c8c09082e013c6468373120217fc3078bc117b63b647388173187e074460e41078382041c30584cb18a631b460b80a522b2300c3c08c3902fa20dc43d8cfb0c5211bc219417d852e0d0c5ea81910509041e1158c6a81a3084c019810702fa03420b6c4bb1aed03460e1806f02da0344174417d820e070c35680d10de2043a068c4650fea18e431f806f01a2413c4728309095e457c20482750d56098434b85a7039a1d0a083c22b18d60b74141915f21ba10247d884631ef61fd4083817c8507435c16e422b8de231b2109c03303f2385c0448ba5123607b20fcc6f101290066432846300320ce20c1c173030507b65d186f5174d070663686f518d1060e5e687a6824f3d743cf83da823f146c37140338066060c09381ed099600541098417096e45e403f8f35185e0cf408f8bcb0382066460680ff184208b4871411f899600540c8807d0046047c63f82be83db00cc6118127030600cc2658059027e07b40fc8bcb0aca132c8bc806f093e12c41158c2b20360e3400b8f45158e001c606422b979615940358457096e127c2e686f5185a18b414484f30366164c1f2889e83db04fc265917903da07e63788c2e83db12c40c886f5185a11bc3058435002e01f20c1c1830066308a0c1c033024e060c4d181c18996005407841838382060a0d9c58305062ec20c1d1b71a96437461780572036015c037858308c61fd4860852d028a3e2c854905b1b8d051625886a51e96107a093c03303f5047e26580f08213100c11540bd965a4a1c30a8f9c8067042409380bd03da00cc08f86f1028a118c860852d0a66268c02b80910346060c5f9414588c6430429187f513461b542c181070de222ec0c090dd09760bac2e68c70820f412486e806f020e416c18981f8823f118c860852d0a661fd44d180570daa132c02385151f6210dc08f8aad03460cd46e2411fa2be047c0a24183896204e4948403389761b5404890490572118c4d1803317ca2f8495b8bef0d36157c88288ab106a060c3788bdf1d862fca019c4630fea412416580330b0643748128409036605f40f242eb98e22f6c4598bc085d302445f941f9a1523e2a09cc4b10c2a04e20d9c463008e14547d884371b8a184c15a915a817b132c54c86f1017a07b40fc8089174a2e4c036869b00122e2c5cb84651d862e44188852909e6127c17081770a262e840d983310b9a1dfc4e5882c817b132c05e8a9880b7118c86a852f00b60b0691c90251cb102f637882c103da118c20186f518ea1e7c7d882a91d861f343e4832f01790b8623290d50a5e112a160c78116b10a063778c6e84fb0ca4182887883db07b437882c105020b4c26580a5206a0b5c13e86f50d3601b420b8c3d18de3cf4736883b10f233ec65f86dd0306301a16bc6f5183509f626580a5197e0aa420186d507d60c0c165827d06ca3d82169c6f518e90b0614082ad8dea315a140c2ad05010afe2bd850b1cf64042156c4cb057e0292140c583057e03ec1d382ad0502316461a82890c5a10fc5db817f0a262ffc188833115250afe36a82bda06a0fa2156c78118b10a1634d90191e3d07b637881ed03f3022437a8ba283db11bc26581f908ae02245d282890c5a10fc3c08ddd1716144c5cb83310622134c59c41399f3a161a093c10903da049c0878109027207b2140c15d186904e61678139024f099c093828121ae457c63984b91176060486e8c1f17ba0a140818bc318820464946428184f2157c2e684b9093e316c20b8281258e0a7c6208785183e01b481186fb09e61d1463b429f8df6)) (q (ReplayFast.packedGroup 6 0x463041d1800231ea0e6c001194907260008b9c838f021c61241c5810e30ba074c4a501d106ee000814b02ce41745e941b78c1a0bda0d6c75f1d9d008625980208033103c00c41a582d213aa0ccc107081e1224128416d844e1e6c3e44161831646c209fc4fb02c1043e84a908c820f103c4ab40ff87aa4a9a07dcd991b8207d489940f982163c2a07bc21f147206ea076c577237d038e1b8813081bf0a4c0e240cd8f6a443a056c1710a22046c34580451c4a038c0ee88d5005e026a04ac07d002e2dba049c2930d36041a000c093000102463db907e8113365444f8d78806f1a547fb8e288033403c80b82ff11fe0782000c0190996000417380151862022461584b9006e12cc0488be3093a10543ce8e2b179601ac2b380950b4a13cc83280a190d603e43fb409580320224615803701222f8c265800105ce12cc3ce8e2b17960054618849d082a052c0b881730c62308404e8b6d181902260448091003200042658be3172a0b9c0cc9051002a463c16a40378032132c8bc80190002132c04a884b185202b461585cd0abe00dc20388f11c6e2b1c3188219048100de00c84cb002a04fc2af85cd0976212c000845b184200dc318811b019a309437a8ac70142052c80f832a81431d642af85cd007a116c5b584f3207e148c82f887910fa228445785b90141033600c800108b6157c2e68c21006e18c4265884b007a22ec0c8832b16d613cc0db841b158d02b600c84cb1d66212a04ac0190002132c17340218f3a0dd436791630b42176c2804019812a00640008021012203b405680fb093a105481584b3099600543ce840f00ba1f3471587c91eba03342a380f71882134c06f40f781ee0884027893b039903de37a8c6e819b05c490a854d202d02b6076845b015a132c00a849d019a2fd45f08bf1209224ec09a82b917be03fc5f240cd802a0722056c4b300de11ac0568a788043025400c8001021e024421084cb019a03ec07b80d108e60344037845b093a31c462c8c7500f62f6c2b3811918f223cc03f8f35002e009460e90250902008461f837f06ca0dc452c806115cd04660038c1c81ef033407d849d01a203dc25c81190de2134420a8c77258e36fc03d886b22722f72094c86b1b7d0466265842108e6116c6e7862109a62d7207bc6fb18dd03467bb83e8819b03340688bf3093a105488a910122be22ec0b6833b081240940c081e5029631c45e08bdb183a31e434d91b081a30334068811917e5034606680d117e64454880915f0676070c61f8c7118122f045ed8c1d21f631e2068c0cd0d162fca066c0cd01a203dc0d6849d082a4454880915f11764ac419d8409204a06040f2814b02522f0c9638bdd236231ca094c691050204a43778bd88253127420a806b227633e44358dbf177d034688086f101a103de02281190252440403780f68233144408c40d181a22fd208cd15f02e204648a640cd88b6033488091150de2127420a92b118162f746398db90ace05f60d28c1e821f0244087414786e20a6c23d410f812a40d4066c0fb17e644043788bf4812b025400c80010996022454c84cb019a2e9400a902b03d9033606681c681d3098c15180e8819b2e8411b86f1019a2e9a074c31101d1033624e841509962e4c34a80cd1bba09c446d922d172e0a6c5cb8b93081e3bf4917875505720b3476c8107171a059c87a81471d3202c4884410780da159c83640cd88b636ec14c81e705723f8c12c8efc812b025400c80010996022454c84cb174a00540f68ba51f7e2e5c26580150966105432980e71736013c0838b910d162e2c5c980cd08262e3204ac4cb15321bc400c8089038e135404a40ff852e495a07bc057117609140d18447089a093c17140338aca3fda00cc01900660244880826701f500ce2658a990996006400a8001007a116c24e84150112385c5d28033046e2e842af86fb174603fc5cd8b9300da3fbc7fb835510f221ac07b8b8a81ff132c00a8ba50df60812019c4cb002a02245d29029038d0066000845b0842132c00c80ff012207e4019810f18da40d463985cd0abe0af40e8847303b62f741458c41093205f20edc5cd08b63e7c5e1811b251a307c6208371081e405c0f184ff1685074681a81c882fb00dc5e14033812205f4019888708b640d40fd90dd055a07444358f650412126408d840303b5074643b832903a1082637a8bbe83f712740e482d703f62f5c5e88bd90abe001a0fdc69b00da132c2108473097600f422d849d082a159418280d90fee21e4435842709e60ab4003905f177e148c08d8552806702440be84bb082a0af407d8be100da1a6c01992b717de157c73688ab239900ce07d8653006507061b892e50e9d05f65f6817d038107260e4915e82fb12ec01e845b093a45646018c17206a319c0fd8bd5051643746298c1703ce00f461c849902fa0a5c5dd88370622208c43d8209040233ec2f28259030d07ee34d806d082a39dc2b3886b111a10a441e85e502fa0fba0fccc7917e60af416941d1957e31ba0e4c33b067a04ae3ae926081ff00640008089174a03fc04480950dea041e1538ba3025609c48b682fd008a3cea07fc08903da132c6ee83f51c2e02540448c8508b6127426988f1069a03fc5b4877f1716057c27d85991ec903fe4788b690236405c0b18b8d048e2e4a02cc2a704e23f6c3068eae8033) (ReplayFast.packedGroup 6 0xa7c5f782cd17e200cc6df886b098e129420a855f06d90b36751829e85830b9c1564241882a128c782421188fa31aa080cc2f1b7e30b2048c5230921022e153831c80570c540158c4d0056022c12b807303ea0d3c8b9408b80563124045802b03ad022e0458101012200ac73f84dd2222136c227849b0916312c0d7cc43082e311c2af84c7009a30447f787ed10f2083c87386290dd21b9c15c82cd00ee40940c085b303c6100c17987bf15ea0b1c5924101805607d2048c02b1d4607d2045c257005700ac5e080910202022c01581af1cfe31ac7b2886b10da21dc26d82ed03fb444462c41af88ba31d2080c02b17820244045802b075231d463881c5098e11740268e7f18d6444426d855f1eca3164245886b0fd621dc21e83c70c521ba415c82cd204a01dc0c085b303ba052c12040919d46022e156802b8116040401581fd09b6444426e8bbf176e113c1a38dbe8117094c015c02b03fa04040458091035e119c297886f0e2208420d7c2c11b7e21ac43b845d010e0d3c612843d0a4641dc0d78bca869f136c244810709b90b065478f6510d621dc436821918ad024688880911b7e21ac43b886d08ba39fc26d82ed18a5024673f8c688117040401581fd011644440488f6510d621dc436808517d2086617684da8123117422a80851a11022e04280339cfe2fb2015c1fd02020244015852f0d1a022c70682c1010e00cc0d78218858314bc22782c08423409472c8faa811714bc0458085070a2f140d7d15d030210ba015c10103fa0244124802b03f63d944358877087a148c83b821100670e7c14e402b9eca21ac43b8085094a105401584c3087a148c1c28032812306bc0488282835f07ec14181db1b7e21ac43b843d0a4606ba173cdbf03b507f675181fd05cd08462528415098611547b2886b10ee10f42919077010e08642b28ff7042107f675181fc868f21ac436887705d907f60809029150104060fe8bbd03fa04041ba8bbb0abe131c2528415177e36fc4358ff7175d07f61a79191020207f41a78c67068e137426d9111089e122c62a8f65098621ac3f58877078e18a437482b9059a40946aa81811e150d3e0fe837502020d3c1b48217810e157c26384a5082a30b46df821710d50da61b7855f098e129420a84dd09b64444227848b1eca081c1b4886b10ee3fdc1bb862921ce304a1bbc6e91792303c166902502ca405a1b7c0850abe131c252841517e20dbc6df434f98d236fc43584db2222314c1a78c1686eb3a8c0fe4321810a0c821b7c86b06db3fdc5f0435d810a2fb20fec25304f204040fe84c7094a10540ed8dbf10d60a0c2af835083fb040407884c703fa0d721b4c18b22b90d7625284150506157c7b2835110d507f622a88d103f504060438e7f03fa07b4080827881171174045410183f62a041ae88d103b60a2c6df8873104e17ac19681f91b7e21ac26384a5082a1a5489c829d1fee15740b390f50bd6059c34a803d252a48b416a829b10821dfc20781010b490d7622e88d103b507f673f81fc868f02145f741fd84a61154261843b03da09e4042829f068e076c2398dbf10d621dc1e3843d0c520a2c6cc84c3094a105434a81fd1fee44e40fc855d0b5e16dc14e81bb21ea4a544c443559b7e0d4e1a7886a86a33fdc14543478516115413c8085053e130c2528415009a0d4c1a8829d01920d1c0fc924b05a90d4613c84550986129401e841502ce38ac2ba835121ea1fac43b8ff7078e10f431485b71aaa0ae447787bf0dd90d4e01e845504f2021414f84a509120d3c4358db903f20d44138922d053a0d1c16a4351894a21ac21485e502ce43d46bd840f1dfa1d648fe8e6a869f122c26184a5082a1fac43b8ff7078e10f431485b7248a1ba2104c7b70dd6264c6f588c10eba469a019c20900662f1205cc017004602e47d5434b8bda098c14c8da0868f0dc42b3829b098e02740a987b121d620540098db285db122c26182ed068b3e5c1e3433f8532427a19bcc0d185230945e58c210986040a19ac16f20c508f6038857504790c0e94a8302866712ac2114331852a0a2a197c5ed065b0a6473a41fd8532079c0fe42619dbe0b520d0c26103410cae01d803917590c962c1800105590c860438be2863b15f42bf90ed205d0c6e2f6803b04c614aa064c2990191068602481a0834f0b6c0d343198bfa409a08fc4af023d0c5e01e8bb485c715f486d42c985c60b2218aca3500290c4e6ce8014819301ac064430d8d224b1a185c163071d0c26253918c85fb4b9c14542f782060b5217acc59186a304c0818bd0817f129c05f42ef894e1e140af8597113e228c3fb87ff0022031a176c7ed10f23922175c4a31e2502f625880bc85d308d418c82d485c712b400a41d7810e308a000c00103ad030e00080c2846b000411a40ef800203ba16ec00122550b5e000842c85ab000461b42d380022e1215fc00118c90af60008b86855b0004631429f80022faa14ec00117a50a2e0008c14812f000404b42858002174a141c00118b909e60008c5e84df00046ae42678002326212ec0011979094e0008bb884a3000465b4247800235c211cc001195508de0008ce08457000466f422780023372110c00119b508660008cca842700046b7421180023492104c00119d908160008d6883f7000462841f9800230020fac001188907b60008c2683b7)))) (q (q (q (ReplayFast.packedGroup 6 0x14401b8283000215940318013053a00ac053800500b607ec02880370506130c0388013053a094c01580a7000a016c0fd8051006e0a0c00c80a70806004c14e8253013a00ac002805b03f6014401b82d70506159400084c3082e00bc0ed806900920a9414586951fde223443c8817025a060410785230b8a078c2bb8579022e3bdc94a8322806f016c0fd8417095e2a442b7850d04a607a414582d5082607e40838ee0805f029c8148004803307e406d828a800b00ac00c8037000a004c0538283053a09e4263802f00e214542318047086e046c75a816f096a076407280230d32137a017c02b014e00640268279098e004c14e818b000a00dc14184630e22094c79688130fde01dc15c840f1dfa48ec17f807107aa0a9483d81e48033029c00c802b005e00dc009828300020a740fd82dd082e0144031c06300e30b54081828a80c712d40ec81f901320a2c01d8f16803300dc009802f003100de0158013014e01cc01b850902e210641ce4037814e00ac13c8013053a062c00281db0a1a12bc00a8253006e118c388886506723b8400b81f90892060c13186410cea0b547cc8fd10ab60c442d281d320f62b3201bc013014e00ac14e8279000a0a2c0ed81fb08b2105c01c809d009a131c0c5856705a60af428684af05b606ac034803705aa054c09b8ad506e20a6c0968d9703f221e407d8811047e391c773820f10b2181c2938ed90b421dfc1d783ad061e0f8a01bc50d095e1a5c0b98795090239c4085857106962be40fc40058056029c092802b014e23440178013000a006614184a704a60a7413c81fb05ae062c20b82f3236100161b98899191a094c14e827903f20cac2f2860f0bfe02740c58ed91ce2052c0dd8173102a204416a88270ffe0a8c18880c500c20012009c0a71d2a00541568de1003200ac05381fb08c6103c91d877f002607e446881db1202000418d828a80270064053802b03f6103c231923b0efe23440ed8901050609e42af84c700023d44129801500d20a2c05c82d5046a0a6c01b801300e224040d0848b05363a3434a80490efe103c2af80d700c610dc2f2821d0d760c0446182b903a9018e01c84f30a060bbc121806300c21bac178897681af0c0c0c780d6806f3fdc01b889f0bca200c2cb40d7933e26644af866d0b6a26a43de89b08173103c231826b2475006600a82ad1bc202e401580a71ea209e4129855f0072035c23781db0516113c25380510986105c7f788790b560064227840f0221035e05c82790abe029c14580d700330a3c14d810f0031035e26184a7082e01a4053802b05161a543fc883b1fde21e47a88253081e00e402880d703b611642d58111894e3fbc3f2865f0caa019c01b810b0f0a0794087c16505a9035e145840f002a0d347e487590efe07e401b919d0bca0ae40c282ff246a06a415a40b98056029c480828280671edc202816d00660e12053ca8110a200aa03ac151047100ce2988208805f01cc261807480570c5408880b900560adc098827b0a421884017849715c500be08784ce805704440158033014e00bc0cc84db01ae1372088c02b0066046c94680b9026218840888c4d18461bf46254111835e071205cc111026200ac0178033014e046c0cb84670a5e217c3888f19062621bc2ac85171be202e491c836514c9065e18a8111005600cc053802f00e645cc0cc891f032e07140438336833305c4737419785ce47cc4b284f30946071c01e84550432109a088c02f0066029c015811b1cfe136c51a84dd0222035e2468198813730f45ec8103183500be01780d7062a0712017c02f01ae075a017c31d0d5a035c01782b7021e04c4310827b1b9e065a017c31d01ae00cc053802b00e604c40179191042e2592017c045023605c42888333248647d41018df7005e083404d81de835f1ab46e7827b05be0ac40cbc52115c504c675180a681af00cc053802b023639fc51a9111251a136c75e848b01ae30746268c7118d6316461f8131032e2f6a098c55f098e055c1b8818b025e2044409887b0fde0bd206bc02b0066029c751911109b6126c75e811b251a28d473f813101ae2ff41638c110636312a06bc48b01ae065e0b1915521ea41ac73d823a826300cc05384db0916126c75191111d7a1374227802b02364a3451a8e7f0262035c62581af1891035e245849b01ae065c13482ed0986040c60c8c1b031636fc43587eb10ee0bd61a28d5485db315426382f484d31e1420a8bd717b22f2485884c70abe17ac01b4197987630f461a8355181d04c618591551cf6264a06bcc670422314c1a98c16814f378401982ed0056247c00a81f521660ab414e80a703f217d409882d5032e0a0c3c280d70515065e0b885111f2a080c0cb8208826300cc926802a814f00ac01982ed123e0a7400a82ad03ea046c1458695014e0a0c2b2811105aa030c14d8371020604c4261887503f61114160411182de044494a8268814f01140b8851123ea080c053820885db37840fa8415002a00cc015827921660ab426382ed053a159c18e82d500e602b406190eb05150c760158033023605bc83742f38d2a0a2a176c02b0bf600ca173c5110bbd00ce12b83150065051e0a3810281af0dc406b403380662a041739111010a2fcc5f88be91b7e117410cc86b10da21dc10c42e79d462a02166c48b09b500ce18a808517e6) (ReplayFast.packedGroup 6 0x16402080630062075c2538011000a4644263855f14fe10540348691010e220c41f810081230cf4014406380620044626800b002207f42518011000a31e4005808517e6006c7518c7118ea157c08c405980360c82028c6870a06092c0fb827680833a8c005403f810a2fd2018c8510015004651a800b8b06028402082790062048c00581fb0022094c16b809d0146365a008c011150237840188123008200142c1803f0296030c20182a9018900fe540800b03f6014402082790062062c2af80a10992160c0488279031604b409780990516018c1b8801f03b20b52008c00b03f6010413c80310316157c050832500b1002e6f080a1008209e4018818b0022094c264803f055a1a4419281230b060b5c8d8800b1e5a024640987ef01210046050803f008209e4018818b099201cc54c804d02360044048c0a300ed004605082ad0d220c940208279006213243f6880f060a00443d8814b202d00fe145804104f200c40c580a1099201a4162869b007e094c7d881f504821fc4048403f81420b1402082790062062c26480ba80632a0414e8041000a00c40fc803f03b60fa46f0403f81b2378465f8583003e07d400280411bc200fc0ed8279014200f422e828b1b2a21ac7b2842704a613cc7c2403f9f1e3d7c01f40d981421bbc15640a3858a0a2a018c29d00620a2a01fc40f1cd500c602082790abe028400281e700620b540b280a3007e0a3c148829903da0364156403f8d360b142648f110016059401f40a3864a00c416a8041014201340b2800501460a3c14881ed01b3100c062c127050d028e0b281e7007f01cc05181811096100c0f0403183ce028434d81f3008209e4264858300d20e24015821f106e20f43ff8823048207d47a88253046a00fc188820100620c9413181db00c218b427982e880630c4401f80a1043e20dc3ff81f30056079c02082790abe01cc018800b0022028c062818101f2212a05dcf2d10261fbc04840a1800a0afa048c04d00ed016e2518e2c80b3018c14540419502006e02d801b082a001415f8059055a1a4426480a10aca02fc40281230122160c145810305aa100c71b825305ae13ec020809d144a0362050c09100b601641568005057e132400d8583053a247c706819304a607ec028804703b611547b2887310d620ec43b83c7087a18a429185c90516001415f82c5233a07e4138922d069a403c8e087b50885016602d80731096016c00d8005057e016414e891f04a638340fd8051008e076c26484a3082a06ac2d6806908aa3d94439886b107e20ec3f58877087a45b40fc828b058a1a6c0f3821f00ee220c14680f50ac6063202cc09100b6006c251856500b20a2c2b28123000a0afc26484a3082a160c03482c50d3603644468253107a046c94682d50186070202cc03d009a001415f84c9082a01a422a845d03f6076c81d805904a607e404e828b0d363c52048cde100b7006c01e805b01761324050928f08e2021c617869101b6309422a80911796247c83b8bb10a463d947a1843c8123128c20a80690aca0c1406c888310f22ec441f8ca70236024421340db985e006c20a852f1c1a40ec5e581b31762159427d809d017e2014063810b2195028602d8ac50176016c00d804d010e036c5e585650141036e48f8e0d1762011c61240a180b6006c01e80bb08ba021c26484a3082a01a406d80a1084d036e02d801b0176021c25184f309f62ec408d8c0d000e4a4c61240bb80b602360028a7e80b7006c2518415000a16b40348a351d46444402d8b8918b631dc63c84c308aa36fc2f5886b1b3221dc21e83c70a4618ac83b8bdd0aca1fdc349808d188249342018d1f178502362b2878502ae023407580f501e604b202dd1111d4628d4026801b0946016c62c8c75008e2f0448f809b97b6159408c405b89924444751801b09461054348807525da115402d887910da0c147b283ec80eb1bbc62b405b8d22132400d8ea325da115421e852320ee2f6406c8bbf249a026a00dc07510a201d4039884b0036016c0fc8005057e3f2405cc6ef03b5016e00282bf003600ec37781db0172064c48f857b00b6042412984a70b060b5411a878505460c4405d88c710ba0ebc1d8836b07e205240f1809902162a5a05dc46f057e1a4435686bb0bca1d641a68f550d0e3a3413640b980b607ec00282bf0036105c34884c9094e01a414e85650ff220ec818828a8037001415f80bb055a076c258846f0c1610d400d843f03f20b840fd828904a605dc2c180db0af6064c63f814905aa08d41b583111bc21e2414780b90d9220e43bf825481b7105c0268073053a212c06bc43f03f20a24129878105aa0306209828a81770ab402d81fb065221e441a808703da035c05d829d065221e44078583080638dc12982d7013a3cb40608039065221e43fe80c71ad613cc44781f881af016c04381ed021207ec194808703da21e441a80bb85aa0a2c10f8cbf03f102e615381f9043e0a2a03ac1f51d4601d42568c4d000a4b7c62740a7800a029c6274075800a07d46278a35189a01d4053c47125bd01d626b81f480e315ec93c85e880c70b1410a83c4809312ac6a740479c62114c2414037853e0ab405d82be805f0afc05281fa80570a5c0fc401982b601d2009c3bd0a1605e2002c02b10a200541568de10056029c002805b00260a740fd84170986)) (q (ReplayFast.packedGroup 6 0x1d64237862d0c1601443474043987a30fc6208c3525da30ca019d1c3071a43b47cd8327045d001604680e90176001405680db010e01cc236847101324bb40534005800a038404c400580e63a8c07480bb01ce00f407280c500ea030c06d8087094e010c05385eb1b7e0234435808f014602840368695130201dc3db80ed01d62104147829b017e101401987c912ae030472d84930aba027c0f781b510b60012075c0db010e01d4061877f0f0a1f2420280be81d301cc233808c81cf38e403940e580e60394238808c81cb01d406180db010e129c03980a701c202646df886b011a119c05d80e50146028475e806d0d2a041c4c0807681cb036c37e808681c3214403940db946a01ca04fc1550225027638c90e0808701cc0218851013101d673f8072808701cc0218a35010d010e02180ad00e63a8c37780a6808701d4021809d017601cc73f80c3062a021c2fa8ea3014e016c439882701b502760398ea300e62b2403a809d0132027c06184a3014e3cac43988270be2021c06dc32d0141027e63e8072813b1184039408d89ba01ca044c75d03d502162af88b70515019e0f68293051501360378348805b006400a82ac803300bc8bc400d801a027c39685f90f5d00468bc825300320294271801103f600b464b91b304f100b6227908304f20224145401984a600442718019057e01cc00a8079059e02040ce81fb04f2115464b401980220afc271801501c2138c00c8a9d08ba325c0dc80768033234407740118b06138c008804d01ca019c0468019010a00b42dd8dd100ee113c22e844501b5019e12980e50b06004425184fb013a2c140168f6f1ba2015c3fd8d991e5a06040418067002a0b3c03c4067889e019a016c4fb0946027458285651ede37443ff845522e200b44518205230e165a072ce15047208dc00a807901ca088422a8c97003608aa072ce15002a03868808078809b0a74271804d04a63dbc3fd8d991e5a06040fd88bb00e5036e54e90830425013622a8dd1011a029402640d9859e23cc7558053100d032e35680f0800b00145c540c5800a2e3a04bc005012d030e0028b9e818300145c640bf800a2e5a05dc005173502b60028ba6814f00145d140a3800a2e52050c005172502660028b98811b00140e84087800a2e92042c005039901de0028ba080eb00145c84073800a0722034c25302d60a72033d083048d018e0f68331055901660bc813d1359003e14f85cf04f1002e26082bb0d360a4c03683c5248e3c44402883d001e002c065404d811e0942024c023002e038201fc44f04921fd46e28d8324b5006e03f82cf192a440475580811d1617741808fcb04ea193200cc00503a213ec13340118032089c0a6825c80170e5c8294005810e001400581ed002200fc3779267185900160248a81009201640fd8417007e002c008800503ea02e400d82790ade39c40b982d512020a746e68253009a226406081f8800b012402c81fb002200fc348800500e6018c01e845505160b146dd81f904e2019c16a829b069a1dfc42085e523820b6477e4067807e01240318a550015018e05c801080b3006c0248279002200fc02c80e70171016654080499cfe002a01fc00b000a39fc15f400b800a002c636800b0022019c00580628037006c008800b007e012402c828303ea0dcc05c4059803600fc2d6800b00e6368c62380ad04ad012600282bf1b46313a01fc01b0b5a00140058073009231b4056803e80930044252841500e61a4402c80491cee21ac54c80851b7e4bba024c05900160d74540801b009224b202cc01b0b5a002c0398059015a0a0a02cc01b002216b40058073015a0162033c6ef18d1018e7518282803716b4008800500360afc0318de10dde0fa40ed40639502006e00d808d010e004475186ef185901761508b1a80370044002800b003631b402cd11118a63a8c63492ed10a2311a00dc01b00ce3a8c02c840f09ba214402e80110d22131c0538415094a018c0c58e77236221ac0a98dbf1879018e00884a5082a1a44255806917b2018c8fb902c80d31bbc00840599d46006c0338c7d09ba11b4042805880cf00140338ea318ed019e008800518fa316c2558459010a2fd426e8851189e36fc034886b10ea302c3f58d990fd2019c80b814b02ce32745ee4067800a00e40428bf5009a042c2a58067205a09645ee818b193a35540a982b924a23102034c0111b7e21d43f4845d00720134002826301d2019c91e8c4080c7131c0a5816702c22f6202cc01117ce2fc4020d2ed17d1006e008800504a62f0c75186ef177d004600d800b18d639fc0084031951e312a00dca35002300441568de1010a0a7c00282bf00160a0c3ce8a79026a0a2c92185e505aa03dc12940118022006c15680731096002c49d8282803728d40058e7f18d500466ed8a351811002e00280850022002c5fa801b18e5002e0318031010a004402c804100d24bb4005911100e901a65f8801b18dd01665f3801b189100460208063094e00c4002800b00d2157c0088c4f189625a48888c428023157c263804100c6129c0028415002231dc0be8dbe802310542af84c7010a0104026801100c6129c00580690d2202fc3fb87f110d636fc5f8805900ee06040c584dd081e07845ec844f02c6476a02cc04100c6105425384c700d2157c34887f710d636fc1628c1a8023) (ReplayFast.packedGroup 6 0xb3c04580490162489c31e88c10f961b8411e859f20f90126002871b1d3618dc772402d800a00cc010802d220200da016c033002215d402484e3005a0a7a024c50d095e1682016c005004200440198123055a00dc0fd8455005a01240fc91d51b720b544398a55104e02640ed404981b20012016c0692432094a010c0110966008453c86bf047900460028049002200b423587591e1e18fc0488639218214b40a1863f11821f32016c0330022012402580050d5a00b2008c0050066012402580ab00660a0c019804900960a7c00280330092012c02f82cf0116021c00088d10eb2003c13c81fb002206046bd828b000a12fc20b855f059e00cc03686950612400c53782d50a461eb4202925b0dda1f1c31b83bf1cb60f547f282e2802300140198049009623440fd84bf082e157c167808b0002224c04180551182028c76f82d5051601b434a888d107a35ec0028083002e008c01982fb05f20a3c00881f8814700cc46881fb097e105c1a8889e8023079c28e906109120dac7a2814102d20042045c005067a066c4ef4087800a017c024803300962344016405f800a01240258033006d012e002807701a1012600280330096028c024819d1c3a00b2024c06f000a00cc02480a309c600f420a804b003e0a0c14f82ad03b609e400a845d057e325c052825303f602a41458fcf10d63cac21381f909e6011402f811d0c3e483202fc005054e00cc04580150596017c3258dc50e2a4a1c1c08087000a066c8c2405f800a0b2c02b844d0a66025a025c0050092012c0608273000a00cc35684e300be066c94a8283053e09e4160801110e206946de826080bf138c00f8005082a1ab4141803704f20b04167855f10d6235c145805f03f5030600286ad006601dc055ce5d006d012e02480a30066012c2718dbf03f221cc4138099865e0a2a025c03303b5012601980a3013202ac025804903b600cc22c81fa80930124002404b800a028c8808098809301fc00282cf0182102c0618301000a00cc00a835920f623cc0258049005a00cc14f81db03f2094c195810d06960a2a061c005059e3f4a060c485000902ae00280a301b20262051c273000902660028033006e01bc002803309620264017846304fe1fd4299852d028a04e47c584310afe3d243228096805f00bc0024099800a268c002803300ee00ba019ce7f0065022663692ed18a5017e25f8ff68067001401980590cba017c04b4081868235ec0d6405f800a136c2448059146a197447982cf00460d04460808905fe03fc0304033800a01bc02c8077033a142c88b8ead0066020409d83c1002e022402f409782560d02030c30105fe4a5415a4059800a014c0cd807c804b31540278c6f18ce31546248c7305d63012009c005004a01644288013062e3a8c51a8f0d00c2314c6018c47042231a45dd8453009e21d4131810d1f0d00960028025033e01dc32e83410a163ab40bf83c10111016602c8061800a004c42880251d4628d403b80ab033e19741a086211e1a16b40bc813d1572025c538806114a60d9c1b080730c9e19645f8409787ee0d9454a8ac1227a028c4744059800a00940cf807710a219741a080131d4628d4310805920f60d7c0bc813d092e025a02cc07702f201dc09e801310a23a8c51a80590c42086c5df8c4b119604fc5ec409794ba2ae2039c0c1000901660028025033e19743ae8340804b001400988511e1a067c03b80591d5a025c04c8ea304f6009451a8620804b030c06280250436033406780db196601cc66140db8be2098c53840cf9a2a32d4131810d14d6153c52540cd88ba11646974025997634d466880251a79031668c8d331a8e17c455c81cb039e294c8eb8aa28187030c2c48cb8818705440ad8ca88133023c04bc0990009016603b8179012e0012009c00500ee004c02c8179012f39740564059800a004c04b808f10a23c3403b8ead1796053c6118bb1184a009622a8dd08027001403b819f10a2025c7868a350cba004c7568ea3252a0d0479c837f00b22304002813d1d460c041678043218e06f43ae802480b33ce42a3835b06ae033c1808025800a0b3c90484dd00b2113c1118c4a802700140cf807702f205fc28591170026009204bc005033e01dc04b817902fe142c88b8013018600961dd8017004a0562061c00500ee05e42bd80ad059201dc5f180c317e5025e0028097013301dc4288f0d17ce2fa45d58bed17c6030c5f9928f062a2fc404c8bf481871bf49774097800a01dc7568bc510a216b416d8ea317e22f9c04b8bab17da11743f98f9f11720a12060c2cf060102fe002865d059e23cc05d8301002e009426e900710a902ee7728004815b296c002405d80ba226a053ca7717e501be0378004814722d414240a189620aac30c888f1e961b4204cc04f008d025604c819102c6025479a409f96b63cd204cd0670322293a024c04902d20ad2046c2cd1d15021e4608302806706745268e7b044900ae4a182328033001403b8a3500320a7c03b91792106015c297844d049e01dc4d184e3094618a4227828b005610ac1539083089e01dc4d184e30a5e01bc6ac829d1ba2094c8e18045006608c424480cd21d900ae0fc82631e56079c2f88873015e1f64015867305aa1e7c20292368033001451a801900ef3acc0024075a04a392a039c45d1ba101c60ce807080a3))) (q (q (ReplayFast.packedGroup 6 0xc1a013c001004d028e83380048143463c002409d8002308204dcf350009026672e8004812f1fd40024091833e0012045d0c100090226168800480f300140008078810f3c3c0024083800245dc00240819eb20012037c06f0c3d01fe03f800480fb0004667405580aa001203dc001199101ce0008c2e80d7000467a4069800233ca032c001184501860008c2880bf000467b405b8002334a02bc001198d014e0008bca809b0004159404b800233aa024c00119dd00d60378034808706440024041800230aa01fc001181900ee0008c30806700045d8403180023092012c00103d900660008be2802f0004616401180ae0012007c001185230840ae8be280030014000865d0032004418a82cf002e30740078851181231340f38ea309b631d47e9849b051e02ba008c019000200440fe8a350001004600c80010022006e51a8c788023000475180190002004451a8c748023006400080110036126c25584ad013631aa00dc4db0001006600280190cba3d6400280190d5a000432e833d002e01dc04b4017800a0b3c4798f350046005c029840900e60d8c26d84a900360cd4030401b800a23cc0298f351eee440473f80770cba136c24580bb0c9a1c6404e853b00e90066002801b000a00fc018877f0022000401988510032197401d8e7f0082009201fc00500621dfc00c865d007600fc6378041833e393201fc00110a20044019800f061a00ec73f8b77007e0224008800100662144007803b1cfe00c43bf86ad0f0a010c20282a50f92382c06a403f8022313c6218bcf1896311c20b84c104f900c60028011000200cc42880190d5a1974018800f0076193c73f8b77007e067c1a092951e7205ec1f9804300821d744d6404198ee306c5ec8c6918ae0a6c0df403f850231ca007c00511e6014c16780110066197400784db0362122c94a80be806300140088001006600c400dc01b001d00ee751800080670014122806480630004019803d061a00ec37792e90bea00c4420829905f900c64288ea3006100ee1868c5b183e302c22a833e806721449708c4e8033001400080110b5a006402b88bb03460414032401980023a8c00085ad001e0044428801917a22f745ec92ed179d006600285ad0022006415c81ff1b8d00662b3806b0002214473f8b770b5a003c01b8691098a006462b8c43082a444c6df4019800216b400788511cfe2ddc2b38037005e0064019403798ee316c60f8c4f082e12fc7fb8128806713142b3806b000221445bb8011082e1bbc7928c4b05fa31a4126886b007a281c7f586b900b500be5f88bf500822f9a00cc0050b5a003c32e818100fa014c04b400f800a0044167803a800300640fd804f082e003c1568011053a00dc13c8567097e00bc0198253000207d41618455051603247fb81f910d60b04138922d07920b52000c00500220a7400c803704f200bc019825303f612fc0278417001e0ab41458695007e0a0c00082d702063d348d882d503f2060491688d904e202e415f403f800a00640fd803704f200bc019828b04a6004414e8567001e0ab401f82bf059e23cc79a807f00a6070c2048060807f01bc28684af007e39c41728571112202e201fc50d0d2a013c20b814b02e60b5414d841301c607e444087450652076a019c28b03f6004414e8567097e00fc035800f055a1a5402481f90d1600cc00782ad103e0cbc09281da8093142425a82f7050500fe20b800f055a07d4161803d08aa0a2c7fb847903ea115400782ad0586013c20b8011053a03247fb8fef03f221ac43c82c1078e09c40c3402f800a006401782cf006e004401dc1ff11e500de00c8077005e006c0024019800a440432e88bb000a003c01b8077032a025a007c005002a003c03b840f003207ec8af875d1ec1006600a8019001e103c15f828b00220a7403b82790ace00ec00f80072462076a01dc005009e105c00a800f081e0a2c03b8011053a0afc65f80d703f2076c7b08d6b06521d74085887903c620d4722834305960fac16a40198966003c03b8015081e4a2403787bb0ee60fe2007c06f000a0054017800f003212cc02690cf071a1a8c7074019800a015c00a8018801f0a2c00280490506003c13c8015005e0a7c008829d057e012c16a92870bca00fc0fc803b00be09fc29680bc80bf001434d8283098a07d400f84151b2a06244358523016610a201fc005250e1794154879f0506005415f81b7014200fc0fa801f007a36546d5404b802a0afc34d8049050609e4262829f00220a740358115238e07e440b8cbf048207d2024c279053e004414e8015057e04d449d828b05aa04540fc40199fb60a0c00c81da80670a0c0008980805b22ec0024021a0920012008c005002201ec0378005004200442ba8033024600b43cc804909c639c408f804b053e0ab401b806903b6043401c904f05163a6c12d81fb009e11641a58082809701bc28681f10eb211bc2a8855b01fa048419d840b04ea02043e583e71d9901260028011005a1e643c68021006600dc72e827900920b040ed886b10ee012c0fd825b0e363a6c3208ee48097001425f820f078e148c31483ab101901260028033004200dc72e8279055a004401687990f1a017c024804b03f60eac22784bf0a46417c43c886d1b72020e06c81f880bf001412d8ef11e1d012e002875900221e643c687a10aea) (ReplayFast.packedGroup 5 0xb4030802100620004020855f097e128c20a8073016600644354007804a3a8c01d802d00c20004020855f0042128c0188007002d0006010802d00c2128c0188033002e003c01d800100a61594003c007007d003e0198077012200840168013004a0c54059800f011a1edc0448a870802469a019cea3004900667fb803e8027004c019400f80e6003c04e801900c221cc4358871107636646de8edf008201c40298147007d004e0098061005b39fc01240138042004c22a80308027160c01280b5002600b402080211eca21c46de886b0946009420a8d790abe012402784bf1d4601a4023805f062a012c7fb806a805b00847b2886b1b32160c01280b5002600b401a807d1e5a1ca468f8181013a0ffc0508080806b00940108f6510d600b425184150abe28d4022809d080e347c03d805b097e00d2022c0211eca21c46de8b630e52016a01acff700ad00b60128583016a004c02080250146015402c8021146a01cc729820701760272010c06510a20092008c1ab0151002606080210012019403c802d0151002600884650012022c29780ae804302a4010802d8022021c31f863908d6022c29685331ca6050c72a402180f2008427180bf00ee02e2010c01108ca022c29781a6802300440ed82ad0dfa0092008c08500ce00440fd802503b63ec400f84e3005a1174010402d808a004400a802d0162020c05591c500dd004603380111f6207ea008c085003e07d401281db08ba0044010c1f90be60a2a008c07704f202141418015057e13140088025003e046c02291f31df20b5414e80df0515004600a802100ce037406981fb0022024c31380348127004405b80968043009408d81dd20de0214021807705aa007c00a806703f60a740fa82bf04f2008420a84c50572024c1454085804a023c04280c180ce07ea042c29f1dda14440fa807902e2082a033c0a900ce021405e817503e902f603b80ae80cf046c05e842100f2007c00a8085008a24a416a80c11df2019c141829d057e06fc14540c180f202f4210801f00ee005422a803d09e6109c435827905060afc6ca828a817b02140b8850903ea01e4288820a814f01dc13c40858d1600940538077082e10ec05e80bf002a21a415f801f04f207e40428282817f01e413740bd814e1ab4056c07903e9029e03b80a7051202ba053c1db004a029c15f80150dfa0ab2053c6f70049000600080ac80bb000402e40958002029a002c0050002025205dc229000902e600080ca813f027c00240678002019a028c00100a101c6038800480c7000403140b380020402058c00122de0012057c00101e102ae8de8004815300048bc40a58002)) (q (ReplayFast.packedGroup 4 0x4c14f8e2b053a04cc1454007800e0016002808f005d00160d5803b000e00bc7518005001e28d43798c74801f0064002c00f000a3a8c73f831518d2005c635400f800a39fc6364005a2223a8c01a8455006e006c18a8c750136003c0138c1d04be302401e8c3f009a008c05a8005063e2f6c1bf8371160e2b7c15783651629008e61f8bc10e52008c5ed403d862a026c19e807f013e08b45e080bb008100de75180350946214401e8c730abe00da01ec07f08aa128c751803d082a026c01f806d002e1a546378981097e157c43588831fc221ec279905f0a4601d201fc017183500d662b8c5b062a005c62c402f805e28d45f9402f806a214401f8ea3005d00fe2348bf1002e2b245f9403b80ee00d4751807717ea00645f84035862a3a8c5f9801717e100ce73f80ac804f00ec0318851014a00fc63a845d00e6006463c8033006a00ec635806310a2029402e8407013e02ec01380419a3e2f6a01fcea300c500ee031803b25ce00ec37e803e80770a5400340359cfe018a019c08f0129008e04c805900fe02bc01980a30046136c02184890292394c9174033800e023c5f9400b82be002a018c0b505d100b60478006804301dc0544009801208d200cc6f7000d005e37e800680270024129400f84ca001e00091110049000600383150066) (q (ReplayFast.packedGroup 3 0x3c0578021002a02a447882d50026005c0fa84fb082a09e42af8039057e007c329802500363954206802303f6002c17e4003801e02bc0108015015223c40048013002e07d427d841500720afc13c82d3057a007c329889f11461ffc41f8003018e00c400684f6804302bc00a80210049008e043863f0051008615f86f703b5006e007877f0f3e00242cb4019887e014200bc283001f005c00c800f10a202f200cc01710a202a200bc033001f12cc26d8015001e1ea42598017015201dc5af85730f761f2200bc00f080e02a2007c00f146a0042007c00f1cfe029c0108bee801f12cc26d879d0966009400a82d5057e) (ReplayFast.packedGroup 2 0x18007001a000400586fd0011000e0028a35000500368888002800f001c001400b9d46000a004c009189500160048003189a0014039400990a2000e008800300ee0a7a001c02d015e0084001846f0c1612c421a801d0c5a140c14f817700560c6400c4003802e004c0fa80091146000c41f8fec8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30414 : (runProg 6 (evenMask 217) (s30414,get4 s30414 0) p30414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.poolC true [11] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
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
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h6 h8 h56 h68 h70 h85 h89 h95 h103 h108 h112 h120 h123 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s30414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z904,Z4552,Z904,Z904⟩,⟨(R u128 Z1645 128),(R (R Z6951 u6 6) u70 70),(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2571⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3651,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1041 u68 68),Z5096,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1883 37),Z7070,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2688⟩,⟨⟨(R u91 Z554 91),Z3882,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5403,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2144 108),Z7448,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u56 Z2878 56)⟩,⟨⟨Z724,Z4290,Z724,Z724⟩,⟨(R (R (R Z1495 u85 85) u89 89) u95 95),(R (R Z6041 u6 6) u70 70),(R (R (R Z1495 u85 85) u89 89) u95 95),(R (R (R Z1495 u85 85) u89 89) u95 95)⟩,Z2325,Z3168⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3489,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,Z4626,Z924,Z924⟩,⟨Z1712,(R (R Z6971 u6 6) u70 70),Z1712,Z1712⟩,Z2590⟩,⟨⟨(R u1 Z417 1),Z3743,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1110,(R Z5141 u112 112),Z1110,Z1110⟩,⟨(R u37 Z1908 37),Z7137,(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u101 Z2729 101)⟩,⟨⟨(R Z612 u68 68),Z4104,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1350,(R Z5474 u112 112),Z1350,Z1350⟩,⟨Z2168,Z7520,Z2168,Z2168⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z771 u95 95),(R Z4344 u112 112),(R Z771 u95 95),(R Z771 u95 95)⟩,⟨Z1513,(R (R Z6896 u6 6) u70 70),Z1513,Z1513⟩,(R Z2376 u112 112),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z953 27),Z4700,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1799,(R (R Z6990 u6 6) u70 70),Z1799,Z1799⟩,Z2632⟩,⟨⟨Z475,Z3799,Z475,Z475⟩,⟨Z1162,Z5180,Z1162,Z1162⟩,⟨(R u37 Z1970 37),Z7303,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2796⟩,⟨⟨Z665,Z4150,Z665,Z665⟩,⟨(R (R (R u91 (R Z1393 u89 89) 91) u95 95) u123 123),Z5661,(R (R (R u91 (R Z1393 u89 89) 91) u95 95) u123 123),(R (R (R u91 (R Z1393 u89 89) 91) u95 95) u123 123)⟩,⟨(R u108 Z2253 108),Z7663,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u8 Z788 8),Z4412,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1536,(R (R Z6914 u6 6) u70 70),Z1536,Z1536⟩,Z2427,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3614,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u4 Z1003 4),Z5063,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1845,(R (R Z7012 u6 6) u70 70),Z1845,Z1845⟩,Z2656⟩,⟨⟨Z506,Z3859,Z506,Z506⟩,⟨(R u56 Z1208 56),Z5317,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u57 Z2080 57),Z7375,(R u57 Z2080 57),(R u57 Z2080 57)⟩,Z2843⟩,⟨⟨(R Z697 u6 6),Z4196,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u91 Z1426 91),(R Z5771 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2281 37),Z7763,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3105⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z4480,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R u27 Z1554 27),(R (R (R Z6933 u6 6) u70 70) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2532 121),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3434,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z908,Z4568,Z908,Z908⟩,⟨Z1649,(R (R Z6956 u6 6) u70 70),Z1649,Z1649⟩,Z2578⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3666,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨Z1066,Z5106,Z1066,Z1066⟩,⟨(R u101 Z1891 101),Z7085,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2695 u120 120)⟩,⟨⟨Z560,Z3898,Z560,Z560⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5432,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2150,Z7457,Z2150,Z2150⟩,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z728,Z4302,Z728,Z728⟩,⟨Z1500,(R (R Z6093 u6 6) u70 70),Z1500,Z1500⟩,Z2342,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z928,(R Z4656 u112 112),Z928,Z928⟩,⟨Z1735,(R (R Z6976 u6 6) u70 70),Z1735,Z1735⟩,Z2594⟩,⟨⟨(R u65 Z437 65),Z3750,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1136,Z5151,Z1136,Z1136⟩,⟨(R u101 Z1932 101),Z7176,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u101 Z2740 101)⟩,⟨⟨Z637,Z4122,Z637,Z637⟩,⟨(R Z1354 u89 89),Z5557,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2193 u44 44),(R Z7630 u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z776 u95 95),Z4359,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1520,(R (R Z6901 u6 6) u70 70),Z1520,Z1520⟩,Z2380,Z3204⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z970 91),Z4728,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1814 u103 103),(R (R Z6996 u6 6) u70 70),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2641 u123 123)⟩,⟨⟨Z482,Z3817,Z482,Z482⟩,⟨Z1173,Z5190,Z1173,Z1173⟩,⟨(R u37 Z1974 37),Z7334,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2800 u120 120)⟩,⟨⟨Z670,Z4160,Z670,Z670⟩,⟨(R u27 Z1397 27),Z5674,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2263 108),Z7682,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u8 Z794 8),Z4436,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1540,(R (R (R Z6919 u6 6) u70 70) u85 85),Z1540,Z1540⟩,(R (R Z2433 u103 103) u112 112),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3620,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1016,Z5077,Z1016,Z1016⟩,⟨Z1850,(R (R Z7023 u6 6) u70 70),Z1850,Z1850⟩,Z2662⟩,⟨⟨Z510,Z3863,Z510,Z510⟩,⟨(R u56 Z1216 56),Z5354,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u121 Z2096 121),Z7408,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z703,Z4230,Z703,Z703⟩,⟨Z1446,Z5780,Z1446,Z1446⟩,⟨(R u37 Z2294 37),Z7774,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z842 1),Z4496,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u27 Z1564 27),(R (R Z6937 u6 6) u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2551,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3445,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,Z4588,Z913,Z913⟩,⟨(R Z1653 u95 95),(R (R (R Z6961 u6 6) u70 70) u85 85),(R Z1653 u95 95),(R Z1653 u95 95)⟩,Z2582⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3708,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1096,Z5117,Z1096,Z1096⟩,⟨(R u101 Z1899 101),Z7112,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u37 Z2703 37)⟩,⟨⟨(R Z588 u44 44),Z4068,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1324,Z5444,Z1324,Z1324⟩,⟨(R u108 Z2156 108),Z7483,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2932 121)⟩,⟨⟨Z752,Z4320,Z752,Z752⟩,⟨Z1504,(R (R Z6887 u6 6) u70 70),Z1504,Z1504⟩,Z2350,Z3192⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3515,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z4674,Z932,Z932⟩,⟨Z1759,(R (R Z6980 u6 6) u70 70),Z1759,Z1759⟩,Z2606⟩,⟨⟨(R u65 Z450 65),Z3756,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z5159,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u101 Z1937 101),Z7199,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u56 Z2764 56)⟩,⟨⟨Z643,Z4130,Z643,Z643⟩,⟨(R Z1358 u89 89),(R Z5591 u112 112),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u108 Z2203 108),Z7644,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z780,Z4367,Z780,Z780⟩,⟨Z1526,(R (R Z6905 u6 6) u70 70),Z1526,Z1526⟩,Z2388,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z979 91),(R Z4914 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1819,(R (R Z7001 u6 6) u70 70),Z1819,Z1819⟩,(R Z2646 u123 123)⟩,⟨⟨Z491,Z3830,Z491,Z491⟩,⟨Z1193,(R Z5201 u112 112),Z1193,Z1193⟩,⟨(R u56 (R u8 Z2030 8) 56),Z7339,(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,Z2804⟩,⟨⟨Z675,Z4172,Z675,Z675⟩,⟨(R u27 Z1401 27),(R Z5691 u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u108 Z2270 108) u112 112),Z7703,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,(R Z3076 u44 44)⟩,⟨⟨Z800,Z4448,Z800,Z800⟩,⟨Z1544,(R (R Z6923 u6 6) u70 70),Z1544,Z1544⟩,Z2450,Z3319⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3637,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1028,Z5082,Z1028,Z1028⟩,⟨(R u108 Z1861 108),(R (R Z7028 u6 6) u70 70),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u56 Z2666 56)⟩,⟨⟨(R u27 Z522 27),Z3873,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1228,Z5363,Z1228,Z1228⟩,⟨Z2112,Z7426,Z2112,Z2112⟩,(R u56 Z2862 56)⟩,⟨⟨Z710,Z4264,Z710,Z710⟩,⟨Z1455,Z5805,Z1455,Z1455⟩,⟨(R u101 Z2307 101),Z7810,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4512,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1606,(R (R Z6942 u6 6) u70 70),Z1606,Z1606⟩,Z2557,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z920,Z4600,Z920,Z920⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z6966 u6 6) u70 70) u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2586⟩,⟨⟨Z406,Z3718,Z406,Z406⟩,⟨Z1102,Z5129,Z1102,Z1102⟩,⟨(R (R u101 Z1904 101) u103 103),Z7129,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,(R u37 Z2714 37)⟩,⟨⟨Z603,Z4088,Z603,Z603⟩,⟨Z1331,Z5454,Z1331,Z1331⟩,⟨Z2160,Z7506,Z2160,Z2160⟩,(R u121 Z2942 121)⟩,⟨⟨Z759,Z4331,Z759,Z759⟩,⟨Z1508,(R (R Z6891 u6 6) u70 70),Z1508,Z1508⟩,Z2355,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3522,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z936,Z4686,Z936,Z936⟩,⟨Z1763,(R (R Z6986 u6 6) u70 70),Z1763,Z1763⟩,Z2623⟩,⟨⟨Z463,Z3764,Z463,Z463⟩,⟨Z1148,(R Z5172 u112 112),Z1148,Z1148⟩,⟨(R u37 Z1960 37),Z7232,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2771⟩,⟨⟨Z648,Z4140,Z648,Z648⟩,⟨(R u27 Z1377 27),(R Z5610 u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2214,Z7650,Z2214,Z2214⟩,(R u121 Z2978 121)⟩,⟨⟨Z784,Z4388,Z784,Z784⟩,⟨Z1530,(R (R Z6909 u6 6) u70 70),Z1530,Z1530⟩,Z2403,Z3251⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3598,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z989,Z4992,Z989,Z989⟩,⟨(R u4 Z1828 4),(R (R Z7006 u6 6) u70 70),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2651⟩,⟨⟨Z499,Z3840,Z499,Z499⟩,⟨(R (R Z1200 u85 85) u95 95),(R Z5292 u112 112),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z7358,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,(R u56 Z2811 56)⟩,⟨⟨Z683,Z4184,Z683,Z683⟩,⟨(R u91 Z1422 91),Z5755,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u108 Z2274 108) u112 112),Z7742,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,(R u128 (R u108 Z3095 108) 128)⟩,⟨⟨Z815,Z4468,Z815,Z815⟩,⟨Z1548,(R (R Z6928 u6 6) u70 70),Z1548,Z1548⟩,(R u121 Z2516 121),Z3326⟩⟩,⟨⟨⟨Z343,Z3644,Z343,Z343⟩,⟨Z1037,Z5089,Z1037,Z1037⟩,⟨(R u37 Z1877 37),(R (R Z7034 u6 6) u70 70),(R u37 Z1877 37),(R u37 Z1877 37)⟩,Z2677⟩,⟨⟨(R u91 Z544 91),Z3878,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1248 u72 72),Z5379,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2134,Z7435,Z2134,Z2134⟩,(R u56 Z2869 56)⟩,⟨⟨(R Z719 u70 70),Z4276,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1469,(R Z5850 u112 112),Z1469,Z1469⟩,⟨(R u101 Z2316 101),Z7849,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z896,Z4532,Z896,Z896⟩,⟨(R Z1631 u64 64),(R (R Z6947 u6 6) u70 70),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2563,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,Z4556,Z905,Z905⟩,⟨Z1646,(R (R Z6953 u6 6) u70 70),Z1646,Z1646⟩,Z2573⟩,⟨⟨(R Z352 u103 103),Z3661,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1044,Z5099,Z1044,Z1044⟩,⟨(R u37 Z1885 37),Z7071,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2689⟩,⟨⟨(R u91 Z555 91),Z3883,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5405,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2145 108),Z7449,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z725,Z4292,Z725,Z725⟩,⟨(R (R Z1496 u89 89) u95 95),(R (R Z6043 u6 6) u70 70),(R (R Z1496 u89 89) u95 95),(R (R Z1496 u89 89) u95 95)⟩,Z2329,Z3177⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,Z4632,Z925,Z925⟩,⟨Z1729,(R (R Z6972 u6 6) u70 70),Z1729,Z1729⟩,Z2591⟩,⟨⟨(R u1 Z424 1),Z3745,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1113,Z5142,Z1113,Z1113⟩,⟨(R u37 Z1910 37),Z7140,(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u101 Z2732 101)⟩,⟨⟨Z618,Z4112,Z618,Z618⟩,⟨Z1351,Z5479,Z1351,Z1351⟩,⟨Z2170,Z7523,Z2170,Z2170⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z773 u95 95),Z4346,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1515,(R (R Z6897 u6 6) u70 70),Z1515,Z1515⟩,(R Z2377 u112 112),Z3201⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z954 27),Z4704,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1801,(R (R Z6992 u6 6) u70 70),Z1801,Z1801⟩,Z2633⟩,⟨⟨Z478,Z3810,Z478,Z478⟩,⟨Z1163,Z5181,Z1163,Z1163⟩,⟨(R u37 Z1971 37),Z7308,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2797⟩,⟨⟨Z666,Z4152,Z666,Z666⟩,⟨Z1394,(R Z5665 u112 112),Z1394,Z1394⟩,⟨(R u108 Z2257 108),Z7664,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u8 Z791 8),Z4416,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1537,(R (R Z6915 u6 6) u70 70),Z1537,Z1537⟩,(R (R Z2429 u103 103) u112 112),(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3615,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u4 Z1005 4),Z5067,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u108 Z1846 108),(R (R Z7013 u6 6) u70 70),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u56 Z2658 56)⟩,⟨⟨Z507,Z3860,Z507,Z507⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5321,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u57 Z2083 57),Z7384,(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z2845⟩,⟨⟨Z698,Z4220,Z698,Z698⟩,⟨(R u91 Z1428 91),(R Z5772 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2284 37),Z7770,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R Z4488 u112 112),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R u27 Z1558 27),(R (R Z6934 u6 6) u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2537,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3437,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z909,Z4572,Z909,Z909⟩,⟨(R u128 Z1650 128),(R (R Z6957 u6 6) u70 70),(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2579⟩,⟨⟨(R u8 Z362 8),Z3668,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1067,Z5109,Z1067,Z1067⟩,⟨(R u101 Z1892 101),Z7091,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2696 u120 120)⟩,⟨⟨Z565,Z4052,Z565,Z565⟩,⟨Z1307,Z5433,Z1307,Z1307⟩,⟨Z2152,Z7463,Z2152,Z2152⟩,(R u57 Z2915 57)⟩,⟨⟨Z739,Z4304,Z739,Z739⟩,⟨Z1501,(R (R Z6884 u6 6) u70 70),Z1501,Z1501⟩,Z2343,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3509,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z929,(R Z4664 u112 112),Z929,Z929⟩,⟨Z1736,(R (R Z6977 u6 6) u70 70),Z1736,Z1736⟩,Z2597⟩,⟨⟨(R u65 Z441 65),Z3752,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1139,Z5152,Z1139,Z1139⟩,⟨(R u101 Z1933 101),Z7180,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R Z2748 u85 85)⟩,⟨⟨Z639,Z4124,Z639,Z639⟩,⟨(R Z1355 u89 89),(R Z5570 u112 112),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 Z2197 108),Z7634,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z777,Z4360,Z777,Z777⟩,⟨Z1521,(R (R Z6902 u6 6) u70 70),Z1521,Z1521⟩,(R Z2381 u112 112),Z3209⟩⟩,⟨⟨⟨Z88,Z3575,Z88,Z88⟩,⟨(R u91 Z971 91),Z4905,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1815,(R (R Z6997 u6 6) u70 70),Z1815,Z1815⟩,(R Z2642 u123 123)⟩,⟨⟨Z484,Z3823,Z484,Z484⟩,⟨Z1180,Z5191,Z1180,Z1180⟩,⟨Z2011,Z7335,Z2011,Z2011⟩,(R Z2801 u120 120)⟩,⟨⟨Z671,(R Z4164 u112 112),Z671,Z671⟩,⟨(R u27 Z1398 27),Z5675,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2264 108),Z7683,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3052⟩,⟨⟨(R u8 Z795 8),(R Z4443 u112 112),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1541,(R (R Z6920 u6 6) u70 70),Z1541,Z1541⟩,(R Z2434 u103 103),(R u128 (R (R Z3315 u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3632,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1019,Z5078,Z1019,Z1019⟩,⟨(R u108 Z1852 108),(R (R Z7024 u6 6) u70 70),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2663⟩,⟨⟨Z511,Z3864,Z511,Z511⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5356 u112 112),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u121 Z2100 121),(R Z7411 u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z704,Z4253,Z704,Z704⟩,⟨Z1447,(R Z5796 u112 112),Z1447,Z1447⟩,⟨(R u37 Z2296 37),Z7789,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u1 Z849 1),Z4504,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u27 Z1565 27),(R (R Z6938 u6 6) u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2553,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3446,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z914,Z4592,Z914,Z914⟩,⟨Z1659,(R (R (R Z6962 u6 6) u70 70) u85 85),Z1659,Z1659⟩,Z2583⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3710,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨Z1097,(R Z5120 u112 112),Z1097,Z1097⟩,⟨(R u101 Z1901 101),Z7114,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u37 Z2708 37)⟩,⟨⟨Z592,Z4072,Z592,Z592⟩,⟨Z1325,(R Z5447 u112 112),Z1325,Z1325⟩,⟨(R u108 Z2157 108),(R Z7493 u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2933 121)⟩,⟨⟨Z754,Z4322,Z754,Z754⟩,⟨Z1505,(R (R (R Z6888 u6 6) u70 70) u85 85),Z1505,Z1505⟩,Z2351,Z3193⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,Z4676,Z933,Z933⟩,⟨Z1760,(R (R Z6982 u6 6) u70 70),Z1760,Z1760⟩,Z2613⟩,⟨⟨(R Z455 u89 89),Z3757,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5162,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1939 101),Z7203,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u56 Z2766 56)⟩,⟨⟨Z644,Z4132,Z644,Z644⟩,⟨(R u27 Z1363 27),Z5596,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2205 108),Z7646,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z781,Z4372,Z781,Z781⟩,⟨Z1527,(R (R Z6906 u6 6) u70 70),Z1527,Z1527⟩,Z2389,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z980 91),Z4915,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1821,(R (R Z7003 u6 6) u70 70),Z1821,Z1821⟩,Z2647⟩,⟨⟨Z492,Z3832,Z492,Z492⟩,⟨(R (R Z1195 u85 85) u95 95),Z5205,(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨(R u56 (R u8 Z2031 8) 56),Z7340,(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,(R Z2805 u120 120)⟩,⟨⟨Z677,Z4178,Z677,Z677⟩,⟨(R u27 Z1403 27),Z5705,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2271 108) u112 112),Z7719,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨Z804,Z4452,Z804,Z804⟩,⟨Z1545,(R (R Z6924 u6 6) u70 70),Z1545,Z1545⟩,(R (R Z2460 u44 44) u64 64),Z3321⟩⟩,⟨⟨⟨Z300,Z3639,Z300,Z300⟩,⟨Z1030,Z5083,Z1030,Z1030⟩,⟨(R Z1867 u68 68),(R (R Z7029 u6 6) u70 70),(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2671⟩,⟨⟨(R u27 Z528 27),Z3874,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1229,(R Z5375 u112 112),Z1229,Z1229⟩,⟨Z2117,Z7430,Z2117,Z2117⟩,(R u56 Z2863 56)⟩,⟨⟨Z713,Z4268,Z713,Z713⟩,⟨Z1456,Z5814,Z1456,Z1456⟩,⟨(R u101 Z2310 101),Z7812,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z883,Z4516,Z883,Z883⟩,⟨(R Z1628 u64 64),(R (R Z6943 u6 6) u70 70),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2558,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z4612,Z921,Z921⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6967 u6 6) u70 70) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2587⟩,⟨⟨(R u1 Z408 1),Z3722,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1104,(R Z5131 u112 112),Z1104,Z1104⟩,⟨Z1905,Z7133,Z1905,Z1905⟩,(R u37 Z2716 37)⟩,⟨⟨(R u108 Z604 108),(R Z4094 u112 112),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1344,Z5462,Z1344,Z1344⟩,⟨Z2161,Z7509,Z2161,Z2161⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z761,Z4332,Z761,Z761⟩,⟨Z1509,(R (R Z6892 u6 6) u70 70),Z1509,Z1509⟩,Z2361,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3524,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u27 Z941 27),Z4688,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,(R (R Z6987 u6 6) u70 70),Z1765,Z1765⟩,Z2626⟩,⟨⟨Z469,Z3776,Z469,Z469⟩,⟨Z1152,(R Z5175 u112 112),Z1152,Z1152⟩,⟨(R u37 Z1961 37),Z7234,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2778⟩,⟨⟨Z650,Z4142,Z650,Z650⟩,⟨(R u91 Z1380 91),(R Z5636 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2222 u123 123),Z7652,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u8 Z785 8),(R Z4396 u112 112),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1532,(R (R Z6911 u6 6) u70 70),Z1532,Z1532⟩,Z2404,(R (R Z3263 u95 95) u123 123)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3599,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u4 Z992 4),(R Z5005 u112 112),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u4 Z1831 4),(R (R Z7007 u6 6) u70 70),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u56 Z2652 56)⟩,⟨⟨Z501,Z3841,Z501,Z501⟩,⟨Z1201,(R Z5296 u112 112),Z1201,Z1201⟩,⟨(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),Z7362,(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120)⟩,(R u56 Z2812 56)⟩,⟨⟨Z684,Z4188,Z684,Z684⟩,⟨(R u91 Z1423 91),Z5759,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u108 Z2275 108) u112 112),Z7744,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,(R u128 Z3096 128)⟩,⟨⟨(R Z824 u72 72),Z4472,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1550,(R (R Z6929 u6 6) u70 70),Z1550,Z1550⟩,(R u121 Z2519 121),Z3327⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3645,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1038 u68 68),Z5091,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1879 37),Z7045,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2682⟩,⟨⟨(R u91 Z546 91),Z3879,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1249 u120 120),(R Z5383 u112 112),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2135,Z7439,Z2135,Z2135⟩,(R u56 Z2871 56)⟩,⟨⟨(R Z721 u70 70),Z4280,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1470,Z5854,Z1470,Z1470⟩,(R u101 Z2317 101),(R u121 Z3150 121)⟩,⟨⟨Z897,Z4536,Z897,Z897⟩,⟨(R Z1632 u64 64),(R (R Z6948 u6 6) u70 70),(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z2565,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3420,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z906,(R Z4564 u112 112),Z906,Z906⟩,⟨(R u128 Z1647 128),(R (R Z6954 u6 6) u70 70),(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2574⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3663,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨Z1063,Z5100,Z1063,Z1063⟩,⟨(R u37 Z1888 37),Z7074,(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2693⟩,⟨⟨(R u91 Z557 91),Z3884,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5409,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2147 108),Z7450,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z726,Z4294,Z726,Z726⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z6069 u6 6) u70 70),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2335,Z3178⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3493,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R Z4650 u112 112),Z926,Z926⟩,⟨Z1733,(R (R Z6973 u6 6) u70 70),Z1733,Z1733⟩,Z2592⟩,⟨⟨Z429,Z3746,Z429,Z429⟩,⟨Z1132,Z5148,Z1132,Z1132⟩,⟨(R u37 Z1911 37),Z7150,(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u101 Z2734 101)⟩,⟨⟨Z621,Z4116,Z621,Z621⟩,⟨Z1352,(R Z5492 u112 112),Z1352,Z1352⟩,⟨Z2181,(R Z7570 u85 85),Z2181,Z2181⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z774 u95 95),Z4348,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1518,(R (R Z6898 u6 6) u70 70),Z1518,Z1518⟩,(R Z2378 u112 112),Z3202⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3568,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z964 91),Z4708,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1812 u103 103),(R (R Z6993 u6 6) u70 70),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2636⟩,⟨⟨Z480,Z3813,Z480,Z480⟩,⟨Z1164,Z5184,Z1164,Z1164⟩,⟨(R u37 Z1972 37),Z7309,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2798⟩,⟨⟨Z668,Z4154,Z668,Z668⟩,⟨(R u27 Z1395 27),Z5669,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2258 108),Z7665,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u8 Z792 8),Z4428,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1538,(R (R Z6917 u6 6) u70 70),Z1538,Z1538⟩,(R (R Z2430 u103 103) u112 112),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3616,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨(R u4 Z1008 4),Z5070,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1847,(R (R Z7014 u6 6) u70 70),Z1847,Z1847⟩,(R u56 Z2659 56)⟩,⟨⟨Z508,Z3861,Z508,Z508⟩,⟨(R u8 Z1213 8),Z5328,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2086,Z7401,Z2086,Z2086⟩,Z2850⟩,⟨⟨Z700,(R Z4226 u112 112),Z700,Z700⟩,⟨(R u91 Z1429 91),Z5776,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2285 37),Z7771,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3111 57)⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z4490,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨(R u27 Z1559 27),(R (R Z6935 u6 6) u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2541,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3441,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z910,Z4580,Z910,Z910⟩,⟨(R u128 Z1651 128),(R (R (R Z6959 u6 6) u70 70) u85 85),(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2580⟩,⟨⟨(R u8 Z363 8),Z3670,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1068,Z5112,Z1068,Z1068⟩,⟨(R u101 Z1893 101),Z7092,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R Z2698 u120 120)⟩,⟨⟨(R u4 Z576 4),Z4060,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1318,Z5441,Z1318,Z1318⟩,⟨(R u108 Z2154 108),Z7474,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2929 57)⟩,⟨⟨Z747,Z4308,Z747,Z747⟩,⟨Z1502,(R (R Z6885 u6 6) u70 70),Z1502,Z1502⟩,Z2345,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3510,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z930,(R Z4668 u112 112),Z930,Z930⟩,⟨Z1737,(R (R Z6978 u6 6) u70 70),Z1737,Z1737⟩,Z2600⟩,⟨⟨(R u65 Z443 65),Z3753,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5155,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 Z1934 101),Z7192,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2753⟩,⟨⟨Z640,Z4126,Z640,Z640⟩,⟨(R Z1356 u89 89),Z5587,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2198 108),Z7635,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z778,Z4362,Z778,Z778⟩,⟨Z1524,(R (R Z6903 u6 6) u70 70),Z1524,Z1524⟩,Z2382,Z3211⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3579,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z973 91),Z4906,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1817 u103 103),(R (R Z6998 u6 6) u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2644 u123 123)⟩,⟨⟨Z485,Z3828,Z485,Z485⟩,⟨Z1181,Z5195,Z1181,Z1181⟩,⟨(R u56 (R u8 Z2027 8) 56),Z7337,(R u56 (R u8 Z2027 8) 56),(R u56 (R u8 Z2027 8) 56)⟩,(R Z2802 u120 120)⟩,⟨⟨Z672,Z4166,Z672,Z672⟩,⟨(R u27 Z1399 27),Z5677,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2265 108),Z7693,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z796,(R Z4444 u112 112),Z796,Z796⟩,⟨Z1542,(R (R Z6921 u6 6) u70 70),Z1542,Z1542⟩,Z2437,(R u128 (R (R Z3316 u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3633,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1022,Z5079,Z1022,Z1022⟩,⟨(R u108 Z1855 108),(R (R Z7025 u6 6) u70 70),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u56 Z2664 56)⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5360,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u121 Z2102 121),(R Z7415 u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨Z707,Z4256,Z707,Z707⟩,⟨Z1449,(R Z5799 u112 112),Z1449,Z1449⟩,⟨Z2299,Z7804,Z2299,Z2299⟩,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z859 65),Z4506,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),(R (R Z6940 u6 6) u70 70),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2554,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3447,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z916,(R Z4596 u112 112),Z916,Z916⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6963 u6 6) u70 70) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2584⟩,⟨⟨(R u8 Z373 8),Z3713,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1099,Z5121,Z1099,Z1099⟩,⟨(R u101 Z1902 101),Z7119,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u37 Z2710 37)⟩,⟨⟨(R u108 Z595 108),Z4080,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1329,Z5451,Z1329,Z1329⟩,⟨(R u108 Z2158 108),Z7502,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z755,Z4324,Z755,Z755⟩,⟨Z1506,(R (R Z6889 u6 6) u70 70),Z1506,Z1506⟩,Z2353,Z3194⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z4682,Z934,Z934⟩,⟨Z1761,(R (R Z6983 u6 6) u70 70),Z1761,Z1761⟩,Z2616⟩,⟨⟨Z459,Z3762,Z459,Z459⟩,⟨(R (R Z1146 u70 70) u85 85),Z5163,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R Z1957 u70 70),Z7228,(R Z1957 u70 70),(R Z1957 u70 70)⟩,(R u56 Z2767 56)⟩,⟨⟨Z645,Z4134,Z645,Z645⟩,⟨(R u27 Z1372 27),(R Z5601 u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2207,Z7648,Z2207,Z2207⟩,(R u121 Z2976 121)⟩,⟨⟨(R u8 Z782 8),Z4380,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1528,(R (R Z6907 u6 6) u70 70),Z1528,Z1528⟩,Z2392,(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z982 91),Z4939,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u4 Z1822 4),(R (R Z7004 u6 6) u70 70),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u56 Z2648 56)⟩,⟨⟨Z497,Z3835,Z497,Z497⟩,⟨(R (R Z1196 u85 85) u95 95),(R Z5278 u112 112),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨(R (R (R Z2058 u103 103) u112 112) u120 120),Z7347,(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R (R Z2058 u103 103) u112 112) u120 120)⟩,Z2806⟩,⟨⟨Z678,Z4180,Z678,Z678⟩,⟨(R u27 Z1404 27),(R Z5710 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u108 Z2272 108) u112 112),Z7733,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R u128 Z3089 128)⟩,⟨⟨Z806,Z4460,Z806,Z806⟩,⟨Z1546,(R (R Z6926 u6 6) u70 70),Z1546,Z1546⟩,(R (R Z2461 u44 44) u64 64),Z3323⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3641,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1033,Z5085,Z1033,Z1033⟩,⟨(R u37 Z1875 37),(R (R Z7031 u6 6) u70 70),(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z2675⟩,⟨⟨(R u27 Z531 27),Z3875,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1232,Z5376,Z1232,Z1232⟩,⟨Z2122,Z7431,Z2122,Z2122⟩,(R u56 Z2865 56)⟩,⟨⟨Z716,Z4272,Z716,Z716⟩,⟨Z1461,(R Z5821 u112 112),Z1461,Z1461⟩,⟨(R u101 Z2311 101),Z7813,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z885,(R Z4528 u112 112),Z885,Z885⟩,⟨(R Z1629 u64 64),(R (R Z6944 u6 6) u70 70),(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2560,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,Z4616,Z922,Z922⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6968 u6 6) u70 70) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2588⟩,⟨⟨(R u1 Z411 1),Z3739,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1106,Z5132,Z1106,Z1106⟩,⟨(R u37 Z1906 37),Z7134,(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u37 Z2719 37)⟩,⟨⟨(R u108 Z607 108),(R Z4096 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1345,(R Z5466 u112 112),Z1345,Z1345⟩,⟨Z2162,Z7513,Z2162,Z2162⟩,Z2946⟩,⟨⟨Z765,Z4336,Z765,Z765⟩,⟨Z1510,(R (R Z6893 u6 6) u70 70),Z1510,Z1510⟩,Z2374,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3525,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u27 Z945 27),Z4690,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1787,(R (R Z6988 u6 6) u70 70),Z1787,Z1787⟩,Z2627⟩,⟨⟨Z471,Z3780,Z471,Z471⟩,⟨Z1160,(R Z5176 u112 112),Z1160,Z1160⟩,⟨(R u37 Z1962 37),Z7266,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2784⟩,⟨⟨Z656,Z4144,Z656,Z656⟩,⟨(R u91 Z1381 91),Z5653,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2251 108),Z7656,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u8 Z786 8),Z4398,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1534,(R (R Z6912 u6 6) u70 70),Z1534,Z1534⟩,Z2406,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3602,(R u8 (R u4 Z147 4) 8),(R u8 (R u4 Z147 4) 8)⟩,⟨(R u4 Z1001 4),Z5006,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u4 Z1834 4),(R (R Z7010 u6 6) u70 70),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u56 Z2653 56)⟩,⟨⟨Z503,Z3854,Z503,Z503⟩,⟨(R u8 Z1204 8),Z5314,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),Z7371,(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120)⟩,(R u56 Z2813 56)⟩,⟨⟨Z687,Z4192,Z687,Z687⟩,⟨(R u91 Z1424 91),(R Z5768 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2276,Z7745,Z2276,Z2276⟩,(R u128 (R u108 Z3097 108) 128)⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z4476,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1551,(R (R Z6930 u6 6) u70 70),Z1551,Z1551⟩,(R u121 Z2525 121),Z3337⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z3647,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1039 u68 68),Z5093,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1880 37),Z7053,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2683⟩,⟨⟨(R u91 Z548 91),Z3880,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5388,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2137,Z7440,Z2137,Z2137⟩,(R u56 Z2872 56)⟩,⟨⟨(R Z722 u70 70),Z4284,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1483,(R (R Z6029 u6 6) u70 70),Z1483,Z1483⟩,(R u101 Z2320 101),Z3155⟩,⟨⟨Z898,Z4544,Z898,Z898⟩,⟨Z1643,(R (R Z6949 u6 6) u70 70),Z1643,Z1643⟩,Z2568,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3432,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z907,Z4566,Z907,Z907⟩,⟨(R u128 Z1648 128),(R (R Z6955 u6 6) u70 70),(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2577⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3665,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨Z1065,Z5105,Z1065,Z1065⟩,⟨(R u101 Z1890 101),Z7080,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2694 u120 120)⟩,⟨⟨(R u91 Z558 91),Z3885,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5431,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2148,Z7453,Z2148,Z2148⟩,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z727,Z4296,Z727,Z727⟩,⟨(R (R (R Z1499 u85 85) u89 89) u95 95),(R (R Z6071 u6 6) u70 70),(R (R (R Z1499 u85 85) u89 89) u95 95),(R (R (R Z1499 u85 85) u89 89) u95 95)⟩,Z2341,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z927,(R Z4652 u112 112),Z927,Z927⟩,⟨Z1734,(R (R Z6974 u6 6) u70 70),Z1734,Z1734⟩,Z2593⟩,⟨⟨(R u65 Z434 65),Z3749,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1134,(R Z5150 u112 112),Z1134,Z1134⟩,⟨(R u37 Z1913 37),Z7167,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u101 Z2738 101)⟩,⟨⟨Z631,Z4120,Z631,Z631⟩,⟨Z1353,(R Z5552 u112 112),Z1353,Z1353⟩,⟨Z2188,(R Z7593 u85 85),Z2188,Z2188⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z775 u95 95),Z4352,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1519,(R (R Z6899 u6 6) u70 70),Z1519,Z1519⟩,(R Z2379 u112 112),Z3203⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z967 91),Z4724,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1813 u103 103),(R (R Z6995 u6 6) u70 70),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2639⟩,⟨⟨Z481,Z3814,Z481,Z481⟩,⟨Z1170,Z5185,Z1170,Z1170⟩,⟨(R u37 Z1973 37),(R Z7320 u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2799⟩,⟨⟨Z669,Z4156,Z669,Z669⟩,⟨(R u27 Z1396 27),(R Z5673 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2259 108),Z7674,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z793,Z4432,Z793,Z793⟩,⟨Z1539,(R (R Z6918 u6 6) u70 70),Z1539,Z1539⟩,(R (R Z2432 u103 103) u112 112),(R u128 (R Z3312 u120 120) 128)⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3619,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1011,Z5071,Z1011,Z1011⟩,⟨(R u108 Z1849 108),(R (R Z7022 u6 6) u70 70),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u56 Z2660 56)⟩,⟨⟨Z509,Z3862,Z509,Z509⟩,⟨(R u8 Z1215 8),Z5353,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u121 Z2093 121),Z7407,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z701,(R Z4228 u112 112),Z701,Z701⟩,⟨(R u91 Z1430 91),Z5777,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2291 37),Z7772,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z836 1),Z4492,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1560 27),(R (R Z6936 u6 6) u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2545,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,Z4584,Z911,Z911⟩,⟨(R u128 Z1652 128),(R (R (R Z6960 u6 6) u70 70) u85 85),(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2581⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3706,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨Z1095,Z5113,Z1095,Z1095⟩,⟨(R u101 Z1898 101),Z7110,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2699 u120 120)⟩,⟨⟨(R u4 Z579 4),Z4064,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1319,Z5443,Z1319,Z1319⟩,⟨(R u108 Z2155 108),Z7475,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2931 121)⟩,⟨⟨Z751,Z4312,Z751,Z751⟩,⟨Z1503,(R (R Z6886 u6 6) u70 70),Z1503,Z1503⟩,Z2348,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,(R Z4672 u112 112),Z931,Z931⟩,⟨Z1754,(R (R Z6979 u6 6) u70 70),Z1754,Z1754⟩,Z2604⟩,⟨⟨(R u65 Z447 65),Z3754,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1143 u85 85),(R Z5158 u112 112),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1936 101),Z7194,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u56 Z2755 56)⟩,⟨⟨Z642,Z4128,Z642,Z642⟩,⟨(R Z1357 u89 89),Z5588,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u108 Z2201 108),Z7643,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u8 Z779 8),Z4364,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1525,(R (R (R Z6904 u6 6) u70 70) u85 85),Z1525,Z1525⟩,Z2383,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3589,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z977 91),Z4910,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1818,(R (R Z6999 u6 6) u70 70),Z1818,Z1818⟩,(R Z2645 u123 123)⟩,⟨⟨Z488,Z3829,Z488,Z488⟩,⟨Z1184,Z5199,Z1184,Z1184⟩,⟨(R u56 Z2028 56),Z7338,(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R Z2803 u120 120)⟩,⟨⟨Z674,Z4168,Z674,Z674⟩,⟨(R u27 Z1400 27),Z5678,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2269 108),Z7700,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u8 Z797 8),Z4446,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1543,(R (R Z6922 u6 6) u70 70),Z1543,Z1543⟩,Z2439,Z3317⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3635,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1026,(R Z5081 u112 112),Z1026,Z1026⟩,⟨(R u108 Z1858 108),(R (R Z7027 u6 6) u70 70),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u56 Z2665 56)⟩,⟨⟨(R u27 Z518 27),Z3868,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5361,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u121 Z2106 121),Z7425,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u56 Z2860 56)⟩,⟨⟨Z709,Z4260,Z709,Z709⟩,⟨Z1450,(R Z5800 u112 112),Z1450,Z1450⟩,⟨(R u101 Z2304 101),Z7808,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z866 65),Z4508,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1571 27),(R (R Z6941 u6 6) u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2556,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3449,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z918,Z4598,Z918,Z918⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6965 u6 6) u70 70) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2585⟩,⟨⟨(R u8 (R Z377 u6 6) 8),Z3716,(R u8 (R Z377 u6 6) 8),(R u8 (R Z377 u6 6) 8)⟩,⟨Z1100,Z5124,Z1100,Z1100⟩,⟨(R u101 Z1903 101),Z7123,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u37 Z2712 37)⟩,⟨⟨(R u108 Z598 108),Z4084,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1330,Z5452,Z1330,Z1330⟩,⟨(R u108 Z2159 108),Z7504,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2940 121)⟩,⟨⟨Z757,Z4328,Z757,Z757⟩,⟨Z1507,(R (R Z6890 u6 6) u70 70),Z1507,Z1507⟩,Z2354,(R u128 Z3195 128)⟩⟩,⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨Z935,Z4684,Z935,Z935⟩,⟨Z1762,(R (R Z6984 u6 6) u70 70),Z1762,Z1762⟩,Z2621⟩,⟨⟨Z462,Z3763,Z462,Z462⟩,⟨(R Z1147 u70 70),Z5169,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 Z1959 37),Z7230,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u56 Z2768 56)⟩,⟨⟨Z647,Z4136,Z647,Z647⟩,⟨(R u27 Z1374 27),Z5606,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2211,Z7649,Z2211,Z2211⟩,(R u121 Z2977 121)⟩,⟨⟨Z783,Z4384,Z783,Z783⟩,⟨Z1529,(R (R Z6908 u6 6) u70 70),Z1529,Z1529⟩,Z2395,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z985,Z4988,Z985,Z985⟩,⟨(R u4 Z1825 4),(R (R Z7005 u6 6) u70 70),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2649⟩,⟨⟨Z498,Z3839,Z498,Z498⟩,⟨(R (R Z1198 u85 85) u95 95),Z5282,(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),Z7349,(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩,(R u56 Z2807 56)⟩,⟨⟨Z681,Z4182,Z681,Z681⟩,⟨(R u91 Z1421 91),(R Z5736 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2273 108),Z7737,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u128 (R u108 Z3090 108) 128)⟩,⟨⟨Z809,Z4464,Z809,Z809⟩,⟨Z1547,(R (R Z6927 u6 6) u70 70),Z1547,Z1547⟩,(R u57 Z2490 57),Z3325⟩⟩,⟨⟨⟨Z326,Z3642,Z326,Z326⟩,⟨(R Z1036 u68 68),Z5086,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1876 37),(R (R Z7032 u6 6) u70 70),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2676⟩,⟨⟨(R u91 Z541 91),Z3876,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1238,Z5377,Z1238,Z1238⟩,⟨Z2124,Z7432,Z2124,Z2124⟩,(R u56 Z2866 56)⟩,⟨⟨(R Z718 u70 70),Z4275,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1467,(R Z5841 u112 112),Z1467,Z1467⟩,⟨(R u101 Z2313 101),Z7846,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z894,Z4530,Z894,Z894⟩,⟨(R Z1630 u64 64),(R (R (R Z6946 u6 6) u70 70) u85 85),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2561,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z923,Z4620,Z923,Z923⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6969 u6 6) u70 70) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2589⟩,⟨⟨(R u1 Z415 1),Z3742,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1108,Z5135,Z1108,Z1108⟩,⟨(R u37 Z1907 37),Z7135,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u37 Z2720 37)⟩,⟨⟨(R u108 Z610 108),Z4098,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1347,Z5470,Z1347,Z1347⟩,⟨Z2163,Z7516,Z2163,Z2163⟩,(R u57 Z2947 57)⟩,⟨⟨Z768,(R Z4343 u112 112),Z768,Z768⟩,⟨Z1511,(R (R Z6895 u6 6) u70 70),Z1511,Z1511⟩,Z2375,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3539,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z947 27),Z4698,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1788,(R (R Z6989 u6 6) u70 70),Z1788,Z1788⟩,Z2630⟩,⟨⟨Z472,Z3786,Z472,Z472⟩,⟨Z1161,Z5178,Z1161,Z1161⟩,⟨(R u37 Z1969 37),Z7296,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2786⟩,⟨⟨Z660,Z4148,Z660,Z660⟩,⟨(R u91 Z1390 91),(R Z5656 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2252 108),Z7661,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z787,Z4400,Z787,Z787⟩,⟨Z1535,(R (R Z6913 u6 6) u70 70),Z1535,Z1535⟩,Z2424,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3613,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1002,Z5061,Z1002,Z1002⟩,⟨(R u4 Z1837 4),(R (R Z7011 u6 6) u70 70),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u56 Z2654 56)⟩,⟨⟨Z504,Z3858,Z504,Z504⟩,⟨(R u8 Z1207 8),Z5315,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u57 Z2067 57),Z7372,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u56 Z2815 56)⟩,⟨⟨Z690,Z4195,Z690,Z690⟩,⟨(R u91 Z1425 91),(R Z5769 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2278 37),Z7746,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u108 Z3098 108)⟩,⟨⟨(R Z826 u112 112),Z4478,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1552,(R (R Z6932 u6 6) u70 70),Z1552,Z1552⟩,(R u121 Z2529 121),Z3339⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z3649,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1040 u68 68),(R Z5095 u112 112),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1882 37),(R Z7069 u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2687⟩,⟨⟨(R u91 Z550 91),Z3881,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5401 u112 112),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2140 u44 44),Z7445,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u56 Z2875 56)⟩,⟨⟨(R Z723 u70 70),(R Z4288 u112 112),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R (R Z1494 u85 85) u89 89) u95 95),(R (R Z6031 u6 6) u70 70),(R (R (R Z1494 u85 85) u89 89) u95 95),(R (R (R Z1494 u85 85) u89 89) u95 95)⟩,(R u101 Z2322 101),Z3158⟩,⟨⟨Z901,Z4548,Z901,Z901⟩,⟨Z1644,(R (R Z6950 u6 6) u70 70),Z1644,Z1644⟩,Z2570,Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30414 ok30414)
