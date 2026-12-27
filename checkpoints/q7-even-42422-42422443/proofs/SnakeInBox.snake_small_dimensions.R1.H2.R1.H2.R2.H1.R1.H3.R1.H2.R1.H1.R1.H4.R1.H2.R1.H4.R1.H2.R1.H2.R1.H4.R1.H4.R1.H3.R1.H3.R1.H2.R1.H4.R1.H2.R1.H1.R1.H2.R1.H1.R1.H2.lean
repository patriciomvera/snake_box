import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s26761 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359079) (lf 90117) (lf 90117)) (node (lf 3288670245) (lf 9372063008604333998182) (lf 3288670245) (lf 3288670245)) (node (lf 14966988999) (lf 738671706776043540) (lf 14966988999) (lf 14966988999)) (lf 8855486620552901755048)) (node (node (lf 5033271307) (lf 963882479503720524) (lf 5033271307) (lf 5033271307)) (node (lf 1450157) (lf 1022431474689376278) (lf 1450157) (lf 1450157)) (node (lf 48934106488855) (lf 96767358402586) (lf 48934106488855) (lf 48934106488855)) (lf 2023669)) (node (node (lf 12147925139) (lf 8855446056262632734764) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124557991190806554) (lf 1022439173015715888) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510321755) (lf 120957419880486) (lf 6510321755) (lf 6510321755)) (lf 2056379)) (node (node (lf 6375612431) (lf 9371972912422530613306) (lf 6375612431) (lf 6375612431)) (node (lf 5436416069) (lf 738667308461096972) (lf 5436416069) (lf 5436416069)) (node (lf 1876195) (lf 122060555403356) (lf 1876195) (lf 1876195)) (lf 3227961))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 1022431474018287628) (lf 11611234467) (lf 11611234467)) (node (lf 12396716465226405969936) (lf 107762072190996) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2056429)) (node (node (lf 13758472331) (lf 14362001415) (lf 13758472331) (lf 13758472331)) (node (lf 3691405347) (lf 1022431474957811738) (lf 3691405347) (lf 3691405347)) (node (lf 135804653068439) (lf 96767761055776) (lf 135804653068439) (lf 135804653068439)) (lf 991349)) (node (node (lf 3825410069) (lf 112162266251316) (lf 3825410069) (lf 3825410069)) (node (lf 1564859) (lf 124807723647036) (lf 1564859) (lf 1564859)) (node (lf 69825364451415) (lf 104457765879864) (lf 69825364451415) (lf 69825364451415)) (lf 3211529)) (node (node (lf 6509830161) (lf 9150621000632472748108) (lf 6509830161) (lf 6509830161)) (node (lf 8560262142083443769540) (lf 122055186694156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 134705543946405) (lf 3342661))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 1022431474152505358) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132505178579089) (lf 738672806019235862) (lf 132505178579089) (lf 132505178579089)) (lf 16175177933)) (node (node (lf 3288604689) (lf 1080989263955099748) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025196665124454420) (lf 1022438072430329888) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120901705) (lf 91270471270436) (lf 8120901705) (lf 8120901705)) (lf 7986798679)) (node (node (lf 50031738707979) (lf 9150666023434607001652) (lf 50031738707979) (lf 50031738707979)) (node (lf 8338874188302428700867) (lf 1022431477910601798) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051161) (lf 14496235576) (lf 53332690051161) (lf 53332690051161)) (lf 3326229)) (node (node (lf 1351717) (lf 131955757547606) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 87970459942926) (lf 42336231399437) (lf 42336231399437)) (lf 1108012517094375590) (lf 3391829))) (node (node (node (lf 1384583) (lf 1144013270325116980) (lf 1384583) (lf 1384583)) (node (lf 11879669903) (lf 1022435872601735188) (lf 11879669903) (lf 11879669903)) (node (lf 5570600981) (lf 107762206408726) (lf 5570600981) (lf 5570600981)) (lf 132506789224625)) (node (node (lf 1812127763) (lf 1144050653720461432) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 15235055652) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 104464611000356) (lf 1794139) (lf 1794139)) (lf 13872496543863466164280)) (node (node (lf 14832377997) (lf 15301640246) (lf 14832377997) (lf 14832377997)) (node (lf 12027664485213765386246) (lf 15235481688) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123710025212065) (lf 120959030493246) (lf 123710025212065) (lf 123710025212065)) (lf 3162407)) (node (node (lf 8412526040113757855876) (lf 125359358771296) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114912724033677) (lf 8191345238716696985614) (lf 114912724033677) (lf 114912724033677)) (lf 132506789404901) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3178857) (lf 286731) (lf 286731)) (node (lf 7046832169) (lf 139654620758136) (lf 7046832169) (lf 7046832169)) (node (lf 14966907023) (lf 91269397528596) (lf 14966907023) (lf 14966907023)) (lf 893027)) (node (node (lf 11476770955) (lf 1035940073541779532) (lf 11476770955) (lf 11476770955)) (node (lf 1974449) (lf 1022439171270885398) (lf 1974449) (lf 1974449)) (node (lf 103367511432038389123694614) (lf 104463939911706) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2007219)) (node (node (lf 5838921751) (lf 131952938975276) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078618) (lf 15234203704) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890977997) (lf 11811618864) (lf 123709890977997) (lf 123709890977997)) (lf 14093884496544902398014)) (node (node (lf 6375563287) (lf 9372062984415078187066) (lf 6375563287) (lf 6375563287)) (node (lf 7047094345) (lf 8191147079233580695564) (lf 7047094345) (lf 7047094345)) (lf 1876069) (lf 3391803))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 1400971) (lf 1044959917515800588) (lf 1400971) (lf 1400971)) (node (lf 15101206733) (lf 120956211920916) (lf 15101206733) (lf 15101206733)) (lf 1859755)) (node (node (lf 1215980696489771014) (lf 14630469639) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12148170899) (lf 1044959918455324698) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 990879885126238240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 958517)) (node (node (lf 5973155865) (lf 8855446060660679245876) (lf 5973155865) (lf 5973155865)) (node (lf 12819243169) (lf 124809334456380) (lf 12819243169) (lf 12819243169)) (node (lf 123710025195735) (lf 120952453562424) (lf 123710025195735) (lf 123710025195735)) (lf 3326217)) (node (node (lf 1319057) (lf 9372026965513663807564) (lf 1319057) (lf 1319057)) (node (lf 6107521035) (lf 5903633721598635327502) (lf 6107521035) (lf 6107521035)) (lf 9003056068993060733092) (lf 3260743))) (node (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 15234875406) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 8191102048734865047574) (lf 1728595) (lf 1728595)) (lf 15906480301)) (node (node (lf 10805715087) (lf 1080990363466727526) (lf 10805715087) (lf 10805715087)) (node (lf 134152566751396) (lf 16845635616) (lf 134152566751396) (lf 134152566751396)) (node (lf 136904298930391) (lf 855774093315080228) (lf 136904298930391) (lf 136904298930391)) (lf 17114800375)) (node (node (lf 14698111115) (lf 918836583665713206) (lf 14698111115) (lf 14698111115)) (node (lf 6778626117) (lf 1044959921408114758) (lf 6778626117) (lf 6778626117)) (node (lf 53332689952801) (lf 12751192124) (lf 53332689952801) (lf 53332689952801)) (lf 3277079)) (node (node (lf 88255274414891845003001860) (lf 8855446081551400173658) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132458639373) (lf 96766553096206) (lf 51132458639373) (lf 51132458639373)) (lf 57731273498697) (lf 3359063))) (node (node (node (lf 1646725) (lf 126452763508790) (lf 1646725) (lf 1646725)) (node (lf 11476983951) (lf 1044959918052671508) (lf 11476983951) (lf 11476983951)) (node (lf 5973254165) (lf 114359276273686) (lf 5973254165) (lf 5973254165)) (lf 132506990543024)) (node (node (lf 12013707411) (lf 17046757502) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 1022425978204897318) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357895706) (lf 122056797306916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 136905641238745)) (node (node (lf 120957017735316) (lf 16643981366) (lf 120957017735316) (lf 120957017735316)) (node (lf 15503794375) (lf 14764761180) (lf 15503794375) (lf 15503794375)) (node (lf 123709890961617) (lf 114362363281476) (lf 123709890961617) (lf 123709890961617)) (lf 3457325)) (node (node (lf 10846928731713944436742) (lf 136354475212896) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 130306960629957) (lf 6051207677487115059220) (lf 130306960629957) (lf 130306960629957)) (lf 136905372803303) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1022405085738827788) (lf 15637749927) (lf 15637749927)) (node (lf 122059750949006) (lf 972858889278521364) (lf 122059750949006) (lf 122059750949006)) (lf 909387)) (node (node (lf 13624369291) (lf 981902375571374166) (lf 13624369291) (lf 13624369291)) (node (lf 132503030833297) (lf 16845553686) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881991) (lf 122056126218266) (lf 122610110881991) (lf 122610110881991)) (lf 2056403)) (node (node (lf 117657945956486) (lf 1035926877187260468) (lf 117657945956486) (lf 117657945956486)) (node (lf 33539064504365) (lf 124809065988152) (lf 33539064504365) (lf 33539064504365)) (node (lf 123160135155916) (lf 8117450194722365145136) (lf 123160135155916) (lf 123160135155916)) (lf 140204511772862)) (node (node (lf 4228046863) (lf 9150566957436944203852) (lf 4228046863) (lf 4228046863)) (node (lf 14564270279) (lf 9395699724) (lf 14564270279) (lf 14564270279)) (lf 107598678076773038304280612) (lf 3522875))) (node (node (node (lf 303109) (lf 3424633) (lf 303109) (lf 303109)) (node (lf 26941055131661) (lf 1022401787338113038) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948553) (lf 7010456384819777716246) (lf 16174948553) (lf 16174948553)) (lf 1941613)) (node (node (lf 1187857) (lf 1035951068658057312) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 1022413883174158368) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 107762877497376) (lf 1777753) (lf 1777753)) (lf 2023543)) (node (node (lf 10805780629) (lf 8855464075059188760628) (lf 10805780629) (lf 10805780629)) (node (lf 1441952) (lf 2056252) (lf 1441952) (lf 1441952)) (node (lf 140202833862871) (lf 972885277557686328) (lf 140202833862871) (lf 140202833862871)) (lf 3293453)) (node (node (lf 15100813457) (lf 119861129461846) (lf 15100813457) (lf 15100813457)) (node (lf 14698520779) (lf 82472901722126) (lf 14698520779) (lf 14698520779)) (lf 108203214782563847118798886) (lf 3375437))) (node (node (node (lf 204817) (lf 11543814188) (lf 204817) (lf 204817)) (node (lf 792728653582860428) (lf 1022405086275698708) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 10066788374) (lf 14698602707) (lf 14698602707)) (lf 8523735143)) (node (node (lf 11879456909) (lf 16107044869) (lf 11879456909) (lf 11879456909)) (node (lf 134152566636692) (lf 124805576097828) (lf 134152566636692) (lf 134152566636692)) (node (lf 136904298930377) (lf 990882084149461028) (lf 136904298930377) (lf 136904298930377)) (lf 17114783959)) (node (node (lf 10805797013) (lf 1035945568885194806) (lf 10805797013) (lf 10805797013)) (node (lf 125907840344261) (lf 1022439175163199568) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332287299617) (lf 14496235580) (lf 53332287299617) (lf 53332287299617)) (lf 3211553)) (node (node (lf 125906229436579) (lf 126458467762266) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344827939107644646129676) (lf 990869989521588238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 66528037642341) (lf 3178841))) (node (node (node (lf 1384601) (lf 442375) (lf 1384601) (lf 1384601)) (node (lf 96768433111182) (lf 1022405086409916438) (lf 96768433111182) (lf 96768433111182)) (node (lf 12544308438262711205908) (lf 8560289131788860375062) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 958515)) (node (node (lf 14161207443) (lf 9371756731943835041836) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 1044959919260631078) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610245066907) (lf 96768163708966) (lf 122610245066907) (lf 122610245066907)) (lf 1121531563521933528)) (node (node (lf 2214813719) (lf 117660227125306) (lf 2214813719) (lf 2214813719)) (node (lf 127008023044291) (lf 15571116136) (lf 127008023044291) (lf 127008023044291)) (node (lf 8302034753247350751392) (lf 118760544075846) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3375413)) (node (node (lf 15503532199) (lf 131956697071716) (lf 15503532199) (lf 15503532199)) (node (lf 8117504253868195217548) (lf 84672327663636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132506789388489) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 76972458180620) (lf 1400875) (lf 1400875)) (node (lf 53331750395921) (lf 990873288056471572) (lf 53331750395921) (lf 53331750395921)) (lf 1007691)) (node (node (lf 9887797105876965343236) (lf 1035945571099918422) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 1022413882771505178) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 8191093047033168429088) (lf 135804250415255) (lf 135804250415255)) (lf 1728691)) (node (node (lf 2214797335) (lf 8264979113515059462196) (lf 2214797335) (lf 2214797335)) (node (lf 4228341815) (lf 811064) (lf 4228341815) (lf 4228341815)) (node (lf 6510338139) (lf 118759067680816) (lf 6510338139) (lf 6510338139)) (lf 3416479)) (node (node (lf 10551960982613844508686) (lf 8855464088253328293964) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 15638012101) (lf 107761535320076) (lf 15638012101) (lf 15638012101)) (lf 134705812644037) (lf 3547567))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 1022413881966198798) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 7010483406417541988374) (lf 123709085556937) (lf 123709085556937)) (lf 7315693645)) (node (node (lf 5435957263) (lf 15033491552) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 1022424878290599968) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769431) (lf 8191345248612301635616) (lf 66526963769431) (lf 66526963769431)) (lf 8121147447)) (node (node (lf 3959644179) (lf 8855473082258443518004) (lf 3959644179) (lf 3959644179)) (node (lf 97322144410151951708749891) (lf 16845881406) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 17114587355) (lf 999913472794427448) (lf 17114587355) (lf 17114587355)) (lf 3195157)) (node (node (lf 11476967587) (lf 8486529212276024311894) (lf 11476967587) (lf 11476967587)) (node (lf 1663115) (lf 84671925010446) (lf 1663115) (lf 1663115)) (lf 1108013067185963206) (lf 3244369))) (node (node (node (lf 598057) (lf 1116991671687872519) (lf 598057) (lf 598057)) (node (lf 1062944631225090188) (lf 124804502323220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 8191210135125922136086) (lf 14698569875) (lf 14698569875)) (lf 13577312605488510992464)) (node (node (lf 14027202705) (lf 16643981317) (lf 14027202705) (lf 14027202705)) (node (lf 65425170178103) (lf 1022435873675477028) (lf 65425170178103) (lf 65425170178103)) (node (lf 1117015867454570648) (lf 999889283538452516) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 66528440295481)) (node (node (lf 14832328853) (lf 14630469686) (lf 14832328853) (lf 14832328853)) (node (lf 1026932878448541828) (lf 1022438076188426328) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12986944728738332016672) (lf 107764890763326) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3195173)) (node (node (lf 6641602578041397330052) (lf 9372063002007264231514) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121509793849541) (lf 107761669537806) (lf 121509793849541) (lf 121509793849541)) (lf 66528037642281) (lf 3293529))) (node (node (node (lf 1138699) (lf 12482723845) (lf 1138699) (lf 1138699)) (node (lf 62125695672361) (lf 124804636573718) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 8191075029336124031002) (lf 1761367) (lf 1761367)) (lf 811091)) (node (node (lf 1220629) (lf 8855355984270085161004) (lf 1220629) (lf 1220629)) (node (lf 11511308765289616048152) (lf 1022424879364341808) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029609626) (lf 104464745218086) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1007707)) (node (node (lf 2214780943) (lf 123157785346106) (lf 2214780943) (lf 2214780943)) (node (lf 4899528773) (lf 82472767504396) (lf 4899528773) (lf 4899528773)) (node (lf 1013430876934635680) (lf 122059750096976) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3408183)) (node (node (lf 2751782949) (lf 139653278580836) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898083468) (lf 7969714097152671875092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136905372803273) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 548869) (lf 548869)) (node (lf 3825541157) (lf 139653412798566) (lf 3825541157) (lf 3825541157)) (node (lf 14027382927) (lf 7010501419716539875348) (lf 14027382927) (lf 14027382927)) (lf 9150634525732254580904)) (node (node (lf 5033385995) (lf 1008918475777507404) (lf 5033385995) (lf 5033385995)) (node (lf 16174686381) (lf 1022435872735952918) (lf 16174686381) (lf 16174686381)) (node (lf 52232641372183) (lf 10335223834) (lf 52232641372183) (lf 52232641372183)) (lf 2056437)) (node (node (lf 12147957909) (lf 123156845821996) (lf 12147957909) (lf 12147957909)) (node (lf 105015911211163) (lf 1044959919931719728) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555817037) (lf 122056931524646) (lf 53332555817037) (lf 53332555817037)) (lf 2089087)) (node (node (lf 6375858209) (lf 126456320278586) (lf 6375858209) (lf 6375858209)) (node (lf 5973286981) (lf 8191093036038052151308) (lf 5973286981) (lf 5973286981)) (node (lf 1892579) (lf 127558113624156) (lf 1892579) (lf 1892579)) (lf 3277113))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 1022435872064864268) (lf 12550774955) (lf 12550774955)) (node (lf 12396716473473078722576) (lf 108861583835156) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1941707)) (node (node (lf 13758734477) (lf 14362402902) (lf 13758734477) (lf 13758734477)) (node (lf 3959840787) (lf 1022435873004388378) (lf 3959840787) (lf 3959840787)) (node (lf 135804116066455) (lf 87964957212704) (lf 135804116066455) (lf 135804116066455)) (lf 8121131061)) (node (node (lf 5972893717) (lf 117659824472116) (lf 5972893717) (lf 5972893717)) (node (lf 17114325179) (lf 124807857881148) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 107756703416376) (lf 6376087639) (lf 6376087639)) (lf 3227913)) (node (node (lf 1297089471455625232) (lf 126457528238156) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1663051) (lf 8191020979543525720078) (lf 1663051) (lf 1663051)) (lf 9003074085041039229124) (lf 3162439))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (node (lf 90673421184014633310388236) (lf 1022435872199081998) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 132506252353737) (lf 738672806287671318) (lf 132506252353737) (lf 132506252353737)) (lf 16175177901)) (node (node (lf 5436088337) (lf 1117018059967332359) (lf 5436088337) (lf 5436088337)) (node (lf 99517816152213) (lf 1022439171941974048) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901657) (lf 8191147092427720228900) (lf 8120901657) (lf 8120901657)) (lf 7986798647)) (node (node (lf 12550627475) (lf 131953475846196) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 1022435875957178438) (lf 1613893) (lf 1613893)) (node (lf 53332690051105) (lf 14764703800) (lf 53332690051105) (lf 53332690051105)) (lf 3162391)) (node (node (lf 55528894308389) (lf 136353804124246) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132727140421) (lf 8191093037137563779086) (lf 51132727140421) (lf 51132727140421)) (lf 1908841) (lf 3424597))) (node (node (node (lf 1646727) (lf 1144013270459334708) (lf 1646727) (lf 1646727)) (node (lf 12819243175) (lf 990873288526495764) (lf 12819243175) (lf 12819243175)) (node (lf 6241853509) (lf 8117459187627968741398) (lf 6241853509) (lf 6241853509)) (lf 132506990739664)) (node (node (lf 3422773267) (lf 17046683653) (lf 3422773267) (lf 3422773267)) (node (lf 93694038668630720082395158) (lf 1022413883576811558) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52233044189211) (lf 107763145932836) (lf 52233044189211) (lf 52233044189211)) (lf 13872496543863466033208)) (node (node (lf 14832279693) (lf 1117019159478976566) (lf 14832279693) (lf 14832279693)) (node (lf 12027736542807803314182) (lf 16846094424) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123710025179345) (lf 122058542137406) (lf 123710025179345) (lf 123710025179345)) (lf 3309863)) (node (node (lf 1368103) (lf 8855473106447699329120) (lf 1368103) (lf 1368103)) (node (lf 130306960662733) (lf 120955809267726) (lf 130306960662733) (lf 130306960662733)) (lf 136904835916005) (lf 3473755)))) (node (node (node (node (lf 548875) (lf 3309929) (lf 548875) (lf 548875)) (node (lf 7046897705) (lf 1022395190134030348) (lf 7046897705) (lf 7046897705)) (node (lf 122059750981830) (lf 96766955749396) (lf 122059750981830) (lf 122059750981830)) (lf 893003)) (node (node (lf 13624254603) (lf 1117004866834595916) (lf 13624254603) (lf 13624254603)) (node (lf 11879686313) (lf 1044959918186889238) (lf 11879686313) (lf 11879686313)) (node (lf 122610110882003) (lf 114359544709146) (lf 122610110882003) (lf 122610110882003)) (lf 2023651)) (node (node (lf 84023517546404981246148614) (lf 136350985551916) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004372998013082) (lf 124807320944696) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305051) (lf 999895880608219184) (lf 15101305051) (lf 15101305051)) (lf 14093884496544365527102)) (node (node (lf 4228079631) (lf 139650460008506) (lf 4228079631) (lf 4228079631)) (node (lf 7047159881) (lf 96766418878476) (lf 7047159881) (lf 7047159881)) (lf 59930430971941) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 3309943) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 15234859020) (lf 12550758563) (lf 12550758563)) (node (lf 16174948557) (lf 122055723565076) (lf 16174948557) (lf 16174948557)) (lf 2056395)) (node (node (lf 9731956875) (lf 14630838362) (lf 9731956875) (lf 9731956875)) (node (lf 12550824099) (lf 15234973722) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 10737909792) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712114405)) (node (node (lf 10268893333) (lf 123157382692916) (lf 10268893333) (lf 10268893333)) (node (lf 1556656) (lf 124809468690492) (lf 1556656) (lf 1556656)) (node (lf 15101321435) (lf 127550328635448) (lf 15101321435) (lf 15101321435)) (lf 3195149)) (node (node (lf 15100813457) (lf 136353133035596) (lf 15100813457) (lf 15100813457)) (node (lf 12175256454401242972170) (lf 7010438366023221690382) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 9003074083391570215076) (lf 3293511))) (node (node (node (lf 1368199) (lf 3539327) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 16845488142) (lf 97318390243469) (lf 97318390243469)) (node (lf 712787) (lf 91269531746326) (lf 712787) (lf 712787)) (lf 1080994217999302828)) (node (node (lf 11879456911) (lf 1117019160485757030) (lf 11879456911) (lf 11879456911)) (node (lf 134152566751380) (lf 1022408385884373028) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709622509721) (lf 882795691481956388) (lf 123709622509721) (lf 123709622509721)) (lf 16712130791)) (node (node (lf 14698373275) (lf 1008908577555300406) (lf 14698373275) (lf 14698373275)) (node (lf 97926681079912863791333380) (lf 15235334214) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332555800657) (lf 13153894460) (lf 53332555800657) (lf 53332555800657)) (lf 3293463)) (node (node (lf 88255274414894044227608580) (lf 123159932829786) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 100344827939109294114947140) (lf 999877188910514190) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 66528037642343) (lf 3408215))) (node (node (node (lf 1253521) (lf 126452897726518) (lf 1253521) (lf 1253521)) (node (lf 12819193999) (lf 15234924564) (lf 12819193999) (lf 12819193999)) (node (lf 6241689621) (lf 118757322850326) (lf 6241689621) (lf 6241689621)) (lf 132506722107568)) (node (node (lf 14161191059) (lf 810742494550982700) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 1022431475763118118) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584816600607743361050) (lf 127554355527716) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1121531563521933528)) (node (node (lf 120957017735308) (lf 17046683702) (lf 120957017735308) (lf 120957017735308)) (node (lf 127008023060679) (lf 15235514460) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709890961569) (lf 118760409858116) (lf 123709890961569) (lf 123709890961569)) (lf 3211569)) (node (node (lf 10847144904496058220550) (lf 139653010145376) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121509793800333) (lf 675621311724306452) (lf 121509793800333) (lf 121509793800333)) (lf 136904835915977) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 1022407284762116108) (lf 11879653541) (lf 11879653541)) (node (lf 122059348295822) (lf 990873288056438804) (lf 122059348295822) (lf 122059348295822)) (lf 909355)) (node (node (lf 7453250302387237781643) (lf 1026938369496236039) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686377) (lf 1022405086678351898) (lf 16174686377) (lf 16174686377)) (node (lf 135804653084887) (lf 738678303577374752) (lf 135804653084887) (lf 135804653084887)) (lf 2056371)) (node (node (lf 117657878806662) (lf 12080037940) (lf 117657878806662) (lf 117657878806662)) (node (lf 1423171021246464044) (lf 124809334456376) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1826911) (lf 107763951239216) (lf 1826911) (lf 1826911)) (lf 140204511576254)) (node (node (lf 6375530511) (lf 119860458373196) (lf 6375530511) (lf 6375530511)) (node (lf 15638012103) (lf 999876089398919180) (lf 15638012103) (lf 15638012103)) (lf 107598678076771388835266596) (lf 3195197))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (node (lf 33538124898341) (lf 1022405085873045518) (lf 33538124898341) (lf 33538124898341)) (node (lf 16175079633) (lf 8191048005539336503318) (lf 16175079633) (lf 16175079633)) (lf 7584194661)) (node (node (lf 1140973581) (lf 15033171973) (lf 1140973581) (lf 1140973581)) (node (lf 33538661834773) (lf 124805307629600) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510288983) (lf 108862389141536) (lf 6510288983) (lf 6510288983)) (lf 8523817079)) (node (node (lf 14563877013) (lf 9150611980239078457396) (lf 14563877013) (lf 14563877013)) (node (lf 1597507) (lf 1022431477373730878) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 990899676335603768) (lf 17114603743) (lf 17114603743)) (lf 3326221)) (node (node (lf 2617548835) (lf 9371927891819419615318) (lf 2617548835) (lf 2617548835)) (node (lf 13758980235) (lf 5903651735997144842254) (lf 13758980235) (lf 13758980235)) (lf 108203214782563297027211302) (lf 3457357))) (node (node (node (lf 335889) (lf 11543085063) (lf 335889) (lf 335889)) (node (lf 1062946280693907620) (lf 1022407285298987028) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134467) (lf 972859988790181910) (lf 14430134467) (lf 14430134467)) (lf 1974385)) (node (node (lf 14026940557) (lf 16107217008) (lf 14026940557) (lf 14026940557)) (node (lf 31339772796967) (lf 90168208359460) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930329) (lf 11006312484) (lf 136904298930329) (lf 136904298930329)) (lf 16577781975)) (node (node (lf 10805797005) (lf 1117010363385823286) (lf 10805797005) (lf 10805797005)) (node (lf 918844288368394372) (lf 1044959922079203408) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12986944728738600517712) (lf 14764703804) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244321)) (node (node (lf 99517413531813) (lf 9150666044325327929434) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114897932) (lf 9529950222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129454227529) (lf 3211609))) (node (node (node (lf 1646745) (lf 1105974) (lf 1646745) (lf 1646745)) (node (lf 104465417191566) (lf 1022408384944848918) (lf 104465417191566) (lf 104465417191566)) (node (lf 12544308436063285182484) (lf 122055857782806) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 974947)) (node (node (lf 12013756563) (lf 11543167020) (lf 12013756563) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 15235072038) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610245001371) (lf 1044926379994841126) (lf 122610245001371) (lf 122610245001371)) (lf 136905708339416)) (node (node (lf 2214813711) (lf 9371909862027747311674) (lf 2214813711) (lf 2214813711)) (node (lf 15503909063) (lf 78074720927756) (lf 15503909063) (lf 15503909063)) (node (lf 1013431976714764448) (lf 120959567364166) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424565)) (node (node (lf 15503515811) (lf 9372026978707803340900) (lf 15503515811) (lf 15503515811)) (node (lf 8707800064226900869260) (lf 6051252713483388846100) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132506789388457) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 3959791659) (lf 124803965452300) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192777) (lf 9932603412) (lf 62128917192777) (lf 62128917192777)) (lf 614443)) (node (node (lf 81000834017446539126980612) (lf 1080981567373705302) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 124804904976410) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 90170691190816) (lf 122609976631447) (lf 122609976631447)) (lf 9224480056518695862450)) (node (node (lf 3825410071) (lf 8855274923874838855732) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705591) (lf 1859640) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 120958090969136) (lf 69825498701911) (lf 69825498701911)) (lf 3514795)) (node (node (lf 10551960982613441822734) (lf 9150611993433217990732) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14564335817) (lf 114358605185036) (lf 14564335817) (lf 14564335817)) (lf 134705812644005) (lf 3490115))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 124804099670030) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178579145) (lf 8117288050842128351254) (lf 132505178579145) (lf 132505178579145)) (lf 7315693613)) (node (node (lf 2214731789) (lf 1144037459110920199) (lf 2214731789) (lf 2214731789)) (node (lf 33538661720085) (lf 1022425977802244128) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510288969) (lf 120957017227296) (lf 6510288969) (lf 6510288969)) (lf 8523800679)) (node (node (lf 6107127827) (lf 9150620987438333214772) (lf 6107127827) (lf 6107127827)) (node (lf 13356277955) (lf 990899676805562436) (lf 13356277955) (lf 13356277955)) (node (lf 17114587351) (lf 13959299128) (lf 17114587351) (lf 17114587351)) (lf 3227925)) (node (node (lf 12013838499) (lf 125358687682646) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 7010483402019495477262) (lf 14698504387) (lf 14698504387)) (lf 1108013067185963174) (lf 3260753))) (node (node (node (lf 79791760605869320014184452) (lf 12080685108) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062946280693858444) (lf 124804502355988) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 981902380672499858) (lf 104463671476246) (lf 981902380672499858) (lf 981902380672499858)) (lf 13577312605488510992432)) (node (node (lf 1204243) (lf 16644087928) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 1022438072698765348) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117012018962432152) (lf 11006345252) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 66528305946681)) (node (node (lf 14832328845) (lf 15033172022) (lf 14832328845) (lf 14832328845)) (node (lf 1026932878649892996) (lf 1022439175700070488) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 12986944727638820388896) (lf 108864402407486) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3227941)) (node (node (lf 8412490009117514285188) (lf 139652607492186) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713566560397) (lf 108861181181966) (lf 112713566560397) (lf 112713566560397)) (lf 108807751456828358694338600) (lf 3342681))) (node (node (node (lf 1006739467) (lf 12483338298) (lf 1006739467) (lf 1006739467)) (node (lf 1369121227708629008) (lf 855766399216762902) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 48934106587159) (lf 87971265249306) (lf 48934106587159) (lf 48934106587159)) (lf 811059)) (node (node (lf 3556941843) (lf 112161729380396) (lf 3556941843) (lf 3556941843)) (node (lf 1531963) (lf 1022431476434206768) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 8117450189224807006246) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1007675)) (node (node (lf 4228128791) (lf 9371954898024021098554) (lf 4228128791) (lf 4228128791)) (node (lf 5436416071) (lf 84671790792716) (lf 5436416071) (lf 5436416071)) (node (lf 827491) (lf 120960775323736) (lf 827491) (lf 827491)) (lf 3424567)) (node (node (lf 3288670247) (lf 131956831289446) (lf 3288670247) (lf 3288670247)) (node (lf 14027415751) (lf 8191075026037589147668) (lf 14027415751) (lf 14027415751)) (lf 136905372803241) (lf 3424613))))) (node (node (node (node (node (lf 155655) (lf 3424615) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 136355548954736) (lf 7046766629) (lf 7046766629)) (node (lf 14966988943) (lf 8117306064141126238228) (lf 14966988943) (lf 14966988943)) (lf 9150666052579047833768)) (node (node (lf 9597722763) (lf 1026932871938015239) (lf 9597722763) (lf 9597722763)) (node (lf 1450153) (lf 990874388038123542) (lf 1450153) (lf 1450153)) (node (lf 103367511432038939215151174) (lf 10335256602) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2007267)) (node (node (lf 810731505810817156) (lf 125355869110316) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 102816351084699) (lf 15235153968) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869901) (lf 127554489745446) (lf 6241869901) (lf 6241869901)) (lf 14093884496544902529118)) (node (node (lf 1812127759) (lf 131953878499386) (lf 1812127759) (lf 1812127759)) (node (lf 7047028805) (lf 90169349013516) (lf 7047028805) (lf 7047028805)) (node (lf 1859779) (lf 127558247841886) (lf 1859779) (lf 1859779)) (lf 3309881))) (node (node (node (lf 1335443) (lf 3473779) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 1022438071088152588) (lf 1400995) (lf 1400995)) (node (lf 101553901350691461164236816) (lf 114359142055956) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1941675)) (node (node (lf 7527046280383705464964) (lf 14630469637) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 1022438072027676698) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571270) (lf 999887084515164192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 958565)) (node (node (lf 3825475609) (lf 119858847760436) (lf 3825475609) (lf 3825475609)) (node (lf 2089151) (lf 124808529051708) (lf 2089151) (lf 2089151)) (node (lf 8523604059) (lf 108856349261880) (lf 8523604059) (lf 8523604059)) (lf 3260681)) (node (node (lf 1319065) (lf 9150666036628746534988) (lf 1319065) (lf 1319065)) (node (lf 6107537483) (lf 81373390077966) (lf 6107537483) (lf 6107537483)) (lf 9003074085041039229092) (lf 3211591))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 1022438071222370318) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353681) (lf 8191093041535610290198) (lf 132506252353681) (lf 132506252353681)) (lf 15906676941)) (node (node (lf 5436219409) (lf 15301910628) (lf 5436219409) (lf 5436219409)) (node (lf 134702322458773) (lf 1044959918857977888) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048137830297584074776) (lf 96768029491236) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 7986667575)) (node (node (lf 14698111123) (lf 136351522422836) (lf 14698111123) (lf 14698111123)) (node (lf 6778560579) (lf 1022438074980466758) (lf 6778560579) (lf 6778560579)) (node (lf 53332690018385) (lf 14898937912) (lf 53332690018385) (lf 53332690018385)) (lf 3211543)) (node (node (lf 55528894341157) (lf 9372062999808240975958) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 90169483231246) (lf 44535388872717) (lf 44535388872717)) (lf 62129454243941) (lf 3473749))) (node (node (node (lf 1253509) (lf 112159246352438) (lf 1253509) (lf 1253509)) (node (lf 11879637135) (lf 1022438071625023508) (lf 11879637135) (lf 11879637135)) (node (lf 6241853461) (lf 8191246163922941165590) (lf 6241853461) (lf 6241853461)) (lf 132506990739632)) (node (node (lf 10134659219) (lf 17046741118) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 124805710282790) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961290) (lf 118758262374436) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 13872496542763149099064)) (node (node (lf 87971266199692) (lf 15435874358) (lf 87971266199692) (lf 87971266199692)) (node (lf 98531217821732469624815622) (lf 1022439175968505948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179297) (lf 127556100358206) (lf 123710025179297) (lf 123710025179297)) (lf 3375405)) (node (node (lf 30239321546787) (lf 126458870415456) (lf 30239321546787) (lf 30239321546787)) (node (lf 121510062301325) (lf 122055320911886) (lf 121510062301325) (lf 121510062301325)) (lf 128108608659657) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3359083) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 1022399588180606988) (lf 11342766245) (lf 11342766245)) (node (lf 114362766901390) (lf 855765297222058004) (lf 114362766901390) (lf 114362766901390)) (lf 892971)) (node (node (lf 10403045515) (lf 13691297868) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 10067140630) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748167) (lf 118757591285786) (lf 119311441748167) (lf 119311441748167)) (lf 2023635)) (node (node (lf 83573018345606) (lf 139649520484396) (lf 83573018345606) (lf 83573018345606)) (node (lf 1126002723126591642) (lf 124807857881144) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832853197) (lf 11811651632) (lf 14832853197) (lf 14832853197)) (lf 115457101795695841518534718)) (node (node (lf 6375563279) (lf 8486466156383682871372) (lf 6375563279) (lf 6375563279)) (node (lf 13490512069) (lf 882782497342423052) (lf 13490512069) (lf 13490512069)) (lf 57731139018789) (lf 3473723))) (node (node (node (lf 106501) (lf 3375481) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 1022398488803180558) (lf 12550758539) (lf 12550758539)) (node (lf 14027432081) (lf 127553281785876) (lf 14027432081) (lf 14027432081)) (lf 1663147)) (node (node (lf 1187983) (lf 1026943867054456839) (lf 1187983) (lf 1187983)) (node (lf 12550824083) (lf 1022407286104293408) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 8191210140623480274976) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712114357)) (node (node (lf 10805780631) (lf 9371954894725486215220) (lf 10805780631) (lf 10805780631)) (node (lf 1556640) (lf 127558583386172) (lf 1556640) (lf 1556640)) (node (lf 140202833862875) (lf 491576) (lf 140202833862875) (lf 140202833862875)) (lf 3244301)) (node (node (lf 1843361) (lf 139651667968076) (lf 1843361) (lf 1843361)) (node (lf 1679563) (lf 8117243010447808053262) (lf 1679563) (lf 1679563)) (lf 57731273252903) (lf 3342663))) (node (node (node (lf 1630343) (lf 9060139013) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 1022399588717477908) (lf 130304007577765) (lf 130304007577765)) (node (lf 745555) (lf 96767089967126) (lf 745555) (lf 745555)) (lf 7584211047)) (node (node (lf 14026940559) (lf 15436128358) (lf 14026940559) (lf 14026940559)) (node (lf 1098977826827436180) (lf 1022413883442593828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043081) (lf 936838887815708708) (lf 136903762043081) (lf 136903762043081)) (lf 16712130775)) (node (node (lf 120409073868947) (lf 12482723894) (lf 120409073868947) (lf 120409073868947)) (node (lf 112713432342723) (lf 1022435876628267088) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332555800609) (lf 13288128572) (lf 53332555800609) (lf 53332555800609)) (lf 3490079)) (node (node (lf 125905424130211) (lf 9371954915616207143002) (lf 125905424130211) (lf 125905424130211)) (node (lf 100344237589254090412032012) (lf 9529917454) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129454243913) (lf 3424599))) (node (node (node (lf 1384593) (lf 442373) (lf 1384593) (lf 1384593)) (node (lf 12819161231) (lf 16845537300) (lf 12819161231) (lf 12819161231)) (node (lf 12544308438262711205956) (lf 8191345243114743496726) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 974965)) (node (node (lf 10403111059) (lf 8855247897879028072492) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 1022435873809694758) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825607806998102042) (lf 792724797640802342) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 136905708437736)) (node (node (lf 120956615032972) (lf 112162668904506) (lf 120956615032972) (lf 120956615032972)) (node (lf 14430036163) (lf 1044959923018727518) (lf 14430036163) (lf 14430036163)) (node (lf 123709890896033) (lf 120959433146436) (lf 123709890896033) (lf 123709890896033)) (lf 3260721)) (node (node (lf 88859811120682653817520134) (lf 126459138850916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886822541) (lf 8191029990041315360788) (lf 130305886822541) (lf 130305886822541)) (lf 136904835915945) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 1022408384273760268) (lf 15637749925) (lf 15637749925)) (node (lf 1712209) (lf 9932570644) (lf 1712209) (lf 1712209)) (lf 811083)) (node (node (lf 1155085) (lf 1026938371845161046) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 1022407285701640218) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881943) (lf 738678303845810208) (lf 122610110881943) (lf 122610110881943)) (lf 1859795)) (node (node (lf 1253401) (lf 1144013269854765108) (lf 1253401) (lf 1253401)) (node (lf 173726931304500) (lf 124809468690488) (lf 173726931304500) (lf 173726931304500)) (node (lf 53332690034775) (lf 108863462883376) (lf 53332690034775) (lf 53332690034775)) (lf 1148555360443547838)) (node (node (lf 6375858199) (lf 123158993305676) (lf 6375858199) (lf 6375858199)) (node (lf 14027399365) (lf 9395732492) (lf 14027399365) (lf 14027399365)) (lf 130307766132933) (lf 3244349))) (node (node (node (lf 1155205) (lf 3473785) (lf 1155205) (lf 1155205)) (node (lf 33538124898317) (lf 1022407284896333838) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101206673) (lf 84672461881366) (lf 15101206673) (lf 15101206673)) (lf 7584194637)) (node (node (lf 2214731791) (lf 15033475168) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286629) (lf 124805307662368) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120901719) (lf 114359947362336) (lf 8120901719) (lf 8120901719)) (lf 8121147495)) (node (node (lf 14563942553) (lf 125356405981236) (lf 14563942553) (lf 14563942553)) (node (lf 4765294659) (lf 1022439173955239998) (lf 4765294659) (lf 4765294659)) (node (lf 14967070935) (lf 999906875724562488) (lf 14967070935) (lf 14967070935)) (lf 3162383)) (node (node (lf 3422855203) (lf 123159664394326) (lf 3422855203) (lf 3422855203)) (node (lf 1663171) (lf 7010456380421731205134) (lf 1663171) (lf 1663171)) (lf 128108608413863) (lf 3490125))) (node (node (node (lf 598033) (lf 11543830572) (lf 598033) (lf 598033)) (node (lf 8707655931444491223180) (lf 1022408384810631188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 990874387568099350) (lf 14430134419) (lf 14430134419)) (lf 62129856913457)) (node (node (lf 11879587985) (lf 16107044871) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930791) (lf 1022424878559035428) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117015867454570696) (lf 855774093315112996) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1144050661371723990)) (node (node (lf 14832378011) (lf 14362001462) (lf 14832378011) (lf 14832378011)) (node (lf 8412634141899923931268) (lf 15235416144) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517664) (lf 14898937916) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277089)) (node (node (lf 125906229469349) (lf 131956025983066) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912724082885) (lf 8191210130727875624974) (lf 114912724082885) (lf 114912724082885)) (lf 62129454227497) (lf 3227993))) (node (node (node (lf 1646761) (lf 139646903238710) (lf 1646761) (lf 1646761)) (node (lf 104465014505614) (lf 1022413882503069718) (lf 104465014505614) (lf 104465014505614)) (node (lf 12544308438262308438036) (lf 127553416003606) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 974931)) (node (node (lf 14161240211) (lf 102266124582956) (lf 14161240211) (lf 14161240211)) (node (lf 94300641405253634983526424) (lf 16845684774) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956933029675210) (lf 11140530214) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 136905574121688)) (node (node (lf 4228128795) (lf 8855419042361449857082) (lf 4228128795) (lf 4228128795)) (node (lf 8486466154191170060422) (lf 666609714423037964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714698912) (lf 118761215164496) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473717)) (node (node (lf 1035920284480454790) (lf 136354743648356) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898132620) (lf 720657307998093332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136904835899593) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 3959775243) (lf 124803965485068) (lf 3959775243) (lf 3959775243)) (node (lf 62128917192721) (lf 8191210134026410508308) (lf 62128917192721) (lf 62128917192721)) (lf 109412288176133264657432618)) (node (node (lf 9887797121270329483268) (lf 1117010364392734806) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3557187619) (lf 124804905009178) (lf 3557187619) (lf 3557187619)) (node (lf 118211661586583) (lf 91270202834976) (lf 118211661586583) (lf 118211661586583)) (lf 2007157)) (node (node (lf 5972893719) (lf 102266661453876) (lf 5972893719) (lf 5972893719)) (node (lf 8523341883) (lf 2056248) (lf 8523341883) (lf 8523341883)) (node (lf 6510338135) (lf 122057602613296) (lf 6510338135) (lf 6510338135)) (lf 3383707)) (node (node (lf 1318945) (lf 125358016593996) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 118756651761676) (lf 15638077641) (lf 15638077641)) (lf 128108474179749) (lf 3195205))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 124804099702798) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353741) (lf 8191075027137100775446) (lf 132506252353741) (lf 132506252353741)) (lf 7315497005)) (node (node (lf 3288473613) (lf 1035953267547095140) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 1022431475360464928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967257) (lf 122056528871456) (lf 8120967257) (lf 8120967257)) (lf 8523800663)) (node (node (lf 3959644171) (lf 126455917625396) (lf 3959644171) (lf 3959644171)) (node (lf 13624713411) (lf 1022438074846249028) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621479638) (lf 990910671452045368) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277077)) (node (node (lf 12013854883) (lf 9150621006130030886998) (lf 12013854883) (lf 12013854883)) (node (lf 14698504331) (lf 8117288046444081840142) (lf 14698504331) (lf 14698504331)) (lf 1044962122311188646) (lf 3342673))) (node (node (node (lf 1187975) (lf 12080701492) (lf 1187975) (lf 1187975)) (node (lf 11879669927) (lf 1022425976996937748) (lf 11879669927) (lf 11879669927)) (node (lf 5973368901) (lf 8117450180428713984022) (lf 5973368901) (lf 5973368901)) (lf 13577312605488510795824)) (node (node (lf 1543675923) (lf 16643981319) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 1022439172210409508) (lf 30239992635415) (lf 30239992635415)) (node (lf 9150593986187843141784) (lf 7231979450987862016036) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 66527500640313)) (node (node (lf 10805747853) (lf 1144037459110920246) (lf 10805747853) (lf 10805747853)) (node (lf 1630279) (lf 1044959922616074328) (lf 1630279) (lf 1630279)) (node (lf 123710025212121) (lf 114361960628286) (lf 123710025212121) (lf 123710025212121)) (lf 3260709)) (node (node (lf 8412526037914533249156) (lf 8486529217773582450784) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121510062301381) (lf 114358739402766) (lf 121510062301381) (lf 121510062301381)) (lf 108807751488355205487591464) (lf 3359067))) (node (node (node (lf 1812045835) (lf 12482723847) (lf 1812045835) (lf 1812045835)) (node (lf 1369155862660448272) (lf 1022424877619511318) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 52232775721031) (lf 90170288537626) (lf 52232775721031) (lf 52232775721031)) (lf 679987)) (node (node (lf 3556974613) (lf 117659287601196) (lf 3556974613) (lf 3556974613)) (node (lf 94905178124558541550665770) (lf 1022435874480783408) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 108862791794726) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2089211)) (node (node (lf 6375612439) (lf 8855464078357723643962) (lf 6375612439) (lf 6375612439)) (node (lf 5973286983) (lf 8191075021639542636556) (lf 5973286983) (lf 5973286983)) (node (lf 843875) (lf 122060286967896) (lf 843875) (lf 843875)) (lf 3178809)) (node (node (lf 3825541159) (lf 9372026979807314968678) (lf 3825541159) (lf 3825541159)) (node (lf 14966989003) (lf 87970862596116) (lf 14966989003) (lf 14966989003)) (lf 9150666052579048063176) (lf 3457381))))) (node (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 139654083887216) (lf 3825606697) (lf 3825606697)) (node (lf 14966939791) (lf 90169885884436) (lf 14966939791) (lf 14966939791)) (lf 9150666052578913616040)) (node (node (lf 10403029131) (lf 1026932874287022156) (lf 10403029131) (lf 10403029131)) (node (lf 1450129) (lf 1022438071759241238) (lf 1450129) (lf 1450129)) (node (lf 103367511432038939215151126) (lf 8191210137324945391642) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007251)) (node (node (lf 5838675991) (lf 126455380754476) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078634) (lf 16845766704) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321741) (lf 1044931877552980016) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902529086)) (node (node (lf 4228079639) (lf 136351925076026) (lf 4228079639) (lf 4228079639)) (node (lf 5973352521) (lf 91268860657676) (lf 5973352521) (lf 5973352521)) (lf 1859747) (lf 3359035))) (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (node (lf 1532075) (lf 1022439170599796748) (lf 1532075) (lf 1532075)) (node (lf 14027432137) (lf 118757188632596) (lf 14027432137) (lf 14027432137)) (lf 1859787)) (node (node (lf 1171471) (lf 14630821978) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 1022439171539320858) (lf 12148170915) (lf 12148170915)) (node (lf 8191327264458147414166) (lf 10737877024) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7852564533)) (node (node (lf 5972959257) (lf 9371927873127721943092) (lf 5972959257) (lf 5972959257)) (node (lf 17114325179) (lf 124809065988156) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 118753161871416) (lf 8523604055) (lf 8523604055)) (lf 3293449)) (node (node (lf 15100813465) (lf 131955086458956) (lf 15100813465) (lf 15100813465)) (node (lf 6107521091) (lf 5682272792713718054926) (lf 6107521091) (lf 6107521091)) (lf 8707908163813707907236) (lf 3227975))) (node (node (node (lf 1171591) (lf 3473791) (lf 1171591) (lf 1171591)) (node (lf 97318390292645) (lf 1044959917650018318) (lf 97318390292645) (lf 97318390292645)) (node (lf 8855446076609772716176) (lf 90170020102166) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 15906676909)) (node (node (lf 9731956877) (lf 15301927012) (lf 9731956877) (lf 9731956877)) (node (lf 99517749035156) (lf 15235022880) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622509769) (lf 90163980468260) (lf 123709622509769) (lf 123709622509769)) (lf 113039213253971785714155574)) (node (node (lf 12550627467) (lf 139650057355316) (lf 12550627467) (lf 12550627467)) (node (lf 6778593349) (lf 1022439174492110918) (lf 6778593349) (lf 6778593349)) (node (lf 53332690018337) (lf 15570108472) (lf 53332690018337) (lf 53332690018337)) (lf 3227927)) (node (node (lf 88253503491431971867082756) (lf 139652339056726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132727140365) (lf 91268994875406) (lf 51132727140365) (lf 51132727140365)) (lf 66527500755045) (lf 3490133))) (node (node (node (lf 1384581) (lf 123154362794038) (lf 1384581) (lf 1384581)) (node (lf 12819243151) (lf 1022439171136667668) (lf 12819243151) (lf 12819243151)) (node (lf 7852466245) (lf 108861718052886) (lf 7852466245) (lf 7852466245)) (lf 1085497268139327664)) (node (node (lf 10403094675) (lf 17046683655) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 124805710315558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 120957285662756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136905775456473)) (node (node (lf 990879889287708812) (lf 16107044918) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12027736550504451858438) (lf 1044959922884509788) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 123710025113761) (lf 8117459212916736180292) (lf 123710025113761) (lf 123710025113761)) (lf 3440941)) (node (node (lf 56628540137507) (lf 131956428636256) (lf 56628540137507) (lf 56628540137507)) (node (lf 130306155323533) (lf 127552879132686) (lf 130306155323533) (lf 130306155323533)) (lf 128108608659625) (lf 3539291)))) (node (node (node (node (lf 548899) (lf 3391851) (lf 548899) (lf 548899)) (node (lf 11879653543) (lf 1022401787203895308) (lf 11879653543) (lf 11879653543)) (node (lf 122059750981774) (lf 882786895388934164) (lf 122059750981774) (lf 122059750981774)) (lf 909411)) (node (node (lf 11476885643) (lf 13691314252) (lf 11476885643) (lf 11476885643)) (node (lf 16174686381) (lf 15234940950) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748119) (lf 120956614574106) (lf 119311441748119) (lf 119311441748119)) (lf 2023603)) (node (node (lf 963853893275631750) (lf 1008905279020384308) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 124808529051704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305037) (lf 104465416306736) (lf 15101305037) (lf 15101305037)) (lf 140204511772894)) (node (node (lf 6375858203) (lf 117661435084876) (lf 6375858203) (lf 6375858203)) (node (lf 14027399367) (lf 999876089398886412) (lf 14027399367) (lf 14027399367)) (lf 107598678076773038304280644) (lf 3506491))) (node (node (node (lf 172037) (lf 3408249) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 1022399588314824718) (lf 1417261) (lf 1417261)) (node (lf 15101206729) (lf 5903651740395191353366) (lf 15101206729) (lf 15101206729)) (lf 1126029664382959786)) (node (node (lf 1171595) (lf 1026943869403299936) (lf 1171595) (lf 1171595)) (node (lf 837768498751226002) (lf 1022408385615937568) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798001593970114710) (lf 104464342564896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443547829)) (node (node (lf 14563877015) (lf 8486529193584326639668) (lf 14563877015) (lf 14563877015)) (node (lf 12752126112) (lf 1859644) (lf 12752126112) (lf 12752126112)) (node (lf 15101321431) (lf 12751192120) (lf 15101321431) (lf 15101321431)) (lf 3260685)) (node (node (lf 15100813465) (lf 8265123247394833252438) (lf 15100813465) (lf 15100813465)) (node (lf 13758980291) (lf 8191029986742780477454) (lf 13758980291) (lf 13758980291)) (lf 108203214782563847118798918) (lf 3195211))) (node (node (node (lf 598023) (lf 11543085061) (lf 598023) (lf 598023)) (node (lf 130304007577741) (lf 1022401787740766228) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 82467399073814) (lf 6107619411) (lf 6107619411)) (lf 8523751535)) (node (node (lf 10805715085) (lf 15436144742) (lf 10805715085) (lf 10805715085)) (node (lf 1098977826827436180) (lf 124805576065060) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043033) (lf 972867685371543588) (lf 136903762043033) (lf 136903762043033)) (lf 17114783975)) (node (node (lf 981886983751221386) (lf 13690830902) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907840311491) (lf 1022438075651555408) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332555735073) (lf 13959299132) (lf 53332555735073) (lf 53332555735073)) (lf 3178785)) (node (node (lf 99517413499043) (lf 125358956118106) (lf 99517413499043) (lf 99517413499043)) (node (lf 100344827939109294114947084) (lf 972855590743670798) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129454243881) (lf 3490135))) (node (node (node (lf 1646737) (lf 1089590) (lf 1646737) (lf 1646737)) (node (lf 104465417191590) (lf 1022401787874983958) (lf 104465417191590) (lf 104465417191590)) (node (lf 12544200349672228290580) (lf 120956346138646) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 958547)) (node (node (lf 12013723795) (lf 98967589650476) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 1022438072832983078) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610379350171) (lf 8560081975002093977638) (lf 122610379350171) (lf 122610379350171)) (lf 136905708437720)) (node (node (lf 120957017686156) (lf 9150548933142830039098) (lf 120957017686156) (lf 120957017686156)) (node (lf 15503777987) (lf 15235530846) (lf 15503777987) (lf 15503777987)) (node (lf 123709622460577) (lf 122058944790596) (lf 123709622460577) (lf 123709622460577)) (lf 3309873)) (node (node (lf 10847144912192706764806) (lf 9371981942711529554020) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8707854109071898132676) (lf 82473304375316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905372803301) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 1022413881831981068) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192781) (lf 855765297222090772) (lf 62128917192781) (lf 62128917192781)) (lf 811051)) (node (node (lf 9887652990688889487364) (lf 1035945570965700694) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 1022408385213284378) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 7231862355198526914592) (lf 119311441649815) (lf 119311441649815)) (lf 1859763)) (node (node (lf 1677910037) (lf 7896044232040197341236) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 127558583386168) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 114361021104176) (lf 69825498701915) (lf 69825498701915)) (lf 3162371)) (node (node (lf 10551960982613844508694) (lf 8486529206778466173004) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14564270277) (lf 104463000387596) (lf 14564270277) (lf 14564270277)) (lf 130307766132901) (lf 3350935))) (node (node (node (lf 1220741) (lf 3506553) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 1022408384407977998) (lf 33538393350181) (lf 33538393350181)) (node (lf 16174948497) (lf 720658407778156566) (lf 16174948497) (lf 16174948497)) (lf 7584194605)) (node (node (lf 3288473615) (lf 15033171975) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286613) (lf 1022421579755667488) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401625) (lf 118757993938976) (lf 5973401625) (lf 5973401625)) (lf 8121147479)) (node (node (lf 1269787) (lf 9371972909123995729972) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 12751495230) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612375) (lf 13153894456) (lf 140202699612375) (lf 140202699612375)) (lf 3178773)) (node (node (lf 11208532131) (lf 9371954913417183887446) (lf 11208532131) (lf 11208532131)) (node (lf 1794251) (lf 8191048001141289992206) (lf 1794251) (lf 1794251)) (lf 135805189808295) (lf 3211601))) (node (node (node (lf 598041) (lf 1026919677798285319) (lf 598041) (lf 598041)) (node (lf 1062946280693907596) (lf 1022413882368851988) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569923) (lf 10066821142) (lf 14698569923) (lf 14698569923)) (lf 62129454063665)) (node (node (lf 14027071633) (lf 16107233392) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930775) (lf 1022431475628900388) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008925627905540248) (lf 990882084149493796) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2039929)) (node (node (lf 10403094669) (lf 1144031961552699446) (lf 10403094669) (lf 10403094669)) (node (lf 1026930679425286276) (lf 990910671921840216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 12986944728738600452128) (lf 15570108476) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178789)) (node (node (lf 125906229502117) (lf 136354072559706) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082829) (lf 104463134605326) (lf 114912724082829) (lf 114912724082829)) (lf 66527500738633) (lf 3277145))) (node (node (node (lf 7379454317793767374980) (lf 139646432886791) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 124804636540950) (lf 1450033) (lf 1450033)) (node (lf 12544308438262711091220) (lf 7010483408616565243930) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 974899)) (node (node (lf 7748434236364146507923) (lf 9371783753541599313964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308765289750265880) (lf 124806381404208) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029675162) (lf 11140562982) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1040507)) (node (node (lf 6375612443) (lf 119859250413626) (lf 6375612443) (lf 6375612443)) (node (lf 1646665) (lf 81373255860236) (lf 1646665) (lf 1646665)) (node (lf 1013431976446263456) (lf 120960238452816) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359031)) (node (node (lf 1384489) (lf 9372063007504822370404) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 720657308266528788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136904835899561) (lf 3375461)))) (node (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 1417387) (lf 1022425976460066828) (lf 1417387) (lf 1417387)) (node (lf 12396644407632368042000) (lf 104463537258516) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1941731)) (node (node (lf 11610988683) (lf 14362386518) (lf 11610988683) (lf 11610988683)) (node (lf 3959873587) (lf 1022425977399590938) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 8191147090228696973344) (lf 122609976533143) (lf 122609976533143)) (lf 8121131109)) (node (node (lf 2214797333) (lf 9371783757939645825076) (lf 2214797333) (lf 2214797333)) (node (lf 8523341879) (lf 124807320944700) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 127555160834096) (lf 8523620447) (lf 8523620447)) (lf 3178761)) (node (node (lf 6509830169) (lf 8855473095452583051340) (lf 6509830169) (lf 6509830169)) (node (lf 15638143177) (lf 120955675049996) (lf 15638143177) (lf 15638143177)) (lf 130307497435301) (lf 3260741))) (node (node (node (lf 122887) (lf 3359103) (lf 122887) (lf 122887)) (node (lf 59927477723173) (lf 1022425976594284558) (lf 59927477723173) (lf 59927477723173)) (node (lf 123709085556881) (lf 87970996813846) (lf 123709085556881) (lf 123709085556881)) (lf 16175177957)) (node (node (lf 5435957261) (lf 1035953267681312868) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337364) (lf 1022435873407041568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288921) (lf 127554087092256) (lf 6510288921) (lf 6510288921)) (lf 8523800631)) (node (node (lf 6107389979) (lf 9371981916323250487348) (lf 6107389979) (lf 6107389979)) (node (lf 14161584323) (lf 15235317828) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 999917870841004088) (lf 1843297) (lf 1843297)) (lf 3293461)) (node (node (lf 8338730055520019054755) (lf 126458199326806) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 8191075022739054264334) (lf 1679437) (lf 1679437)) (lf 9076843046387410583718) (lf 3375445))) (node (node (node (lf 1253511) (lf 1144013269854748677) (lf 1253511) (lf 1253511)) (node (lf 12819243179) (lf 1022431474555158548) (lf 12819243179) (lf 12819243179)) (node (lf 5973368853) (lf 8191237156723686408214) (lf 5973368853) (lf 5973368853)) (lf 132507057660081)) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 1044959919126413348) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454455960) (lf 8117423166527531106340) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 13872496543863466164312)) (node (node (lf 14832378005) (lf 1035953265466703926) (lf 14832378005) (lf 14832378005)) (node (lf 56630687899719) (lf 14496325720) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025212113) (lf 118760007204926) (lf 123710025212113) (lf 123710025212113)) (lf 3309861)) (node (node (lf 8412526040113556504708) (lf 8855464099248444571744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306155323589) (lf 118756785979406) (lf 130306155323589) (lf 130306155323589)) (lf 108807751488355205353373736) (lf 3391835))) (node (node (node (lf 2885787659) (lf 12483354682) (lf 2885787659) (lf 2885787659)) (node (lf 11216124826914660876304) (lf 1022425977131155478) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232775720983) (lf 91269800181786) (lf 52232775720983) (lf 52232775720983)) (lf 111830139851395718072385586)) (node (node (lf 10182836929063844724740) (lf 119858310889516) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178115550791936065562) (lf 1022438073504071728) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810525) (lf 118758396592166) (lf 1810525) (lf 1810525)) (lf 2056411)) (node (node (lf 4228128783) (lf 125356808634426) (lf 4228128783) (lf 4228128783)) (node (lf 7047028807) (lf 87970325725196) (lf 7047028807) (lf 7047028807)) (node (lf 811075) (lf 127557845188696) (lf 811075) (lf 811075)) (lf 3211577)) (node (node (lf 7046766631) (lf 136354877866086) (lf 7046766631) (lf 7046766631)) (node (lf 14027415695) (lf 738671706507608084) (lf 14027415695) (lf 14027415695)) (lf 9150666052579048063144) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p26761 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xec1ad43098e020c22185c70106150c36380830c8b4f16042d345ab8b0216aa00dc0390035168e31f85a29b231bfc7124b858076364238bc23b046e2e12008c717002131fe63f8c9d02e62f1a747c4b918d53a36314822d04561a6c745c45308aa00aa744ccab1a9e15446a84e878c52189c0498df89d0b05bc0b48087014916c632885b09d071a1434586ea9caf011c72b4e818df21bec4bb4e7f8d5617bc3754e7d8c7607141204e7b8a3e14944e54e798df21bdc4ed4e318d9a160c2f48e308deb1aec35e89be8de71bcc34086f49cef04bc3774e75899e12aa739c3ad081d39c626784a6994b32645fd82b91949006e030801b03b939be21586689cdb04846f34e6b8d0e123c3774e698d921c423bac7750ed320743b44e5b99b6306c15c8d2c9c5f00d401d843d07f136de01b803914b62b4415c8b08900310cc334478789de053a358c6b10bd223342e1803b0b46231401b80391cb621441448dbf11ca39ac6db86510d761bdc31d857b0d4e16443fb88410f0e200473485b103c609bc10c822710f60a6c1888e2e9cd700dc01c81c51b6d39a6190886f10f6086c1888dee9ccf00dc01c82c68ffb0af43fe881d0ee9396e01a80391bd70a0c10f82549b6f0b1c42d4dab9b6e19fa671c1f915e122d672d805a913f016c72d809c8d6300ec2d188c500721994331842b111a0d24671803b0b46231435886ad10b607141478850907f10cc33146b18d62239436486ec8d63198c20a8433085622d44468deb0d621b2c36688cd113e194428d8705107e21043f585071b5537ae01d85a3118a198c20a843308561bac6f5806500d2135a6f5ce67111a18e445a86f70a0e0d2473488a7074a37dc6f583ca9cd300ec29a8d6e9ccf147c45a4e658d9a13243754e63851219922d1c5810d5617bc2d14e61903a1ff272fc6510b5d1c8e414872300b539762118e419c82016a721c2890cd1371e02d8e43038d1d0e41c8742904320f4410867e8e7320ec39c472b8e56371c13f4e5b9c9a1c8272cc7530345395e02582709cab39542808505132939564e585071325394e097810c888b111403b4e518d761b0c4b5477b90661dea727c6a7104720cc411867e8fab20a43ea473590721cd23dbc7b71c9b20ec3954e4b826a035403b4e49808e01342064e4781ae01da722c7bf08e1390e3ac87209c831c8c41487b885230a4403b475b90521d6a066c0cd00ed0a4e14a829300ed38fe15682ab1bfd1e6637c829f027e369c27387918f221e643f34e3d8dfa1b3c3884dad8df60c6c3f947dd9b5a1f72174c6c505d10c1e18387108f9b20cc3e64e3b86920f2a71cc0d900ed38de3cc87909c6b0a041374807903a201a6f7c6fb063637ba719c6fb053e0c6417e4e3186e616e2717c31d05f938b6227851509c938ae37d813f0a3213a2714c14b1c29389e35d86510e093896313869509f50ba608482e89c4710ac2064e21875a0fba6c5c39900ed361e3808d87061a362c15582ad1c051c96392805a9b0f1c04316822b045a361a70fc7530f0320a43c047858fd21e1270ec44f090d386e2da8602860f1a3c18348118c9e1c1230ec8110c3938661db862e9c2f1b443874e018e021a6415582ad1c0213f270ac701044e0c841854e13844e18ba708c4290ae1381e70387cc9c1f1c041138327060e1a3c38a4e0d8c92028c12b4e0b90821f72385c6f70e1538260848c588fe71afc384471b8e361fca6f2c05b1bca0be226cc0ed022513562598486895b135403984d8894f12b434684a69c0f20cc4224d9387720ed401547078dee1aec32887068b6715f42d9480d8b060dcc36985c08e3b1c74406861c9b1b16043448d931b8208442d247e58fca36346dd4e058e361f923efc83d0fbd380e1de8e00829b02440a68e01877600aa6ffc3b3075e00aa6fec7050e331c643ef4dfb900a21126fcc5850b0e00aa3d9c81d0f6520566c788149bef113428284e49beb193c6f9c6f70e0d201641988049be3028c12c4def853e0bf26f6c44b09091c1637b87049bd71f7442087b09bd303940824de785ee016c6f2c7830e4b204c39242d1807208340db81dc858f0b1c34482d09bc7114427b40e981d603a434d4de1854a0c1a6efc68f0d3212926eec48b09261a6a6edc0f509e2116a6e2c5b5072637126ecc1b703b6076435782ca9baf06dc0ed4dd59ba218bc37f814e9ba7083c10682529ba31c04111862e9b9f0eb43174dc5809637126e6c20705e5000600480010406071a6e5c4f30c5d37261d8862e9b8f20ec3b54dc583ea00a41ba4dc3809a0e4c03b475990761d626e0c20d009606dc0fa47a390721e8a6dfc6fd0d9236f221cc43900ed36f619287109b771bdc35f831f0e1936e61ce80769b6f208c419878a9b3f1bfc2958d9e9b6b112c25984849b6721043c34db18dee0a7c35f83011b361c1a6d7cda50aa536b642087ea8e331c6442145ff8bfe13f26ccc57b0d4e18ec6cc4dab8966154a6d4c5810b45369e09f83009b4b363c3f54da3869e00aa0e9c1a503a601da6d0c6ff08a214d46cfc3b709e9367637f84510a6a0edc27e4d9b90861e2641e87889b3307142c94d978e020c1a6cac2ed0dc5203e30e8843107a203a6c9c2ab03e9364619d838d0d560d5a6c7c841107d363638d88489b1713ec34c830c9b13141c2364d8789f617fe22b8459005517f62fe80750bfd) (q (ReplayFast.packedGroup 6 0xcba796c6cd11a93cae29982f09e530424792c4b5090d25d625a846c91ab1ab437748d1854a0c32178c9751cf214f44b389d5140e0c7c35f8f25140a1fcc42288490fd21c6c4f389d511a2235427f8511077e12f474d86a105e21b8a792c9671e4a281a793c7e71c0a38dc42488310c2636ea792c8d711a613fc2268ebf12863c744c287e5827e1e6427386130fc93afe22686bf05321aa47908ebf09c93c8e0eb85a49d7f184430a8ebf1b753c8635f87e11c0a208c424860f1b753c7e36985ba85e30bc436f46c38afa1b0c4114f1d8e021b3435682a51d1a0b2c0ac830c9e370a941844f1986320a7c78ac13f0602186c7154de1844e3782210c7e90dc50bc62aa82ef05e210824e9c0a30c92087c140825692eb0c9478a897493930a7c17449759392259c73489d3097a36f436884ad1abe0c6418389749e2f01d403884de9e2b1be41928e3d09fe259c78a829f027e27ec6df844d0afa1b0c50284e70d423af278ac325060e2612766cecd090d3c4e08180769e23042436284d58896135270ec1091c3910860d0838908413c3e35682ca9e1b18b412b4f0b82121b142598e1c9e1304bc0884f078d021c42183c227060d3c16368871480d701ac2234f03854a0b2a780c3b709e93bfe07c81649dfb04b40864efb8e721c8277cc1d70c8e16aa77bc06b09bd3bd632283569de70ec47724ef184360a6c17f4eef8dc61fa43c54eed8762143427d4e41854a1a6a210ce4108413bae09b8e149d330ec474c4edf8d963b7a774c37308153b9e19f83529d5f0c847574ee58c92028c1fa4e079c0e121a771cd8f09ca184438247c5869218e4352844b08da1f143df8e610f92163c2428ee18b860d742dc4edf8bc616e276ece0509cd3b6e0a5830c9db3170c25886de9daf052c6c34ed58d96178c3764ed382e2121a768c63909661a942258507069211b41e58ecf8f661f12766c7cf0cfd3b2e1cf85b89d9337ac2534ec788d230aa762c1ad0aed1e5e3cb805a9d8706b42bc43518c8a0d446d44ec18dee0c7414d870d1d7f20844214ebd9c0a19fa6fbc3491bed3aee25a86e29d7312f43714eb78d3e171c3704eb584460c32759c76f0e4d09f6393876f04f93ac62e3883d8c7220f26fbc5051bee202a757c2271b2d3ab628683ee9b130d24259844b0d4a3622755c10b0e861c7a6d8c6cd00e2133c3798db10ddd3aa6143828500ed207628183a510393a9e19287129d4b1f742aa4ea38b1e3a862368e9f8f8e1ffa749c3b71d253a7642187df10153a6e25e85010aa53a6628484f49d2f1b2474ac5330e1d3a4e28584f49d232f040bd8bb09ceb1b4429d870e9cd7081c6f34e5f84260782716c2170c010a36146828b00ed37de23687c30fc137c6013810c9bd703b40864ddb8d4212f436f427f8e4e1dbc13f4dd98a52114427a4db18d5618026d3c2170c09363667f85ad1ae1227e19d837490833814272483d8692163a41dc4b50dbd202e1d2880a907300b444f479986321e622ffc6ff0bfd20ce01c8dd8860f1bf418348318df6369a415c31b1b6116c62be85b090531a3473548278afa397a412c6431bd5207e3668e74903b1be4716481b80963632409c6491be11fce37b87f290171be46fb47f98916376a2c7c57b0b1d03fe01780fe8b5f15f42d741c9806207220e3c031038d0d2e019834a813700b404d4097805a025a04cc02d01310276016809c8217010408540a9807e02a20f5c04303d507b602181ec83d3010c0f441cb8062072a0f7c04303dd0d8e022836286cb01141b24361808a0d821b3c04506cd1c2637b87088f8320f43e047f5907a1fe2394c8410e511f2642087c88eef21043bb479f90261e7a3aec8130eb91cbe409872e8edb204c3b647bb90261eea3d4c8130f511d1e41487468e7720a439d47a790521e9a19cc7f506711f3e3fa87ce8f8f1fd43e347b58fea1ed23a6c7f50e99187640e861c8ff7207440d47e9906620c23b9c8330ee51f0e41987c28f4320cc3fd47978f2e1e823edc7970fb51ef63cb87bc8f5b1e5c3d646c78fd21b1a3d7c7e910151dbe3f4876e8ec71fa43b1475f8fd21d7a1d5c83b07551e7641d879c8f2720ec3c94011907200423b0c8390ec11b1e41586c68cff209c33f479b904a19fa394c81f0cfd0eae3d783aa86731e6c19c405b8e52016a393c72700b51c86390805a8e3f1c7c02d4e73869218e435283d1012a09640e0859285fb1bec17e43018df60c0217fc6fb05fd1c3637b870c89d31be427444ed8df213b2272c6f909c9139e37c84e689d71be427545918af616422c9c57b0b25394e0248e529cd31bf47344e6f885639ca717c6411cdd38963208e2e9c2f1bf470b4de9806e37a226cc04909b1378e37f8de29bc31c046f04dd7841a375a6e2c2111b8936f637e8dbc83eb012c0fa4375809a0dd2388c6fd0e211c4e37e87128e1f1bf438747158dfa1c520edc03903b513e637f84f889ef1bfc27b430f8e020c3a27ec6ff09f913d637f84f489f71bfc27d41bf8b0e06fa1a0c585068117062c185c0821f012408741138092044a088c0490221029601a80a4820b00dc082410d809204322d2c5810b4916a62c085a88b7f160c2df45bd8b0616f22ddc5830b7516e62c185b883b300e40ec41e1807207820eec03903b9077e01c81de86ab00ec1aa435380760d4a1acc03b06b10d5e01d835686b7) (ReplayFast.packedGroup 6 0xe5406983e1088d386e0698fa09b8b3acc13d4b4785a209ba544ce571bf1230e5a38b5b09022a22456c0e7010e37e242cc149028a00aa2dbc64f0d6637ca2d0c6af1e451276020849d176116661c884da893b12740228bdb0b6e125c5ef8859115a2e944618bd9170a0cec44986af0b3216845f348c3915a2e940228bdb0b6e125c2348bde915b21640228bdb0b6e125c5ef849d00862f1c6f482c50d5a1abc5e28bcd11262f644568be70422386a456c6dd0b1a230a449c33b06ad21660228bdb0b6e125c5ef849f17ca12740218bc706d60e4c1c7838d1b822f9c5ee8bd9178a15142c6846908c62e945f18de902be1abc2bb88ac8b6f16dc03981108b6f16dc5ef804517b6010c5e38dc517ce044c24e802701ca2e9444985a10d5e0d5c42b45a1893a2f3436e885908d20ae45ec8bc50b420d5a449c04517b62e1442bc46917b116de0228bdb00862f1c6e28be7093a04bc1c8810f09b603943568b850d562e945ec8bcd05a22f1415c858d10ad12760218bc7008a2f6c5258a49093a04bc24b8391021e009c7da85b706e912760218bc7008a2f6c5258a4911261274251869b1f6a06f480d81f500e2043280dc04506e62f6a449c043178e01145ed88930b6e29245258fb50225224e5ef8043178e01145ed889f17b2406c6e08dc5178a16a45f3858d112612d4461501b9b8a1bca2dac5b50b6e1baa6f4c12b1bd140660db81d8a02f083c10b85be9efb113c7be5015855608ac6cb4fc78b5608546d44d0b8c8a0d3c2d54cd98d3e3f1a5c9cb9319b208e4685501381a203641f94d87829614346c350118cbe18ba700c6991c0117fe316822b045a17fa210c4211089403e2bb81af0362403c2fc86f2a01f01dc2fd86f29fbb0d247ee500d851e1992805c6bf1be540261d6842b1dd1401e1d884f4a00b17a43315003905a1b8a7ffcfff0de613442699001852619aa7ffc5630de53ff6320843d0cc53fee096810e9ff30a6436287289fcf3f9c32c4e0189fa0ef47004ff788a212927fac3730da6129272cc7231cb13fce2e886de9b9f160c6e74ff19ade3b1c6be4fef9c6e212c6f94fed8a52378a7f5c5291d310a8615080108ed702f413d80971c9a1daa7f4cfc50dbd117e6f9861305f90afe3b987e910460afc22f86e29fcf1fa440c4fe58da616e27f1c5e10cc53f8673087e29fbf3f6c1e84fdd8b1e0f2c7edc7b50ffd3f6610a81e09faf0e641ad4fd585321ca27e9c5e30de13f463e687ef0aa519b6336866f0d3a1f3424384b10ddd3f3e3278635082e19627e6c21b05f93ee632786b30ba23ee46f94e21885238827e5c68f05913efe7df88469f9314a425241d783ae191c12948178fea205a7bfcf7f10893f1e2e8858e9f8b1fd44174fc3855204041654fc18b8a163a7dfc7fb0cb53ef634686f09f7720543824f238c8e3c8a7dcc8150cb13ede481850111fd1ac62fd86b100ed071e15c81c69f6b03c4077869a9e4f0eb479347a78e5a1e9c1b04fb38c023cf430343f987f2188c1f84fb1855608ac1864faf81fe0bcc3c2873e83d716b40f547b98f72107a7d6c35706a619146e74fab8ec207a27d4c59507be0d527d3c6250c5a0fd27d2c5511af93e8e06c84469b1b36346bf4fa187ca111a006c00d03d13bce2868ef29e4f19247934d858cae36127cfc37f0e453e760848f6b18d53e6e311862d04a53e661eb83e70c5d3e5e0958f9581ca04327c9c2030062010408d87249f03031c7c0475f8b3a0d5a079c0f30d351cc62b484d680b3015c02a8059038e1d7c39f87311f2303fc00380969f1f06e40ed4f8d87ba0d4a7c5c0f102253e263af873e9f0f0cec44f85e306ad02a603d80a88ce719cc33d8df31b360bf27c2c21303b9362e01d8d8a9f0716741ad4f81810a0292772c50f1dc93dfe3f486e09efb1adc25c851509093dee394882c9ef30e1c5a94aed96862bb42d68b5c9eef143429e4dfb8d761c1c6fd8826913f0e3444f4f758fd221127b9c1b3038d3dc612581da9edf1c2c6d2855685e30bc42778e149edb170c3794f6b825a04423a2c0ff0e721d125ddc18517753da614c86c29ecf1c6c2aa4f6586463d827b1c44b1e513d86184868f0e213d7e31c8e089ebb1cbc39e4901874a0f423dbc92913be071448043278d661c22183c327060d026e05f84250f6e026a7adc0ed021d3d6633a861109c93d5e14c82e69eab04241734f4b8fce381471b88491e953d4e36983730b713d460e286a70b213d3e18f87f29e9b04fc7a5c31d0e161c24309867706013d2610f82569e8f087c1394f27843e18ba75fc13f05fd383e0e282bc9c130d242c946718ce20b9a178c4ff12ce2754707898506320a7c09f82f1140e321c274861b0c2220c46cd8dba990f0a7c18c8f2685e327547078985027e259c18c82f1064a1c3c64386d109b238244e04e0f85e227544b38e0f140e1be427f8f351d7e250a7a2c6d30d353d0e21483ad1dd13d063228f3f8d5e36a279dc61509c93cce22684e69e0b0c8c7824f2b810a00aa178c4ff12ce0bc47958e791e66275450389c1063e1afc084844f1e761f84702877b0f9a21242448dbb06ba184c328879913f6261479a894305323c8417486a303c6281479ec6cb0b813cee22784ff09ca0e9428789a69e73194436188451b753b563558ed49e6f1b2c46a4f3586423782799c52f05e13cc61908f2f8502))) (q (q (ReplayFast.packedGroup 6 0x368c2d250a1a142016a891c6ab0bc63b7c2d285a9071a0cec32283529d771adc75d5121826604121b8c04d06e200aa765c4db0b323b2a4f7c5cb13dd34f669e8c1308d234ca88fcddf1ca612ba88ec6050b49446e7e38075073207642d25119905e445e37c844d1041368e0e88da29f8f16ac7e381d8a22b0a3c889c6430cd14446670823d172d3f2e3408fcaa21f39843fd8591046e196a886c11102560b2a885c1090a4631ca701c6990552380c27e44f7a216216427b84f908b20ef4015510b88ae0eec27a51098762028c32483f6887f0a9475a4439887e10e2883c3bb077a2164015810102d1440e881869909e944161638f9b04a2055c27d510389f213d434384570592073c42c51018c86088c12950ff9efe16da7dfc64f0c6616dc2e88fbea1fb087c321862e9fd711447f550fb8c761a9c2e890f91f8a3d42222c44308893f3614d83111f9943e617686b90dc11ac62fc86b0901f1bdc4074003808a000a7d7c1211f5d3ca63628f289e431bdc7904f398dee3ce2746c7011d193fbe35f8feea1b30e2c86c46738c1e19ca7b1c6c51ec51f9629287e49bef1a946fb4db180e636c2419c20d106543d614f90f4a017193c8054e478092391a834c12120d10d8e1c28362a08b07e482241eb83fe07aa0e3c203038d3e1e1cc8f8685e3144c1784eb78a3e3d3a643c525190d15fe35a8eb6867315fc19c50db842a436a7d4c39d1f51167e1ca859ea0ef04ac83b5073873241ca7b9c1f91ee533663198cd8a093187c8244fe38c7e3f8a054c0b301513dc61098f708b631aec2d848278d76209a3fcc33f0ff1127601f849c91270e3444950f7872e408238ac6cf0e293be63578ef89baf00e46eb4fef86363fbc6f750f584360c6c17e480f8afa203c38350cd8552433271fcdff1c7e050c18650f385063d22878c3b10a1a13e2877d0830b7143b63c882fe8e331c6438650eb873e137a874c21303b1439e1a990ad06ad43961c380c50e3d438e1cd84daa1c3010408e8722a1bf076479f81daa1bb1aac2d24f8387323e0a86dc59d03b9436610590d782521c8a86ac6430ccd434e72690aea1a304d406b8d8a9b731b342574091842e36e2047c091011e18ba1fdc3fb0c5d433e06b8446a19b0a9c015459f87be167c1aa50cb8052076a864c3ad0c8218ba723c12d1c8d39063808e409ba33ad46e890c7828e050c6fc50c58c820eb41308e6ea1871a1c34686ee9053129c366882909491c762be864d0e394306299895aa17f212c38550bd85020caa85dc5e90de542de09690b7021e116427a4ef59dea0fd21f8c3f107ea19144494fc18c663f0285cc8111b4a156285bc12d0937126c7ad84faa16b0a2413950b38e4a1f5c26250a5817e429207ace4d0da103ce07a80f2a15f01ec85750b18d9a137a857c0b3013142b632285a4a1570cd483d50a9872201da853c0451cb1429603e809921471ccc850c7bd083d427e3d6805aa13b0efc04c509b80fa41fa84cc391026a12442b284d6a12f1cb404c83bf06a5425603e80bf116a41fa849c2b905f1424639f878505f1422e2b5813509bd096e1cf908a84a30944312825aa11f15a426f508d8f460d82845c13520dd422619a8360a10f0e641ab508587260dd2841c33b071a0d4a840c39709ad41fe05f83c5013141f61e380988da301f404c453b8da214ec38a507b86f60d8283cc5ef0c7e199283bc0e5021d3e7e0228f9e802b005400c8076855f06ec15740138026005c03b4f919c9a3e42045c33d06a90226044808b0c5d41d624a9070a0e716741aa475f87321d7a80cc20d20310d8e19a85ad06c541c60978f5aa0df00d40678076a0db0ffc317506b867e0d6241fc63f107d0986130862e87af034c1eb808b014941a606f82b901fd419e0978495021d4196393878505e5418e01481dc8937126c078810ea0c303b472947a9876e13ea0e4c1f903660722001c7a90e4a000c1b04db981b236e282fc03307061c927c6c3951f19417652a85ad14b9416e2408a8aa0b31fd4401505796ba151c5b65055811a37e2829caa30aa22a82824c629209141462a88b10a09f296c5678b0905762962826c0b51481412e6c78708a09309647c28256a08f195c55e409d878a02fc04e503d856e048407f49a58736137a499c58312660d244d289a18b8a2682499c5d10b8e0d244cf49318b02160c497c92f1266172c4984ce3a07a338c56f504585763dca6e9cdd303e9410e01c803504b1410639286dd0f060be281fc07d012d3e162c085871f09250609984de9277250449d4a5ba07e296c15a8a52a07f0adc15c8ad0a07b08140ff8aca9b8f06cc6e3503b8176030c51050398e461c843968f918e723e4281bc3eb06b140d65a9855116b940ce021803f146d40c68188b0303f62bc2818c20903fe2b8a80ec39120393ee67dc8abf1586151455e4fb99f722d342a38b509f7315442a48b5a93c729842a88a5e93bf18cc7dc49418b8a25024eec9df13ba17444f149df8b8e172c4ef502f9b661dc255cc58d157140b6345869509561004254502b96e22d8436e8b1aa05340a42a8854f16b140a65a7854d1699409e30d84eaa04b16042c3821503b93a8e31c83491d45408e59f846916c140862c0858506ad407e3d78726a03b160c2c2849106e9406e5b08b550aa22b1a7d0c3dd072a0d52791c2db14e122b601b88ac9d67) (ReplayFast.packedGroup 6 0x2541e746178d661a848f3445f88a23d1215fc2ed06360a7c35986fb08be185c15f509fa13e41ea8f6c31b053e13d427d8513026e47b438451fb88ba16da7f7c21b1fdd47e610d83111fdd47de2938f6289c7256c271831912f147562be91d492970c7c4a551d58b96465a271c4e312f142f67ea900289c7138c85e91d48bc318fc2f050bda3d627ac8de90bd120546f64ad91bd23eb3a044f251bd8ca246f28f5c5391d4d46f610d9009a37a20aa740c4510a6a47ac6ce4df39b8209ba59bc21f03ad138e27189788ce7183c38644e392b61ae48fa8e810d422cdc4e59117108647dc4f586731b5a16dc6f989e513ce184c80484e30a2235828fbc53b23ab1b5c4da84ad23a947d64ad829f12f1409e8138300a3e736b438288450c1e208a804c9eb0a26148480489b489c7113488b882310861e2c6d684e3060147c628991e4a3df086c4184fe98ba23fa466c51b18d42478c59b91b09d631a8475851ed9b360c028f5c6d306e63fd48f4d061095d479e29291e586320a7c37d844d027e4514276861b0c2a36ac418514586320a7c09f9144a3c71acc4084f3b851238ba382c6f90e0a211479d8842a32f1a842259196a30b160c2fe8b70a2f71fa43e186a108ee45ec36f515f8e521efc4169184a05f0a6c10d81c505fe40bc1605127863a3f32769c5271da50bf618e82fd1f9a183c6d542fd863a149c17e88430e193916350844b096a1ca47224fdf90461f84272445d8ba215ec35986f70d42211c4228e610fd211744114e9f8c6a0e9422691271d3e3f7c09b915ea3c336cc3fb45e18bc219928efc6ff0c8211628a6c64705a13d2e37b89cb1cf6113409f8f4b0e1213b48a68844a3bb11348db51db9b4205546ce51d98a1a3682803c50d200d475e31f8da8a3ab12d46af43bd82920ef427e4ed99ea63b647fa51d38c86095a770c4ff1b4116ce32885b2890b1adc25a844b0f9a1fa42428ee1107544262869108a3a3040c16351cf9b663afa88ec16902de021c0a7511b83b2446c88e51cd8d0a16046eb82c8a39721143f951c99aa2355c36e8d2ca38f12d42938d7ca38b00ec01b8c10a3870e5420551c18c5a13ea8dfc14b1b390b3e01c8037059d46f609b8d9ca3770d2435087a10f86382441e81c10dba0b1c07c8476901f194440751b99d3a1c226fecdfd101543be2f090ef1b5146de09f85251e96139a4d7c527135d46d66148d7b08d235b279dc8230fbe3cea8d9c42b0ccd0bf637d878905f9115e6c8845709f545262e88cd908c61b7a22fc78b108a117a339c7072292210a30bc6170ce546c688b8842a35f2f4c0c08caaa35b35446a58469183546ae1cb84dea18b431471751a98c8200ec01a919ea34f023c0a751a58dfa384a8d1c5390e1d14de29b8e16a2c735545e9819318ad0bf617e882088b30ec42868eed1b22115e22b845922c618ba8d0c7911e65467e215919d875a0fca6e8c21f1c19204e15282231ba2204c0e78e3ea3370e541ad5199827e34f2752c5011d4a3cca7eac6b91fa9465e35b8f7b107546561cb835a9bbb377425645ab807600e42d55193820605923eec7dd101546462e18f52a31f09440b182c69bef11346fb518d88b23bb28a3c44b228d3c962258f24a317052c11388d0a3131ecc1e54ee587623b928c3c6df08c6163a8c2c83b230745ec23651818c4e1a6a8bfc6cd0d5a0a9474688d09c070a9c701514b8a16459233dc44b22950bf630b867b05f945f61db84f89f7b1a1c7de4f558d8a3d528bdc5c3068636a28bcc6cb0b7145861a49160a2ef1a2434786f0a2eb15c40b484b122b545ce32290dc88bb1b7c22e8cd8a2e3012c02685c0a2df04dc27342bf8d720a6415f516d9a7a05dc405516b8a16052c7f6516981be03fa8b3c02f006611d2370c5cb0d6a1b828a5c57d229545961db852b09f1458e11482250055205e3528635102e20f28b0c4751202457e07c915d812a0592789cf13058d456e07c8470a2b318ec2c7515782020b1a7edcfdb120144662bd91188cff11b43e3867e906720cc163515588a21a6a480c50512013f1e014834f1f8d20ee350883a9d771a8475d51498d4245228a9c34919b120ee35b883aa2a301cc03886069fbf0d247ef8cd89d3f1a841a48cd91d3e11d2876d0ed1a79453e3c584eb229b1854411514b8d82208a8a4c57d0d6a445a8a3c4b508e1451637d87e10fce208c71b861706010afe35082bea2870e5c1a94d3d8a0a44b261dc1a702063802608cc3b182234f21f8c3f9071a0fc28a0c039006a0942792c6b71e4944fe1cc8352a27b18d4319899ca277009c0a7513981e6053a89bc1f31e3d37263208dc899f7141467d4d3181a2029261dcd3d08ca11ac6984bbd977a30ec0c98cb89823303c2318c109c03143c051816e8bff17fc700830c9b471abc6d15135940a44ce4f885c713f544c62e889fe87db1a3427e43db87b60fb43174cfb8d4a0d2467d912d889a44b2897c6cd095139ce73087b31ce544b61d284eaa2570b9c3bb882ca24f14148934817902e196a75ec7290fed33ee7f0859285bb1134352857b0692141416e4c5d821a040c16542e1867a0d6216ec3a518ba33ec27582e105ba3af2894c39706ad449e35286330ba211341a483a5224e163a688c5051a21449e7f084eaa24b178c654c6cb0b7531560b780d11d092f465e88ca902f231526d1c6451b52)) (q (ReplayFast.packedGroup 6 0x47ea0ebc6a103ad185e30d861683af093490381d705da093435c88450fd23ae20ebc21f1b2a1bfc88d89d31b2a093437081d7240e15ec4e98d95049a1ae414f86fb108a1fa44118f190c72435628391ba9e3312f422586df131e171c6d6ce811345075e12681d7097a141c90382810d72211442487e90e361b7c2e1851f0aa6105420b90d513e11b86140821f0dfe093418d893512421b844a1864304a6070428f8dad1c32211c2c18e61127a171c9114d958d4236520ebc21f13a60a044ce81d712413656126853f247e48d459b9241049a1ae442288430fd21f7c3c48f191b2948d69209235139e274c4c99241049a14fc91f847b8c7215ec126831b0d720a7c37d88450ef61fa4411847b2376249223dc6b905da43e417382e50dc615fc2e1847b03c6274478f89b0a46b48d4126524193a6093429f8e54a47f39ec6d64f199e3209326cac4bd1b2a249291ec3ad07ed46ee3f491baa4770edc27e52398dfe386230bc3a323d9093630b82fb049948de3ef8e2b874a140c71550db8d3e0c6c2db88430f12211c327863721b548d628b8dad10861f7c3c48f189c131ae435091f2857f0d2431c869f0d720bb415f86e3106a20bc73087c11c120aec23b51bb897a46ec371523384ee4862918c6a321f148be37d821b0c6e18728f9c29f0df6140428b844d23e5436e86d90f49fe71a7c7f951cba3fa12f435086b90dae0a7c37d84790a36112c25691cb1b5948b6276861b106148ae1cf8ffc9d3b3a74386522991fe3f344925227821223f2912c1091361488e34f86390b21488610f8252a41f12e42a952078a3e36b28fbc5271361440e71b884b0f1e381422785210e1a18442764f9b887a47da4efc62d04e11b8620b89de8ce70dcc25745998a16438c903806500be16647cd91028b3301940818c54849b1b848fe8599049a483c8fe81ad0a160c6c35c86a10ce616dc42287e9243e0bb437184b10a5615ca90fd17512454876203862e8b331b848fe824d0b31481e2848e9921c615cc3438699240d484e0d6832c8b7f112c4dd4599a4320a04144827706361b5c339864f0b6e4814423821b0c6e1da43fd882b0cb6197409b85c30b96105428581ad02d605a42bc80950206166412181c11f960cb413185bf22ea26fa8fbc6411c8519ce18d829f0dee1ae435089c10a4e112c8fb87cb0f9a19ca871c57321c615d2902d17511f9093690286e0848f091c126862e9caf087c8a086431c86398c1298e572425486e32d865921ca1b7a370c6e112ed48660d68330a42708542224c5d8662098c19646e1a3fa3174370514f81ce4482370c31b0d42249417686e1229e484c4ea521791fe48561479214a29f16dc7ba914e8dc3249437089d50d420bb4909c289242623fc90ac6431001484e18d829f1f9a0c443c58773057a07144e7863f100131768fe8c5d241e2752908c50f087a15d2907c1ad24170a241984c5da3fa0c6c14f91fb0d42273c62e9106a29f26c48a78924a20f45d44d846e1863616dc42287e90d42249417690f90dc2377e2e1920a98bb1abc18d85b7108a1fa435c8fc3241a1b7c2588ddf0a5e31726efc35d06e637ec4e84c5d894e377c62e467f8af60d2433f4f9b8c4618b482182811f36395c0e79106a41b170c2e5920b9ea627427a1c52f1e8545d618f918c9e8b45d40b584151e89482605083b307e90d3e3228dff069e00aa895c6b905da0a64895514b8296452a903c133059548168fe92038a1636821a7c34f07dd47f6271895a9eaf0bb47ab51f5821231aa22fc58308bd453e1768eba9e970a7c1804e1d8d7212d42918e1c89c73d2c19084e29b9f19146e751498d4245223dbc0190f6d409e14f86f9027e45148a7902687db14e41db83ed234546f607781128ce721143398820a28f1bfc1db85351b3a3864135822508260db442c4f4b92f23d2c8a386b90d4239d44e589b5104b148c8f241d38c860a3c3329115073a028c220882503a60cc27a5d14712f20a7c35c84e3062e1a847a589eaa28f138c1929146a25744ac75d518f8d420d247f451478d72451c4bc86fb053e47f48a38979053e463c10f86ff09c60c5c4f589e723ea117488d89e0a28f27ac90189b509c60c5c8a391bca407463c14786430dfe138c18b86a1043e274c1298995038247d44238e611ebe27842c08e18a3eb27ac38391f4a3fb1b5c25684e3062e1a844f589e7136a16dc22584b52397443c422518fa31e0c9427151bda3ee26d28d8c311057d463e271831712f2240c4f591bd136a46368fb91478a4e1f348e55105a31e441288dc5810c8e3862887cb5f104543be08984d92319436e2e8910e8443088486d44e389c6256a71fc6a1228d1ede02f810489c7138c18387b69037149490247b793d6480c8fe84e109c61b5c80a8e151d5e051c0a186890d1e1edc40d8e3f0a22395418f8d609c7f274c3228fc7223616ac8b8802a9037138c757868f0d12089c31f82891c7e09bc877881a8f6f138c75782971c2a04dc80a920323fa1ae490389d303be38fc18f852519c246c43db4e3f89c63abc34b9015044e0a2472b8e3ea40f113427086a11caa39ec902cf2109cd38fe11387010c8246a471f8e12a4073cd4271520186da0d0288dc6450b56446c7e38061005547f68fe89caa3ff137c25551fd9c52138a880c28f2201457e25a86a122bd2cde1408b369e8b) (ReplayFast.packedGroup 6 0xbb418c86e3088220ba701c0ab11d136a6531863f0d5e16ac2c0843b015623a48ed9147065911063c484409677138c21d80ab0d722cec4fc8e031b512cee0558b3b135938262318c209c07171c7588fc51bb5378e2948451076e36847fa85691dd13776008921a9bab01bc77b4a898a0e26b2531cb3b0876298c2718a8901561ae44d68635082e19e46d4ce81140536568c789ac9677476421d4a898156281a531d203087519e632685cb0cf126a63268658887739d421d46799fce376a21dc0ab0876276c4d484e30d421ae42268678935302ac4d485051f3626b24d4c44d0d4220c635c86728dc31b8c1768946887702ac4ed86a10d72113421d84e30cf31404339c319204d179e28084bd01561ae414f869f0c8a18f221dc43b0a1e113435080ab0d7226b409f91451a7910ee05585e70876141450389ad0dc202ac35086b9053e445c41786df0b9619e221dc6a101561ae414f8673140e26b40d68b69087519ce2f386730c8a02ac31e86e18afa19e67a18a028c7b113435080ab0d720a7c37d91170e5220bc3df86df0dc611b42e182ed06863cfc4a345e7815612c42f385050c7a26b22f3c6790ce61a8405586b9053e281c47288e9135a06b421d857d140612c42978f5306e63fd42b885e70bca129c773843500ee2cec095846914c510ee31a83a5089a1bec39488230f621efc3f0912d0a5e10ea339c29f0d7202ac339869f8d42281c4fc91191fe519ce37d829f0d7202ac0d686730cf227e45038e9f135919e6258863d835a18f2339c44d0d42118c50389f919b215ec75e463d8a5e384230bc729105e1efc8c18dda8b4b1a842e8867f135112e62bd8f7b1fe511ee2988e168883190c1db84510a6a36741de8137028a0c046fc82191ba910ee09b8f4487771b4c33942bf86760d52126c7890fbe48b20ebc2830ccd02ae126853f057e48fc14f831b10861e241dd821b1f9a21143f482bf03ae093435c86fb015615ec34f90db104612e423d844b1062162445388ab13aa0a2432089b11bb6170c2e3866713a210ec2208f1f1bae07c4789447b853e0eec18d88430f12086c418824d0a7e0afc72a80ab0d3e11ec4c944b990861e24418892481570a7c18d88430f120eec10d8301026e0afc0eb824d0d7212e441888430f1221143f488a7115648a44e786af0c8a376c2e183510b4a3f0c0ea81d11b4637fc0508229012602ac03b81a5232512e615f824d097238244c944b9857e093425c8e09220d12e615f824d053e0c6c42187890776086c35c88310c7a14fc72a88490e3621143f488470ff6273c25e8ddb0b8612e473d82890c7e154c20a8666897327543278417241a19621ddc2bf03ae093470488fe85cb105c31a865c857f093490386fb053e21141dd857b0d721a7c411844910861e2437f861705120afc28683b11dda47b48d48149028a08645448dc8857f0a7c35c831b108a1dec1dd869f0fd2075c12682bf0c1a086c47d82e521aa23ba172c69f0d720bb487c82e50dc615fc2e181e30972241c78f88fc857f210c3c483bb0df60a7c422857b0d721a7c41182bf06360c0409b9223077618ec18d88430f123f3414f8301026e211435c869f049a367486a921e857f1ae434f81d7049a23ec31c8609097a46ec15f88ee8c2f075c18d829f0dc2242410d8301026e3ae21ddc8450fd2093435c83bb1bb516fe327865888bf190414491b287770eec1d886ff03ae117c10c821b120a1604322862e88bf1b5c126853f0d720eec28683b110861e2442286ff06360a7c37d830123da04dc34384490d321a548788ddd0d4212f488743bb8b86210c3c486ff03ae093418d829f08be0a242df84ff0c12086c7e68301026e141c4ce888d111e248431f86af0cce115c6d483bb072a0d4a304c50711f516fe22f82890b86212438d88430f1221140eb824d06361ae414f8617060204dc30485bf11f62674446888f1f9a18fc25e89210cce1abc20a917b0aa603e42898e030595182642287e90f86093435c868708921a6422886a1097a11c437180f905da0b2c90f45bf849a212438d85c3053e0c6c4218789060204dc42287cd0d7216fc30484150cce188c31f84fd0a26367425e89bb1da61552304c8490e3621143e188470f661bec78c86a1097a208c238855b0c1203e40ce915d079d16fe14f831b10861e2418081370b86212438d824d0b7e12f428f85528b7f1054333863f1b3a16fa30bc6ff03ae086410d89050b0218fc70c445f8b86210c3c48845108e075c126853f06361ae414f86fb1b2a0c0409b845f09fe446c32785cb0cf223ec4d186370d4212f48e586171046263c5af8fe50922378a33cc5070499185e37d84490cf2185c30e511b8a0e269a22fc29f0636210c3c4824d03ae365418081371bde14fc2e188450d721bec88d845f2362472c8fd51b18bb2193c42387fb0f66211420b86350cba1b0c1e786150d42208a361c07d04761daa22fc24d0a7e1bfc0eb86b9053e1bec48489f111ae234c8d886a1097a472c4a186c31046270435789fb16be117c7f284911c05446e14f831b10861e241808137049a212438d88470df63ae4327911b2447112c8fdcd9d131d446e33c8449082e18d430e8f19874613f428984bd0aa53ae62258d9d1381365642387fb0f661834309861b043a086c48488fb0bb2105c32e876b0a0e0f3a370c31b053e)))) (q (q (q (ReplayFast.packedGroup 6 0x282261dc5c51351204e2878d528a5b11348b044398d3a1a1c76c42c58c92204a145c1ad0d0e1a143418c3b1c0214b41628ee5220a0a2c21c4f7f8d0e3a4a7bdc5550aa6049406190649d2714ac7494f63892a12b24fac6af0d5a27d44b081d31e6a25fa783c3231e0d3d7e29785749ea31f7c8b74f458d0e367a79fc1d312d53be642388451cc21fa477c4f299e5220ac4b44f298436274c4854f1988961af414f88209d331a1c2958e989e271acc7bf91e29e03172c2e289f48bbb407c2ee4ef98d6645226d2cda50e113bde36491a29ddf202c7f0883c9dd30e441ba4ee78d9a1bc2770c08f22713b4e11d8b9e9d9f02340a74ec3818a428275dc52f20ed3ae65f2817918e5179e0d685e69023146c35e88109d3f089491c4e5785321aa44104e458c8225b26e3c1f91b8d3866088810d0d9a3ed2709cd19181611a46894e11996232dc2348bfc9c070ab41874dc98ffa0d247ed4da9875a365621583ee8edf1dbc13d44e38c82138a5abc3a50c392cee2c0918496331a5c8e64a8d8e02384a542c6451f8d27ce37f8dc8907b1a947af45b38d7616ca418c641233d1ff6352883c8fdf18ec7a846e385020cc2370c5c30b8e16e4501469f850248821e7c3a50a060f3a2d2c63b1ea207143fe45998c82199229bc5c713e514b60d6850f01461924700816b01ce469a271c43d0cd110ee10a82c683a71bec14f86b90a6e10ec2d282ed0b32074c29684e30a0e2482296c6fb053e1ae421d85a505da14b22d2c44b0d421a7a296c5990a6e074c0558947124214142968924887716640e9843b0b4a138c283898e8b4b10ec0e98599150a20c4296c52d1d4d166621d86a10d721b5c14f86fb0b32138c25684bd16be16942cc84e3097a1b5c21d84ad0a6e248c1768d408d3f3aec4178b191041166637081d309fe06b434f85988dc31fbc29b81d309fe10ec35086b9053e1bec49182ed035a1b8425886e3105e2c6488b88211362112429690068dc315cc29686e093770c4448647ef815610ec4e38537128e0c64084912a8a6f1fbc29b84e3097a1b5c21d84ad06320c946af4599896a112c21d86a10d720a7c37d8598906326c4282898e8fdf18f429b46e19362479434fc5130bcf10a42ba453788761a8405586b90dae0a7c37d853709c612b425e8b5f138e16962258e028b3304242d2453788761a8405586b90dae0a7c37d89c7089612d429b81090b32144c2d2cf630f9620845af8f09151916660d68599066114de05589db05f60a7c35c843b03a613fc28289ad0a6e1a848f8453793b6271c25a81ad0dae48442b990e30d3e04cc3578fc32239110629c8f0083a7074c225844d088210ec8f589b08973084c19841d388761a8435c86d7053e1bec29b81d30b4a138c2568b5f1c061fba0e9c4b9088214dc21d86a10d721b5c14f86fb0b4a138c2568b5f10421ca43e5882f0f7e1b7c23880f9058e179c6d480390b861a8445189bb0cfe171c4c789bf03a61b3c6eb85ba8bcf18fc2f345a5835a482c25cc43b0d421b5c29b86e109c612b425c87ef16be16923f7c6b9053e1bec49182ed0dc620bc5af8820897314dc36b843b0dc212b427184410d720a7c37d8b5f0fde12e44e047ef8dc2138c2d2c6a10d720a7c37d8e0289731a8425c89bb0d5e208c41085a50fde20bc32286df131e172c20b89bf0aa61b3c289870e8dc3110431ec1ad064a0cb229bc44108761a8435c84b1097a12d48fe81ad0c7a142c29b463d8ae614b429bc319204e26c2220c0ab087614dc22046179d9e0f42220c43b0dae20c425a863d095a2d7c22080ab0d421ae437d84b5053e185c4d6867f13f218fc410915f105e1abc370463d8876110430b8831096a1a8405586b9053e1bec4d6867f13f218f42be8b5f16d2280c2b48fe28c7b110405586a10d721bec21d8617106212d414f89ad0cfe27e431f81ad0c7a276c2858b3a906302ac4e346178882185c5428d95106214345ab48318d4202ac41889da96af1b5c21d853f095a1a8435c829f0df62d5c701c8210f9636a628e8f289b2b10ec35c86d7053e1bec8fe843d0a1e06b46bd8d7716d232ec91584db0186465c722811f025e068c1c4802f1a8631bc3a982ef00821c8a542c0ab0876271a30bc4b1097a47f421e850f1d851106055843b0a6e11022f3c6af0b4b12f435088210c2d110636b843b088212b427185a5097a2d7a2d2c6fb053e1ae4055843b0882138c4e384bd0d42208c41091971c8a1fbc41785c301f21b8c17685e70b4a281c4d6894713f2475420b86af0596280c2ad868f033a31742dd45e78882138c25e86d7087612b40558d7b0a1a179c4ed4441887602ac22085378896271a220c537035a1104285843b01561ae44e384b5140e36544fc8b3b16ae4594838810915092cee25a86a101561ae414f86fb104620843948e450f1620bc3df80f91d7611b41768343128e3be44868169043604dc531c319060119ce14f831902e20c0229bc441087643bc28580ab138e042463744418d4202ac35c89db089a19ca21dc43b0a6e1104770843a88832cec53184e3097a1102531ca63087614a40d6850b0ae612c42658e03051e395a59dcda908762cec2288529035a142c2ba8cbb09ea36041ff818117c511062208e038d4202ac35c8947121a0bb418c8eef1f99110635084bd14c610ec14791411c0602ac35c829f128e) (ReplayFast.packedGroup 6 0x40321a2c9f50506174404186af0d02281c3708893087e47f422e84ff0a0e14041a289db0c820ec46ca445d8506020c21f80e323fa1abc34089f50dc2224c1ae85d1140e170c2e38a0308ba1a0c4ed47079e7e262a341c2830106038c8fe89f50d023d4c4e386b70e0e1a0c4d64707876e19042158eac88bb1a042dd8083050627d434e844d1ea6271c28a8f7d08ba1f2c1a287c108e203e480346838a3a1f12242c50b1bb1117625a86b70f8910fe14189f50ba2020c50385c3087e0a24335443f93ea020c14185d10866281a1a2c283068a25b421cc1d3129d0d160418f071359020e1418083068a1a1c28f83a39d2647f21a2c0830a4a0a0c79a82c592ee02ac4ac428b8d5e1c1a120c245017a09020dace0b1dc505364b380ab1309038e25e91fc81073cd4041828b029a380414188d923fa1abc34e80e31e9e0b12071c44d108a210c3e187df101613944b68e45074610f4287870707de14bc1a1897512e1020e145844d029a380414186b313ea1a7479a887d10f226148f186330c9e174446f845d1e26211c4228843098639843fd87e90fbe33642c88f3309ca0d1410181b50106038c6ee428b9c023cd44bb828b1e9e2532145c9f51c020a2c4b6828311b247f43408847108a39847588983090a378c4b8428b850623648fe850905150b16700894c85173784141414d850613fc70088d923fa1a1c0a685050516367c4bb428b829a141427f828313ea1a1c78c89591e9e45d442389b11cc23ac46ef87fc829b27d41418ef91c0223648fe86b30d5e1a740a6898512ce234c46b89a71e9e45d4423884513820b1473087e9121218ec8c38f43226505360a6844d09fe380414188d923fa1acc4fa869d051625b44a78f4f22ea211c4228843131e39843f487df087e04dc276860b230e10e42e389a2887f10fc4689219035a08b4698816a85170a2c3428683044e4322145c4ff050623648fe8e251c021acc4fa869d10fe25347a78847108a39843f48f45230e18ec14588f49e8b0a0c46c8fc923f905364fa82831df2380446c91fd1f8e05344bb894d12da3fac8ba89709df33be48f1414d89fe0a0c46c91fd0d6627d434e8fc50c763d144c9894f111e22347a79175108e21144c78e610fd237647f69187029a170c2e3913713453d164fa863b050623648fe86b30d3a3d144ac8f4f108e211473087e9230e3f262e18ffc9e8b0a0c46c8f4523f93f1e4b389d5134e45d47f589c09f8b0a0c46c91fd242a23fc47d88f31fd648127a2c6871e893dfe1b6840a9e8b142c78cc14b2382234276dc6870d023f2221cc52f0871380614180ab11b247f44fa81ad1c02174490589669c030a0c18e86b313ea38043fe904b0fed380618e8283015623648fe89f51c0248cc7df4e01929e3e6c4b3476d824a068c70f82f284f71db413d4de191b23d148fe48d99e6a236246fc6b323c63dd47f948d985061acc4fa88d91e9e0c7c05588450fd246346ed89710b86171c46ecf531305236646c88450fd20a0c35986811bb6170c46e82830d661fa44fa8ddb0b8e259246ec4851ea6255246cc2830d661c2418e894c8e8b056c1f74707875a10f4320840b0a1e224c71042838d5a0a0c76c8a088bbb1afc3864475889a0d24282847487a3037408b8744850738041e886ad0bba261c14189d7089a3e6c4f48501236d0a0e35683d11c0217744c3828311b6237c18e870723be04dc180829f12d11c1e3568e0107a210ac4fa86830d0a3c9c485863b075a19042ee89870d3a1a043c68e610e0e170c2c783431d591c1e71b884b0f161dec18e8edb0e0e27fa1e8c6ad07a21494293851f13ae270c90189e887a31ab44fa8283135637842ee89871c02237446c86530d3a0f444eb8f1913fe25a432886bb0e1a210c3c4829f1e720c0422581371b3a270a78cc6ad13ea26ac6f085dd130e1bdc2bd869d0d023dfc73087fd0b863d4c76d896913863c643bc4f7f8d5a27d42ee89870af61a7437b89691d021afc14f89c308961e6a76dcf530b7625a44e181e3139137de6dd89689bc31ab42ee831d130d177635682831c0227d434e8de10bba462c4eb45dd9356237446c86530a4a0f461d28505089a18e41a486f70af63bbc4058df70fc61f8473087b30c3a1f0c3fe83d10796194423a8205071202fc09185dc9bc3089c70087198d0a1a0c86442838d5a0864309861b1db6275c22682831216086c4c38de111a20c5c09b89690a4a13b435f87188507380435682830c863b6c4eb860d043227d41298257038202547bf8e0d13553dfe1a48fdb10793b6e3568f7f130e1a2410c8eda9eff1ab470082190436242c3428f298c8648e26f7c6f7053e36ac6f74e019e523f1435689d71c023dfc4f44e018a3e3802794c6ad204e27a446d88df20e2407c70089f51e52261c4b48f4f108e2124730871b1f8e361c4d54fc7882e141c7e34f298d5a409c4f48e01203e193c4fa8f291356105c283831d0e16211c4248e610e363f1e3fe85531f8e435625989c29e5341c4700901f0d5a193c3438eed026e3ca2838cfc50d5a275a813cfc50d5a3dfc4eb501f8d5a2812803c68913a620ca7f3c50123b93f8e35f91f29f8f170c2e28f5313fd3f1634e86ad1c023f1479a89869f8b25a435f91e69e17193c3854ee58a323c2a766c44b09661bec14f81090d8a3b32700ce011db31a046de4e018d5a)) (q (ReplayFast.packedGroup 6 0x12c76d409f8b02027c16e801900be006c4318105209d0b7604f8e490c521a5c2c0861f0b06161c2c289bb20864124757828104a6370481281dd04e201d403880850056251c30f8629208616042c280a306aa0b742c089f91316293c7cb8a6e949f1a5434b80f7022236744ed813f149e0adc54d42dd8b02161c2c2813702b637ac42c8e7913f226b416e89da93771a5c75782cf931626ec4a3409f8d2e1a141648f190d0a1a5c164809f167a160c34286970592370416786291f8637e4057827094fb29cc54585ad14fd29be537813f13b616042c283550d161a5434b868513ee13f476c815f13de26b40b8834914f9027e314861f0502027c12b4a6f952e29bc16d8a9a813f1a5c1678685013d3c662c18dc10c5216042c38061008e076c14082709e273c8c5574f079f2e3b6e53c82db15cd2d4e82e8a6893fb2d4c5a049ef9db62aea29bc9ef0b02160c502853713f93be677c838b07122d3277ccf7916b93b8e2c085851f412d4e5a985ad15d53b6e55785ad15893ac67588b709db3160c2c2853506e93b0e24090b29d632bcc2d68b4a9d5b163456c4e9996e22cfc2c68ae09d272ae45624a5794ae2bf26ecc6290d2e3762724c583140539163138e489c6b1fbc8f08fcc9c4b0e7c711c2170b212cf62c0858716792b5656b8a13078a2b52710cab1046e2ad26cfcd9f128d2c8650e8b21078a2c921fac5810b0a40841ac850f07e9387e8118a6a946329bc5188179152538061cf85909bc71a2c34286ee9bc3198419842918b02161c01c82130522076a6eec5830b0a125c1ba4dd9a18e0c3255ccab91559371e28189da9b3f27e40e2890c927f16042c1893e99b30ae47d74b058d2e1a1416543d38c4e187c1e949f78b0e16144fb4af985722b6249fc9370b8a24fa52bca5708d22be2500cae1160a08e451549ef8b0627ba4fbc8591b2127be4f785d10b8a28024f7c5810b0627bc4fb4cd78cae2c1259ec21303b527d656290471561272656d858d16790fd631385810c3e16141ca83f506b1027e7e1809f1bf125d6377839f1c59238e076905491bf0e7c30048d9856e0ae466b487f873a164241bc6250cc911161cd844509bd03361cd80cc906b47f44f44833997635ec2a88d76905f153c2a68d7490331acc28b85010d42038c0da900289d3146427445fb8bf217ec03b480597c631bc0bc8cba90070edc20947f580c6017c26b47c5809a011c1d68e228e33017c03184de8e271b3c8b8470f87220e6c20546e58bd245e2370c68f223d1b7e02690a88d5f04348ff46ad875a0f8419d840c8d3b0eb4214840c8d030c8c33ac5330e25184e18c89c88c0714842279103049a0c0442186130e190e3e1c7837489fb1bfc8c084fc8bcf1aec38645af8d1a13c438743d381420fda1e6c3d30c160f322c8c5830b02180a2c7ce1f034515fe18d900a8aeb1af4293870c8a13087c71a44ed98ae05e45e944e3810e00aa261c6ff22a90b3e04182ce890b0c8c29d4473979a31440bc8ca687ff0ffc4aa445d92ce074c4c240839db2020a1ffc1d312e10e8e0218dc6868f113c09f84ec868b052c7b2428b88020d02141c50f0bcd080632190f28107020c1418347096a271c26184c10962080429f89f50516281c31988e311ce0d1434e86870d0214bc7fa84a514060d7435a864d0b5e200c40288070fea206441a91530b22196c32c857f04063b0a1a3c20101060e8c4ed89f50516281c1a282830d3a0d1c35c81d3231e3fa436f898b135a0d0c416850f085238843e483f90c4a387446889c702a63d7a1a3c08312d5080604183a313b6238c473828b140e0d1414189f505621a748fe80e30402376c35c896a8403113428c85010c6620d441788371cc21fec3ef87c10e36163c2c884e509ce11c42a98555068e184406f841d033e196c07f82011df50e8e4fa828b0106281c319834505061ab434e868707460ffc0718eed0a1a47644e384ad0d6e20ec6bd8fe9106a11ac1a18e61184e44242c88157121a354411e8b9c87ff3a641d1c9f501060d14141869d0d0e26b422e83a285170a2c1a2808313ea1a244d687fd0fee382c23983ff13b634f48cc8137061a262a1ffc28b01060a0c1a289f5135a1ff473088351076271c34e845d23fa0ffc3578893232a3b6a1ffc2830d3a27d41a28083051626b422e91fd0ffa398441a883b138e1214141869d13ea0d14041828b135a11748fe87fd1cc220d441d89c70a520d246b7850b035a15d465883ff03022f62239c08305061a744fa8345051626b422e91fd0ffa398441a883b138e18b4239848513b511ce145808313ea0d144d687fd0fee382c8cc86e488bb1ff47308835097a141c6ed86751d450a2e215828b08e60d0c38c862d08b911ce215828309c6038c8fe828b0e3218b43208345010627d4357869d0d121a04779890d22b21ffc73087c7106a376c33a86b508da11cc50184ff01f20fbc44988330b81138e14587190c5a19041a28083050627d434e843d1fd614241fa89c709c620ec1248835121a39848ac428b8106276c14186e10a260a2c28c91fc8dc33e6c04188e311ce190438c842b068a0a0c4fa86af0d3a47f407185010dc23ccc09f86e5844e262a370c501089a18b415887e11c161f0c3f487eb08e211b46ed86e501f20d0c1a386b91ef60fcc16381f701463e3a341c3b108bb1904756443f8c86) (ReplayFast.packedGroup 6 0x2a6c5278a5e83d702d4524840310fe07ac0ad8007008e22b434a840509c6099450d85870b023dc405a868b0b0612bc30189fd13c629345338a5314aa29742c685ad090626e24feca8702fa2d924f1c46b000d180e545817d13c50d8e35f829f0c0507ae43f8a1b080a27f40f58177155107ae2c3887f0b023dc4202840313fa05dc1328007152e2a5454f836303661eac3b181ea93fb21fc4fe8aa694370e7471649fd82ea099c59a487f81823e3c43f80c315f627f40be8405160127f653a84e3080a2a640bb8b0093c7291c2028b6c93bb03040d149bd86f61c924ddc37f0e49001e59f90f7167e3c4c00343f58b02161c8188f7119c503d607a8720800f2cfc4ee85810b0a0fd400389bb206e28a24ddcb3f13ba0fd4003868b0d0a1bc453f8ee30b0216141ac83eb1446288450d86dd0aa2143c4f443f58c52160430f85830b0e07dc1fa820b040a07fc5678ae51ba6076a1fac1f70b06161c58b81fd03ea2bc2003c9bb14fe3df459f89dd1dc63be40038a7f017600b459f85811126429c5a44007967e27747718007137629fc05d802d1efa3be476d90a71619001e4dd8a7f017600b434586850de23df459f89dd0b02161400383f514c20d6444983bf16863e7c3968aa287eb1b744f48b3f0b0216142878358800f26ec53f80950d161a143788f7d167e27747718ef91db6001c36e83f513d1001e0038b42937729fc7be8b3f13ba3b8c77c8581206a3e544f189bb1622001c4498b42800f082c53f80bb005a2cfc0228f9f0e5a00b439087390b02161c2c2902106b201d41df80991072001c11780ff03b62be24ddca7f167e277477190351f2a278c05d802d0d161a143788f7d00761a542c18551161e1b741058f5f1f362d047cf872d09663cfc8108a4100c601d447189bb095627f44de4f9b9db62cfa7afca7f167e277477180bb20a63d7c76d8b409ebf01f401685810b0a3e7c3968f5e9f2b29fc05d802d1efa2cfc4ee8ee30b0216141ac8893077e0564829807d01321cb47ca8f9f168615445a04f959f2a082c8284aa3813242bc03e8a4306aa2a8a7cac20b161d3c662c085830ba2172c45f4a9b80922a6a4eecb3f0b0216148438b3f1e3227727c7c0c10176285a783c12702322a0a574c04500862ba24eec9dd14fd3a0e7838b4493bb40a40ce861f0af23a0c4f4866313ba2dc27bec1271ef704945884f7981864132585caa902e22a2a4ddc5830b0e07d249dcb5d20b62d2249ccae513762c2a498c583126224ec1ba85d112713d7e84e8358956f2adc5568265155e06cc06d8a5114e20b7c7d58ab50e6e293a53fcf5f158e2cfc87b8b3f1e262cfc7bc8a4914fe06b47bd493b8b0624ec4984f7b8b0216142048f7b02aa05847be83bf06b13df65a58b5516c22dc45158aab008a00b405f86d10e5a436458d4f7b8c3e198c7418b6116aa2dc45b5854b164529fe0d6861f0cc63a0c5b88a7f16453de678c8b3e9ebf2cfc78c8b3f014e189c76d840c9e8b1cbc04b4f3f8b0216142328359169e0efc1f590af14413cae313840c9c5b16042c18e2c9e470df486b4f19872a4082716c6611c593c4e2c08585210d3c1e5ac8481150d335e5b88cd716a93b6e2c0889294ff2d545b7854516c1230e4618edb08fa11fc53f4edb9686120c5414ed9825a3d6a271c04901da138a731c627081d392685190ae9bbb264c09f896c9b6f1a2c34a8049009a12aa58fc6270c3e2c7a6cac9e50a022742591c9dd13d12c7e0ae83f71ca92c260238f2a95cf0e6c4a04acb873613724eec5810b06277254dc0e51bf129e6313861f1b290d560238354871f160c2c2838e94df038c26244e38b0e161401a84e294b701f405e809691ef037c47b4a4f857603fa007c1eb0b5a003c1b249d98ac6135a4c4c3930815260602181ff0e4125d634b868505963e1247bc11f01fd21fe05a80c1147107760ee861f1cc6390c108887e83bb1a2c34281dd0dd90dd62e385c514090b761ba817102e628ba04fc09f13120c5c314861f13b20b74140825285bb027c18b8989149e25ac18c89d9123e16044c088f7038a0b744ba498186322602527c09f062e18a434b8d96947b011c025827493b318a42c18dc11f0a09ba4c4c09f062e18a434b85830d0a26241378dc10591262604f8317050226224ddc2df14ed262631486970d0a2c641648b3d04dd25d65678adf05aa0774565493f8d161a1437686ef026617ea431c61f0cd2035c358409f813e25aa42fc68b0b02160c34289750dd917262c18587041e07d229bcf1315650dd6538818514650d5601b85870b0a0234073802a85bb1a2c30f86850b86398c376853683bb160c2c3821103e9027e724809f163e2c2416e81dd06aa36dc6ec435586aa2c2416e88611bb10d5634b8b090b061a1416482cb1b823c1a0eec6970d0a0d5453c81dd1f2e0b2a0eec1dd128d0d560ee8b090d2e16042c185870d0a010416d811b15ce07d413682631b8207dc1088a3d15ee0b2459680b710be24dc49f85c904f9077658482dd0b06161c17581dd15ce07d413682631b8201c451e8af715a2413c7ca8a79030a2a744568a1d047201ec3b541dd96120bb415885810b0e0b6c53c8355021a01c409581dd14b50d561588b090d1616042c185870b0a1a1407280ed14b62a7481281dd165a01d42d68b2306ea37746ce86f113b204fc4c442dd8092))) (q (q (ReplayFast.packedGroup 6 0x30c092872090b700b4059871e90a300b4391871f0e5a1e8c8578361077e0ccc1a94831808a12fc259909e903702ec368466f882e207428a8e0b0fd6483a301c2811e8d168e14c82ed00750b2604182c88acf038c41a84b312dd11de0968dea845308a4057809288df11dc337846e89c7089c137438d806a01dc10b86ec80cb00d404886ec80771a9c7074039998a2e2c11e8d0c806f0a6443a403580ca38a4453844d00ca0e344288f3510b600d446281c50d520c842b38037007200ec70a8eaf026e21bc14b881b063e300c2358cdc806b019479a885b0d5200d42b3803900761aac2d485e3119a138c453844d1d5e21bc14b85251e71138e714806590f601944374461908e1fec2df4065871a168c42880650d4a15ec73385670d7e00dc01c821b10b60c440e28def09c61184600406580ca00d22d5c0830dd9168e1c688511cce159c32791f910b5138e428885b21ea47846cc432f8c9e196a034c4610581019e190832e80cb00ec46285a311a500d60338065006a00e44468851043e1924140825480cf236c44b885b00ca223401a803b0b5621ec38082271062019c034886f11a643ec4628dcf09c516ae17d86028b4f1afc6f7406591b61a842b386b3077e1bdc01b8035007621bc3018f3510b616ac03285a7171a2dd450c846108d242f2032c06500d2137c8e28e290a21169e46d86031e6a16ac0328037007601a42d38c1109b622b4699850522d6229a456c3c91a85169e46d86031e6a16ac42d88ad117a230c01b8c1508d2169a461c0370076303c15d8d22917b00ec2b48d37078a34ea456c8db00ca00dc01c803b00d2180c79a85ab115a2ffc665846908d60f146678cd1211e3332456c035007216ac5c048978ace3cd443d80ab10dd21fe0208eaa90eb15ec72748698476330a430c18d030a30f23cccbbf03122ea23aecc930576328a3abcc77177630e22b3c5671b7e23922b3c5670c06236a3a2c5010f31180e43781d310f5159e18385668b5721bc42d82ed11b5169e15d8d268acf21d44708f3510c20bb40328037006a00ec0348567182205bc0d684de8acf38541908155065914de3528ea289c700e401d86450b56169c355860487a70d246cc438d850245021aac4331d890afe02580470c5a09d213ec38d057d071e0e38f8920d107ae32b838904f9014e31c8fdc80a302c400381eb00a229c40b0815d150e11ac526405183d60144058815d158d01460f580b1000e01440a9815b14a211ac560405183d602c434a869701ee14dc2b386950d2e03dc02881eb006a189c0b084fb00a602e405b87450ade0d5450d85c907a6061455243d3800e0d0c2c18d951caa0f4c6fc804d13c62d4a1aac1851531014e0b080070a6e28b42358a4480a307ac1aa805100a6180c0b0800709c629842358b588e8b061455044e3800e138c2318a648c0702c42b3c2dd1525014e00380b102a62afc2348a5080a3161c0f585811ee202c402880530d2a1a5c29b80f702a6099c55b435581620d5455f84e314a10d560f586950d2e054c07b853706aa02dc51684e3148514de01a85870b0a2c22271c469000d0d56003834314ad07ae0588007068628ac05e81eb06aa2ac457e84e302be295a271c00708c62bfa1aac355143607ac816838f145602cc058868b0b061a1437885c909c614dc5418a8b14ee29f436e89628a6f17243458a1b0d0a1bc4816838f0b0640ac4b1895315da12044618405147d138e2e4853709c62a3c16d8af289c71724194893886ab138c51541eb945602fc5aa8567145602f40598a3908060d5409a839b03d6180a2b3c35503d628ac0598567080629222b3c567143617243a28a47147e16b451b456794360e6c2e485670e8b04d41cd86038d161a5420284af09ad159e00385810b0628bc5238a3714760b6c435895f10d21634725821314690d5651580bd016602c45198ab1080a100c0588a1b04ca27bc5628abb008e29c400383430d161a542c08583158612bc24189b9112e2ae41098975026603320f5ca2b017a02cc05f80b1000e0d0c313861f0b0607ac1aa84e30ade0e3c2b4856314e228cc5588abb15822b0c50d826509060f244f783f71319138e05f8b5486ab2d5434586950ade158c5198403095d07ae345869503d614bc25441eb945602f405980b1000e07ac1aa86030ace138c538856d08c62a1a2b3c0070b062afc5218afd0ace15b450d826511862d6457683c91319180e00383430c4e187c1fb856d158d138e05e80b30162001c2c0858309c628cc5588abb1436099424089ef131a0d244dc44e3800e15b42318b6a86ab07ac51580bf0162189c55e83550ac2102a1aacb4d000e118c5a741eb945602cc05f8007071e2a045208b4d08122d440c48aa106aa11a452f40db9b423952058c0bb016a02c481d8a0b01b62834202817d144d036e05d80b110fe40ec50d8a29016a282c1328a150806287c2d680db008e238c0f540db800e16042c1803901b622f20f5c0b1017602d4505903b141e10140bb8a2681b7163450940b190fe030c05881eb1ef2011c0428265164a2bac06d84e31542099c0ba8b3289c7161c2c08f7115ae001c1a186270c3e22b452f9045045e1d1405240db818607ac2c3887f0b023dc456b8f7904ca2bac0d98047006a02146fc80db00a2014c3ab875d0e7a138c5408fab05b62c3a271cb25006a) (ReplayFast.packedGroup 6 0x328e63c8ced03fe341a63cc1fd0416081c6774c7799ea07ec6844c31856e0aec6644bb59f3202925d7c62f09e63b825d5c20321250f8e2af83e300d529e622586bd14f1206622688188dc30ab43704929a462376c4944a7d86423abc546901514f92ea66188c7702f22ed20bacbab031605d40c38ba897571d5c0b98171175521863cc886102e205dc5d7479998f221843cc4c79976630bc0c98c789733328c6618b9f07862e62661c3c5078e35b2651cd6917360f246bb4bbb8682294250cc203040e331238bcc6f08d6318201cc0390e2e2862382c50117751846308870499270e542234a298d1e1a2437685f50bee01da042c0471f020214514834100550d8e09f836298ab087c2c086470c5d033602380cc98730e547d141b983720762123c02f207106de2ce90cb20e5003e3b087a3001d022e0db804b073216746eb82471452022a619c13509ad21860b98860982f12cc408851b1b5d30460de81f4971f2e3c1e28d38939b366c87a49b78aa2322a4d9c0cb00ed26be4d989af136e148c4e64c0f994e35042a88d3a980316747ec4bff85321afc3824bbb8a3204fc8d08ebe976f012c1088076972709f48e1835a971b3f643794ab9889a2ae25c1cdaf1e152e060dd81de96eb086c7a5443584360c02217c435085e01da49bc6a50d5224da4d7c525135d21a65c98869046e08f45c4486990d22e0a5accfa51af1163e2c782f896af0a7c8f7495d863a2572478c31f11e12d4e11e8b518b1a24124aecb5112b926ce28f851d0a3226ca5a8c31912f52d062a485471ae928f63128a3c967f3db471a4b35986605e45db445f80ea01c426b426b84d641b20e3c1c708be431252fc51f1e15134666a8d210572305a0d8c2a703b506be0d881af166a17ec268856f14bd2cd60d881af0bf61bca599c29f0c2604fc12687789623081c72c4b0f82aa3282586c5c50fdd2c260718ea48fbb1f7474d4b01889a0e941a4883d1dde2bf43ff85450f6a0f2a57ec3491d4220f2274c3a50a0613a2035c07300d526a631a84171351232e8b888ca90eb0a6c43a433f87320cfc1ab40eb89f603ac0824afb81be336257cc0dd20791846308860f1fbd2b3e2c086ab0d352ae613785171db91c2e28b826f0e121c2c7028f5883d708240f54ab782664202553c15b1b412a8e2808f328fe7084c164470d844e0c8413944e58d7e09bc70285170dee140422684e50c2218543868e57108509be28b884904de1c22168c6ab0dd909be28b88491e1609bc35f896684df09bc55b88490a2e1fca137cab9156e2a8c28b88490bce1ffc4c1822706420a2479a826f20f224f416889ed2202241c3f781c50b86337c2cc850313451fce38487f30d7a2a9a55cc51710921e3c7a64ab78a2e212419389690a2e21243f94aa79c622552551caa70a7e13845514aa79092145c78587f312cd179e32885e695473cec2884aa18af60aec1598ebd0b252a7e0949064953711c407c82ca953302240524a95873a111a53fc6f916ad0ebe1d7834094b706a40d285fa879b00b401983cc8c2f00b40198505074a18d430b8a5a904f41644134a7d855a28b253cc5270212381c53c49df93be1032074c0e9224120fe35584c90d9a1bba2f7c5ef107d29e62938dba879b105c1e64a77806200cc353859294b711348b3477585821dd412248b5817a07ec45a8a5a94eb1cf407f493f83f60b6c15b8fae806b00d449f4a67806a2a6a066c0350199298601a8dd893ef00d44fb4445806a11122fdc0350bf51b7e01a86de94bf00d4800434f806a0d3a2ffc0350bfd115e01a845688b300d422c4a5d806a45fa1b8c03506e1295e01a8da294ab00d462a44f7806a13da529c0351c8d294601a90cc949f00d476b4a4d806a361a42cc03510b1292601a900e812300d40484a43806a3ffa520c0351e3928ee01a8e8a947300d47544a37806a3a3251ac0351d0928ce01a8e86851b00d41464a2f806a392a149c035052528b601a8d92945300d46ff4a21806a37e250fc0351b8500ae01a802a80ef00d403b4a19972a08e466d48e1a462238441648218af61a9c14c8820941f00d41cd8e38941b3a440c8817f187d206629f88189417147476648c5808a23124fec0451e451b8634c86e0874700c41d1466f8a0619ba23ac6a508e9278e31c8dc891c70c4447149bd8c7233ea07fc11701fd26e606f903c87730de48444229877208a24c6c4532401200e29c88028a130c94284496f864a180a4b1c0831e05257e0418e408d6b020c7e142cb81060b2a33fc6a50cfd19e635a86789273020c886493388f23e72472d0211f59169635385a491c71a9c81748e18d463f5246dc6b321fd234e4998006919b00d41cf82171c9503fe06e80fe918b030c4de481b878a206a45ec047009a104445e853d076e103245ec8bd1b4222aa45ec8bd11d2011c02684110a26223c43986bf063e46e2435ce271e9e21aa461cc6f030a2f8a45ec04d008e22b61d6840c914f14044554897809a01242288db88e2305fc0bd8bae8953202c7f087fc88bf117c717842b075a16142c1868b000e42141a1840b081a29e413387110a1e3dda0e3c03508be38bc10b842b075a39bc20590c501960e4c6e186850d2a1a2c2c884cf1cee12a20d9c1b3038d0b3604182cc911b1254784487b8476296a07ac02d01e907b60d981c90b8e07b2437c3810066)) (q (ReplayFast.packedGroup 6 0x13e6037920b0dfe3acc14582251f31043e7238e4e80df0edc03784f9080a05a483b838c80df482c035814500de32ec202810f141913c618f896685170edc27b885909e20a2a279c51f0a3a25cc4ab81d3138901be65d86e324160514037808300d61bfc200833104c6024461c85bd0de61b542794c37825234da037c06b00de041466c816e97a3101465d47098dea1c225e7c9c7059e25ac0848bd1179e30da755c227064242d2754c31d063e2532383c70714113a8e4b689ab0156253a6cdc62504e1305e5b58b610a9a2b1a43ac6fb10e920ce20b8507182d01be0378073020a28d2417c82f106532ee6cd8cba98a745dc1644bcf8a9a314c0bc8bce997732ec6bd85471b0120be4178cb70a9632d26cdcd9b197a15346be4d9b8a82150c65b4c3d9b3625e25dfcbbf032230f2591cb2316753a46003834315c22bcc8278e9903913a2e2158e8b1c5d366e74889ea9323140428389909777001c1a180a31775313e28f831d189d184628b85010c21313e7e68d9b064d18462268610976b034c5da402180422b340768c4e9acf0e7c1cd866697db0dec1c08d6695ef2bdc5f64b89818202ec5c442c593ae0b144ed4ea1826646aa74dc39f073619aa6f2c3971bc92d26003838506f22d22210c6b30d463adc17684209d2302ac4ad4883915e0d244414e8d86ba37ea745c26108193a1e71b90be8fd706d43f54e858aaa1c6c1374e778a022752585cb0b1589032e02380ca9cdf0db40154e6d85ae3052731c2630b8138e612f862e986b38e461a818703162ec261acbb9032230d271ccbd718b606146444ba786e622b259ac13f157121866ce851086cb1e8c1b2479990c21e6459a817d174d36166c28b6a9c0f381c71c8eb89c93061c6474e179ac231bc0c88be29b0b27dc72a4be186f62f82676ce171e112ae62808ab890c304dc430436386360d8a5d5c12117552d5e18c8b56954f2a9c6ce4bf597ea398a4c6c11719d906de10a81b6876b0ed44c6485181662142296c6390a5907b60ff81ec81eb02ec07a4be1817e39220f5c0c503d5115e37f845688b31bfc22c4bbd97c632ec0b98c8e975b2ef45d68be09973260c2e2897e98e332746258179178d2eb60be8181175930760228c1c98cb18ac20944af8d5617dc376433f8d9a319437685f7067e12ba636c8a7117112be44984ae98cb1b343438b85095d31266328c710b5a31224cdc39f0dce136a40acd791b0a347238ac71513350cbe6fa8815065d2f865f08cb902f231b2733c14b0a79306615382c89827084c6f74c059832304c15a8c048b7700bc73641bd809a16ec1b781bc9c9f193c37a8e4b9f761972723c6330c6e24126f7c1b103c126864d08c7b187e062465e49a19bde05c40bb8c72933726844cd4e41807240fa71cc18102fa2ec2716c0bb0131370e6e18ea69c1f06b42564e07987e32f40c98bc09bff02f405f8d169bf3080c0fe8cc085a344a43af82d09be7047c0928c149bdf30d40be8c909bcb0e6c1fc4dd9920a171448344ed89da32aa671cce3197d374e05a80bb16e5373e631816e9b8714cc6e14dc9994e30fc16d8c9c9b8736fc2564a31822e048462842dd85ba28c26ddc119024a314263acc75189a195c6344db985be0b6c6974da998b6312c16a8c509b4722e444785031155230e4618c8e9b2b018c02f84dc9b27302c61686571849361e6bb8d1b0cae360a690cd1b181611ac689438d871a348264ac39b088d0e361c68bb902f230d21c6c17302e22ec2065c0cb07192aee2f68076927f037449f43b3810e0292011c3f900460ecc77a44f393ee13cc55d4c6389de1442617c3ef02c6328a608cdc118220b3260ec04118c50fbe30f862707dd2eee30f862707ed06c616581b1058d03de34b869501ed2b0e52882ca957705242788bbb0d3525462c18ac315662aec5388aaf13de120c16d895097ef085c4d94bf5a03a3caa5f9c1251bc92ece1078c1084b3187c314825897530924127862e932f187c31482568c47188c78647158ba2172c4cb40158e2a37ca009c0150026053a3aec75d17e62fd415a8bf696073c0489889ec94431a9c7e04021804228824fac6530b0617f44fa4af782f63072566c0232275285e0038251142e2bdc5818b53159905d65d48174944300940a740f781ee28825d3c181174d06f60de802a8eaf030c1c48e5882eb1d5c0ba8bb3032230ba42dc03f10b5313e047802a90b7349c42d49118b5a2442621c04b041e01da620cc4318820aec627475d8eba0adc15c8c9498870adc15c8c429ad3102468a4d399e1e1a3c46a4b59979232040c28c4c941b28345eb8caf02f2316a5a0cb4116b134de1058cdc8357030c0d549b3808e26ca699c7371a4f1cd40544ba982ea2ea40bf817b174d0bd616d82f49a47084c163400f86fe003a690cc7b1782061461f40c7808e031c03b41ab816a2f720d3c1a7035601da42ac63710a9341e91e844699f70b6c8324cf382362fba662cc51190606145e6464b866204d466245958b2a192a677c6050e2601da5a8c23916a133b606e810a99c731d40bc8be699bf161c30f869721be0b324ddc045137533761c5904099b3034c223486f8e7221ba66ac49f0225333e35a810c999b19046d44ccb89022262664c135210133160d4807699870e0484a4ca38c3e189c1f942c381060b0c34d4c7998f2328c10481fb19e5) (ReplayFast.packedGroup 6 0x6c04f804700920a4207bcde301ee027a00dc035013e057c34b85810596006c827885c8523054c6c881b398da2a9454381851489027e04f80351bc604d414880d7073601dc2b7861f000e0d0c345868500ca1bb44318211042a341c0ae815314d62ca457f8b1315de2b6c5328aa5046e06ca04fc03505221a2c3428de3026a019401a815f0b0e1a5c165858102c241240ef904f14c2378c09a84b1052215b427f84150d161a14376886311be39d4195809f062e2cbc145851f1706250a500ca2716550a465008291143a00d434586850dda0e7c0b08b470ad614448ed8c32943b001c1a18a1d07de28046c24a9d88c62d82513c0070b022db45138b5315b9287601a815f1c3d28060d6803490bf001c568858d16591ac6358820b03fe2b92358cb1703fa2bc207ac007165a287454e838501e9134e0038b25143a206c54e43f384062fca01ac3310d161a143768a1b006a378c07bc04717e900d6198868b0d0a1bb450d8de3073e217c26980f7006a0a46003834307de361207bc69705960b240998290806b0cc434586850dda286c42f861f1bc6001c1a186271402404c1f980350d6204bc050815b01ed28061988f8509a61a2c34286ed1436378c2c185870b0a2c6c26781330a223ba442c8a0096370cc434586850dda378c1cf829310bd134e198868b0d0a1bb46f1839f10be134c1494ae1800e16043fa888308f2255c1dc8b4495570964541c0070b022cbc5b88a2b16a62b82509c2370476284a535c00708d629aa46fc5690b02160c22f88de94b3047c0928a58940328fc437c007158e2d545708a6b15562c6c101886f20d10956314861f04aa001c1a18581140128fe51f826515d12a0682981711bd22a042a88a82955b2ab47498e211209374e12c80070b02374a5a8c0070b0228745688b5116593b360588ab1017a284244ac0b1157a03145584881800e1604440834911292d0e5a18006964f001c01987211cb2393455e8a9321362842557caad03f22aba56bcab5024e2c9a538cf0714e12afe56b8f7b157d28fe022803f147d2d36003838107062d3270fc0070686387a5b2cb65169e15245604eb9842a237a727c2150591374e5568ab514222d4c56241d78c3e075a56bc129024e2aca538cabf023a29c2539c043008229ca458caeb03f22b5a26ece9b09b922662d68898915f27a445785c71161280674c8a011209299e03180610b21024e0498a669b9736a416b8dd28be3046c0928c3e852b0a5431282930be2198c1ca91d698ef1bfc6e54bcf979e31da606cc0d1c9e21fa4dbc9b7191936e667c8db918b53a8e6a98d510a96353a5a1c37907062d0a733cea313590886128822104ad33ce5188cf29cbf080c1058cea984300bc0198c209c9f34bc6e9c2df19e936be59d904f126134de6e98ba916fd303608d8c0c9a5718943344cc7841608146634cd98d3212aa618ca85005607360e690ac981b0b5c43f43a3856a0e8a5fcc39b21152aee090812517f124b665485eb8bd62aea487c9e9125a243c0558918980730c460182b5181932b610a81d8994736bc71349a98b9626a21a8c6ab0bea0d424a9c6bd12a53266362803692a71afc4a945218c9e14825c9cd81185611ac6b745218d7a148474e43ff87fe270a581cb0322690da61b485eb22f107c60f885ed19510b861708b9292a71acc4a94c7b922602ac4a24c758d1e1bba23fcd5118ae11fc6aa4c73851241e262cc6cb0d563f4a284c1e30a113116362829f10452f5604182cb0d1e1bb2346c6870d1a1bb25e8c02f1df626e25e7c1fd040e33c25d4cdd301662f0213fc02d040e08ec13f4b47800e0d0c6514b41897a43524e2c207041234aa417c82f138926de4db8c7a9073315410f8b4684ff031441c841704fd01c60dc8597243a01c254cc2070ed520be5a0882e938b2d0465b497b92f632324bec2151bdd17ce05e82070e5517c62f985f100ed25ce64889731a3925ee68c8d511a822e744ae8c2692e72e846158d5512ba3512395c23b0e5621ea4aec9b91eba21ea41cc0c5040e20e2038d01900e1255e283888e92970e645db49299aa63b4c68d466181b2198454a482f997a151465a470981a22ea454c46f59ac605ec63940298dea00a400389af0a7a2d942318b5a8deb27dc01440678512019a014c0290dab0c84196435997aa31640bc8cac805300a41ac8979136a27ac4e5836312b517e608185f9052516f623e837d09890f9e29389b486b300a41ac83b707ce13d227cc6f30dde1aac7eb446184ce0cc21acc3590a7a1ea401483e7a18620d21acce670dc604dc014920b06b10d6e4ae894b12f50d664818979043625e44f589e712b6193c4154357821231d2145c92b12060c444bc407586b60d6403a906284e311ac613424b8496304a112cd7b18de12046b941bf978631140bc8c98805300a429e8cba821f11847854029805220ba040d22711e501c60dc827080df020403f861c805301bc014816b07ce0ec437f86d5066100a65e88cbb09f205bc83b833101b209dc03783b1082a293c90585130802109c14580290dea08941968317147201c41ab910907ee397c3128263037e2f3c7d985bd22ee043a112c3b10dfe1914112862e8deb0a9c08182c9042601da145c06f06620ec437f828b07be1b5671c832c821f1bd438488450fd2043c4fd8a0512ce074c494837512f9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40405880930036187c2c380f71e2e170c86f8cdf209e333449840f78036001c78b825508d629a2058c035158202c408080930036001c1a184ad1baa3c5c23c8255106a045403b86df07362d145a78b65008a0cd47b18a870232075c1f780f683af0114003803516ce0e1401985830b0e0f141dc8a250f461c7c0fa83f481ef001c01a8b67158202c41a1861f0b0e03dc10281d721bd08160038385006a00cc1a189c915b60d2c1028796822b001c01a825516ce0e1401985830b0e0454099812f14ca2c4c54380dd041621fc16d81f515dd095600d8e00820300d4049801b182e20d204fc0351b0a024e12a809f0126013431380470ac6104a049c0070b02024c21e81010692231a049c2590036299c026804b000e1a2c04982911e32118c57688ca8523001c2318b5c84b336dc00d8a67009a012c02480350b062d9c5778b451d06226212ace45013d06ce00d85810b06222c44485c7110d0406026801b14ce36dc440804b0b06222c44484b515d9027e08080f50136027c30f866507360a4c09989750b920b72080c01b0b0616042fe861f0136389440040f78036160c2c0871513320dd44cf40f581ea187c331809f8036027c59d40f58136006c71283f6813f006c2c085831605026e0038a9d00f32dac01ac079006a006c02f806309be01e46db801b14ce013402580490b062d845478eb119962d2a049cdb70036299c02680490b02160c44d88c111920dd449d40798136027c0af8079006a006c07a8ae71436006c04940f5813e058c1484093a05609644f44079813e057c07a809f013600d400d800700660d0c34586950c521a5c2c0861f0b0e16143428ecd02b2095c27e829115ce024c07b90df03be375c55f81f705620404288802b14660efc03c840316921294574872120ee06cc3918e4d0ea602644a881a30a8e288a07bc6290c3e095c00d858104aa285c5008b511426241407b883485231a5c342869501361a2c04f815909fa00d45a385108367001c0198b6d162a33745ad40f7800e415c2a38eac81eb058c04fc0f701ea027c1c740f78c52187c07a8257013e03dc30f8665059903d60b081b3013603d4148838f92ea2aaa16ec00700662b1c5b88af31d2202c452c83850eb22602148c01b0c4e286c4c48e2284b32dbc563854716c106ce34b86850d2a026c345815b09fa00d40d983e50a2106ce01a809b01ea09640d9861f0cc509660d985810b0e3dc416641b38036389450d8fb9106903d604d80350c3e03d40d98665059a03dc4cb80d307ca325470f41b3803616042c18de10bf903d630f866900362c8c5b78b550a922b1a04dc1b301ea026c0af816112ea096450d8a82813706cc07a809b02c6056450d8aab1f0a1ad416e409b836625d458280f5143600d41c78a1b12ea413c5828401169228fc00d815b07ca10942028931087e34c400f809b0a2103d60d9801b0d2e187c07a815f12ea0b2c82782910cc624c45b84291803616042c182890bf903d60d98035000e0d0c1c9829102c6056461780f51f0a2cf408186b5051a1444519801b000e0d0c29a8409095a0e8207ac007068600d40d98a61052230bc0ac81630726006c07a8861095903d612c8dd30d2e0b242698b2d198e03d2269ca8105150a461c98975160a0a42212cb2d158a2c5c56f8a69155202c452c820317a10b365b8801b000e0d0c34b85810b063a64166904f125d0e4e00d8e25203620d2148c01b0c3e0a421c7d049150506ce0d9815f06610b762028a3284ab18a430f8253000e0d0c2c08aac8367387c00d861f066206cc6b3908a83bb04845e841b38c52187c0b08257003616042c185fd04aa03de34b85810b0e0b2c0ef409f806a006c70f839f1e2e164204dc2dd154e044a049c01b0b0616042fe861f1bc219a201ac0350136027c50d85690ada14fc313862902c6056455f832d04c61ac456380f7071e100c049902c81ef2d0c51f81b2813f00d42b68330813700d42b48e1e806b027c5a380350036001c2c0861f0b06026c712866316e22d5451588d3078a03da04fc163006a187c00d86970b02161c04d8f711c4a0b34148409b806a15ac1984035835a143c5a6853f0036001c2c08583006a387c0ac8425013e077455e8a111ba62a4c56283c5167a01f438a822f0135077604f80b109a5027e00d8e23072628fc2c185810bfa445459e81dd0ca62d3429f8f9700a229c45938aaf0162001c1a18b27013e068c56a875103f2393450a8a9710362baa269cabf169a14fc2bb8ebb0b921ac45398b2681eb374c00383430b022c8456b885f110a03d2212ce1f02b200d429f801b0b020fdc2128a11156a2a4c4fa8ab10be62aca212cabf0c52187c12b8895169a068c3a88e4d09a6109458c8c79164e010c50a8ae310f62a5a212c61f0cce006c2c085831bd22c0c58543f78036160430f85830cd217f2148c6631b5d00d6287816302b616042c380351ee20a047c0832d04c640cc43741b3800e00cc0588e5881ef1c544cc409f813e2abc0d187550f761094458409f800e00cc02d8e590f7a109455e40358036160430f85830cd217f466b902b1409006e00d8035052205446c8809f1bc603dc2b78049008e06ca148c627013e001c1a180f70c3e006c6f180350ade0a441fb804d009216044418ae112ae1e945948a8714ca1ce457c8b128523378c01a80f70ade) (ReplayFast.packedGroup 6 0x9c00f8ac30e7a1cbc0d48161171602fc03e809717a241fc11784531a251c560248f97065604b46058d091a1a11dc64089b90e7e1e140868027003e2b0c7b582b702421ac468e818d179239d413686631b3a2f3c17c86d7121e147c28c89268e13094431188388dc702cc5c546e1841626ea358c1ad0d611b6e0aa8d1a8dab06240a88c808d631a54650469b9bfe41f234bc37b1ad11a560ce83308d1712f45f94685856e3432246c37d08023452229c4531802252c6fc445383fa082c72f90191a09032e5d08b7f0a8e2e72063c55d00cd0276247848d08a611442458691099a1b3426780cb099211e4205862d075a239472a85111aee346c6b98d6d18de30745f680c5077200cc3d287ad1c9a02740fb805b0236350a04ec4cf099a031c494809d173d1a0e1fc8fa711c91a068bc8dc088770e7c21d80768b5f2f1c16d8bb08a430b9c36d84868883042429043ed87da16bc22043ef87de394a336ce750a66370c2fcc0670ae50d5664e8d0303020d545e345f394b61bb22f7c97711fe0c4449243b1a2ee2b3a0e3c42b0c820ec480281c70be61a0c29a889e89871b3426145d9827e1134292824c8b7f086c14d83110e0916de35983270a1f3dd46ed44618f9612220e7c2a7039d110e4228f4e87ab0f7c1ea83c486ab118419642c59ac632bc0be8c5a81f325644eb81d312ed019e16e8067086614cc762406780ce0b141aa8707141225ac28589db05ba13fc1498ec501f214bc4e3435580ce110c16e4067858a0b744a3835500ce1c1a1aac2c512d6143c28582dd13b611344d68e790b6e0d5440545b78d521f8c3f08e611ed2280c2f486cb087e39fc48683d313f1157e5168f7f00550b1616e850b09fe0b144ac844d00ce46dc4a642c589fe143c16e82c506aa019c22686bf0bb23aa48dc42c58a160b742af80670589157e16e844305ba142c287855f12b2253c292880b0fce38dc2db8067129916de4899127242a23ca2afc2dd0a1e13fc2af8067089a176422685b70b7d17663f2896c8b7f1f9448e45b7889a1aa414c85251e42202a2afc2dd0a1624940338977242e0c7c59f85ef139d110e336855f14910d56289835481f338743e587c11c7e03e44b142938886258c90c81030525157e69c83310bf2290a0e7c1cf05910b7616e855f0a1625642db897703a63a5c4eb45b786460cb22afc2dd1cea143c27f844d1d2e157c4a789ab131e074c70e852312da1f2c7a88f648abf14fc34083ff0a46202c3f087e70f9a38dc75383251e5e157c70e90c08abf261c1c9c96916ae242a16ec50b0726275428789930c6a276c34289d70daa25dc18e85b7108e21143fd87cd0fd20b742978577082a48342df42dd93b622a4452853f05ba26c479291c7096a20ec083855f196e35d42ec87568d0b142c1c9850f0daa264c4ed89770d2a210c3c48845108e398473c86850aee19b449291270d151a1629789590d7e26c422586850de627442e1857d0ffa395c4e789250bea0cc469c810314711a564ea864f063a15d44d88f2d124a20fc4e78b3f0d171b8c47f468592b23cdc76a89251932273a331c3211c2a3abc80a8143028e39bc37045218d723d5a1c9c50f09fe1b54342839323ba25b21c9c393130a259c64391988727193c75485250a420e4c74e86bf0d76255433189648d0b143c4d686d5131625ac8cc87e71c6e2d5c371890c8cdb34e419886f302060242334c4a913f10e4e4058e0510920e4a331c52f06e620a22e5c5c30b962372328c7e10d9219b2317c9cd0bcd18a62258c98800f001c63b4627800e1c22038c00700e10b0e00382c28c3f001c74f45fd800e27ca2f9c0071d1517260038f288043001c01045c7800e38e22c8c0071769161e0038a7c8b0b001c5d7426b800e09aa045c007011503a600380e887b7001c1ed4583800e48721fdc00707f5130e00384c28b03001c70c456b800e2a32047c007011d14b600391a489fb001c79344d3800e48e2252c00721f91096003895e8113001c0444261800e0982079c00701e50fde003906c87eb001c80843ef800e3ed21f2c0071f310f16003862e8743001c34d43938c9e478c6fb438f8c9e19444fd437588ba281216ec2dd05e90d961db840a85eb271c29189da85bb14948fb42cd84123712148caf717f509663448c7480f3140403c4255a37a24e2102c095175107fe14f8a62807b046c01e41d78a3a3c420dec56915cd06ce0948aba822b00fc42841018d4a14b207bc37b106103d63538aa0816300b445a409f805e330a04dc53f161101e63528b0080a31a3c0de403d83fa0bd201ac6a515f9006e1018afa800f006c003806300be014426f809a800f03d401e8007026a014400d89a4800f387c01a89f700f2014401e800706862c7a049c0bd0e5501460d6803d8036160c04f804b009a299c01e89ef119d00f604f801b14ce017c0308063012600d400383430b02187c2c1858700a222bc01e854d01622eec86f84df0036299c026804b000e16042c18ad915da163445f40b1807a027c00d85830126160402888af0a0e06ca01ec09f0126006c12c803d08f23652028c09f0036299c0248a8b008e05e4523403d8036299c0268b4900920144025803d006a001c0198a8715de2d145b3811903fe0cd42d683650e3d027e04980350036001c1a18101013e0fbc1cd8941006a027c00383431776)) (q (ReplayFast.packedGroup 6 0x233c71388450f9a075c439405d8c6630ea026c0171145012e28b87eb0aa5006600b88a3003a006400b86bd0a2620d4205805f00262b2c20a8047009207e46358179032236942ac4019802e20d4205805f00262b2c00e851f1af9005e02f804d0092018c00b84a70032104c00c88b9009a012400b84a70962007400984151156145c0258225119e31b4651404b8032013402480170e32129a00cc049002e011c0d68e06802f005c0d688b9003206742898013082a012c424871b0aae14d43e28da2809722e400e8eb710e5006600b81ad003a012c009880d0a2621ac424871b033a105400c85571171006600b801300c601740d6844723b231b200bc0630a5e017c20884df057e081400b91d90032053c2178eae882314bc00e8205057e004c8ec804b101a04dc2898415009a01243668c6d10d6210c42487df0e361044255844909ce22aa208c5130962154c45c42bf8a5e081429a8da318c6011c0248804840b011c1024225809a012c79e41bf838a06fa0dbc013085213fc451888f1b421414455406182ae474a00ec01d11d206b40268019002e011c02485330cea200c191814f0f3100764748013003a10ac0268047100614440db401d809a011c4018e750e26017c02e8019003a018403187f508b60afc2088cef0449104637e86c904b22b3a15fc06300c21804112c7f5009a012c45c88cf114612cc6c641b7809a011c73a88031172228c6e188a7009a0124112410b823606da009c013021622f4023804d0096012415f8155186a0ca44ef42bf808e01247038a0d071a0c8422a410b808e01240d6838d1c0e283400c8017064214ac0a74013809a011c208810b00be0174023804900c2018c29c8013064a30d2085c323057e28f4296400d8e861d84006810a88ab006400b8786885f0134024868f19b110b68f186b30a1d104e44b84de8817038c259889c87770edc27a8155247509a60b5914f02dd03368d78d54813b10bc04e83bb025e3d4c8758f53101a084404e83bb025e1ba413480cd18ca0fba134c40b0c56160204ecf53073e203410886d322e209a487580770bd2123c04e842d019a433c7034269891e115440686d322e204d4134840b03e628b2134ce711ea637843488f53101a454403583ad0c8a104c13483c4813b1a1c04e8410885f3d4c1cf880d04221b4c8b884cb085e01dc0568410814b034c05243a1810629441d04571930a250c18889088a971aa433d42539f2e05b200ac6fd064a25bc10f82810b060054129448385ba15c2229c12501822c4217ac9db05ea202a20cc13f1c561e445ba43a3840e082c32d4089811208a211bc129046e0e8a1f7c3ef09323c220e3c6ff038d0f4615482ca83f307e45e6420580920e320fcc04b00922ec42d78419090607e41e88ba483f301245d881f902ba055c5e08171177107e65b9802d083201345ed801d08a608142a5837f06f22f9c5ec875f210e2f142c481f88a97120c02580490b5e2f1c0fe8bb10236127483244538906106402580490b5e2ec408d815117720384085874b0f0a3734229448389062e9415b8bd289070ac43db4453830e01ec1948bd6883301245d8804d17b6017c03184790902120c5ef8be513b201245d8804d17b612045ef8479009616bc5e381fd0236017c03184190f06136c36b82f6883301345ed8bdd06f6012c02485af109a2ec42418be509022f7c5e381fd023612744628725178215944338419115a21920fcc04b178e07e40248bb1023616bc2298ba50f6e0ac40e487590efe0bca229c2b907a30f444c641b783fa0b6c43f419385961a3c2dc8c1080f71a546508453189a010403d8c8116b2061c0c48d0f1a3a342408d81b702ba2e2c01684051a2e37fc2a586970e5a064c391454b80f6320434a8ca1036e05745c5807d02be346c34d8d16836f302c34a8ca108a601ec6268c811a12038468682b70a9606dc7d7454b8d2a3284229807b16b2313464081871a1e342416d826d19e106de34a8ca108a601ec5ac8c4d1902061c687819384da2f3a03dc69519421b6c34a8ca108a6313403d8d1d03262f2436a8c0b0d62011c27f84651a42346409a83970a96137c19f864a80f71a546508153171634342298c4d02a2302c08b802f0dc61a1468a8d210d0610145e4807b0166342457c873d0e5e1b8404c80971a3e0efc11781b700711a0e34a8ca10d621cac68c86e302a234841cb854b02a6346c583853506563954341832115991cae34a8ca102a2302c37187408d0b1a14371c695161d1a1668d86951942054460584651a3212442a5c69519421ac46648d20891b0adc8488af888a704b46f58f971816114c0908d0888a734247cb84531a2e12341cd83951c251236640854b0e6e1e8c2298d1701ae04b402486b100ee1234689868508be11e424b83b91a291a162468f971c25123609681110d0a320468c812d0092114c68b80d700ee07dc2a5873d1f2e302c017872b091a127c68a80450e4a1b8c3a0c4651a351b8e20281610dc62f22395cd190d62347438a88350a82346c1ee8df106a51c5636686ef170a20a2342c12d0092114c68b80d700ee07dc640854b0e7e1e147cb8c0b0d62137c36b868505f1152e7cb8c0b13723432229cf97181634246868477190226e47b58715092a34643a087db093e34541be84790d620484537854b1a360114024812d021a) (ReplayFast.packedGroup 6 0xfce1c384011a9d03365e98cab1a5a01ec0b984ed019a321407690671aa22f4c1038cab024a33546a6837d10b50f4e0c48d54849f0b742b942499f022cc4124824f07ed0f2e2028d54868f056c6a942ff85b60bae1368cf6811734b459881fd040e082c67b8d0d0116355a0a0c045093a042e2048d4c81c3046c0208203006207040a8815d190a2e5407082e102161c8467b8e4d02823902170c0bf01660baa082c031072e0b8465582f500820bfc09984db0dae05c464280e7020a34b415883f286732fdc27642ff872e0b8465582f5183607046968e5b1f2629d217ac0c3016a0bae6a782e3880a2f4a170c56518650b666aa82bd82a2062464242b382aa321214ec29d01ca039c132826318690a7622d834323590a3e061837b2141091e25c82c8848b194c035402b842600aa11ac39b0ade30ca045c75f004e022a110c6cb0da6136a107d0b109ad079610b814e83870e6c3984141841e00aa080c117005e01041be8ec281fb0d2431a867b1a21000e061800280b3010410182b9048e03fc02c873d00123d1207dcb7916e605e45bf407988f2042426c8c4117d60ad45f4405380a601e432080fb087a390a07dc05300f2190421580fb01460a3c8ce82210ccd03ee029807901fa03ec4f540fd875a19042b540fb928e03ec4c5407980f2262c3808947089a162449b80530af61be427e8101140e24344b5829901fa280c5868e511d7903f638084fd121a11342bd86f902821f8407e85c30fde1fdc7fc89c71e8627ac28085191dd63cca07ec44d0af61be47a99179138e0d743628e570f9603f44f585151b6905063d08c990fde46444e34101928e281c504844d0af61be42e888e112d503f6190921280f301e44a3407f83a6245203cca0700f2014c17d8589126e0b3c486829b077e086c8e7807e81f716fc486407f84360714319829b0fee1d943b88a770fde090416088e70ba6175407e80fa80f3274c029c079128e11344d680530b861be42708a0312d63d4c4e38c990fc20bd203cc44d135a14144a3805300f201fc11183a50df2171472881011ce6190c50341018d4e15ec3cd829912d501fe4c589ad02021efc3d88053028216344a381c30b1600c414d8079045e1a9c1d2844d0a0a240423a84eb08da0f2c05f82bb0716239c3908e4d207e025c03f90ec828304043fb883d135904064d68e0b233103ee10d83110536071431d844d0d4e1c8c396810101f609143b387650ee621d46d982bd1f9a1b6416c85ba81f703ec04c410184360c4414d81c50c761a9c47187750282026207dc31100fa0ea417f4079928e26b407d890d038a18e403c89ea81f724344d681ad128e071428283d3137a1ffc09b87b50f8e0402029c053135903d6291834680a712a42918505128e1a9c1d28053082a0b84329844d0a6e12c4254851301ea120c07140f58df211344f184a90a0a14dc35383a500a602fc20b83870ffa1fdc7058d3d0ffe1f1c23a84eb069203ec03e84150a26185c2bd84c50fb21f443e987db0f46393404b818f031203d40f2872905320a7411a8367067221dc00842358ffa1fdc319823483cb1ff426287d90fee18cc32986770b4a079436382358c9a1c74118881683cb12c417590b3090622ea07ac7a30eee18cc11a80f505660adc38e86c706ce0b8c19c80430022079402d42e1935a11344a386a7074a14144f184a90ffa14dc02987ff070e15143e384eb05c21a0c3eb852314dd0b864a387fd0ffe1f1c4f18505089a1a9c27584a90a6e0e940298545070e02fc01682e111ce3972170c9470ffa278c3fb8e0b1a7a141422684a90a6e0e9435380530a8a0e1c05f82e1207e1ccc3de842285c30d2425489470ffa1fdc70581c303ee144c2c4822f03c20b848b681ad192d1a0e05f87bb0845120e0d6848289d71134282834908ea048c23642ff889a086c14d88e305fe1e343c78e611c0a366423584ea8cf70d2428283a5101612a43f18657231119e6893831d1d0d19d613785011ecd031e2b080c68cdb20743f087cd1dc9198e31a84170cf1192e7cb81648c57210413745678a7e159a300c1d312cd17fe8db867d063a3c522fdc5f703aa43722fcc431002d14c62988f048be714bc04ec37301390e865c48c9f017a2df2009c0130741120e00984828877004c21d40c78026031a2f5c0130bf1161e00985f28b03004c336455f8026157a16ec01305b9019e00980668a73004c331429380260a4a14ac013052914b6009892c8a1f004c618450b802617aa014c01300510086009802089ef004c2c341a78026069a27ac0131451139e009864a835f004c0d744cb8026296a253c013141d116e00988cc80cb004c03244458026111222cc0130bf50d3e009834e88af004c2ff44558026115a217c01308b1104e0098a5c8823004c52b440b802613da15fc01321a10a360098a5084b7004c83742258026096a102c013149d07e60098a4c836f004c42c4091802602420a7c0131b1501de0098a4080c7004c51d405f802628e2026c013146d0126009828c8057004c517401d802628b200cc0130055005e03b80138026006400b843311ad005e00e804d0d7a005c009841500be011c13b804880bf18d442a89d3111d012690c8018808f193c7254017803a149400e85270a2600640d68017008e0124448850b036e2eb200cc8b9003a013428d8019044a))) (q (q (ReplayFast.packedGroup 6 0x439c07482bf0046004a02dc00300b6063e6aa803d057a315a096c151007904660a88c8480b7000c62b803d02a2321402d8119030a0b8a08cc03d02be3a8a02dc03d02a232140668b950006315c6a88479030a061c5e98d490a5e00f4082802d0006315c08e804114de0ca43ed84051bfe022c02d4105870e04a2073c153190903360ae803c81830e0c1bc8d510922353201eccab007a3214001817118ad02c66a8800318ae11e4240811f1a9900f601e8d510162000c62b8cab008205646a9854d02ae2e54016817b09da352420282671a9e01ec1c380cc807b32ac0018c57025a063c6a58397016203042b18d4f195605042ae81330006315c08c804102ae1fe45ca8269005a0ac407384db1a5a022c36b8105133608847e58d571b820e2467b87270f0a00f2082c3970266136c041800318ae2cc437682c31f0e336c6a6837b0209039e05880e70006124c29484251d9e13b20c7c0b10182158c6a78381006632ac29f800318ae01040bd84ed1a92099c03d80cd88a634b2060c00318ae32ac0c78d2d195603046a780c31aa6033441a81330006315c08c8041041a083c3738377072e355c6a5820b00660f0c850420d8182353c6a980cd0266000c62b8cab0232010410684d7156e0e441cf8d4b1a9a355c01983c304160a3a106ccab0182353c06180cd106a04cc058800318ae04640208491099a05c46a68c8506f6055c5ca8269005a020c58886ed06723432060c0cd106a47f409980b10006315c655811916620e6c26b820f091634b4060912101ce04b2060c1330562020c161806500f62864060858e819b04cc655820d1aa6153c6a7839b041e02c426f8249172a09a4202808300ca0332124c00318ae32ac0ab812c841b32ac0018c57031f0564096c171190902c60018c57195601d60be8d548017354c6a884631a95000e00580b1195601d46aa80030a92150c2a38d4f1aa6354409781c28007000c0968d508283030c0c78d4e800702c403a84b10bd602c465581270962002c03a8d5523fa20d483b8c1b235a11946a9811f1a9a0df423e85bd0fa21f5c3d187bb06ce0d841998f8d0006353a08fc89f170a3e1c2da8ca8801702c465580751aaa047c0968d510a8e002c6a684a3028247f48d68de911aa27a20a0c0751aaa02c4655812d1aa2151c08f8140801702c4655812d1aa2049c03a8d550a8e047c23c837d14de1f443e987a31c9a0ee41b08d4b0666002c1068d4f072a0d4c65583bf07c238b45ca420d88f204b46a8837d016232ac093811f00ea35542a38a6f0fa21e8c1b3836106660ee46a587d70f76000e06180030846107c2e783bf227e355a096c0b1195601d46aa906102ee321208fc479016232ac03a853f025a353c2bb80c3092e3534022837b1f2e306c017811f0492428402d83bf0f5a0832124c0b100ea04b42bb84c7025e35540fb91af136601ec1038d2c841b42ac83d8d4b0666450a096c0b100ea04b42b9843305b904b62b48f9720c204b20c7c0c1017602d46868b9517a610a4124412d82d202c60c78151190a02c46a8812d1a9e0e1c03a8d550a8a057c0ae8d53172a0f1c852418f835a02c409680751ed635446a78d550a8a46b40a0c715106904b609680b102be3bf40138f8d235904b60588f97028103c62018d4c81cb05541fb40b1835a04b459880f108f2125c24c848f1a9a011423b8c85031e0e6c06b8a531dfa009c012801f01de039400983bb1836352c1bc8d2d02420984194807b07b241a466d846b041a137c6a98cf7159e05840ef8b95045e02c21ecc7370f460ee2130cd490656353422d8d23188600ac80b8d2d1aae33dc72d82d51221063e03a80f1092e35346a7837b08ee0114247849908f204b45988e531f2e009c0778c1b005e063c194807b018a0eec6a583b90f5a34b4130812100b50eee1cb9129159e137a0c7cd55190a063c6a440f181e23fea14ec2151cb503c603a8d5501e233b41dd89ae80eb223403a42619a5a07f4103820b011633dc6868d57053a352a06cc09f1992352a03ac07501b20b845ca40d981b205840ae814198360fdc6a84129880a353a03acd5101b201d45ca815d01b205846a98465183501d66a880751a9a127c1f99077005a34b46a88129235a0504204808b21062f4c39083bf21a501d61308c8500fa00b46968d5102520364022837d07b227f439287270e5a1cf43d7903f013208bc1df8f97183646b4232906922d2354c66d82b10ac23e0c03a901901c6355c2c48cf70b5a176a1eccf97011646b2130c47701b3036426c8cab04c222347448c8502e60b8a130c3d91a9a10241ec8d4d07d635441f98cab01b20bd424e907704c10fae1ec8d4d20ea3214655817308122f4a1ecc88d01b241dc6a8837d1956011417a8261983600bc6558d51024e46b472c808b9a5a080c04540d999560bd424a849f094235446a6804506fa3e5c60d802f1a5a0fac5ca80d908a611946868d5304c211d48d6408b8116336a130cb31077e46b41ee83e907b2353c5f0826117a503666a8837d008a32ac093853f1d1215346a9848301b20f748d644839d12101406640d99a5a306c017866101b2355c8e4820b0e4e1ebc8d6919b1926162432985de87d73e5c24a8d51195612841f58e890a9a10146a98bd302b605cc64243eb983635442328d53235a0fac23ac4f90a5e20d21fbc4651aa5) (ReplayFast.packedGroup 6 0x1b7c01586810b5100f605883291a5e002c142828100e201d40d6819d182606c401e8ce101920a2c5d5851f1d6e1dfc42487390e9a26e457c819680e3069402f8285016201d406a8329018201c41cb86df094e34bc6ae8d591ab60484177804508d635840aa81611912027c5cb40c1816206b4194845b01c6357a01ecc13036200f44a240bf856e2472058c003016202fc01980c0817f0a040588075017e0aec669808b21d233d401282df1dfa3142064c2811b7e0b3c75780c384b21a24347845b0dd902fe05f80c198a20b7c67a826503222f32058c07506520b5c1408003056e02fc0588963202a385418390e902a623c4623823d16f102c603a8003056e02fc16b81ad016239d46df8dbd0d1e0b2c4a283191232245c6e18e8e816301d400182b7017e0a0414282d7035a0d6c05882cb058e06c40dd831901821a3c14283291b5207d476a81a51d96159c63540c18502000c03a82b701620a140d882c7059606ec05f82d7065236a40fa81a500be0dac2f28192817f11dc7b580331c2a39d4058c31f0632247a03ac07501620b5460a407598120ca460f807508ee2fc40c58265174902c61948c1e81170a0480c40758652307c7368bee805700ac62d40719a5e357c36e8d6480b70c241568efc807b300c26840339f2e0f4477e402b85b633e2013c5f50de5008e1cf8bb68007000c62b8027001632ac17a80748017009c0018c5700162f4c059818501ce2e52005c0231aa2002c60d80e5004635440058c1b0006315c64281891aaa00ac0b083f68057009c5ca80bf0251009e0138bd3004635440018c570016306c276818501ca3212013c027004635440158d550a8a353c019837d01e100ce0118d51004e00ac6aa85451a9e15046a9800308fe315c0058c1b022e00bc02091ad07ba3e34045908306661c7c8468d4c8057008c6a88105004e008c2048d4d080a353c7448ea302aa008c6a8800318ae12046428161172a00ac019802b004e008c6a8800b1836000c62b808b005e01f401e833301ed00f601790e1212d00ce0018c570016306c06e8117005e01041cc8d5703d634341338265011630346a4402b8046002c8d64027804635440138d4d0016306c2328d530006315c0198cab09da05ec6a4826700f600ac080806701c500ce0118d510016306c2328d530566009c6a680231aa2002c60d84651aa646b40018c5700661584071808b020100ce00183d318ad009e0118d510016306c01384651aa646b484183bf07ba353c1c387b9004635440018c570016306c08b802f0e8e1f54870898d098a0bbc6964027804635440018c570902353423c800b235a12d4013811f13d1009e0118d510006315c2408d4d0016306c8d684651026420a011c013004632ac0a0853f0006315c0058c1b022e00bc02084ed02f63524133807b005639640118cab0006315c0138d4f02fa3554276837b021500ae0fd82ea804706b4009c0131a9e008c0018c57195605ec6a484ed02e23214133807b02fa3554061800b1836045c017840904da353467b837b03f623143aa873d01fe0ac44ee802b0a9e0d1a015c07b0006315c0058c1b022e00bc0208b3103d637146ab822f0072085403881e0804704d40098d4f0016306c0118d5308d6352c1cb8c3309be00cc01580c500be3432019c397026a000c8b180c9067e005a015c00b1836008c6a9846b1a960e5c61984790026353c0018c5701ba045c01790991a9a0dec015808b10fd00ae0098d4f213235340058c1b0046354c2358d4b072e30cc23c8135041e00ac0a98b9506f6000c62b80331a920b5c6964033872e000c62b800b1836045c696808b05fe04545e9402b826a002c0018c57190a05b40c280cf04b609845e982ff1a59008e0098d4f0006315c0058c1b022e00bc020815502c232145ca8189030a061c05f8d5517a6352484c83291a9a01ec696837b040e1c9406c874908f20bfc4c640138046004c6424023804e055401380331a96054c5ca802300560efc1ef839b01ae04d400b81f70006315c0058c1b022e00bc01e8bd322c602cc85784910e5a353439d8f9f01fe0a746ab403d8006315c59884051aaa09ac0ca8d488067009c0058c1b02aa11ac6a9402b81b6354a013ccab0006315c276817d0795008e0118235080a000c27640239aaa000c62b823502fa32aa005c03d0232002c6a780138006315c0c4818505c63552005c03d001603245e9812d190a000c0c28c568017004c0968c85082a002c01e815f004615940ae8ab7172a352c1fc8b9900fa02fc1c0907f131e393401e815d172a00b4098800318ae010408381870e4235240fb8329002e01ec1cf89c48047000c0c74013807a057c0668d51070e2e5405f8d53078e1054751812d190a1b4439687d50006315c6a8811d007a06b441a8a6f08c602c46a5400b8046004c01e815f0015008e0098d4b00460e446a683350736353c1bb803d02a2321423c815d172a01f43d3907e804700f40a88c850026352c01984790006315c020815f1aa605745ca83c90312355406082e11a5a0384368811b19b61cb4391802b040e01ea009c03d0006315c02d8151190a004c2b283d280272cc401e805b072e057c6a981510262000c62b8ea1041e0b640ae848b0026009c19e912109f6020c16186ed08b6094401c8fb6802705741cb815f2252450c16886ab095e)) (q (ReplayFast.packedGroup 6 0xac009c325000b00f47078023035a00140b0845f186608941cb868d0f5214f44d78b92800b06b4009800b00f6383c36b8023007a08d46198377073e0e5c61080051a76351c6418b910412195c049400580f603241038039056e048417c877f0f061ce43928005207900e603d8bf11b26024c5bb4023835a12b436b80231db206b409a8153035200f40058bcf00f6004c01c80eb017a08ec03c852d022e2fbc6288a31056e3e4408a41178c4601ec00980eb005a2f3c0208197163a305408b820118aa374475c8c951a8e07ac69d4197847602f4679848d18120b6c17b827b0f0503ae5c38b7716f224fc5c84079807a06a410781ad00263b64477808117de0adc6284039835a004c005803d0352083c0a9832104a200e447e805900f223ba011ced902aa06b409a8153064206a401e800b0046383c107845f046a30cc36f80eb072e3794340825100262e640cb805906ae263a110c983127a0c4448340df8a26037c4d7420f826a10ec5ea4131971e34d2057c0af0261083628b8e8484172d0441a404d809a482c0058d2b11a205444b141fb81060a2474d8331026a083c2c341f5850e02b438640d782a2035a0d3c1a70bd507ce0d281a9002d01863798b8d004e018208cc1190589076e5ef855117b9075616780ab00b1050622586bd0a4e05020c1c57b0305074e22685190e89046e0fe811a83870c444c341bb8a3e3dba0dad209069d061e0c389c6807b06b401e407d951227aa01ecdc302a2057c03e84ad18660edc1cf803c80fb05440ae800b135e14f403d80031a8a32445d0823b00fa2a62075c0eb09b9065e1288b99007223e2033c1ad00cd065615680188323251448e81d3122501fe4a281911cea01fa0c9c4d91f1648ea0c8cc7b123901fe03f891e81cb0394602418f831627ac28e89c68317147c1f3418982be054427d4187821225aa08dc041023633ea0c2c6b301d1060e22586a5013905f61db8454807738d40e2863b0d4e086c188829b0f1a1e2c73087690ee6366473e824100760b041c282070b75033606691b504e235aa0b6cf1f1fca07cc1b8405180a216e20a0c6a91d8104c61da8018825b0c8430141299b563afa08fc1ad049d035606a82528233046437a8cbc823306540c18c3e822b1dfc17c410b801e1c7a082c0e301fd040618f831d129103fe28086a10d66145c038844d052e06d416587bf22b503c618c8440806b112c01a40a597962e8c15c8bc2813f393c00b4061842a005a026c2a50596013421b843100c20196081801680c30a94123815f040901361838061009a0a941498437085610c4032800b12c60b240a88131061a005c10a883680cb14440144061886e0a94030830d00ca0294123406580ca17e2030c065054a020c111822b00c21fcc14a81db05910186032862501e2018415280650c4a08ac078822d00da0b2435a809f003103c61ce8664814b0544165409f802e075404f83b480cb040c4b1404d854a01341654061886e005a026c2a5026601840268445054a04cc03080651c9e20da032c2a5061a054412340618fe6129a026c04d054a1b9c41b80ff06190136099808300ca0a940268eb504460182026c101009a03fc468404d854a04cc1cd8083045a0c0c02680f1046a070c21e80a502d5040678d80ff82a2482a078c13309be104c26b40eb88b219aa074c44d0a2e14040da882d0f7e1a8407181d31032376c038847104160a6c1518fae81cf087c12b86210e11039646c8cd1057634a2070c3210055037e0a5845681b31b2c6e040d782b200a206ac4771f2e05ba067c9eb1b8e26b2066d1b508ca3822033c0670af1032606280bd1735030e18d862e81831c2c421878904de38142ff40b3889e2cca058c5690ada0b7204fc42b23350116022804319f9027637d8c4481370c6420c408f863a1762044c08f0111022e04e8ff4805700ac19540758822143a038c6f90c21016e2d78bcc807b1a3427d40339b9e0592015c00b0659006e4fc805313b5002e00d802b035a256c4ac85010015006e00d805b07d9002e02d800b00661ad479a801b06520fb401e405b8016006c0af82cb0d1e36f201ecd611c2e31bc7678e4880170a0400d800b005606b4194805b202a3d841a290e902a2054c0aa895b12b2140401e405b8502002c015805991e625341888912807b01645cf8ce7047a23aa00dc01b005606b40ce895b12d6147c7578e151c52030c09b8959013625a200dc01b005606b41948277007a0ac4144828112ce069402f837700b634bc62d8041023621b44ad896b11e6193c52f8637108e1fec32e83a3083a419202dc94d063a25aa01ec01b001600ac0d6832912d6069401e815f02a20a04145851f1d5230d46b18c89080e03ac2f7813f129900f6015800b12d60ca47548d2f183e0adc489401b80660a0423b800b007a00ac19482cf1d5237a46448d2f183e006c06f82b71f5e40640fe8cf880b330a415b8d42807b0ca401e401b983e34bc670801b191100ae0158f9702a20ca402c8265186901666e58db8805701d419480b10056258c01e800b1a5e28c462d8db904ba0994045830b17ae33840a98b97222202cc02c403d88ee016a015c071034a017c14280b100ea0354194800b1a5e048415b803d013e25140198c5b00562be4608873f0bca1e146b2820b05f1027e6978b390bea1aac01383ef072e) (ReplayFast.packedGroup 6 0x12244ea84b106ba14ac62c819313f631242fb85f5034d0086502832308b9007e0d08bf2801f0004015400d832e242a003c20502960bc422b400184ce003424e8001000e098c010800300160a047cb801f0366003c5648af514da2d8c05a81fd0061007e0978e53199e0092007c00104260a040038f971bde1624144800d04c60084005801f17fa30246138173030207f45f88c2b1bd6136424f84a100e611e46118e6306fa36c43028c2d0b5a1b7400788090bb5007e00580071f2e00840d9800d05120a0412f801f0002084c6f78321093a098c017802d196e33fc0b9818103fa32346be8deb09b2127c250807308f235c47318db10c0a35fc1bf810a805b000c15b802f1f2e06cc24e8c37005a00c40fe8c7f06aa341426c84a10b2e166c2c24031856e00c426084bb0b1d00c6017868b1cb100b6017803d0b3a384200fcf97016a02e469b8cb50b220f9400f8a55021a02c4035400d8002001c10980210006002c5e08a4b05020c847cb8def174a0adc0168bdf001a34dc04b81aa805b04bc1f78f09199e1aac03f4025804a43a2006c02f093a30dc5f3859d10ad001e1408007001600842f8800100060a1c144832104be098c1338043008e00340188b7f193a2f0402c81fd05620bcc693877c801b34dc2f8817916e6016c5e3802d00b207f41588e0705e6046c3be8761001a10040f7835f17b5011e69b849d0be230fc5d88b791522312c01681fd1c0e216c023853f0ac6068c63587530eaa27f482f8c6718c20fec19d859e808f0ddc5488401088e319c1ea837918c1010e005800704ce098c14380210be20004109804317622de46258c6903fa216c1bb838707120e0400b8c6b19c63184099859d12f9010e005800704ce34dc24e826306420a2414380210be200041098003008600c45bf8c9d178201640168d3303fa0ac457c906517fa0ddc0324043893a05e45b9805b178e2f74016896700b207f4158906508361db2003c04304be098c133800700b605e40058a91071a056c043815700f21c5c5f74043801600c4003c0d10002000c005832104be099c02c86b51c0e0e340ad8157076644741258645000d000601080030016011c64d82b5040602145fe8001012230fc06e8faf0063098c6e440018016011c19280210086015402b800116fe013c0018c9b056a00c45648cb7007a0e1c1c1837d196a32c4659811706763ea41fd409180860ddc097805e810b002c02383250042010c02a805700022dfc042815704ce37a41c640858016011c19280210086015402b800116fe03441bb8c5d010a37240768103042e005a042c00b008e0c94010804300aa015c0008b7f01a2013c1bb800319360ad401890770256005c10b8cbf007a0dfc24b8cb28003326c1018003056a08f4000877f05e60be436b80a905f602ac38340438016011c05d82c718ba010c7cb8dc88087002c02380bb05920a9c62e8c9d00861a6416391570042326c1018003056a00c414088f3020608f45bf80d101da085c0488a1f03ca005c65a8085073e2f0465b80b9153d03b6023800b00060b1c64d8c5d193a3f2c0108203056a32fc2d580ed05e63e5c2f840ed8efa1dfc3b0875903da25a205dc0210006002c0238c9b056a0a0447780210016011c64d8003056a0a04192823f0466099c5e08321128e244c35f831704ee0a2448e857104c631ec327832f1b9220ac2e1818d0de6223465e4047850204d40bb80bb022a0c841338021064a0c5c005827705120a141318046817747441638177026a0084001800b04ce070c02f8f9702ae0ddc24e820300620494390800101f5011e24e820300060ad401881cb093a04dc023835518e222340768cff19aa0df467e40478006016416786bf056a0494169816503463adc28f88430f1202ec5ba830111da183402340bb80060ad405d891b047e011e20d804682cb0b3c10182b50ea21d4c3ac878103920be47df8570822b05dc0108003026a0a04192800b05120c84133849d03860e347cb816502d207541bb805f025e0b741458e1b022a26da0eac203056a00c40e5c1250e462fcc3ca81d50629070e133800b058e3e5c1c6411582e604520bbc267001634dc14081ab016a025e1eb8a4b0512097c2e38591003e021c1c68bb91f2e04340bb816907c62f92000c7591c9a0ad411e8001012d04d6010800304c63304021828904ce04d45e281790396311c039812b025e301c0e18ce5005e0adc07684d9030230dc6748ceb094233547318db11b4d070e0e18bc4839705e46238deb038705cc63e41978386251209ac0b504ce2f1205dc00300620ad410183130f2a1e043ad872305f2072c7b983770dae175c2c4860718ba3412054c00319360ad418987950eb63dcc62e8c9c8043002c65380bb026a099c5e68173190641d46a0800b017600845c8815b1a863e5c2328c1480432c740058ca7015202ec09a888d181e35042a68d43080a2f340b98c8307fa00841818deb07ea0f8c1e240218016303c09a8ca71a8215346a18b1d080a2f340b98c8309de02ec010865f07c637aa09acca71a8a060409a40bb84ce11ca054c00b194e02ec0cb81a30e9e1cd413380a91799065e6f98f971b7504d61338bcc822f18b431283e10c4d04560ed8bc081d717144f040939e160c9c502407987b634c201ecca7196e30dc65f40399bd64184035882e8047)))) (q (q (q (ReplayFast.packedGroup 6 0x248435489950d7601ac4c786cd099e13344a7829900e2264c261899512421aa435d894f053201c44c986ff0c9e147c8df8d9d1b4225b4079815b0cf20abc47d805f04a101e68ed804280d71aec2be89950dee204422588431cae253a033c94f005a265479a896d053e0c6c2bf884510861f343c4806711f610d403581d7131d01ae09b8f351b3a3772033cf3512da15fc4218845053e1afc03385c30d6a020c37b85a1133a15ec35285c50306023c41189a3131e264c22486cb0b723b9c0b684910779019e35a802d132a019c0e78b37227a26742bd86a5129e3cd44b6831b1fc6147c5058993021e263c20a8d9d0a6a05242af4067805a26544a788fb0c9e3cd44b6821b0afe20ac42281370f9a37740eb91fa80c72e7411c8ce480b71bc406c8c5280a3147c09a4033809a04a403c81de803b00cc00e852f0a720076757831701ca385426c8f3102321a6400e840701ca00cc70a808d00b610241a081f5018e089c380805102de0f6c51a4051855a3cd4890801d00661014033401d81ca089c18b801d02ea0c3a00ec033062e089c13a870d025a045c0a181471d5e405427b8019003a1a645d9836f00a20d0434e80ec806738a40728317060e3854019806309b205da031c033062e38540a18147202a006400e836d00c60ed2019c30701ca0c5c7148e150066136429e8118806701ac0728317006614e2035c0e5062e38a470a8f31060e053479a80e7044e1c040ab808700d6050c6cb901500321a2434c8a85170202941ed83af015e102426c8ca5052205ec62040a59e6a039418b8e291c2a3cc4113806b1b2e4054043814300321a245428b8102ae0c1c0a680e70eba05fc052853d0d5a0ed2035c087044e34c47c0827280c7089c38081170e1a10341ea80dc8067405470a8143028e3abc3478f35006600640318f97224201aa072ce2901c9039e4a3831f1225039618b82270302002c0ce8f35060e06b470a8143028e04dc0aa815302a23abc80a84e30032039c34786992032065c0a688690a7a01ac25880e5063e276c75289ea81cb244c4ac895b0a0203920a6ce7b0299065e479831f121905d68de8174832b0eb41f888ac831b361c0394189900a3d6c5de4131810a04c405a40eb81d6279202ac523027e113c35b829f104a042418c824d0ef21f2c29040158c7a275c02a89e90a320c1c4c3813f0a023ccc3f38e370726192400a40559356275c0c489ff00aa25a20c4c9ab13ae0c1c4c3809b13d211ec2c0853313863dac8858968813719342be813f0c6a0e9420b84e90fc61ecc3fd8a7f245e0f3c1728659043a173c3b540558d9e0c1c4c383191d2a39d44f489c301360154284890a830b25b41a4897e82ef26bc29e817706b1060623b8e031df905e627f8205019d05de3888bbe82e71a8c48e4169927a171449a41659e9209448a68d9a829b27ac09ac51913b5012e22684bb0836012a099cfef12b500be017857e826310040394007800e3cb2097c45123d23fda095c67d052e2a6a085c21f021500e63298038800f07ec003404d809a001a094c665000d04960e38006823f31cc003411b887e001a08bceab000d04562fe8006821b3784003410b8b92001a082d113000d040e32990ce81ff194c64a40fb8ca6324a076c6530b2903763298c3881a306bc00340c18996001a05dc653152902e641b8006816b1b9400340b38b32001a058c5e1000d02ae2528006815341e40034097a176001a049c6531d6502467188006811738bc00340858bd2001a03fc643000d01e631f800680e719ac003406b86da12aa02dc2ab032900ce20384090286051c380869905560c1400c816f0066160c1f4834080af12f407f40518d1e014202ac5230165013e18e80c0808f19140e881b4807b1b34355802b0dde12bc000803c8087003c1984025a186062469c40218d7a0a6c17e4007800e27540238985027e010c4f380211cee3ccc01283170086279c00389d51c0a09bc1928a06804b013c5028047130a010c4f3800713aa009429d8185140d013e02389850086279c00389d51cd23f9c5034047804a12144b38a070086279c00389d5004a011c027813708260414502404f940e010c4f3800713aa13c455c4047940e010c4f3800713aa13c427289428087009429780250086132408f404392ce009450286b90086281c297831f023e00942978021000e27542f9838f1d3a0a0c4d34043804a14c41ba4021800e275401285251cea281a003c025000e480c4f34007800e009428f8021140d00f626684e6800f009429a803d140e0094228808b13f6001c4c2831d0bce21243a688430f12211c40387b31b4213fc6ce8137076e1bfc4b38b7503fe2424306861b09fa31544d38aa713e2010c2078365014e0d7413e819b0b660b6c0984043934e105471d403d804a008629d8ef700410096012896680631bec2278128805f060c422402da43200049094025804a281c18389851b7e180450240259382149c016898508861f34012402d9e6a00b44e0894305320c7c29386f702121b1422586a91e7227ec01781e305d21de43bd8e57108a183c2ee402f8d961b1489285c113e20d744108460805b0c7c4e08527140a00b44a184410ef62114049402d940a3cd40a640258ef6259c4e081d713ce112c17d81830c260dd44f881e312ce270408486c51d2e281c2938363090e) (ReplayFast.packedGroup 6 0x59a073c9d3001601ec6c08ba11f6e08ec00140d99b022e84002805f082e0f246bc8d6f02d606a407d4095812a014401380050a22039c06c811107ba3fc40af8f9713410446417800b02be25ca073c051004e03640888bf901cd044632589a081cf069400590eb102903660aa8042812b0144002850d00be105c6bc8245012a36740ac89a51fe2420c764409580a2008c1058d7c80a3014407691db01b1014600280511976008c6d080ec80a30014028850d0a3e025406fd1bf0029025600280df01cd009e021802702c2054c8be80ec804f0444013816102a636048be8e54804f0014088805f082e35e406980ff1afa024c6b78095197a32ec0138ec68223010c1d681a502c2057461581111afa1c3c26f411188ca3602086c4651af90426005816102aa057c03d8b9b19163094001895d1a7504164e9805f0a0e04060168004815f026c0024021815e0082003c0af000d03d6057817881e702bc0cb40ed815e0532028c0af00a103ae057818681cf02bc27940e5815e367a06fc0af01bd0366057818e81af02bc06b401b815e006a029c0af00a500a60578028819f02bc06740d5815e1c1a068c0af059d032e0578e78818f02bc4fc40c1815e14f2055c0af12d502960578a08814702bc4e3409f815e262a047c0af1405021e057890c80b702bc4ed4049815e251a013c19d02c62e840658549037a2e6a002c005004d00be05780230051001601789cb015e113400286a512b60a7c17d802f1cf215ec4f5835b0d7e208c3c587e1029a04fc916402f92b601244da80af000a00bc04380270436016c17d82b105161a9c2bd844b0b4e27aa043c05b120500be05788351256001c0248027000a27ac4da802f12b5016e05780870146012401382fb00460d6c04f864900be20d404180050b12023c2e1805b195203aa047c0af000a023c3fe409f815e009c17d835b0092028c002809f0d4a02940e0869e814b02bc00286330b26023e3fb89eb011e363c32780a4814702bc0608087810e019c41a409f86860d24884805e810f02bc0248027000a15ec4f589b51256193c0a04049800a021c024878d1cc2476402f883d0382003c55382508093256c043883508a2009c0028589013e143477691091de6028c09b8893072a03540ff881f00920864706409f813e02bc4f5409f800a017c1a48589106a021c36686ff013e130c041892b076e3a046ce853501562794075812f14420d74413409f815e009c4ad80050b1220d402f809f000e15fc4238e610ffa3a04075409f804e0bec04382811b3a36840a2815b055e0942043c0af106a009c4f5895b1206086c04380070c9e4022043c0af120627ac01382fb000a0a2c49590f5038a1e34730883d007b476402f402781c225e2008c1d1183100164f08087166e240c05789eb12b61afc04380e106b630f44f480071bea21143e6877b12f2086c327882b026e211c09f813d0272272c0028d9d015e021c4f486b513d6001c327895b053e1afc15888b3116e26d4011808f022604241748f5514f212dc2258c5914f607f417c848913ca48bc3be833703ce0042002c0af010e038461e89e900020cc401e81a50352001427a86f3004e027a060c0071069021e05789eb0182193c06380e1015e27ac4bc828b010d031e32389d3043e017c26980af13d6256c35f80c10c9e272c0a68dfc8183047c41a40af864a00aa053c9d3002902962ee857512a9008673c892513b626c44bb88ff0d52112c01040238046010a04dc50700bd023e016818a811b1aac77340878266240a03ec0a7032901c622685170a0218aa02ac05d139d00e63cf8725069609e42ea865a802b01c402f8055082e14fc00a803913b601f4504814d0fb901f602f80151316015401c89db0a7e053404d8a031ea6170c2f1866880d70a040b2403980d6015400a845100be14fc8ed8d9d1d0214d45018663141200e4897406b80be015420b853f002a262c2588043033a01ac4ed80cf0ab648dc3f64071802a25ac02f8055082e14fc4e3818f00fa12cc7e881d680ab005401689ea802b47ac31e8e75002a272c4ac89b1244a015412281110966370c63540559396017c20b8dc31aea12cc4d840158c7a39d400a85230a3226d200ace75002a25c431e89b500be0c9471e809b137d005631e805f002a256c3378dbf12d1005602f863d074a00543368978802b1b140848055104a005432880f480bf017c4d6830712da253c038898f010e264c21c8ef71355021e02f89ad060e25b402a8dbf135501c602f8e751359019e007810502360304086405f80be00b44ca405f8e06017c0708e6680bf14fc4a78071010e017c033899309ca2482043c703011a26540038087124102360688042810f14fc02f8993129e1394038c01d0201017e02f8070800f003c198802b000e030400286f280e301c4060804280e31bcc035c04323b6008a02fc06b1b5a01ac366894f00be1aac4ce85c51c52367429a896d025e0c6c746405f80d61b344a7805f0dd6170c714896d063637ec1ae85351fed01ae0338921131e01c403589a280e31b2c03886ab0bc6017c3754071932a204442280671242253c37b86291339017e258899500ce248437b805f134601c44c7851b0d7a204422588450f9a37b41ae894f1dbe32644ce407192421aa44ca864f1d0239544c9844d0a2e2ffc4a7405f80ce)) (q (ReplayFast.packedGroup 6 0x1f40cc4009820200e452f88470ff63f3c02f850d03f2002c00b802310861e24403851f003e193c013810f0cb600f413c8041034a06a42858025137e00244b84025820200e400b802314be211c3fd8fcf00be143428f8027021e01041db864f0cb600f42598024808314fc0144025801606940d4802521860184776815300c500f6080841b083a005c011803914be21143e6851f00161b5c47e8853109e1af425981d709aa041c7358d40804f005c01181010a7e002c72383510bee07cc014401781c2007c01391d9002e18dc0234017804e476400f80470096193c080803914be211c3fd80450cb6010420a802723b20efc01e847910861e24403851f003e002c117801704f200244e885e3174e0da42f681b1015a0192004c21b1bf616c4407833720f61e943d583ab0ec6002409e8b7503d1012e32781010072297c42380450082009c8ec83bf007a11e400f8f5313a215f46fd89d311fe086c917833720f61e941d58959027a20aa022c1010082106c20e8415004e476401e803914be212438d8847003e193c00585c30cae3d4c4e8857d0b8a173c4e7808d22e612c4022804793a623fa022c1c1115222941df87690a3e1bdc10d801704861ad4023806f09fe02642aa872d033e1c8a020c01f004e476445488a5007a040401c8a5f10921c6c4218789108a1dec42387fb0a3e193c00586d70cba043c10485c31ea6274435d805d0b9a273c04684b10ab2067c0d089d30e4e23fc3c286790436256417c829f0ce60b9a013c03d004e002c080803914be211c3fd805f1f9e170c20b851f0a7e193c7a980410cf201145c184b11dce02340418168808b13fc06d40418016040401c8a5f108e1fec02f8fcf0b86105c28f86091bb22e0c258808c804f002c080803914be211c3fd805f1f9e170c20b851f0a7e007c0138e55170612c47a9808d00aa2742013c05f045e040401c8a5f108e1fec7e7864f05ca09dc20b88490e9a1ecc28f91db1b3a368429a813709fe056c01383cd170606ec1d0838b024e0b3201ec01f12ee00f4080803914be211c3fd851f08a21bfc00586cd020236848ec84ff00be105c7e78b830b8612c41d8403d803e25dc080803914be211c3fd804119723f3c01e4041803e3a044bb4039803a3aa200fc0e10a4a3aa4080826f1c0a013c02280e11d52040413787c71c0a1494005894d09ca202c2808ab9123a017c09b80830d6a00e400f85c300a23d4c7738397197212c432285fb082211bc0f980a11dfd007e01c852501c23aa4080826f1c0a202c02f80710c1614044a686bf00962ae422684e510f221f452f88450ef61f1c00586d7065e0164020820d08da05c400f867080b309e44e988f48083038408084bf1d5201c43058525021e253435f832f018a139400583a70a02012c43c887d008a1b5c07b87210e4e37ec3c9878513060c5417c83731a4900e607081011d522534272891d157204ec292826f1c0a202c02f807107520e9c30a860b0a021afc025844d10f221f40228a5f108e1fec3e388450c9e1bdc1a189d311ea0144197810f04f200e433a84bf08ce439415088228073067c0d080390e7a23dc2a887210f3a0102028c5c31ea63d0465c404581c23aa4080826f1c0a1494022804f827e2a8a022c0e11d52040413787cf12e2075c4a6404188e211bc352834a807f2d5c0554027808200fc0cd4017924a19e44bb400b805a002a006c9d7124a313c47f400b8006005c01380050086002c0b0815502be01ec006840508120324084841b005609b45e78045009e1b0c5c881dd16ed013e5bd8c8317e2048413f400d802e010c0af815502c2002c0068023041625ea006c005004e005c27f800301c2010c0b0815500da30d4662800d0452057c0d28535009e1a3c34c828d055214441da836d069a1aba006c06b001a014402c406d802e010c0af816101c2000c27f8027000a3dac77e853501de00ac027c317059601ac2f7800d01a2016402785cb02e6236c028c2ed0321005e070802700da14d400280170a0203e200bc0030086014400281a50352002c03d80171aee063420d841d21d635ec049814f07f205740664093842a08446738d01046e350a00bc00b00f606a40d28051004e109c2008405134a005c6b9849d17c635ec0fb80b706fa024c64788c31f2e30a40ee8d428127054c0a88b9f1852048c42d406d804e030410280230a2600bc005807b033a001410580d500da270c499896880db1acc85c865708590146013806d00a202bc06083b7000a017c20b8d77048a101424d818902a6230a028c06d000a017c20b802700a235dc0698093048a101407f8d6d1af602544028deb177902560ae8469185101b6002805f082e18d40138513008606740d4800b00f601b423c91db00a2032c6bb8b69173e155c20080bb01f602f43f88d731b0635b4104865507820ee430e87ab04621dba036c043001601ec0d4800500be105c013802301820edc85b80af1aee2e7c6bd8c6f080a040c05d811d17c60ddc6c1820910b50146289853500be001428180cf1322478c42387fb1f9e26a46ef4027800a009c0288ba1012a360406c805f082e0f246bc8d6f01ba03ec1ca806d0352139c65d40d981b2014404a8d81004e2e84021800b02a2000c03d8c2b0476039c011810c81cf274c8ed8fb681b30254028802722fa036407389a11f2e) (ReplayFast.packedGroup 5 0x6a004c0e5018e002c00480ab010e012405285a30ee21ddc00880f1013d004600e84408017014c02d80d1229607e400280f500be12cc01a40098002031c072805300b60124043800f0896002437d809f02962b4c7d88cad0065002605586c508f21a9c14c857b0f3639843f785c3003d000600480010146002c016800509661ad4089802301d631aa005c0090002028c00880490016016c00a820503f200b405584ff00be00143628299082e112c2598ed10c3219fa00ac009013e00540438049002e1e2c7e683190155005e00480490002028c008809f08961a9c2bd809d0155005600480a680170024029801080030024000800b13a6021a005c009002e016c070809f027e00b400280ed15461f9c71b8009002e016c070803f013d0006004801500be005c02d800b0d9a00442c48053005a00ac212807701da000483580fc802f00248ec80de802300240708015018e005c00880490d52027c14d89d301a2002c891808f0afa1914043821b0df6006405186c10a9600c43c5805b1de204dc217401981c2002400a89d300220124043809f004e00142df91d900b500460058009018e038400a8645002e1aac68586b500220b2400c86930111005e00480e1013e00544e980870436031c322800b06a2005c024802d002217ec00281f30156074c02d850d081614d401740178012038404f801513a6021c10d86fb0016031c158829b06224064892808f002e076401280270146152c3c58e330155009e004800b107e031a012c0050012038404f801513a6021c188829b0436031c32287050c3e016a00bc00b0012031c2fb86ab002e399400fc0230de5005e00480c701c2005400585f70d5607344e982b1150a027c04383110536086c32280050e0a016c28681b702f900260128009003e005c4d88023020200e452f88490e36147c2598026804b002400f802511fe18dc00b81010a7e03044d888a9114a008c01c8a5f108a1f3442387fb0202106c20e86bd0a3e193c00586d70966075c26a8d3f020e0e8c6f34025804a274c02f4025802e007c00489b110660402004c0170046040401c8a5f10921c6c28f800913a6017c20b8025004f14fc2ac8553033a13fc01440258012040401c8a5f10921c6c28f8417004a06740828556804b002400b8023020200e452f88470ff63f3c32782e50716105c012822f0f6614fc01484ff079a06ec0cf81a10599009625988a08013002c00b80231eda002c00b81010a7e008c1db86ff0072297c424874d108e1fec28f8fcf00be143400491771f7a3bb40a280d702923c3c0128415021e18c472383c50d5601d40dc9172804b04dc020819d02a6))) (q (q (ReplayFast.packedGroup 4 0x54026809b07fe00042258009000a146c02689530dee095475491f512d2002c3508b5f108a208c3e1812a802b00244a2892322ea244a009c001001e022c02f80070152244c49189351b121efc3e481d68023038400080110dae0014004851f001e0054754801310e225348938e370076212c4b085e701622592009c00100123aa4002851f001e08bc15880130f1621147e685e71306047c0f88e8106d204c404280b512fe07840f9819300e6100c0df401380020024754800f0026210c3c48fcd015200043d0800f12fe1fbc6cc85c30172000408a8184802700040028009023e147c75485e70d7e1dcc3d082990dee004c00b86a7038a00dc0348d98802f27b40f8836903e6010a009c001045e0ac4110802b0086025c8ed80128023005407080050012147c754801110861e247e689870036253200ac019003a00240078005002a147c00b8906803b000403380198032242c004800511e6006e071842080330004085401780020214059805f0162241405a827d012204c404081930692317a00ac00101e60014004851f0bce21143e18125023e017c48280791b1223f2008c0091e9e002e004832712d10026004800b0002047a004c0010012019c005c0e101a9002600080090016013406a400b8012001e000802d000d002600480a300f2) (ReplayFast.packedGroup 2 0x340038009000a09bc00887c70d42000c00486b3000a113428084bd01d2206405f8470801b0004003800b01da003c004800512ee275c18e800d0b6e01fc2e18128800f00040058005000e0134009401180220022009c0091d5203e402b8011957204fc4c3400b80f2000400280110026082c256800f0116)) (q (ReplayFast.packedGroup 1 0x247548b351299000e00280091d521392000c0010006001c00580ed00122564070897700ce23fc2f780c3004202444e8400381c2000c18b802a8007) (ReplayFast.packedGroup 0 0xb4003800101c200240028ea90016000c59a891c8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26761 : (runProg 6 (evenMask 217) (s26761,get4 s26761 0) p26761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 29] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h62 h64 h78 h87 h91 h92 h94 h96 h103 h106 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u117 (R u103 (R u87 Z2848 87) 103) 117)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26761 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z982 4),Z5867,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2008 103),(R Z7085 u94 94),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2715⟩,⟨⟨(R u1 Z182 1),Z4480,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z6210,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2198,(R (R Z7342 u64 64) u128 128),Z2198,Z2198⟩,(R u121 Z2930 121)⟩,⟨⟨(R u78 Z472 78),Z5174,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1473,Z6482,Z1473,Z1473⟩,⟨(R u42 Z2349 42),(R (R Z7629 u64 64) u128 128),(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z714 15),Z5576,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1831 4),(R Z6795 u92 92),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7850 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),Z6006,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2053 u39 39),(R (R Z7151 u64 64) u128 128),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u117 Z2739 117)⟩,⟨⟨(R u78 Z263 78),(R (R Z4615 u62 62) u126 126),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1250 57),Z6270,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2234,(R (R Z7433 u64 64) u128 128),Z2234,Z2234⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u4 Z560 4),(R (R Z5361 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z6538 u94 94),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2413,(R (R Z7688 u92 92) u94 94),Z2413,Z2413⟩,Z3352⟩,⟨⟨(R u15 Z767 15),Z5699,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1865,(R (R Z6882 u64 64) u128 128),Z1865,Z1865⟩,Z2606,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3881,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,Z6078,Z1098,Z1098⟩,⟨Z2072,(R Z7204 u92 92),Z2072,Z2072⟩,(R u117 Z2782 117)⟩,⟨⟨(R u4 Z351 4),Z4680,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1313,Z6334,Z1313,Z1313⟩,⟨(R u42 Z2256 42),(R (R Z7500 u64 64) u128 128),(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u57 Z3013 57)⟩,⟨⟨Z619,Z5412,Z619,Z619⟩,⟨Z1706,Z6630,Z1706,Z1706⟩,⟨Z2455,(R (R (R Z7726 u64 64) u92 92) u128 128),Z2455,Z2455⟩,Z3420⟩,⟨⟨Z864,(R (R Z5812 u62 62) u126 126),Z864,Z864⟩,⟨Z1931,(R (R Z6945 u64 64) u128 128),Z1931,Z1931⟩,(R Z2665 u119 119),Z3708⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4310,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1158 87),Z6150,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u42 Z2145 42),(R (R Z7271 u64 64) u128 128),(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z2904⟩,⟨⟨(R u1 Z398 1),Z4726,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1361,(R (R Z6398 u64 64) u128 128),Z1361,Z1361⟩,⟨Z2295,(R (R Z7538 u64 64) u128 128),Z2295,Z2295⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z693 78),(R (R (R Z5497 u62 62) u91 91) u126 126),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1787 u39 39),(R (R Z6686 u64 64) u128 128),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2484,(R (R Z7793 u64 64) u128 128),Z2484,Z2484⟩,Z3498⟩,⟨⟨Z916,(R (R Z5841 u62 62) u126 126),Z916,Z916⟩,⟨Z1963,Z7031,Z1963,Z1963⟩,Z2693,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3793,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z989 4),(R (R Z5872 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2021 103),(R (R Z7106 u64 64) u128 128),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u53 Z2722 53)⟩,⟨⟨(R u65 Z207 65),Z4496,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z6222,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2215,(R (R Z7369 u64 64) u128 128),Z2215,Z2215⟩,(R u121 Z2934 121)⟩,⟨⟨(R u15 Z512 15),(R (R Z5188 u62 62) u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1496 u94 94),(R (R Z6494 u92 92) u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2376,(R (R (R Z7642 u64 64) u92 92) u128 128),Z2376,Z2376⟩,(R Z3234 u64 64)⟩,⟨⟨(R u15 Z718 15),Z5585,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1837 4),Z6826,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2560,Z3591⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z6022,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u103 Z2058 103),(R (R Z7169 u64 64) u128 128),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u117 Z2748 117)⟩,⟨⟨(R (R Z304 u23 23) u39 39),(R (R Z4643 u62 62) u126 126),(R (R Z304 u23 23) u39 39),(R (R Z304 u23 23) u39 39)⟩,⟨(R u121 Z1271 121),Z6286,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2238,(R Z7449 u94 94),Z2238,Z2238⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u4 Z566 4),Z5399,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1640 96),(R Z6554 u94 94),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2428,(R (R Z7693 u92 92) u94 94),Z2428,Z2428⟩,Z3359⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5704,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u53 Z1891 53),Z6902,(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2610,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3885,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,(R (R Z6098 u64 64) u128 128),Z1105,Z1105⟩,⟨Z2083,Z7224,Z2083,Z2083⟩,(R u117 Z2789 117)⟩,⟨⟨(R u68 Z365 68),Z4696,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z6348 u64 64) u128 128),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2274,(R Z7513 u92 92),Z2274,Z2274⟩,(R u121 Z3026 121)⟩,⟨⟨(R u78 Z634 78),(R Z5419 u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u42 Z1729 42),Z6646,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2463,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2463,Z2463⟩,Z3427⟩,⟨⟨Z888,Z5819,Z888,Z888⟩,⟨Z1942,(R (R Z6981 u64 64) u128 128),Z1942,Z1942⟩,Z2669,Z3716⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4350 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1167 87),Z6162,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u42 Z2151 42),(R (R Z7282 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R Z4732 u62 62) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1367,Z6422,Z1367,Z1367⟩,⟨Z2319,(R (R Z7565 u64 64) u128 128),Z2319,Z2319⟩,Z3092⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R (R Z5506 u62 62) u91 91) u126 126),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u103 Z1797 103),(R (R Z6697 u64 64) u128 128),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2491,(R (R Z7807 u64 64) u128 128),Z2491,Z2491⟩,Z3531⟩,⟨⟨(R Z938 u23 23),(R (R Z5850 u62 62) u126 126),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1967,Z7039,Z1967,Z1967⟩,Z2697,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),Z5970,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u103 Z2028 103) u119 119),(R Z7123 u92 92),(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,(R u53 Z2728 53)⟩,⟨⟨(R u65 Z219 65),Z4592,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1224,(R (R Z6232 u64 64) u128 128),Z1224,Z1224⟩,⟨Z2220,(R (R Z7396 u64 64) u128 128),Z2220,Z2220⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5322 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1505,(R Z6514 u92 92),Z1505,Z1505⟩,⟨(R (R Z2395 u106 106) u126 126),Z7663,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨(R u15 Z722 15),Z5684,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1853 68),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2582,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3860,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,Z6038,Z1079,Z1079⟩,⟨(R u103 Z2062 103),Z7179,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2753⟩,⟨⟨Z334,Z4656,Z334,Z334⟩,⟨Z1288,Z6302,Z1288,Z1288⟩,⟨Z2242,(R (R Z7467 u64 64) u128 128),Z2242,Z2242⟩,Z2999⟩,⟨⟨(R u68 Z583 68),Z5404,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R (R Z6568 u64 64) u94 94) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2433,(R Z7707 u92 92),Z2433,Z2433⟩,Z3378⟩,⟨⟨(R u96 Z804 96),(R (R Z5794 u62 62) u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 Z1905 117),(R (R Z6916 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2635,Z3671⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4182 u62 62) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1123 u94 94),Z6110,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2121 121),(R (R (R Z7247 u64 64) u92 92) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u68 Z372 68),(R (R Z4713 u62 62) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z6362 u94 94),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2285,(R Z7518 u92 92),Z2285,Z2285⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z679 78),(R Z5476 u91 91),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1750,Z6662,Z1750,Z1750⟩,⟨Z2472,(R (R (R Z7762 u64 64) u94 94) u128 128),Z2472,Z2472⟩,Z3470⟩,⟨⟨Z899,(R (R Z5830 u62 62) u126 126),Z899,Z899⟩,⟨Z1949,(R Z6997 u94 94),Z1949,Z1949⟩,Z2677,Z3725⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R u87 Z1178 87) u119 119),Z6174,(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨(R u42 Z2159 42),Z7290,(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z428 65),Z5087,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1404,Z6442,Z1404,Z1404⟩,⟨Z2334,(R (R Z7577 u64 64) u128 128),Z2334,Z2334⟩,(R Z3102 u92 92)⟩,⟨⟨(R u15 Z706 15),(R (R Z5557 u62 62) u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1805,(R (R Z6710 u64 64) u128 128),Z1805,Z1805⟩,⟨Z2502,(R (R Z7826 u64 64) u128 128),Z2502,Z2502⟩,Z3563⟩,⟨⟨(R u87 Z950 87),(R (R Z5858 u62 62) u126 126),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1972,(R (R Z7067 u64 64) u128 128),Z1972,Z1972⟩,Z2704,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5985 u92 92),Z1023,Z1023⟩,⟨Z2045,(R Z7133 u94 94),Z2045,Z2045⟩,(R u53 Z2733 53)⟩,⟨⟨(R Z250 u14 14),Z4604,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1239 57),Z6246,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,Z7408,Z2225,Z2225⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z551 4),Z5333,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u15 Z1565 15),(R (R (R Z6529 u64 64) u92 92) u128 128),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2405 15),(R (R Z7681 u64 64) u128 128),(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3331⟩,⟨⟨(R u15 Z729 15),Z5694,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1860 68),(R (R Z6862 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2600,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,Z6054,Z1088,Z1088⟩,⟨Z2067,Z7193,Z2067,Z2067⟩,(R u53 Z2759 53)⟩,⟨⟨(R u4 Z341 4),(R (R Z4668 u62 62) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,Z6318,Z1302,Z1302⟩,⟨Z2248,Z7483,Z2248,Z2248⟩,(R u57 Z3003 57)⟩,⟨⟨(R u15 Z611 15),Z5408,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1680,(R (R Z6600 u64 64) u128 128),Z1680,Z1680⟩,⟨(R u103 Z2441 103),(R Z7720 u92 92),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3413⟩,⟨⟨(R u65 Z843 65),Z5802,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z6931 u64 64) u128 128),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R Z2660 u119 119),Z3691⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4303,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1127 u94 94),(R Z6126 u92 92),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2128 121),Z7262,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z379 68),(R (R Z4721 u62 62) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1348,Z6382,Z1348,Z1348⟩,⟨(R Z2291 u106 106),(R Z7528 u94 94),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3061⟩,⟨⟨(R u78 Z685 78),(R (R (R Z5486 u62 62) u91 91) u126 126),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1763 u106 106),Z6674,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2479 u64 64),(R (R Z7775 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3489⟩,⟨⟨Z911,Z5836,Z911,Z911⟩,⟨Z1955,(R (R Z7015 u64 64) u128 128),Z1955,Z1955⟩,Z2684,Z3730⟩⟩,⟨⟨⟨Z175,(R (R Z4413 u62 62) u126 126),Z175,Z175⟩,⟨Z1195,(R Z6194 u94 94),Z1195,Z1195⟩,⟨Z2189,Z7304,Z2189,Z2189⟩,(R u57 Z2926 57)⟩,⟨⟨Z440,Z5134,Z440,Z440⟩,⟨(R Z1420 u32 32),Z6462,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2345,(R (R Z7604 u64 64) u128 128),Z2345,Z2345⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z710 15),(R (R Z5570 u62 62) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1822 4),(R (R Z6763 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2506 u128 128),(R (R Z7841 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3574⟩,⟨⟨(R u4 Z973 4),(R (R Z5862 u62 62) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1976,Z7077,Z1976,Z1976⟩,Z2709,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z984 4),(R (R Z5868 u62 62) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2010 103),Z7086,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2716⟩,⟨⟨(R u1 Z193 1),Z4488,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u87 Z1212 87),Z6214,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2207,(R (R (R Z7352 u64 64) u92 92) u128 128),Z2207,Z2207⟩,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z478 78),(R (R Z5176 u62 62) u126 126),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1487,Z6486,Z1487,Z1487⟩,⟨Z2350,(R (R Z7631 u64 64) u128 128),Z2350,Z2350⟩,Z3211⟩,⟨⟨(R u15 Z715 15),(R (R Z5579 u62 62) u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1833 4),Z6803,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7851 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),Z6010,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2055 u39 39),(R (R Z7157 u64 64) u128 128),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u78 Z274 78),(R (R Z4616 u62 62) u126 126),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1254 57),Z6274,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2235,(R (R Z7434 u92 92) u94 94),Z2235,Z2235⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z561 4),(R (R Z5388 u62 62) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1583 96),(R Z6542 u94 94),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2414 15),(R (R Z7689 u92 92) u94 94),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3353⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5700 u62 62) u126 126),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1871,Z6898,Z1871,Z1871⟩,Z2607,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3882,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1099,Z6082,Z1099,Z1099⟩,⟨Z2073,(R Z7205 u94 94),Z2073,Z2073⟩,(R u117 Z2783 117)⟩,⟨⟨(R u4 Z352 4),Z4683,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1322,Z6338,Z1322,Z1322⟩,⟨(R u42 Z2258 42),Z7509,(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z631 78),(R (R Z5413 u62 62) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1712,Z6634,Z1712,Z1712⟩,⟨Z2458,(R (R (R Z7729 u64 64) u92 92) u128 128),Z2458,Z2458⟩,Z3422⟩,⟨⟨Z879,(R (R Z5814 u62 62) u126 126),Z879,Z879⟩,⟨Z1935,Z6956,Z1935,Z1935⟩,Z2666,Z3710⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4312,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1160 87),Z6153,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u42 Z2147 42),Z7274,(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z404 1),(R (R Z4729 u62 62) u126 126),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1362,Z6402,Z1362,Z1362⟩,⟨Z2299,(R (R Z7545 u64 64) u128 128),Z2299,Z2299⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z696 78),(R Z5500 u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1788 u39 39),(R (R Z6688 u64 64) u128 128),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2485,(R (R Z7795 u64 64) u128 128),Z2485,Z2485⟩,Z3505⟩,⟨⟨Z917,Z5843,Z917,Z917⟩,⟨Z1964,(R (R Z7033 u64 64) u128 128),Z1964,Z1964⟩,Z2694,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z990 4),Z5954,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u103 Z2024 103) u119 119),(R (R Z7117 u64 64) u128 128),(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,(R u53 Z2724 53)⟩,⟨⟨(R u65 Z208 65),Z4504,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1219 96),Z6226,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2216,(R (R Z7387 u64 64) u128 128),Z2216,Z2216⟩,(R u121 Z2936 121)⟩,⟨⟨Z517,(R (R Z5190 u62 62) u126 126),Z517,Z517⟩,⟨(R Z1497 u94 94),(R Z6498 u92 92),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u78 Z2378 78),(R Z7649 u94 94),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u15 Z719 15),(R (R Z5586 u62 62) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1838 4),(R (R Z6828 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2573,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3856,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R Z6026 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2059 103),(R (R Z7171 u64 64) u128 128),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u87 Z310 87),(R (R Z4644 u62 62) u126 126),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u121 Z1279 121),(R (R Z6290 u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,(R (R (R Z7452 u64 64) u94 94) u128 128),Z2239,Z2239⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z574 68),(R (R Z5401 u62 62) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R Z6558 u94 94),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨(R u103 Z2429 103),(R (R Z7695 u92 92) u94 94),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3373⟩,⟨⟨(R u78 Z799 78),(R (R Z5705 u62 62) u126 126),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1893 u39 39),Z6908,(R Z1893 u39 39),(R Z1893 u39 39)⟩,Z2611,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3886,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R (R Z6100 u64 64) u128 128),Z1114,Z1114⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7226 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R Z2805 u126 126)⟩,⟨⟨(R u68 Z366 68),Z4700,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6350,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2275,(R Z7514 u92 92),Z2275,Z2275⟩,(R u121 Z3027 121)⟩,⟨⟨(R u78 Z635 78),(R Z5424 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1735,(R (R Z6650 u64 64) u128 128),Z1735,Z1735⟩,⟨Z2465,(R (R (R Z7747 u64 64) u94 94) u128 128),Z2465,Z2465⟩,Z3428⟩,⟨⟨Z890,(R (R Z5821 u62 62) u126 126),Z890,Z890⟩,⟨Z1945,(R Z6989 u92 92),Z1945,Z1945⟩,Z2671,Z3718⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4352 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1169 87),(R (R Z6166 u64 64) u128 128),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u42 Z2154 42),(R (R Z7286 u64 64) u128 128),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z5073 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1396,Z6426,Z1396,Z1396⟩,⟨Z2320,(R (R Z7566 u64 64) u128 128),Z2320,Z2320⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R (R Z5508 u62 62) u91 91) u126 126),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1799,(R (R Z6698 u64 64) u128 128),Z1799,Z1799⟩,⟨Z2493,(R (R Z7811 u64 64) u128 128),Z2493,Z2493⟩,Z3546⟩,⟨⟨(R Z940 u23 23),(R (R Z5852 u62 62) u126 126),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1968,(R Z7042 u92 92),Z1968,Z1968⟩,Z2700,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),Z5974,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u103 Z2029 103) u119 119),(R Z7124 u92 92),(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,(R u53 Z2729 53)⟩,⟨⟨Z225,Z4599,Z225,Z225⟩,⟨(R u96 Z1226 96),Z6234,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2221,(R Z7400 u92 92),Z2221,Z2221⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z5325 u62 62) u91 91) u126 126),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6518 u92 92),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2401,(R (R Z7666 u64 64) u128 128),Z2401,Z2401⟩,(R (R Z3261 u119 119) u128 128)⟩,⟨⟨(R u15 Z723 15),(R (R Z5685 u62 62) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1854 68),(R Z6845 u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2585,Z3599⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3861,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1081,Z6042,Z1081,Z1081⟩,⟨(R u103 Z2064 103),Z7185,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u53 Z2754 53)⟩,⟨⟨(R u4 Z335 4),(R (R Z4665 u62 62) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1294,(R Z6306 u92 92),Z1294,Z1294⟩,⟨(R u42 Z2243 42),(R (R Z7473 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z587 68),Z5405,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1659,Z6578,Z1659,Z1659⟩,⟨(R u103 Z2435 103),(R Z7708 u92 92),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3380⟩,⟨⟨(R u1 Z814 1),Z5795,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1907 117),Z6917,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2639,Z3675⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4183 u62 62) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1124 u94 94),Z6114,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2123 121),(R Z7252 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2859⟩,⟨⟨(R u68 Z373 68),(R (R Z4714 u62 62) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1343,(R Z6363 u94 94),Z1343,Z1343⟩,⟨Z2287,(R (R (R Z7521 u64 64) u92 92) u128 128),Z2287,Z2287⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z680 78),(R Z5478 u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1760 u106 106),Z6666,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2475 u64 64),(R (R (R Z7765 u64 64) u94 94) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3471⟩,⟨⟨Z901,Z5832,Z901,Z901⟩,⟨Z1950,(R (R (R Z7000 u64 64) u94 94) u128 128),Z1950,Z1950⟩,Z2678,Z3726⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4364 u62 62) u91 91) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R u87 Z1179 87) u119 119),Z6182,(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨(R u42 Z2160 42),(R (R Z7291 u64 64) u128 128),(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5100 u62 62) u91 91) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1415 u32 32),(R (R Z6446 u64 64) u128 128),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2336,(R Z7586 u92 92),Z2336,Z2336⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u15 Z707 15),Z5558,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u103 Z1808 103),(R (R Z6730 u64 64) u128 128),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2503 u128 128),(R (R Z7829 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3566⟩,⟨⟨(R u87 Z956 87),Z5859,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1973,Z7068,Z1973,Z1973⟩,Z2705,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1032 53),(R Z5986 u92 92),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2047,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2047,Z2047⟩,(R u53 Z2735 53)⟩,⟨⟨Z251,Z4608,Z251,Z251⟩,⟨(R u57 Z1242 57),(R Z6250 u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,(R (R Z7410 u64 64) u128 128),Z2228,Z2228⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z554 4),Z5336,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1566,(R (R (R Z6530 u64 64) u92 92) u128 128),Z1566,Z1566⟩,⟨Z2407,(R (R Z7684 u64 64) u128 128),Z2407,Z2407⟩,Z3337⟩,⟨⟨(R u15 Z731 15),Z5695,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1862 68),(R (R Z6873 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2601,Z3629⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R Z6058 u92 92),Z1090,Z1090⟩,⟨Z2068,Z7198,Z2068,Z2068⟩,(R u53 Z2760 53)⟩,⟨⟨(R u4 Z345 4),Z4671,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1305,Z6322,Z1305,Z1305⟩,⟨(R u42 Z2253 42),(R (R Z7485 u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u15 Z612 15),Z5409,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u65 Z1689 65),Z6613,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 Z2444 103),(R (R (R Z7722 u64 64) u92 92) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3415⟩,⟨⟨(R u65 Z845 65),(R (R Z5805 u62 62) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1914 117),Z6937,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2661 u119 119),Z3692⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4306 u62 62) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1128 u94 94),(R Z6130 u94 94),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2131 u106 106),(R (R Z7264 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z2881 u64 64)⟩,⟨⟨Z387,(R (R Z4722 u62 62) u126 126),Z387,Z387⟩,⟨Z1349,Z6386,Z1349,Z1349⟩,⟨(R Z2292 u106 106),(R (R (R Z7530 u64 64) u94 94) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3068⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5492 u62 62) u91 91) u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1764 u106 106),Z6678,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2480 u64 64),(R (R Z7781 u64 64) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3491⟩,⟨⟨Z913,(R (R Z5837 u62 62) u126 126),Z913,Z913⟩,⟨Z1957,(R (R Z7021 u64 64) u128 128),Z1957,Z1957⟩,Z2690,Z3732⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4414 u62 62) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1203 u23 23) u32 32),Z6197,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2193,(R (R Z7306 u64 64) u128 128),Z2193,Z2193⟩,(R u57 Z2927 57)⟩,⟨⟨(R u42 Z450 42),(R (R Z5136 u62 62) u126 126),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1447,Z6470,Z1447,Z1447⟩,⟨Z2346,Z7608,Z2346,Z2346⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z711 15),Z5571,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1825 4),(R (R Z6778 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7845 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3575⟩,⟨⟨(R u4 Z976 4),(R (R Z5864 u62 62) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2004 103),Z7079,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2710,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3787,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R (R Z5869 u62 62) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2012 103),Z7091,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2717⟩,⟨⟨(R u65 Z202 65),Z4491,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z6217,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2210,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2210,Z2210⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z490 u106 106),(R (R Z5181 u62 62) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1490,(R (R Z6490 u64 64) u128 128),Z1490,Z1490⟩,⟨(R u42 Z2353 42),(R (R Z7632 u64 64) u128 128),(R u42 Z2353 42),(R u42 Z2353 42)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u15 Z716 15),(R (R Z5582 u62 62) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1834 4),(R (R Z6805 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7852 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z6014,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2056,(R (R Z7162 u64 64) u128 128),Z2056,Z2056⟩,(R u117 Z2741 117)⟩,⟨⟨Z277,(R (R Z4641 u62 62) u126 126),Z277,Z277⟩,⟨(R u121 Z1268 121),Z6278,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2236,(R Z7441 u92 92),Z2236,Z2236⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z5395 u62 62) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z6546 u94 94),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R u15 Z2417 15),(R (R Z7690 u92 92) u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3355⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5702,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u53 Z1879 53),(R (R Z6900 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2608,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3883,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,Z6086,Z1101,Z1101⟩,⟨Z2076,Z7212,Z2076,Z2076⟩,(R u117 Z2785 117)⟩,⟨⟨(R u4 Z353 4),(R (R Z4686 u62 62) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1334,Z6342,Z1334,Z1334⟩,⟨Z2267,(R (R Z7511 u64 64) u128 128),Z2267,Z2267⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z632 78),(R (R Z5415 u62 62) u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u42 Z1720 42),Z6638,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2459,(R (R (R Z7731 u64 64) u92 92) u128 128),Z2459,Z2459⟩,Z3424⟩,⟨⟨Z882,Z5815,Z882,Z882⟩,⟨Z1937,(R (R Z6958 u64 64) u128 128),Z1937,Z1937⟩,Z2667,Z3712⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4324 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1161 87),Z6154,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u42 Z2149 42),Z7275,(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R Z4730 u62 62) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1363,(R Z6406 u92 92),Z1363,Z1363⟩,⟨Z2316,(R (R Z7560 u64 64) u128 128),Z2316,Z2316⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R (R Z5501 u62 62) u91 91) u126 126),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1789,Z6690,Z1789,Z1789⟩,⟨Z2487,(R (R Z7796 u64 64) u128 128),Z2487,Z2487⟩,Z3527⟩,⟨⟨Z919,(R (R Z5845 u62 62) u126 126),Z919,Z919⟩,⟨Z1965,(R (R Z7035 u64 64) u128 128),Z1965,Z1965⟩,Z2695,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),Z5962,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u103 Z2026 103) u119 119),(R Z7119 u92 92),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,(R u53 Z2725 53)⟩,⟨⟨(R u65 Z212 65),(R (R Z4506 u62 62) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1222 96),(R (R Z6229 u64 64) u128 128),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2217,(R (R Z7391 u64 64) u128 128),Z2217,Z2217⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5192 u62 62) u126 126),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1498 u94 94),(R Z6506 u92 92),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u78 Z2383 78),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3237⟩,⟨⟨(R u15 Z720 15),Z5675,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1848 68),(R Z6831 u92 92),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2576,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3858,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),Z6030,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2060 103),(R (R Z7172 u64 64) u128 128),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u103 (R u87 Z317 87) 103),Z4651,(R u103 (R u87 Z317 87) 103),(R u103 (R u87 Z317 87) 103)⟩,⟨(R u121 Z1280 121),Z6294,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,Z7458,Z2240,Z2240⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z577 68),Z5402,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R Z6562 u94 94),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨Z2430,(R (R (R (R Z7696 u64 64) u92 92) u94 94) u128 128),Z2430,Z2430⟩,Z3375⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5707 u62 62) u126 126),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6913,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,Z2623,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3914 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1115,Z6102,Z1115,Z1115⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z7237 u64 64) u128 128),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u68 Z367 68),(R (R Z4702 u62 62) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1338 u92 92),Z6354,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2276,(R Z7516 u92 92),Z2276,Z2276⟩,(R u121 Z3028 121)⟩,⟨⟨Z644,(R (R (R Z5429 u62 62) u91 91) u126 126),Z644,Z644⟩,⟨Z1739,Z6654,Z1739,Z1739⟩,⟨Z2467,(R (R (R Z7753 u64 64) u94 94) u128 128),Z2467,Z2467⟩,Z3465⟩,⟨⟨Z894,Z5822,Z894,Z894⟩,⟨Z1946,(R (R (R Z6991 u64 64) u92 92) u128 128),Z1946,Z1946⟩,Z2672,Z3719⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4361 u62 62) u91 91) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1172 87),(R (R Z6168 u64 64) u128 128),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u42 Z2157 42),Z7287,(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z424 65),Z5084,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,Z6430,Z1398,Z1398⟩,⟨Z2321,(R Z7567 u92 92),Z2321,Z2321⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5530 u62 62) u126 126),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u103 Z1802 103),Z6702,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2495,(R (R Z7814 u64 64) u128 128),Z2495,Z2495⟩,Z3548⟩,⟨⟨Z941,(R (R Z5855 u62 62) u126 126),Z941,Z941⟩,⟨Z1969,Z7050,Z1969,Z1969⟩,Z2701,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),Z5978,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2030,(R (R (R Z7127 u64 64) u92 92) u128 128),Z2030,Z2030⟩,(R u53 Z2731 53)⟩,⟨⟨Z228,Z4600,Z228,Z228⟩,⟨(R u96 Z1228 96),Z6238,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2222,(R Z7401 u94 94),Z2222,Z2222⟩,(R u121 Z2942 121)⟩,⟨⟨Z546,(R Z5326 u91 91),Z546,Z546⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R Z6522 u92 92),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨Z2402,(R (R Z7672 u64 64) u128 128),Z2402,Z2402⟩,(R Z3263 u119 119)⟩,⟨⟨(R u15 Z724 15),(R (R Z5691 u62 62) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u68 Z1857 68),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2598,Z3601⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3862,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1084,Z6046,Z1084,Z1084⟩,⟨(R u103 Z2065 103),(R (R Z7187 u64 64) u128 128),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u53 Z2756 53)⟩,⟨⟨(R u4 Z339 4),(R (R Z4666 u62 62) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1299,(R Z6310 u94 94),Z1299,Z1299⟩,⟨(R u42 Z2245 42),(R (R Z7478 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z590 68),(R (R Z5406 u62 62) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),Z6590,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2438 103),(R Z7709 u92 92),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3382⟩,⟨⟨(R u1 Z819 1),(R (R Z5800 u62 62) u126 126),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6923,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,Z2649,Z3677⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4184 u62 62) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1125,Z6118,Z1125,Z1125⟩,⟨(R u121 Z2125 121),(R Z7253 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2866⟩,⟨⟨(R u68 Z377 68),(R (R Z4715 u62 62) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1346,Z6370,Z1346,Z1346⟩,⟨(R Z2289 u106 106),(R Z7522 u94 94),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R Z3050 u91 91)⟩,⟨⟨(R u78 Z682 78),(R (R (R Z5479 u62 62) u91 91) u126 126),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1761,(R (R Z6670 u64 64) u128 128),Z1761,Z1761⟩,⟨(R Z2477 u64 64),(R (R (R Z7767 u64 64) u94 94) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3472⟩,⟨⟨Z905,(R (R Z5833 u62 62) u126 126),Z905,Z905⟩,⟨Z1951,Z7006,Z1951,Z1951⟩,Z2679,Z3727⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4366 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R u87 Z1181 87) u119 119),Z6186,(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨(R u42 Z2161 42),(R (R Z7292 u64 64) u128 128),(R u42 Z2161 42),(R u42 Z2161 42)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5113 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1418,(R (R Z6448 u64 64) u128 128),Z1418,Z1418⟩,⟨Z2342,(R (R (R Z7587 u64 64) u92 92) u128 128),Z2342,Z2342⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u15 Z708 15),Z5562,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1815,(R Z6737 u92 92),Z1815,Z1815⟩,⟨(R Z2504 u128 128),(R (R Z7836 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3568⟩,⟨⟨(R Z967 u91 91),(R (R Z5860 u62 62) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1974,(R Z7071 u92 92),Z1974,Z1974⟩,Z2706,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1043 53),(R Z5990 u94 94),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2050,Z7142,Z2050,Z2050⟩,(R u53 Z2736 53)⟩,⟨⟨(R Z254 u14 14),Z4612,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1244 57),(R Z6254 u94 94),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2230,(R (R Z7422 u64 64) u128 128),Z2230,Z2230⟩,Z2946⟩,⟨⟨(R u4 Z555 4),(R (R Z5338 u62 62) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u15 Z1569 15),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2408 15),(R (R Z7686 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3341⟩,⟨⟨Z758,(R (R Z5696 u62 62) u126 126),Z758,Z758⟩,⟨(R u68 Z1863 68),(R (R Z6877 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2602,Z3633⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1093,(R Z6062 u94 94),Z1093,Z1093⟩,⟨Z2070,Z7199,Z2070,Z2070⟩,(R u53 Z2763 53)⟩,⟨⟨(R u4 Z346 4),Z4674,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1310,Z6326,Z1310,Z1310⟩,⟨(R u42 Z2254 42),(R (R Z7487 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u15 Z613 15),(R (R Z5410 u62 62) u126 126),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u65 Z1692 65),Z6614,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u79 79),(R Z7723 u92 92),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3417⟩,⟨⟨(R u65 Z851 65),Z5808,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1917 117),Z6942,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z2662 u119 119),Z3696⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4308 u62 62) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1156 87),Z6142,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u42 Z2138 42),Z7268,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z4723 u62 62) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,Z6390,Z1355,Z1355⟩,⟨Z2293,Z7531,Z2293,Z2293⟩,Z3072⟩,⟨⟨(R u78 Z689 78),(R Z5493 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1765,Z6682,Z1765,Z1765⟩,⟨Z2481,(R (R Z7786 u64 64) u128 128),Z2481,Z2481⟩,Z3493⟩,⟨⟨Z914,Z5838,Z914,Z914⟩,⟨Z1961,(R (R Z7026 u64 64) u128 128),Z1961,Z1961⟩,Z2691,Z3733⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4415 u62 62) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1207 u23 23) u32 32),Z6202,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2194,(R (R Z7319 u64 64) u128 128),Z2194,Z2194⟩,(R u57 Z2928 57)⟩,⟨⟨(R u42 Z456 42),(R (R Z5163 u62 62) u126 126),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1469,Z6474,Z1469,Z1469⟩,⟨Z2347,(R (R Z7617 u64 64) u128 128),Z2347,Z2347⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z712 15),Z5573,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1827 4),Z6790,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7847 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3581⟩,⟨⟨(R u4 Z978 4),Z5865,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2005 103),(R (R Z7081 u64 64) u128 128),(R u103 Z2005 103),(R u103 Z2005 103)⟩,Z2713,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R (R Z5871 u62 62) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2018 103),(R (R Z7094 u64 64) u128 128),(R u103 Z2018 103),(R u103 Z2018 103)⟩,Z2718⟩,⟨⟨(R u65 Z206 65),Z4492,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z6218,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2212,Z7367,Z2212,Z2212⟩,(R u121 Z2933 121)⟩,⟨⟨(R u15 Z500 15),(R (R Z5185 u62 62) u126 126),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1495 u94 94),(R (R Z6492 u64 64) u128 128),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u42 Z2359 42),(R Z7641 u92 92),(R u42 Z2359 42),(R u42 Z2359 42)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u15 Z717 15),(R (R Z5584 u62 62) u126 126),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1836 4),(R (R Z6817 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 (R u117 Z2551 117) 121),Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z6018,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u103 Z2057 103),(R (R Z7166 u64 64) u128 128),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u117 Z2747 117)⟩,⟨⟨Z281,(R (R Z4642 u62 62) u126 126),Z281,Z281⟩,⟨(R u121 Z1270 121),Z6282,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2237,(R (R (R Z7443 u64 64) u92 92) u128 128),Z2237,Z2237⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z564 4),Z5396,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u87 Z1594 87),(R Z6550 u94 94),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u15 Z2420 15),(R (R Z7692 u92 92) u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3357⟩,⟨⟨(R u78 Z797 78),(R (R Z5703 u62 62) u126 126),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u53 Z1888 53),Z6901,(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z2609,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3884,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1103,Z6094,Z1103,Z1103⟩,⟨Z2082,(R (R Z7214 u64 64) u128 128),Z2082,Z2082⟩,(R u117 Z2786 117)⟩,⟨⟨(R u68 Z361 68),(R (R Z4688 u62 62) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1335 u92 92) u94 94),(R (R Z6346 u64 64) u128 128),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2273,(R (R Z7512 u92 92) u94 94),Z2273,Z2273⟩,Z3024⟩,⟨⟨(R u78 Z633 78),(R (R Z5417 u62 62) u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u42 Z1726 42),Z6642,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2461,(R (R (R Z7732 u64 64) u92 92) u128 128),Z2461,Z2461⟩,Z3425⟩,⟨⟨Z885,(R (R Z5816 u62 62) u126 126),Z885,Z885⟩,⟨Z1939,(R (R Z6970 u64 64) u128 128),Z1939,Z1939⟩,Z2668,Z3713⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4344 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1163 87),Z6158,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u42 Z2150 42),(R (R Z7277 u64 64) u128 128),(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R Z2908 u119 119)⟩,⟨⟨(R u65 Z418 65),(R (R Z4731 u62 62) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1364,(R Z6410 u94 94),Z1364,Z1364⟩,⟨Z2318,(R (R Z7563 u64 64) u128 128),Z2318,Z2318⟩,Z3086⟩,⟨⟨(R u78 Z700 78),(R (R (R Z5504 u62 62) u91 91) u126 126),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1790 u39 39),Z6694,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2489,Z7799,Z2489,Z2489⟩,Z3530⟩,⟨⟨Z932,(R (R Z5848 u62 62) u126 126),Z932,Z932⟩,⟨Z1966,(R (R Z7036 u64 64) u128 128),Z1966,Z1966⟩,Z2696,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1002 68),Z5966,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u103 Z2027 103) u119 119),(R Z7120 u92 92),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,(R u53 Z2726 53)⟩,⟨⟨(R u65 Z218 65),(R (R Z4508 u62 62) u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1223 96),(R (R Z6230 u64 64) u128 128),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2219,(R (R Z7394 u64 64) u128 128),Z2219,Z2219⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z543 u91 91),(R Z5320 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1499,(R Z6510 u92 92),Z1499,Z1499⟩,⟨(R u78 Z2389 78),(R (R Z7659 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨(R u15 Z721 15),(R (R Z5678 u62 62) u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u68 Z1851 68),(R Z6836 u92 92),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2581,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3859,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,Z6034,Z1076,Z1076⟩,⟨(R u103 Z2061 103),Z7173,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R (R u117 Z2752 117) u119 119)⟩,⟨⟨(R u103 (R u87 Z323 87) 103),Z4652,(R u103 (R u87 Z323 87) 103),(R u103 (R u87 Z323 87) 103)⟩,⟨(R Z1282 u91 91),Z6298,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2241,(R (R Z7460 u64 64) u128 128),Z2241,Z2241⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z581 68),Z5403,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R (R Z6566 u64 64) u94 94) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u103 Z2432 103),(R (R (R Z7704 u64 64) u92 92) u128 128),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3376⟩,⟨⟨(R u96 Z803 96),Z5789,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 Z1903 117),Z6914,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2634,Z3663⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4181 u62 62) u126 126),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1118,Z6106,Z1118,Z1118⟩,⟨(R u57 Z2095 57),(R (R Z7238 u92 92) u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u68 Z371 68),(R (R Z4704 u62 62) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1339 u94 94),(R Z6358 u92 92),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2278,(R Z7517 u92 92),Z2278,Z2278⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5452 u62 62) u91 91) u126 126),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1744,Z6658,Z1744,Z1744⟩,⟨Z2469,(R (R (R Z7758 u64 64) u94 94) u128 128),Z2469,Z2469⟩,Z3469⟩,⟨⟨Z895,(R (R Z5826 u62 62) u126 126),Z895,Z895⟩,⟨Z1948,(R Z6996 u94 94),Z1948,Z1948⟩,Z2673,Z3722⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R u87 Z1177 87) u119 119),Z6170,(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨(R u42 Z2158 42),(R (R Z7289 u64 64) u128 128),(R u42 Z2158 42),(R u42 Z2158 42)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z5086 u62 62) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1403,Z6434,Z1403,Z1403⟩,⟨Z2325,Z7576,Z2325,Z2325⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5556,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u103 Z1803 103),(R (R Z6706 u64 64) u128 128),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2498,(R (R Z7816 u64 64) u128 128),Z2498,Z2498⟩,Z3550⟩,⟨⟨(R Z942 u23 23),Z5856,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1971,(R (R Z7052 u64 64) u128 128),Z1971,Z1971⟩,Z2703,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),Z5982,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2044,(R Z7128 u94 94),Z2044,Z2044⟩,(R u53 Z2732 53)⟩,⟨⟨(R Z249 u14 14),Z4602,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1235,Z6242,Z1235,Z1235⟩,⟨Z2224,Z7403,Z2224,Z2224⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z548 4),Z5331,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1553,(R Z6526 u92 92),Z1553,Z1553⟩,⟨Z2404,(R (R Z7677 u64 64) u128 128),Z2404,Z2404⟩,Z3317⟩,⟨⟨(R u15 Z728 15),Z5693,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1859 68),(R (R Z6855 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2599,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3863,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,Z6050,Z1087,Z1087⟩,⟨(R u103 Z2066 103),(R Z7192 u94 94),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u53 Z2757 53)⟩,⟨⟨(R u4 Z340 4),(R (R Z4667 u62 62) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1300,Z6314,Z1300,Z1300⟩,⟨(R u42 Z2246 42),(R (R Z7482 u64 64) u128 128),(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R u57 Z3002 57)⟩,⟨⟨Z599,Z5407,Z599,Z599⟩,⟨(R u1 Z1672 1),(R (R Z6597 u64 64) u128 128),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2439,(R (R (R Z7711 u64 64) u92 92) u128 128),Z2439,Z2439⟩,Z3412⟩,⟨⟨(R u65 Z840 65),Z5801,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6929,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,Z2659,Z3690⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4291,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1126 u94 94),Z6122,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2126 121),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2878⟩,⟨⟨(R u68 Z378 68),(R (R Z4716 u62 62) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1347,Z6378,Z1347,Z1347⟩,⟨(R Z2290 u106 106),(R Z7527 u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3052⟩,⟨⟨(R u78 Z683 78),(R Z5480 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1762 u106 106),Z6673,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2478 u64 64),(R (R (R Z7768 u64 64) u94 94) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3488⟩,⟨⟨Z908,(R (R Z5835 u62 62) u126 126),Z908,Z908⟩,⟨Z1954,(R (R Z7008 u64 64) u128 128),Z1954,Z1954⟩,Z2680,Z3729⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4367 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,(R Z6190 u92 92),Z1182,Z1182⟩,⟨(R u42 Z2162 42),Z7298,(R u42 Z2162 42),(R u42 Z2162 42)⟩,(R u57 Z2922 57)⟩,⟨⟨Z436,Z5114,Z436,Z436⟩,⟨(R Z1419 u32 32),(R Z6454 u94 94),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2344,(R (R (R Z7596 u64 64) u94 94) u128 128),Z2344,Z2344⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z709 15),(R (R Z5564 u62 62) u126 126),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1818,(R (R Z6747 u64 64) u128 128),Z1818,Z1818⟩,⟨(R Z2505 u128 128),(R (R Z7839 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3572⟩,⟨⟨Z970,Z5861,Z970,Z970⟩,⟨Z1975,(R Z7072 u94 94),Z1975,Z1975⟩,Z2707,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z6002,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z2052 u39 39),(R (R Z7144 u64 64) u128 128),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u117 Z2738 117)⟩,⟨⟨(R u78 Z262 78),(R (R Z4614 u62 62) u126 126),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1248 57),Z6266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,Z7431,Z2233,Z2233⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z557 4),Z5339,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u15 Z1572 15),(R Z6534 u94 94),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2411 15),(R (R Z7687 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3351⟩,⟨⟨(R u15 Z765 15),Z5698,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1864 68),(R (R Z6880 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2605,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3880,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1094,Z6074,Z1094,Z1094⟩,⟨Z2071,(R (R Z7201 u64 64) u128 128),Z2071,Z2071⟩,(R u117 Z2780 117)⟩,⟨⟨(R u4 Z347 4),Z4676,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1311,Z6330,Z1311,Z1311⟩,⟨(R u42 Z2255 42),(R (R Z7488 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u15 Z615 15),Z5411,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1694 65),(R (R Z6626 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,(R Z7724 u92 92),Z2454,Z2454⟩,Z3418⟩,⟨⟨Z859,(R (R Z5809 u62 62) u126 126),Z859,Z859⟩,⟨Z1924,Z6943,Z1924,Z1924⟩,Z2663,Z3707⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4309,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1157 87),Z6146,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u42 Z2140 42),Z7269,(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z2901⟩,⟨⟨(R u1 Z392 1),(R (R Z4724 u62 62) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,Z6394,Z1358,Z1358⟩,⟨(R Z2294 u106 106),Z7535,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z691 78),(R Z5494 u91 91),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1773,(R (R Z6685 u64 64) u128 128),Z1773,Z1773⟩,⟨Z2482,(R (R Z7790 u64 64) u128 128),Z2482,Z2482⟩,Z3495⟩,⟨⟨Z915,Z5839,Z915,Z915⟩,⟨Z1962,(R (R Z7030 u64 64) u128 128),Z1962,Z1962⟩,Z2692,Z3735⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4416 u62 62) u126 126),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1208 u32 32),Z6206,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2196,(R (R Z7331 u64 64) u128 128),Z2196,Z2196⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z461 u14 14),(R (R Z5170 u62 62) u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1472,Z6478,Z1472,Z1472⟩,⟨Z2348,(R (R Z7626 u64 64) u128 128),Z2348,Z2348⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z713 15),(R (R Z5575 u62 62) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1828 4),(R (R Z6792 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7848 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3582⟩,⟨⟨(R u4 Z980 4),(R (R Z5866 u62 62) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2007 103),(R Z7084 u92 92),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2714,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26761 ok26761)
