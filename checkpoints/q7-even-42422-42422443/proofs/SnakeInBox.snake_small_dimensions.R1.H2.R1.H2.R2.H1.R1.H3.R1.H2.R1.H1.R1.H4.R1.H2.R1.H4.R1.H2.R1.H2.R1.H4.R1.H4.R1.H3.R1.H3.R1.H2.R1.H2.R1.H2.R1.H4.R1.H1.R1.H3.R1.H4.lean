import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s35058 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3309861) (lf 999900284157624368) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1135019265344110668) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161600707) (lf 1080976068271784012) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 855766401967898636) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1006739467) (lf 3490135) (lf 1006739467) (lf 1006739467)) (node (lf 15906152589) (lf 1144039658738401380) (lf 15906152589) (lf 15906152589)) (node (lf 13758980235) (lf 9298194960918998990938) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 999900281875922958) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 7896026217641687826484) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 1022424877485293588) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 7305604289999667413014) (lf 2056439) (lf 2056439))) (node (node (lf 10805797013) (lf 1144013270459334708) (lf 10805797013) (lf 10805797013)) (node (lf 101717107974297) (lf 9371864823832450269238) (lf 101717107974297) (lf 101717107974297)) (node (lf 794715) (lf 1022424879364341808) (lf 794715) (lf 794715)) (node (lf 2072701) (lf 7231871362397781671968) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3391797) (lf 855787295641927736) (lf 1597579)) (node (lf 3288670247) (lf 139647037456462) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 8855446073854818779212) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 7231952416195958210572) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1207006482650996740) (lf 3408225) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 11142328842871013425166) (lf 1144052852877934716) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 114912724033677) (lf 9371981942711529554020) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 999917874062229518) (lf 8523751535) (lf 8523751535))) (node (node (lf 5838659603) (lf 819750798618968110) (lf 5838659603) (lf 5838659603)) (node (lf 103915996995733) (lf 8043699249423435006004) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 972859989528608790) (lf 1761367) (lf 1761367)) (node (lf 2072821) (lf 7305703369191469744150) (lf 2072821) (lf 2072821))) (node (node (lf 2214813719) (lf 1135007169977434117) (lf 2214813719) (lf 2214813719)) (node (lf 105016045559979) (lf 9298167919530025418806) (lf 105016045559979) (lf 105016045559979)) (node (lf 1144037465621479638) (lf 124807321976892) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9408965512754617893054) (lf 8560118000500578123808) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 188423) (lf 3375425) (lf 122058542907452) (lf 188423)) (node (lf 12416589993) (lf 1035947767908483077) (lf 12416589993) (lf 12416589993)) (node (lf 1035945575462789254) (lf 1144034160575987790) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638241449) (lf 999880490666328078) (lf 15638241449) (lf 15638241449))) (node (node (lf 79174434898054) (lf 3211625) (lf 79174434898054) (lf 79174434898054)) (node (lf 8781442908838841073806) (lf 8855274920576303972398) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412365) (lf 1022431474018287628) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 7674566191972782178324) (lf 1974385) (lf 1974385))) (node (node (lf 5972893719) (lf 1080959577006932014) (lf 5972893719) (lf 5972893719)) (node (lf 30239992635415) (lf 8265123228703135580212) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 1022424878290599968) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023607) (lf 999907978994302998) (lf 2023607) (lf 2023607))) (node (node (lf 1335331) (lf 1008908580172857402) (lf 1335331) (lf 1335331)) (node (lf 12685107381) (lf 8855355991966666555450) (lf 12685107381) (lf 12685107381)) (node (lf 15101272273) (lf 15235530942) (lf 15101272273) (lf 15101272273)) (node (lf 3514795) (lf 8560181050895361425440) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187975) (lf 3457357) (lf 7674737355146901635140) (lf 1187975)) (node (lf 12550758563) (lf 1080987064931844192) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 9371954913417183887446) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 6493974567954688507918) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 3391859) (lf 11879456911) (lf 11879456911)) (node (lf 3691421747) (lf 9298140893534214635566) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579089) (lf 1022425976594284558) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 855787293226008596) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14564139161) (lf 981883680853491717) (lf 14564139161) (lf 14564139161)) (node (lf 105015642742935) (lf 9372026952319524274228) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 1022435873675477028) (lf 14564384969) (lf 14564384969)) (node (lf 16443580633) (lf 999895884634652698) (lf 16443580633) (lf 16443580633))) (node (node (lf 10773348927599102173188) (lf 981896874993221637) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 139650796011694) (lf 9371927876426256826426) (lf 139650796011694) (lf 139650796011694)) (node (lf 107598678076773038304280612) (lf 1044959922616074328) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211535) (lf 999913477492047908) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548899) (lf 3227943) (lf 882809992380973104) (lf 548899)) (node (lf 100616656707747) (lf 117656804573262) (lf 100616656707747) (lf 100616656707747)) (node (lf 5167980613) (lf 8486466156383682871372) (lf 5167980613) (lf 5167980613)) (node (lf 135805324288167) (lf 7674566187574735667212) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10403029131) (lf 3227993) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280492531852) (lf 1135033558861054054) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1679437) (lf 9372081016405773746266) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 936853185627815950) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161240211) (lf 3473791) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286613) (lf 9297978767246163886132) (lf 33538930286613) (lf 33538930286613)) (node (lf 729171) (lf 1022435872601735188) (lf 729171) (lf 729171)) (node (lf 2056403) (lf 6789122477532624715798) (lf 2056403) (lf 2056403))) (node (node (lf 12684845205) (lf 918834388467810358) (lf 12684845205) (lf 12684845205)) (node (lf 12416622761) (lf 1135007169977630774) (lf 12416622761) (lf 12416622761)) (node (lf 1024091) (lf 1044959919931719728) (lf 1024091) (lf 1024091)) (node (lf 2089087) (lf 6789194540624220913696) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 972881985465417784) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1035945571099918422) (lf 3825541157) (lf 3825541157)) (node (lf 56630151012419) (lf 9298185946023162839116) (lf 56630151012419) (lf 56630151012419)) (node (lf 13282160193960348811304) (lf 7969840193544191967244) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1187981) (lf 3539297) (lf 1187981) (lf 1187981)) (node (lf 105015240155303) (lf 8264952088618760306734) (lf 105015240155303) (lf 105015240155303)) (node (lf 936861435992506508) (lf 9372081023002843512934) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449927759) (lf 855766402504769556) (lf 7449927759) (lf 7449927759))) (node (node (lf 118207768879251) (lf 918829990421299246) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973625493) (lf 8855355988668131672116) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 1022413882771505178) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980549813) (lf 7674674279463350894614) (lf 16980549813) (lf 16980549813))) (node (node (lf 157232310468630) (lf 1144014369836744758) (lf 157232310468630) (lf 157232310468630)) (node (lf 9224227824150620029098) (lf 9371972910223507357750) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 1022425979681292348) (lf 1843297) (lf 1843297)) (node (lf 17114734817) (lf 891817190561988640) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1237127) (lf 3506497) (lf 999907981544439868) (lf 1237127)) (node (lf 1400875) (lf 1135026961187028997) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 1135030259721961550) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 6789077437138304417806) (lf 909421) (lf 909421))) (node (node (lf 1140973581) (lf 3359083) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 8043699246124900122670) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 1022398488803180558) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510795824) (lf 6936714443421567451156) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825475609) (lf 1144009971790233646) (lf 3825475609) (lf 3825475609)) (node (lf 11437512780695877238806) (lf 9298140896832749518900) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804116066455) (lf 124809469231136) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 1044957169407819798) (lf 16577781975) (lf 16577781975))) (node (node (lf 11208532131) (lf 1080966172666970117) (lf 11208532131) (lf 11208532131)) (node (lf 1548469) (lf 1035930175722340410) (lf 1548469) (lf 1548469)) (node (lf 1013431976446263456) (lf 1022431477776384068) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211529) (lf 999917875270189088) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187973) (lf 3440975) (lf 8560226106682844512324) (lf 1187973)) (node (lf 11879669901) (lf 1135030260460388448) (lf 11879669901) (lf 11879669901)) (node (lf 14564335817) (lf 9298194958719975735382) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 7674566188674247294990) (lf 1941675) (lf 1941675))) (node (node (lf 14026940557) (lf 3539315) (lf 14026940557) (lf 14026940557)) (node (lf 3691405347) (lf 8855446057362144362542) (lf 3691405347) (lf 3691405347)) (node (lf 1008921229187940496) (lf 124809469083662) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958547) (lf 882809990501924884) (lf 958547) (lf 958547))) (node (node (lf 6107127827) (lf 1008905281637974068) (lf 6107127827) (lf 6107127827)) (node (lf 9076653869361651925158) (lf 8264979114614571089974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905540248) (lf 846767996055027750) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1908921) (lf 122058542628890) (lf 1908921) (lf 1908921))) (node (node (lf 12148056227) (lf 1008918475777507404) (lf 12148056227) (lf 12148056227)) (node (lf 3825606689) (lf 9298167921729048674362) (lf 3825606689) (lf 3825606689)) (node (lf 130307766132901) (lf 6789041407241773760524) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293461) (lf 8560081975002093977638) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 7674728336952530599984) (lf 1335429)) (node (lf 127005875364007) (lf 125353386082382) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571876035) (lf 8265123241897275113548) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394278) (lf 855774098549407756) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 1135039055815114757) (lf 1433647) (lf 1433647)) (node (lf 7315529805) (lf 9371972933313251541088) (lf 7315529805) (lf 7315529805)) (node (lf 1974509) (lf 7674728318260832927758) (lf 1974509) (lf 1974509))) (node (node (lf 10182836929063844724740) (lf 102263641554949) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 7896044232040197341236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 958553) (lf 1022407285433204758) (lf 958553) (lf 958553)) (node (lf 9224480056518695862450) (lf 7674566193072293806102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684894349) (lf 981884783385329718) (lf 12684894349) (lf 12684894349)) (node (lf 33539064487963) (lf 9298122883533751631926) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389402701) (lf 1022424879901212728) (lf 8389402701) (lf 8389402701)) (node (lf 210015244730478) (lf 7969786161343779700768) (lf 210015244730478) (lf 210015244730478)))) (node (node (node (lf 303109) (lf 3359035) (lf 7969876246530466807864) (lf 303109)) (node (lf 7046897705) (lf 1135024762902249558) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 9298239989218691383372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145191) (lf 7969885229540465754124) (lf 16175145191) (lf 16175145191))) (node (node (lf 1171471) (lf 3506533) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 7527091332868290822190) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062963875027648652) (lf 1022395190134030348) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449731119) (lf 6493947549655459119124) (lf 7449731119) (lf 7449731119))) (node (node (lf 963853893275631750) (lf 981880385204600878) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 6936804533563976614036) (lf 1008905279020580916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 1022431474957811738) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 882809990636142614) (lf 8523800663) (lf 8523800663))) (node (node (lf 270361) (lf 918836587625283642) (lf 270361) (lf 270361)) (node (lf 9224227823600260169882) (lf 9372026953419035902006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 1022435875286089788) (lf 53332287299617) (lf 53332287299617)) (node (lf 139654890127584) (lf 1044939577892864032) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 204805) (lf 3178821) (lf 972885284402954308) (lf 204805)) (node (lf 3959775243) (lf 1144034160575987717) (lf 3959775243) (lf 3959775243)) (node (lf 5973286981) (lf 1135033558256894030) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 999881590177972238) (lf 892971) (lf 892971))) (node (node (lf 2214731789) (lf 3375473) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 9371864819434403758126) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192781) (lf 1022407284896333838) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194289) (lf 7231916391796985692180) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805780631) (lf 837768490630152197) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091751) (lf 9371954894725486215220) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 1022418281489170468) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023641) (lf 6936696432321592819738) (lf 2023641) (lf 2023641))) (node (node (lf 12013854883) (lf 1135009369605242938) (lf 12013854883) (lf 12013854883)) (node (lf 105015911309487) (lf 8486466146488078221370) (lf 105015911309487) (lf 105015911309487)) (node (lf 811043) (lf 1022435875957178438) (lf 811043) (lf 811043)) (node (lf 3326217) (lf 6789194542823244169252) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253521) (lf 3244369) (lf 999917877820325958) (lf 1253521)) (node (lf 12685025445) (lf 1035953267547095140) (lf 12685025445) (lf 12685025445)) (node (lf 1663051) (lf 8412724223781565628506) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 6125057700878335901710) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 9298185929530488422446) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609772716176) (lf 1022405086275698708) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974899) (lf 1044939577087557652) (lf 974899) (lf 974899))) (node (node (lf 12550627475) (lf 1035926879402246196) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 9371783759039157452854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 1022425978204897318) (lf 122610245066907) (lf 122610245066907)) (node (lf 1024123) (lf 1044957169676255258) (lf 1024123) (lf 1024123))) (node (node (lf 15369314469) (lf 1035940071326973957) (lf 15369314469) (lf 15369314469)) (node (lf 175925618933792) (lf 9371972912422530613306) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003074085041039229124) (lf 999877191997177868) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326231) (lf 1044939578295517222) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 999913478297354288) (lf 1335431)) (node (lf 8486322024707362447494) (lf 131950455947342) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8412634141899923931268) (lf 9298140910026889052236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 7231916387398939181068) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 1144046255673950320) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724082885) (lf 9298240000213807661152) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484301) (lf 7674737325460087685134) (lf 16980484301) (lf 16980484301))) (node (node (lf 810731505810817156) (lf 126452897726469) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447603) (lf 9297996781644673400884) (lf 103916265447603) (lf 103916265447603)) (node (lf 565269) (lf 1022420479572934678) (lf 565269) (lf 565269)) (node (lf 8389566517) (lf 6125057705276382412822) (lf 8389566517) (lf 8389566517))) (node (node (lf 103364831690900) (lf 1035927978779656246) (lf 103364831690900) (lf 103364831690900)) (node (lf 11585104750433446215706) (lf 9298140897932261146678) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 140202833862875) (lf 1022435875017654328) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114718431) (lf 855785095008026656) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1351813) (lf 3506491) (lf 882809993186279484) (lf 1351813)) (node (lf 15637749927) (lf 1008926172358901850) (lf 15637749927) (lf 15637749927)) (node (lf 127008023044291) (lf 1135024762163740750) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145189) (lf 999917873928011788) (lf 16175145189) (lf 16175145189))) (node (node (lf 5301723147) (lf 3457383) (lf 5301723147) (lf 5301723147)) (node (lf 131404458746023) (lf 7527109347266800336942) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364581849158054887438) (lf 846753702403866636) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718439) (lf 6789122476433113088020) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 1026916381612605486) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 1135006070466002996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1022418281220735008) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 1044939577221775382) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509830161) (lf 981886982274367546) (lf 6509830161) (lf 6509830161)) (node (lf 68723570860085) (lf 8043699252721969889338) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025179297) (lf 124807724646468) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260675) (lf 999906880153747488) (lf 3260675) (lf 3260675)))) (node (node (node (lf 335897) (lf 3162439) (lf 122059750883408) (lf 335897)) (node (lf 1400971) (lf 1026943869269082208) (lf 1400971) (lf 1400971)) (node (lf 7047159881) (lf 8855419057754612645974) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 7305604285601620901902) (lf 811083) (lf 811083))) (node (node (lf 5436088337) (lf 3482023) (lf 5436088337) (lf 5436088337)) (node (lf 16174686377) (lf 8265105211006091182126) (lf 16174686377) (lf 16174686377)) (node (lf 123709085556937) (lf 1022420479036063758) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177905) (lf 855785094202720276) (lf 16175177905) (lf 16175177905))) (node (node (lf 12416393365) (lf 918833289090400308) (lf 12416393365) (lf 12416393365)) (node (lf 135802102669463) (lf 8855473082258443518004) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 1022424878559035428) (lf 6510288983) (lf 6510288983)) (node (lf 16577667257) (lf 8560009910810986151962) (lf 16577667257) (lf 16577667257))) (node (node (lf 55528894308389) (lf 1144016568994218042) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015844192430) (lf 8412697184591615311930) (lf 105015844192430) (lf 105015844192430)) (node (lf 1859747) (lf 1022435876628267088) (lf 1859747) (lf 1859747)) (node (lf 3260685) (lf 8560118002699601379364) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646745) (lf 3359063) (lf 1044957173837004888) (lf 1646745)) (node (lf 15906349233) (lf 1135032459349426276) (lf 15906349233) (lf 15906349233)) (node (lf 6107521091) (lf 9371954915616207143002) (lf 6107521091) (lf 6107521091)) (node (lf 2056363) (lf 7674593210272011567118) (lf 2056363) (lf 2056363))) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 9298239972726016966702) (lf 12282388643) (lf 12282388643)) (node (lf 680003) (lf 1022418280415428628) (lf 680003) (lf 680003)) (node (lf 2023669) (lf 1044957169273602068) (lf 2023669) (lf 2023669))) (node (node (lf 14698373275) (lf 1135006071070359604) (lf 14698373275) (lf 14698373275)) (node (lf 3825639465) (lf 8412634131997808754742) (lf 3825639465) (lf 3825639465)) (node (lf 1126021967331868826) (lf 1022418282294476848) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2072827) (lf 6936714450018637217824) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 1080976069815566412) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 9372080998813587701818) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 7231790286609372577804) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522847) (lf 999917875672842278) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155659) (lf 3326245) (lf 8560118009296671146032) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1144026463994478597) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161633475) (lf 1135019264605536332) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 999881590043754508) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812045835) (lf 3539287) (lf 1812045835) (lf 1812045835)) (node (lf 15906349197) (lf 1080990361923141637) (lf 15906349197) (lf 15906349197)) (node (lf 14698504387) (lf 9371981937213971415130) (lf 14698504387) (lf 14698504387)) (node (lf 8389533805) (lf 855787292823355406) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 8264961099116549947444) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 1022425976996937748) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 999883789738131478) (lf 2023651) (lf 2023651))) (node (node (lf 10805797005) (lf 837769595174993974) (lf 10805797005) (lf 10805797005)) (node (lf 12416639157) (lf 1008906378532208694) (lf 12416639157) (lf 12416639157)) (node (lf 6510305357) (lf 1022425978875985968) (lf 6510305357) (lf 6510305357)) (node (lf 8389500989) (lf 7969741125347505913888) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1335443) (lf 3424565) (lf 999902483717783608) (lf 1335443)) (node (lf 3825541159) (lf 981902375571374166) (lf 3825541159) (lf 3825541159)) (node (lf 47834058006599) (lf 9298167931624653324364) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227529) (lf 7674674273965792755724) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9731940491) (lf 3473761) (lf 9731940491) (lf 9731940491)) (node (lf 11142328842320922066958) (lf 6715425586424339398702) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306155323533) (lf 9298240002412830916708) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211023) (lf 8560262105793049591822) (lf 7584211023) (lf 7584211023))) (node (node (lf 5838921751) (lf 819750798753185838) (lf 5838921751) (lf 5838921751)) (node (lf 99517816152213) (lf 8265060178308352278580) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587207) (lf 124809469149206) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007269) (lf 7674638250666331865110) (lf 2007269) (lf 2007269))) (node (node (lf 2214813711) (lf 1135007170581987382) (lf 2214813711) (lf 2214813711)) (node (lf 105016045559963) (lf 9371954895824997842998) (lf 105016045559963) (lf 105016045559963)) (node (lf 139653010940122) (lf 882808887701962812) (lf 139653010940122) (lf 139653010940122)) (node (lf 2089213) (lf 855787294031314976) (lf 2089213) (lf 2089213)))) (node (node (node (lf 319495) (lf 3408193) (lf 1044939579771912252) (lf 319495)) (node (lf 15637815465) (lf 1035947770123173978) (lf 15637815465) (lf 15637815465)) (node (lf 1035945575395639430) (lf 1026943867054456910) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145161) (lf 5903633721598635327502) (lf 16175145161) (lf 16175145161))) (node (node (lf 95667176464518) (lf 3260777) (lf 95667176464518) (lf 95667176464518)) (node (lf 8781505959783715651726) (lf 9297996778346138517550) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434573) (lf 1022435872064864268) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 7969714097152671875092) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797333) (lf 1135002771930857477) (lf 2214797333) (lf 2214797333)) (node (lf 11437233557518980268054) (lf 8412697181293080428596) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 135804653068487) (lf 1022425977802244128) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783975) (lf 7969930271034297679894) (lf 17114783975) (lf 17114783975))) (node (node (lf 2617548835) (lf 1026922978682372154) (lf 2617548835) (lf 2617548835)) (node (lf 1548475) (lf 9298077849736501100602) (lf 1548475) (lf 1548475)) (node (lf 123709622460577) (lf 16846143678) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 7969930276531855818784) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253511) (lf 3490125) (lf 999907982081310788) (lf 1253511)) (node (lf 12550758539) (lf 1135030259721961477) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 8486529212276024311894) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 6789122473134578204686) (lf 1941731) (lf 1941731))) (node (node (lf 14026940559) (lf 3424627) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 9371927869829187059758) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353737) (lf 936826794463068174) (lf 132506252353737) (lf 132506252353737)) (node (lf 16174948529) (lf 7231970434992514236436) (lf 16174948529) (lf 16174948529))) (node (node (lf 7969822190145161576596) (lf 981883683739484212) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 135802505322663) (lf 9372080995515052818484) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384921) (lf 1044959919126413348) (lf 14564384921) (lf 14564384921)) (node (lf 16443580601) (lf 855787293628661786) (lf 16443580601) (lf 16443580601))) (node (node (lf 11342749859) (lf 981896874993221639) (lf 11342749859) (lf 11342749859)) (node (lf 4094107697) (lf 8412724206189379584058) (lf 4094107697) (lf 4094107697)) (node (lf 107598382910851810972958756) (lf 5534662810227242549260) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178773) (lf 6789194543922755797030) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 936853187909517360) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 119855827861582) (lf 100617059360931) (lf 100617059360931)) (node (lf 6778626117) (lf 8855401037858544992332) (lf 6778626117) (lf 6778626117)) (node (lf 128108608413863) (lf 7969714092754625363980) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476770955) (lf 3277145) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877965000844) (lf 1135033558995271782) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 44535388921869) (lf 8486529217773582450784) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 972881982646845454) (lf 8389501005) (lf 8389501005))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 9371765743541136310324) (lf 31339638464533) (lf 31339638464533)) (node (lf 680005) (lf 1044959918052671508) (lf 680005) (lf 680005)) (node (lf 1859795) (lf 855771900197208086) (lf 1859795) (lf 1859795))) (node (node (lf 12684845197) (lf 918834388602028086) (lf 12684845197) (lf 12684845197)) (node (lf 12416622745) (lf 8265105215404137693238) (lf 12416622745) (lf 12416622745)) (node (lf 8389353549) (lf 846777891659677752) (lf 8389353549) (lf 8389353549)) (node (lf 1720444884832141422) (lf 855780696961450016) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1089541) (lf 3473719) (lf 122058542874680) (lf 1089541)) (node (lf 7046766629) (lf 1080981567373705302) (lf 7046766629) (lf 7046766629)) (node (lf 56630687883331) (lf 9371972922318135263308) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282160193960214593576) (lf 936853185493598220) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13758505101) (lf 3375461) (lf 13758505101) (lf 13758505101)) (node (lf 97318524477583) (lf 8855247898978539700270) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 9372081028500401651824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927727) (lf 7231799298206673846292) (lf 7449927727) (lf 7449927727))) (node (node (lf 118209782161559) (lf 918829990555516974) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025317) (lf 9298077846437966217268) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419007622332438) (lf 846761398985261082) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443547829) (lf 999900282412793878) (lf 16443547829) (lf 16443547829))) (node (node (lf 157232310468622) (lf 1144014369970962486) (lf 157232310468622) (lf 157232310468622)) (node (lf 9224227824150620029082) (lf 9298194941127789690934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288977) (lf 936852083230507068) (lf 6510288977) (lf 6510288977)) (node (lf 2072817) (lf 936853186835775520) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1368199) (lf 3522881) (lf 999913479102660668) (lf 1368199)) (node (lf 3154468899) (lf 1135026961791287386) (lf 3154468899) (lf 3154468899)) (node (lf 5973286983) (lf 1144037459110920270) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 6936651389728249266190) (lf 893027) (lf 893027))) (node (node (lf 2214731791) (lf 3457387) (lf 2214731791) (lf 2214731791)) (node (lf 7583703087) (lf 8265060175009817395246) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192783) (lf 1022399588314824718) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488242360368) (lf 855774099086278676) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5972959257) (lf 1144009971924451374) (lf 5972959257) (lf 5972959257)) (node (lf 105015777091763) (lf 9371927873127721943092) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061571270) (lf 1044959918857977888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 6125039693076896153626) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476967587) (lf 1080966174076698682) (lf 11476967587) (lf 11476967587)) (node (lf 16980091061) (lf 1080966172667134010) (lf 16980091061) (lf 16980091061)) (node (lf 827491) (lf 1022435875822960708) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 8560262115688654241824) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253509) (lf 3457359) (lf 8560262135479863541828) (lf 1253509)) (node (lf 12684976293) (lf 1144037459580928096) (lf 12684976293) (lf 12684976293)) (node (lf 15638077641) (lf 9371981935014948159574) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 7969714093854136991758) (lf 1958115) (lf 1958115))) (node (node (lf 11879587985) (lf 3252619) (lf 11879587985) (lf 11879587985)) (node (lf 3691405331) (lf 9298167915131978907694) (lf 3691405331) (lf 3691405331)) (node (lf 1080978823225868432) (lf 138003608616974) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 958515) (lf 936853186030469140) (lf 958515) (lf 958515))) (node (node (lf 3959644171) (lf 1026919680013271092) (lf 3959644171) (lf 3959644171)) (node (lf 9076653869361651925142) (lf 8412553067204515938358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1022420480646676518) (lf 1794139) (lf 1794139)) (node (lf 1777849) (lf 7969876230037792391194) (lf 1777849) (lf 1777849))) (node (node (lf 15369281699) (lf 1026932871938015237) (lf 15369281699) (lf 15369281699)) (node (lf 175925887434800) (lf 9371954898024021098554) (lf 175925887434800) (lf 175925887434800)) (node (lf 134705812644005) (lf 855762003921321996) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162391) (lf 8560118003799113007142) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 7969876242132420296752) (lf 1597573)) (node (lf 6715398561535624495238) (lf 126450682937349) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125907840311491) (lf 8412697194487219961932) (lf 125907840311491) (lf 125907840311491)) (node (lf 8781695141208057757862) (lf 7674584201973245181964) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13624270987) (lf 3440987) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 1135039056419192944) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448781) (lf 8855473106447699329120) (lf 5436448781) (lf 5436448781)) (node (lf 16980484325) (lf 7969876223440722624526) (lf 16980484325) (lf 16980484325))) (node (node (lf 10268876947) (lf 112159246352389) (lf 10268876947) (lf 10268876947)) (node (lf 93091568007182266614972436) (lf 8043618184630142189620) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 729109) (lf 1022408384944848918) (lf 729109) (lf 729109)) (node (lf 2007157) (lf 7969714098252183502870) (lf 2007157) (lf 2007157))) (node (node (lf 12684796045) (lf 1008906381149601846) (lf 12684796045) (lf 12684796045)) (node (lf 33539064422427) (lf 8265123229802647207990) (lf 33539064422427) (lf 33539064422427)) (node (lf 1024077) (lf 1022425979412856888) (lf 1024077) (lf 1024077)) (node (lf 1720444884832141422) (lf 999895885037305888) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 565253) (lf 3391803) (lf 8560172056890246201400) (lf 565253)) (node (lf 11342766245) (lf 1008926169741606917) (lf 11342766245) (lf 11342766245)) (node (lf 118210990497987) (lf 9372026965513663807564) (lf 118210990497987) (lf 118210990497987)) (node (lf 132506789404873) (lf 999907978323214348) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3154255887) (lf 3539301) (lf 3154255887) (lf 3154255887)) (node (lf 131403519221903) (lf 8043600166933097791534) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523139599) (lf 1022398488668962828) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194343) (lf 7231817312605183361044) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026202252887867526) (lf 981880385338818606) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759972) (lf 1026919677798498356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 1022407286104293408) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 936853186164686870) (lf 8523800631) (lf 8523800631))) (node (node (lf 270353) (lf 102263641718842) (lf 270353) (lf 270353)) (node (lf 1548349) (lf 9372080996614564446262) (lf 1548349) (lf 1548349)) (node (lf 1585320401054597152) (lf 122058407960636) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162371) (lf 7305793446681575456800) (lf 3162371) (lf 3162371)))) (node (node (node (lf 204817) (lf 3227973) (lf 122058945577028) (lf 204817)) (node (lf 1433771) (lf 1144034161046044762) (lf 1433771) (lf 1433771)) (node (lf 7047028805) (lf 1135039055815114830) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 6493947546356924235790) (lf 909411) (lf 909411))) (node (node (lf 3288473613) (lf 3408241) (lf 3288473613) (lf 3288473613)) (node (lf 11879702697) (lf 981880382318821422) (lf 11879702697) (lf 11879702697)) (node (lf 62127843418129) (lf 1022408384407977998) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507191877809) (lf 7674638249566820237332) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416393367) (lf 837768495797583924) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091735) (lf 8486529193584326639668) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 846766896543399972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023609) (lf 855771900465643546) (lf 2023609) (lf 2023609))) (node (node (lf 12013887651) (lf 1135009369000722439) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866551) (lf 8855401027962940342330) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876195) (lf 124809469542470) (lf 1876195) (lf 1876195)) (node (lf 3178765) (lf 855780697229885476) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384593) (lf 3342673) (lf 8560262136579375169606) (lf 1384593)) (node (lf 11879620749) (lf 1080989263820882020) (lf 11879620749) (lf 11879620749)) (node (lf 5302231115) (lf 8486511200076538052698) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 855774098683625486) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 3375485) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 9371972905825460846638) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 1022407285298987028) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 7674728321559367811092) (lf 811059) (lf 811059))) (node (node (lf 14698111123) (lf 1080962875541815348) (lf 14698111123) (lf 14698111123)) (node (lf 1515577) (lf 918834384776822838) (lf 1515577) (lf 1515577)) (node (lf 122610245001371) (lf 936839988602601510) (lf 122610245001371) (lf 122610245001371)) (node (lf 1040507) (lf 6125057710773940551712) (lf 1040507) (lf 1040507))) (node (node (lf 125906229469349) (lf 1035940073407561804) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441184869865881632) (lf 8855473085556978401338) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9003074085041039229092) (lf 8559928838321111941132) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408159) (lf 7674728331454972461094) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 8560226095687728234544) (lf 1597575)) (node (lf 8486322024707295297670) (lf 138546787237893) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026930679425286276) (lf 9371927886321861476428) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 7305703363693911605260) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1155085) (lf 3244381) (lf 1155085) (lf 1155085)) (node (lf 11142049619144025096206) (lf 1144046255808168048) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 114912724082829) (lf 9372026976508780085344) (lf 114912724082829) (lf 114912724082829)) (node (lf 2072813) (lf 999907978457432078) (lf 2072813) (lf 2072813))) (node (node (lf 1237015) (lf 138547525812229) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 9371783757939645825076) (lf 101716973740197) (lf 101716973740197)) (node (lf 958485) (lf 124807321665558) (lf 958485) (lf 958485)) (node (lf 958565) (lf 7305658333195195957270) (lf 958565) (lf 958565))) (node (node (lf 103364831690892) (lf 1035927978913873974) (lf 103364831690892) (lf 103364831690892)) (node (lf 94905178115550791936065562) (lf 9371927874227233570870) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202699612375) (lf 124809469427768) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114718399) (lf 7231952427191074488352) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1613957) (lf 3522875) (lf 891817192441036860) (lf 1613957)) (node (lf 11879653541) (lf 1026940568519524357) (lf 11879653541) (lf 11879653541)) (node (lf 963880284776317062) (lf 1008926169741606990) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789388489) (lf 855765302590472206) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5301985295) (lf 3506535) (lf 5301985295) (lf 5301985295)) (node (lf 131404458745999) (lf 837765193437495342) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920481182758551566) (lf 1022420478901846028) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911023) (lf 6936696429023057936404) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910037) (lf 1035923578652311557) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 8265105214304626065460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 846764697520144416) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089207) (lf 7674728322658879438870) (lf 2089207) (lf 2089207))) (node (node (lf 15100813465) (lf 981886982408585274) (lf 15100813465) (lf 15100813465)) (node (lf 8389107765) (lf 8265060181606887161914) (lf 8389107765) (lf 8389107765)) (node (lf 15101321425) (lf 114361960783952) (lf 15101321425) (lf 15101321425)) (node (lf 3293443) (lf 8560172043696106668064) (lf 3293443) (lf 3293443)))) (node (node (node (lf 598041) (lf 3293511) (lf 1044949475510779984) (lf 598041)) (node (lf 11745452195) (lf 1026943869403299936) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 9298140915524447191126) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 999883789201260558) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3506545) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 8855401021365870575662) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579145) (lf 104463134908430) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 7231952420594004721684) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563877013) (lf 98964972617780) (lf 14563877013) (lf 14563877013)) (node (lf 105015642841255) (lf 9298194940028278063156) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401625) (lf 1022425978070679588) (lf 5973401625) (lf 5973401625)) (node (lf 2007273) (lf 855780696558796826) (lf 2007273) (lf 2007273))) (node (node (lf 10773132748219717271556) (lf 112159112151116) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1144019321196298414) (lf 8486484160886587736122) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1876069) (lf 124809469624400) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 855787294299750436) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1646761) (lf 3408215) (lf 1646761) (lf 1646761)) (node (lf 15906250893) (lf 1135032459483644004) (lf 15906250893) (lf 15906250893)) (node (lf 6107521035) (lf 8855464095949909688410) (lf 6107521035) (lf 6107521035)) (node (lf 1663147) (lf 855780695753490446) (lf 1663147) (lf 1663147))) (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 9372080992216517935150) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 846758100450377748) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 6493947550754970746902) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868947) (lf 1135006071204577332) (lf 120409073868947) (lf 120409073868947)) (node (lf 3825639449) (lf 8486421108292781178934) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967331803290) (lf 846773493613166640) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2089211) (lf 855774099891585056) (lf 2089211) (lf 2089211))) (node (node (lf 56628003282983) (lf 1135019264605519877) (lf 56628003282983) (lf 56628003282983)) (node (lf 13624713411) (lf 981896874993238092) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7674512144379207122956) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 8560262118987189125158) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286731) (lf 3162407) (lf 855787295105056816) (lf 286731)) (node (lf 88859811120682653817520134) (lf 1144026464464650316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8338874188302428700867) (lf 8043744298613848326220) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 6493974566855176880140) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812062219) (lf 3178841) (lf 1812062219) (lf 1812062219)) (node (lf 846773498378748044) (lf 1080990363466727526) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14698504331) (lf 9298239996915272777818) (lf 14698504331) (lf 14698504331)) (node (lf 7584194637) (lf 999902480899211278) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579237) (lf 8486322028001467220020) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569875) (lf 936830092997951508) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 6125039690877872898070) (lf 2023635) (lf 2023635))) (node (node (lf 12684894363) (lf 837769595309211702) (lf 12684894363) (lf 12684894363)) (node (lf 12416639145) (lf 1026920777310126134) (lf 12416639145) (lf 12416639145)) (node (lf 8389402715) (lf 1022435874480783408) (lf 8389402715) (lf 8389402715)) (node (lf 14020088513050675347516) (lf 999890387479085088) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597587) (lf 3522869) (lf 882809992917844024) (lf 1597587)) (node (lf 7046766631) (lf 1008923973335646294) (lf 7046766631) (lf 7046766631)) (node (lf 56630151028807) (lf 9371954907919625748556) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807456308923179341512744) (lf 855787292689137676) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155211) (lf 3490145) (lf 1155211) (lf 1155211)) (node (lf 105015240155307) (lf 6862999539014284247086) (lf 105015240155307) (lf 105015240155307)) (node (lf 130305886822541) (lf 9372081021903331885156) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 1044957168870948878) (lf 7584210991) (lf 7584210991))) (node (node (lf 84023517546404981246148614) (lf 837765197128482862) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 8412634130898297126964) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1044959918186889238) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007221) (lf 999895884366217238) (lf 2007221) (lf 2007221))) (node (node (lf 2214780943) (lf 1135007169977434119) (lf 2214780943) (lf 2214780943)) (node (lf 103916399648923) (lf 8855464076158700388406) (lf 103916399648923) (lf 103916399648923)) (node (lf 139653010940118) (lf 1022424880169648188) (lf 139653010940118) (lf 139653010940118)) (node (lf 2089201) (lf 7674692299359418548256) (lf 2089201) (lf 2089201)))) (node (node (node (lf 581639) (lf 3440961) (lf 7969876248729490063420) (lf 581639)) (node (lf 15637881001) (lf 1080983766262743130) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 1035951066443415630) (lf 1646665) (lf 1646665)) (node (lf 16175145129) (lf 6124994650483552600078) (lf 16175145129) (lf 16175145129))) (node (node (lf 95667109314694) (lf 3309929) (lf 95667109314694) (lf 95667109314694)) (node (lf 8781505959783715618958) (lf 9371783754641110941742) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523155985) (lf 124809469067276) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992464) (lf 999887088138846228) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410069) (lf 1135002772535476270) (lf 3825410069) (lf 3825410069)) (node (lf 11437512781245968695334) (lf 8486484157588052852788) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122609976533143) (lf 1022431475360464928) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 999913476552523798) (lf 17114783959) (lf 17114783959))) (node (node (lf 2886000675) (lf 1035930177802911802) (lf 2886000675) (lf 2886000675)) (node (lf 16980091067) (lf 9371864826031473524794) (lf 16980091067) (lf 16980091067)) (node (lf 15101272225) (lf 127558584090728) (lf 15101272225) (lf 15101272225)) (node (lf 3383707) (lf 999913477223612448) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384583) (lf 3359055) (lf 7969930296323065118788) (lf 1384583)) (node (lf 11879669925) (lf 1135030260326170720) (lf 11879669925) (lf 11879669925)) (node (lf 14564270277) (lf 8855464093750886432854) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 855771899660337166) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 3473779) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 8412724199592309817390) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353681) (lf 1022431474152505358) (lf 132506252353681) (lf 132506252353681)) (node (lf 8892402629997261095088) (lf 7969840197942238478356) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1269787) (lf 981883683873701940) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 7527109351664846848054) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272265) (lf 1022413883576811558) (lf 15101272265) (lf 15101272265)) (node (lf 16443449529) (lf 936853186433122330) (lf 16443449529) (lf 16443449529))) (node (node (lf 99517145063587) (lf 981896878013235276) (lf 99517145063587) (lf 99517145063587)) (node (lf 4094107681) (lf 8486511182484352008250) (lf 4094107681) (lf 4094107681)) (node (lf 107598678058756990325784612) (lf 5903597691702104670220) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195157) (lf 7674638259462424887334) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 972881984928546864) (lf 1138821)) (node (lf 127005338427555) (lf 123154228576334) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681079912863791333380) (lf 9298122895628379537484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 999887087601975308) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624254603) (lf 3293529) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877562298508) (lf 1144040758115811430) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 5436448837) (lf 8855464099248444571744) (lf 5436448837) (lf 5436448837)) (node (lf 16175177957) (lf 122058542530574) (lf 16175177957) (lf 16175177957))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 7527109350565335220276) (lf 33538661720085) (lf 33538661720085)) (node (lf 679957) (lf 1022401787874983958) (lf 679957) (lf 679957)) (node (lf 1859763) (lf 7231844335302459260950) (lf 1859763) (lf 1859763))) (node (node (lf 10805747853) (lf 100064618463286) (lf 10805747853) (lf 10805747853)) (node (lf 833265998702641304) (lf 8412679167994082541622) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 794701) (lf 1022420481854636088) (lf 794701) (lf 794701)) (node (lf 1720444884832141422) (lf 7231916398394055458848) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 106501) (lf 3178809) (lf 1044939579503476792) (lf 106501)) (node (lf 3825606697) (lf 1135024762163740677) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 9298194953222417596492) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404901) (lf 1044939576550686732) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13758505101) (lf 3424613) (lf 13758505101) (lf 13758505101)) (node (lf 131403519221927) (lf 9297969756748374245422) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062963875027697804) (lf 138001326563388) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735119) (lf 7969669061156398088212) (lf 8523735119) (lf 8523735119))) (node (node (lf 118209782145171) (lf 95666437734446) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025301) (lf 9371864822732938641460) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110882003) (lf 124807321698330) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023543) (lf 855787293360226326) (lf 2023543) (lf 2023543))) (node (node (lf 157232310435854) (lf 918836583665713157) (lf 157232310435854) (lf 157232310435854)) (node (lf 9224227824150619963546) (lf 9371981917422762115126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288929) (lf 1022431477239513148) (lf 6510288929) (lf 6510288929)) (node (lf 2072801) (lf 972881983854805024) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1630343) (lf 3547567) (lf 999917877149237308) (lf 1630343)) (node (lf 3959808043) (lf 1135026961187028999) (lf 3959808043) (lf 3959808043)) (node (lf 7047028807) (lf 1080989262411497550) (lf 7047028807) (lf 7047028807)) (node (lf 1007725) (lf 855766402102116366) (lf 1007725) (lf 1007725))) (node (node (lf 3288473615) (lf 3539307) (lf 3288473615) (lf 3288473615)) (node (lf 7583703081) (lf 8855355985369596788782) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434513) (lf 1022401787338113038) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312604388730732592) (lf 7231862348601457147924) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5973155865) (lf 819754097153851444) (lf 5973155865) (lf 5973155865)) (node (lf 101717107957927) (lf 8855446060660679245876) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 1022408385884373028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 6493974574551758274586) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013838499) (lf 1080966174210916410) (lf 12013838499) (lf 12013838499)) (node (lf 16980091061) (lf 1135009369000886330) (lf 16980091061) (lf 16980091061)) (node (lf 843875) (lf 124809469526084) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 1044957170078908448) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384581) (lf 3490127) (lf 7969930297422576746566) (lf 1384581)) (node (lf 11476967565) (lf 1144037459715145824) (lf 11476967565) (lf 11476967565)) (node (lf 15638143177) (lf 9298239994716249522262) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 999887087736193038) (lf 2056431) (lf 2056431))) (node (node (lf 14027071633) (lf 3449251) (lf 14027071633) (lf 14027071633)) (node (lf 3959840803) (lf 9371954891426951331886) (lf 3959840803) (lf 3959840803)) (node (lf 1080987069898653840) (lf 1044959917650018318) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974947) (lf 972881983049498644) (lf 974947) (lf 974947))) (node (node (lf 6107127819) (lf 1026919680147488820) (lf 6107127819) (lf 6107127819)) (node (lf 9076626847213796245654) (lf 8855274924974350483510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696388194831515674) (lf 124807321796646) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 15638143161) (lf 7969930273233320935450) (lf 15638143161) (lf 15638143161))) (node (node (lf 125906229436579) (lf 1026932874152804428) (lf 125906229436579) (lf 125906229436579)) (node (lf 175925887434784) (lf 8855464078357723643962) (lf 175925887434784) (lf 175925887434784)) (node (lf 128108474179749) (lf 7305550241306580729868) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211543) (lf 855787294433968166) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 999907980739133488) (lf 1138823)) (node (lf 8486285992611741450374) (lf 126452897726542) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 8486484170782192386124) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076843046387410583718) (lf 6494001588452941152268) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11476885643) (lf 3473755) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349391) (lf 1135039055815114759) (lf 26941189349391) (lf 26941189349391)) (node (lf 5167947789) (lf 9298194964217533874272) (lf 5167947789) (lf 5167947789)) (node (lf 15906676941) (lf 999906878945787918) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147925139) (lf 9060335621) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025196665124454420) (lf 8264979113515059462196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973254165) (lf 1022418280549646358) (lf 5973254165) (lf 5973254165)) (node (lf 8389566565) (lf 999887088273063958) (lf 8389566565) (lf 8389566565))) (node (node (lf 846764701211852940) (lf 1026920779524898870) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 11585104750433446281258) (lf 8412697182392592056374) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1567320846489043020) (lf 936849884207251512) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 17114783967) (lf 8560081971703559094304) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1155205) (lf 3440955) (lf 999913478834225208) (lf 1155205)) (node (lf 11879653543) (lf 1008926172224684122) (lf 11879653543) (lf 11879653543)) (node (lf 127007083520195) (lf 9372081008709192351820) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638257865) (lf 7969930265536739541004) (lf 15638257865) (lf 15638257865))) (node (node (lf 5301739535) (lf 3408231) (lf 5301739535) (lf 5301739535)) (node (lf 105015105904783) (lf 8264961095818015064110) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523106831) (lf 1022405085738827788) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114734831) (lf 6051252713483388846100) (lf 17114734831) (lf 17114734831))) (node (node (lf 963870386017198214) (lf 1008901983103090734) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9002857885867424759956) (lf 1035926877187457076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653084887) (lf 1022408385615937568) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 972881983183716374) (lf 7986798679) (lf 7986798679))) (node (node (lf 794657) (lf 963872583899070522) (lf 794657) (lf 794657)) (node (lf 4094124085) (lf 918836583800078394) (lf 4094124085) (lf 4094124085)) (node (lf 123710025179345) (lf 1044938474623098940) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195139) (lf 7674728328156437577760) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335889) (lf 3293509) (lf 122059079794758) (lf 335889)) (node (lf 1400995) (lf 1144034160575987719) (lf 1400995) (lf 1400995)) (node (lf 5973352521) (lf 1144052852273938510) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 6789095451536813932558) (lf 909387) (lf 909387))) (node (node (lf 5435957261) (lf 3441009) (lf 5435957261) (lf 5435957261)) (node (lf 11879702673) (lf 1008901980485697582) (lf 11879702673) (lf 11879702673)) (node (lf 101553310987325458780586000) (lf 1022413881966198798) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177961) (lf 7969786154746709934100) (lf 16175177961) (lf 16175177961))) (node (node (lf 14563877015) (lf 918833285130780677) (lf 14563877015) (lf 14563877015)) (node (lf 135802505339063) (lf 9298185932829023305780) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 1022420480512458788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577798361) (lf 7305631313796454940698) (lf 16577798361) (lf 16577798361))) (node (node (lf 8338730055520019054755) (lf 1135009369739460666) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866543) (lf 9298122885732774887482) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 138003609075782) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 8560081973902582349860) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646737) (lf 3375445) (lf 999917878491414608) (lf 1646737)) (node (lf 15906250917) (lf 1080989263955099748) (lf 15906250917) (lf 15906250917)) (node (lf 6107537483) (lf 8855446081551400173658) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 7674584203072756809742) (lf 1859755) (lf 1859755))) (node (node (lf 1812111379) (lf 3391869) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 8855473078959908634670) (lf 12148170899) (lf 12148170899)) (node (lf 712787) (lf 1022408384810631188) (lf 712787) (lf 712787)) (node (lf 679987) (lf 999907978860085268) (lf 679987) (lf 679987))) (node (node (lf 12550627467) (lf 1080962875676033076) (lf 12550627467) (lf 12550627467)) (node (lf 3825655861) (lf 8043699250522946633782) (lf 3825655861) (lf 3825655861)) (node (lf 120410684874907) (lf 1022435873809694758) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007707) (lf 6493992592248802672672) (lf 1007707) (lf 1007707))) (node (node (lf 15369412773) (lf 1080976068271767557) (lf 15369412773) (lf 15369412773)) (node (lf 4765294659) (lf 9298194943326812946490) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 6493920523659648335884) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473695) (lf 7969930279830390702118) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 999917876343930928) (lf 1204363)) (node (lf 1384489) (lf 138547391594574) (lf 1384489) (lf 1384489)) (node (lf 1026932878448541828) (lf 8412724216084984234060) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498697) (lf 7674638245168773726220) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1206973497100812292) (lf 3318163) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11142328842871013457958) (lf 1144052852273938437) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 112713566560397) (lf 9372081019704308629600) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941709) (lf 7969930266636251168782) (lf 1941709) (lf 1941709))) (node (node (lf 3691192343) (lf 810743599364210734) (lf 3691192343) (lf 3691192343)) (node (lf 101716973740181) (lf 918833285265195060) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852302357) (lf 1022424877619511318) (lf 7852302357) (lf 7852302357)) (node (lf 7852564533) (lf 999890386807996438) (lf 7852564533) (lf 7852564533))) (node (node (lf 103364428988556) (lf 1080963975053443126) (lf 103364428988556) (lf 103364428988556)) (node (lf 11585104749883086422042) (lf 8412724203990356328502) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1144037465621479638) (lf 1044959920468590648) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17114587327) (lf 7969822190140798730272) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1105927) (lf 3178813) (lf 936853188714823740) (lf 1105927)) (node (lf 12416524453) (lf 1026940570734198874) (lf 12416524453) (lf 12416524453)) (node (lf 1035937878814244998) (lf 1080983764853276750) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789388457) (lf 7231790287708884205582) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81605370723237347941498886) (lf 3539303) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 8043618181331607306286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920480632667160590) (lf 124807321583628) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718383) (lf 855771900062990356) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214797335) (lf 1035923580733145134) (lf 2214797335) (lf 2214797335)) (node (lf 1499191) (lf 8855401024664405458996) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 1022420480244023328) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 7969876227838769135638) (lf 2023655) (lf 2023655))) (node (node (lf 15100813457) (lf 1008908577555300357) (lf 15100813457) (lf 15100813457)) (node (lf 1423205656064114740) (lf 8412634134196832010298) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 123710025113761) (lf 124808529952848) (lf 123710025113761) (lf 123710025113761)) (node (lf 3416479) (lf 7969885240535582031904) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598057) (lf 3342663) (lf 122060287754328) (lf 598057)) (node (lf 12550791339) (lf 1035951066443415557) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 8855446079352376918102) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 8559982882616152113166) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3539313) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026295952) (lf 9298122879135705120814) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353741) (lf 124807321600014) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145169) (lf 7969822183543728963604) (lf 16175145169) (lf 16175145169))) (node (node (lf 12416458905) (lf 98965106835508) (lf 12416458905) (lf 12416458905)) (node (lf 105015642841239) (lf 9371981916323250487348) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691792317210438467608) (lf 936838889090973732) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007257) (lf 7231916395095520575514) (lf 2007257) (lf 2007257))) (node (node (lf 10773348921001831055364) (lf 112159246368844) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 139650796044470) (lf 8855419042361449857082) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731139018789) (lf 1044959922079203408) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326221) (lf 1044939578161299492) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7379454317793767374980) (lf 3424599) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12684927117) (lf 1144039658604183652) (lf 12684927117) (lf 12684927117)) (node (lf 13758980291) (lf 9298185953719744233562) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 999895883829346318) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013707411) (lf 3506557) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 7527091336166825705524) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 1022420479438716948) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 6789095455934860443670) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868939) (lf 1144013270325116980) (lf 120409073868939) (lf 120409073868939)) (node (lf 11511025036863824265240) (lf 8855355989767643299894) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020317460381850) (lf 1022420481317765168) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056411) (lf 8560027928508030550048) (lf 2056411) (lf 2056411))) (node (node (lf 56628003266595) (lf 1135019265209892940) (lf 56628003266595) (lf 56628003266595)) (node (lf 14161584323) (lf 1008918473160114252) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 999880490532110348) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 855785096081768496) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286739) (lf 3211559) (lf 999902483180912688) (lf 286739)) (node (lf 96218610196643) (lf 1144026464598868044) (lf 96218610196643) (lf 96218610196643)) (node (lf 1613893) (lf 8265105227498765598796) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 7231844329804901122060) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9597722763) (lf 3211609) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877965000868) (lf 1135033558256893957) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 981896882577490058) (lf 9372026973210245202010) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8389501029) (lf 882809990099271694) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013756563) (lf 3441023) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286629) (lf 8855256909476329340980) (lf 33538930286629) (lf 33538930286629)) (node (lf 981902380672499858) (lf 1022431474555158548) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023603) (lf 6493974572352735019030) (lf 2023603) (lf 2023603))) (node (node (lf 10403094669) (lf 918834384642424837) (lf 10403094669) (lf 10403094669)) (node (lf 12416639129) (lf 1035927976699084854) (lf 12416639129) (lf 12416639129)) (node (lf 745549) (lf 124809469362224) (lf 745549) (lf 745549)) (node (lf 1139548161054703804) (lf 8560036935707285307424) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597603) (lf 3408183) (lf 936853188446388280) (lf 1597603)) (node (lf 3288670245) (lf 1026938371845161046) (lf 3288670245) (lf 3288670245)) (node (lf 47834057990211) (lf 8855464088253328293964) (lf 47834057990211) (lf 47834057990211)) (node (lf 13282128667113555558440) (lf 7231970430594467725324) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13758472331) (lf 3514795) (lf 13758472331) (lf 13758472331)) (node (lf 97318524510351) (lf 8043591159733843034158) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062963875027697860) (lf 9298240003512342544486) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523735143) (lf 5903633724897170210836) (lf 8523735143) (lf 8523735143))) (node (node (lf 100615582834835) (lf 837765197262700590) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447573) (lf 8486421107193269551156) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788998) (lf 1022405086678351898) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980549861) (lf 855785094336938006) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812127759) (lf 1135007170716205110) (lf 1812127759) (lf 1812127759)) (node (lf 105015911276699) (lf 9298185933928534933558) (lf 105015911276699) (lf 105015911276699)) (node (lf 139652943790294) (lf 891816086956720188) (lf 139652943790294) (lf 139652943790294)) (node (lf 2089185) (lf 999902482107170848) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1171591) (lf 3473729) (lf 999906882032795708) (lf 1171591)) (node (lf 8560118009301034123428) (lf 1080983766396960858) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4899528773) (lf 1080987063388209230) (lf 4899528773) (lf 4899528773)) (node (lf 8855486620552901755048) (lf 6493929531958414721038) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1187857) (lf 3342697) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 918829986730311726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412361) (lf 1044959917515800588) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992432) (lf 8560009907512451268628) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893717) (lf 1135002772669693998) (lf 5972893717) (lf 5972893717)) (node (lf 11437512781245968695318) (lf 8855419039062914973748) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 135804653068439) (lf 1022435873407041568) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783927) (lf 999917874599100438) (lf 17114783927) (lf 17114783927))) (node (node (lf 3422871587) (lf 1035930177937129530) (lf 3422871587) (lf 3422871587)) (node (lf 16980091067) (lf 1008908577555464250) (lf 16980091067) (lf 16980091067)) (node (lf 15101206689) (lf 1022425980218163268) (lf 15101206689) (lf 15101206689)) (node (lf 3178761) (lf 8560226086891635212320) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646727) (lf 3408207) (lf 999913479639531588) (lf 1646727)) (node (lf 12685025451) (lf 1135030259721961479) (lf 12685025451) (lf 12685025451)) (node (lf 15638012101) (lf 9298185951520720978006) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 7305631307199385174030) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 3506547) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 8486511175887282241582) (lf 3959873587) (lf 3959873587)) (node (lf 1080987069898653896) (lf 1022435872199081998) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 974965) (lf 999902481301864468) (lf 974965) (lf 974965))) (node (node (lf 3959644179) (lf 1008905281503756340) (lf 3959644179) (lf 3959644179)) (node (lf 7010591510958326464662) (lf 837769591484006454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 1022418281623388198) (lf 15101272217) (lf 15101272217)) (node (lf 1908953) (lf 972881983452151834) (lf 1908953) (lf 1908953))) (node (node (lf 125905424130211) (lf 1008918475643289676) (lf 125905424130211) (lf 125905424130211)) (node (lf 4094042145) (lf 8855446063959214129210) (lf 4094042145) (lf 4094042145)) (node (lf 107598678076771388835266596) (lf 6493893502061884063756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277077) (lf 7969786164642314584102) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 122058542809136) (lf 1204357)) (node (lf 127005875298467) (lf 123154362794062) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713432342723) (lf 9371909871923351961676) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394310) (lf 6936714439023520940044) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403045515) (lf 3342681) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877964951692) (lf 1144040758250029158) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 44535388872717) (lf 9298185957018279116896) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 1044939576684904462) (lf 16175177933) (lf 16175177933))) (node (node (lf 3556974613) (lf 98965106622469) (lf 3556974613) (lf 3556974613)) (node (lf 93091568025198314593337380) (lf 837768491972378676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 729157) (lf 1022405086409916438) (lf 729157) (lf 729157)) (node (lf 1728691) (lf 7305631311597431685142) (lf 1728691) (lf 1728691))) (node (node (lf 12684894357) (lf 981884780365135877) (lf 12684894357) (lf 12684894357)) (node (lf 1531963) (lf 8486466144289054965814) (lf 1531963) (lf 1531963)) (node (lf 1024097) (lf 124807321944120) (lf 1024097) (lf 1024097)) (node (lf 210015244730486) (lf 7674638256163890004000) (lf 210015244730486) (lf 210015244730486)))) (node (node (node (lf 172037) (lf 3277113) (lf 7674728341350577111096) (lf 172037)) (node (lf 7046832169) (lf 1135024762768031830) (lf 7046832169) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 9371981929517390020684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257893) (lf 999906878811570188) (lf 15638257893) (lf 15638257893))) (node (node (lf 1679501) (lf 3457381) (lf 1679501) (lf 1679501)) (node (lf 105015240155279) (lf 9371756733043346669614) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062962225558880396) (lf 124807724097604) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735087) (lf 999881590580625428) (lf 8523735087) (lf 8523735087))) (node (node (lf 819738705199775878) (lf 95666571952174) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103915996881045) (lf 981883680853704756) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 1022424877887946778) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 999902481436082198) (lf 8523800679) (lf 8523800679))) (node (node (lf 1318945) (lf 918836587491065914) (lf 1318945) (lf 1318945)) (node (lf 9224218816401005428890) (lf 9298239977124063477814) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510223393) (lf 972880880249536572) (lf 6510223393) (lf 6510223393)) (node (lf 1974497) (lf 122058542678048) (lf 1974497) (lf 1974497)))) (node (node (node (lf 204807) (lf 3457347) (lf 936856487383924804) (lf 204807)) (node (lf 3959775267) (lf 1135026961925505114) (lf 3959775267) (lf 3959775267)) (node (lf 5436416069) (lf 1135032458745249870) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 7305586271203111387150) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 3285391) (lf 5435957263) (lf 5435957263)) (node (lf 7583703057) (lf 9298077843139431333934) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418185) (lf 1022405085873045518) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194321) (lf 855780696156143636) (lf 16175194321) (lf 16175194321))) (node (node (lf 10268893333) (lf 819754097288069172) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957911) (lf 9298167918430513791028) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 1022413883442593828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023657) (lf 6789122479731647971354) (lf 2023657) (lf 2023657))) (node (node (lf 11476983971) (lf 1135009369000722437) (lf 11476983971) (lf 11476983971)) (node (lf 2072765) (lf 8412679170193105797178) (lf 2072765) (lf 2072765)) (node (lf 811075) (lf 1044959921273897028) (lf 811075) (lf 811075)) (node (lf 3293449) (lf 7674593222366639472676) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646725) (lf 3211601) (lf 8560226107782356140102) (lf 1646725)) (node (lf 12684976269) (lf 1035953265466703877) (lf 12684976269) (lf 12684976269)) (node (lf 8560262142083443769540) (lf 9372081014206750490710) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958091) (lf 8560009904213916385294) (lf 1958091) (lf 1958091))) (node (node (lf 14027202705) (lf 3187075) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 8855464071760653877294) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898621072) (lf 1022399588717477908) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974931) (lf 122058542579732) (lf 974931) (lf 974931))) (node (node (lf 6107389979) (lf 1035926877187244037) (lf 6107389979) (lf 6107389979)) (node (lf 9076653869361651826838) (lf 9297996782744185028662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 1022424878693253158) (lf 122610245066955) (lf 122610245066955)) (node (lf 1108019664322756792) (lf 999913476820959258) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12148088997) (lf 1026932874287022156) (lf 12148088997) (lf 12148088997)) (node (lf 175925887369248) (lf 9298185936127558189114) (lf 175925887369248) (lf 175925887369248)) (node (lf 134705543946405) (lf 7674485122781442850828) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277079) (lf 8560136018197622521894) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 7969930285327948841008) (lf 1204359)) (node (lf 8486322021408760414342) (lf 131950321729614) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 918844288368394372) (lf 8855419052257054507084) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870067985174806694) (lf 855775198061051916) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624369291) (lf 3490139) (lf 13624369291) (lf 13624369291)) (node (lf 26941189316623) (lf 1135039056553410672) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827885064449117683724) (lf 9371981940512506298464) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941733) (lf 8560172033800502018062) (lf 1941733) (lf 1941733))) (node (node (lf 12147957909) (lf 119855827861509) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593222676) (lf 8855274923874838855732) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 958533) (lf 846759199962005526) (lf 958533) (lf 958533)) (node (lf 1024117) (lf 8560009908611962896406) (lf 1024117) (lf 1024117))) (node (node (lf 87971266199692) (lf 1035927976698888197) (lf 87971266199692) (lf 87971266199692)) (node (lf 11585104750433446281242) (lf 8855419040162426601526) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123710025195735) (lf 1022431476971077688) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114783935) (lf 6936804522011184791584) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1220741) (lf 3473723) (lf 1044957171689521208) (lf 1220741)) (node (lf 12416524455) (lf 1008926169741606919) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 1008923970718318670) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 999913475881435148) (lf 15638257833) (lf 15638257833))) (node (node (lf 3154239499) (lf 3424615) (lf 3154239499) (lf 3154239499)) (node (lf 105015105872015) (lf 9297978763947629002798) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920481182758551622) (lf 1022413881831981068) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194287) (lf 6493974571253223391252) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870385950048390) (lf 1026916381478387758) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002839869819446395028) (lf 1080962874132250676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 1022413883174158368) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 122058542596118) (lf 7986798647) (lf 7986798647))) (node (node (lf 6509830169) (lf 981886979388424197) (lf 6509830169) (lf 6509830169)) (node (lf 8389107771) (lf 7896125300132025040954) (lf 8389107771) (lf 8389107771)) (node (lf 15101321433) (lf 1044959920737026108) (lf 15101321433) (lf 15101321433)) (node (lf 3227907) (lf 7969876233336327274528) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598033) (lf 3342661) (lf 972891881472720976) (lf 598033)) (node (lf 1532075) (lf 1144034161180262490) (lf 1532075) (lf 1532075)) (node (lf 7047094345) (lf 8265123247394833252438) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 855768601125404686) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 3457393) (lf 3288604689) (lf 3288604689)) (node (lf 16174686383) (lf 1135002771931119662) (lf 16174686383) (lf 16174686383)) (node (lf 101553901350691461164236816) (lf 846754801915494414) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177937) (lf 999895884231999508) (lf 16175177937) (lf 16175177937))) (node (node (lf 10805780629) (lf 918833288956182580) (lf 10805780629) (lf 10805780629)) (node (lf 101717107859607) (lf 9371972909123995729972) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 124807321780260) (lf 1777753) (lf 1777753)) (node (lf 16577798329) (lf 999887088541499418) (lf 16577798329) (lf 16577798329))) (node (node (lf 1351717) (lf 1144016568860000314) (lf 1351717) (lf 1351717)) (node (lf 140200551833775) (lf 8265123232001670463546) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859779) (lf 1044959921408114758) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 855785095276462116) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384601) (lf 3424597) (lf 8560262142076933308496) (lf 1384601)) (node (lf 12685025421) (lf 1135032458745249797) (lf 12685025421) (lf 12685025421)) (node (lf 6107553867) (lf 9298167939321234718810) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 7305658328797149446158) (lf 2056395) (lf 2056395))) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 9298194936729743179822) (lf 12550856883) (lf 12550856883)) (node (lf 745555) (lf 1022413882368851988) (lf 745555) (lf 745555)) (node (lf 111830139851395718072385586) (lf 999913476418306068) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698111115) (lf 1135006070465789957) (lf 14698111115) (lf 14698111115)) (node (lf 3825655833) (lf 8265060179407863906358) (lf 3825655833) (lf 3825655833)) (node (lf 1126021967331868874) (lf 1044959919260631078) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1007675) (lf 6789140497428692369440) (lf 1007675) (lf 1007675))) (node (node (lf 8412526037914533249156) (lf 1080976069681348684) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97322144410151951708749891) (lf 9298239979323086733370) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003056068993060733092) (lf 855765302456254476) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490079) (lf 999913477626265638) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335435) (lf 3375413) (lf 8560262124484747264048) (lf 1335435)) (node (lf 2751782949) (lf 138547525812302) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878649892996) (lf 8486511192379956658252) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243913) (lf 8560081960708442816524) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887797105876965343236) (lf 3375457) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11142328842871013457934) (lf 1144052852743716988) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 130306155323589) (lf 9298194966416557129828) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211047) (lf 999913476015652878) (lf 7584211047) (lf 7584211047))) (node (node (lf 5838675991) (lf 810743599498428462) (lf 5838675991) (lf 5838675991)) (node (lf 103915996995749) (lf 7896125296833490157620) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308436063285182484) (lf 1022425977131155478) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 958517) (lf 855780696290361366) (lf 958517) (lf 958517))) (node (node (lf 103364831641740) (lf 1080963975187660854) (lf 103364831641740) (lf 103364831641740)) (node (lf 105016045559987) (lf 8855446061760190873654) (lf 105016045559987) (lf 105016045559987)) (node (lf 123160269373654) (lf 104466221916220) (lf 123160269373654) (lf 123160269373654)) (node (lf 140204310257855) (lf 999900283083882528) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 122887) (lf 3350935) (lf 972881985733853244) (lf 122887)) (node (lf 15637749925) (lf 1026940570868416602) (lf 15637749925) (lf 15637749925)) (node (lf 8486466154191170060422) (lf 1135026961187029070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 7674512145478718750734) (lf 15638241481) (lf 15638241481))) (node (node (lf 783705509597364358) (lf 3178857) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 8264979110216524578862) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1022424876948422668) (lf 1712209) (lf 1712209)) (node (lf 1144046262788341934) (lf 7231844334202947633172) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3825410071) (lf 1035923580867362862) (lf 3825410071) (lf 3825410071)) (node (lf 31339772698647) (lf 9298122882434240004148) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631447) (lf 124807321747488) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023639) (lf 999906879482658838) (lf 2023639) (lf 2023639))) (node (node (lf 123156108083344) (lf 1008908580038639674) (lf 123156108083344) (lf 123156108083344)) (node (lf 12685107381) (lf 8486421110491804434490) (lf 12685107381) (lf 12685107381)) (node (lf 15101321377) (lf 124809066823768) (lf 15101321377) (lf 15101321377)) (node (lf 3449251) (lf 999907979665391648) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605869320014184452) (lf 3440973) (lf 127558248546408) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 1035951068658057312) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 9298167937122211463254) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 6125039686479826386958) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715087) (lf 3359091) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 8265123225404600696878) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 1022424877082640398) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175145137) (lf 8560117993903508357140) (lf 16175145137) (lf 16175145137))) (node (node (lf 14563942553) (lf 963869285364187188) (lf 14563942553) (lf 14563942553)) (node (lf 100617327796375) (lf 9298239976024551850036) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 1022431475628900388) (lf 15101272279) (lf 15101272279)) (node (lf 2007225) (lf 7969786158045244817434) (lf 2007225) (lf 2007225))) (node (node (lf 88255274414891845003001860) (lf 963882479503720524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650796044462) (lf 9298140900131284402234) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280644) (lf 124809469689944) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 7674728330355460833316) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1138699) (lf 3473751) (lf 1138699) (lf 1138699)) (node (lf 15906349221) (lf 1144039658134208519) (lf 15906349221) (lf 15906349221)) (node (lf 14698520779) (lf 9371972930014716657754) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 855785093800067086) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 819754093462863924) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 124807321649172) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 855768601662275606) (lf 2007219) (lf 2007219))) (node (node (lf 981886983751221386) (lf 1144013269854748679) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 101717107974313) (lf 9298077847537477845046) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224371956382669815962) (lf 124807321878576) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056379) (lf 6789149504627947126816) (lf 2056379) (lf 2056379))) (node (node (lf 56628540203047) (lf 1135019264605519879) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 1026932871938031692) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 6789077436038792790028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260709) (lf 7674674293757002055728) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p35058 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94c14451e585c20dd41a250c3a1861bda8f1c03700720bbc8f1480f9206203a8f1c383066d478610f8d76a38f017c8e380a0a3bf0f0c4e851d9806a00e412b91d8a3bb1acc30851dba17a21022f8c5d30be122de45b88ed10d117c639186390be147661e1828c915f236445751d78d4e17fa3e5c8eb0f96017a8d7c05f235e076a8eac7150d0e172c19b833503ae0ecc2f0878523a722b447688f8a3a3054c03e51cf855208523f5c8ef0fd547362b3807ca36b05748da48e191ee238437b47e591e21f928e5c58918f147262c58c24a38f1f543e451c58b2630428e1d1c30b02161c61151c398ee163460c44e589ca01f28e0c72f0e6e2eca8dfc2e305ce2c228dec347120e20a64768828a3771c74471c8ed11c61bda410c8f71041222647588888fbf23bc3ef51b987ba0afa293c7350a4e44a42ff486f90de1f5647887d4a36f057c8dac0eb00f946ce076807c947f02a41454a3d947e28f403e51b180be07748d7c7fd0f9146b616d807ca35729f4540807ca35342341f5416182c201f28d3c2d7234b1adc16151a3827e05342945195873246542b651a189fa100421d519f86e20da40808153026146263be857b0af219bc8c4519da30a15f433e85050a0609648cdc2550051466607681bf00f213ba849c3c32125465e17f82fd2295465641d884d11310d2639c8348a32703ac0df487d91da21f28c8c8a710d9463e077807c9203213441d48b991b222e2418c90110621e363b9878d0de20e522a9c4bf0aa5463685e88f2a3171b1c16482bea3131c143d051218eee4482432c90310c944ae2e6912aa30f038406051858ce61c2c2be434982460d228c1c42d0bfd4606233807ca2ff1dfc84183af210a0bf417f914c8f9b1f3402f50838efe19ec13082632105232e465865ea2fb1adc15f517b885a3a6a8bcc7710e621e3a8bbc51320b923d63bf88f50af145d63bf81790af615e433d88f58e1e0ec23dec7bd11e945ce26186c8a2e31a4426e84aca2df097433e516da29619f28add15b10f945ae3bf825d07aa1af41d487070f41459634e9164a2d321041f7516784ae0f0c8b2c0af05151e463b98790a2c71ab43c848a591ea23dc42147c18f8222928b0c101026d457e2ac85288aa70b24364454d8aa61c142a6515d8d5e432a8adc8ed120d456640c91578ee61cbc353878c8c0717343015155847208cc2f948c98baa176410a47c58f8a232432f51538cbe23cc48188c8912f1f0444b515191ee22428a6c4852299453e04b817b229b120c014514b890211f401444ed89da22428a4c0970806042401451478c3618028a2d12f120d450e2eb85d900514506398878a90c32364430513f91ea23dc469513da116234289dc69d21cd44e6091852aa26f1a843c5513587860a1a899c25d058544962e9869721cd20ce05782889033445448047c38f8620623dfc7730f26241c3df8829120a1ef4419824d05ce44941ca913187c60d12409c813225f23b445b512d849a0a72895c42d0c0544a645c88d910fd449e07382dca24b1e4c888829ca24702bc146512185ce0e5288fc6510cba1b2414a84baa23b197425d511b82aa04ba88cc4f50a4d1e2e3b9878aa22f0934165829ca22b240c479481591b22052889c773049a0a8c3c99111902a2364484510f818a030c00e80710261443610986bb042d442e07c8118a213012c10986bb21a51f3646787cca20f0bec388810506d544161fc843c8c0f012c30382ad0429440e01c8233039207da19dc35307190cc619886ff0675440627e8578a1ff03fc07e8710a1fb0bc41d450fb825e1d3409850f985de0daa83fc74b20fd43de383870f0a9514d629685350e2143d608485710a0d43ce01b815900f918362ea860d0cf943c63928334a1db013487650efa1ce19f43be817e9f8308d411982869f673ecc7e084471f753ece22684531f6543b61ff843aa1d741f4220845b08ba129a873c77f04ae19f27bec16108da439a7b9cf731f0e087c7be4f73844a08ac7b950e986a20aa41ec4f75845e08ac7ba50e7809608dc03e50e58ae619f2871c2530d3a150e23f867c8a7b150c29e8710a1c30134230807ca1bf17543bd87430e2143761c690db8e4a0ce286cc181030a0ce286bc18d03220ce23fec8f10ff9434e11990d2a1ab05740df50d38096072410b485991de2162868c4d900f9433e41988f70fe5433605d81aaa1971dcc3998792a19311ac03e50c791e61f1441888df072a196c37b50c58c96194437b83952187238c4768834a18301c42b450bf89ea156429350bd920620c285dc77305ce1ccc1ce909d0f1913b63de890489cf139c03a84eca10342042bf50b98ee61abc1268791213a0e6285bc37507d942d61788338a167174c2f850b18e9a1c42857c77d08fe15f2856c90d07de212e3e1884aa15705bc1ce50a9824606a2853c7210ef21a6c3c350a5882600a2851c1ef00f942863bf8257075d427e3b9909ea1331dcc84c87c511e6425441987bd120a427e3c787910dce19243c25095872e1bac84a509d920a426e47b8832a1331dcc4188901072e1bc43c7509785c60e5284ac3990ca21e12849c2570759424617b83e0a11f0fe422d872308354236420908b92062402844c7330f1d421e3e0890aa10b15f438783aea10715f4840c5030a0a00a283fc5d50d76084430b507d87fe110a83dc7470f41) (ReplayFast.packedGroup 6 0x49ee04880c4a4f32e5c2c28b9ea4ef095c87e527583d20a1a939c47f0aed49a639e9268a4e30ff420b526f8d3a02bc256526d8e3e238a8add15b0a5149ae30c84210c1d49a631792618c1e185433086bb22aa4984109526790321e12932c8f321161e42931c6bb0c1d49860e485f2a4bf0b8c1dc9258a4bb0fe421d525b834214a292cc785231a0e5a427c881109d495e35c874308be11b430752558472084a929c7250719105634a8415216549463b982e30f16493e4708904a49b023c05f524b820249260a9812ea48f0f041d7524584820e32921c47709f622d445d9151232222042b684bd034e14aa920c7c91016080291fc2c3058a096c10b523d84ba0ea291dc83b11ed48e61718396a46f023c0624fcb9f0617f47e551238d12448a91ac1f5066548c609287eb0f714876129867ca42f023c8c35215811e03028ebc2e3073947562e98253239f1a5c33e51c781c6030a8dac2430c8d467e080812ea33b15342a58501025d46562cb918389fa15da891c40b0bbd447e126839ca2270384061510f87f210fa090c11f024243d63d987b8a1d700b48e350c58ee24752855c77d2339425e3bb9194a12b1ac488f5089808e48c2842c5d32439149e2e68526a10348248cf49038efa4202326c64d218923c63b8909491df1cd48c148ed8d5e444a475c04d21d523a63bf908491cf1ddc855486d8b9a21b2472c73f242d237e3bb909691b317348eb48d78096473a467c2412369233639f92148677054c19d48cb8092443a461c69d2245229e3b990888a5b14b487a43998eee0e622efc5cb0bbd044601781108bff17342ff41dd806207720efc03103bd076e01881da881b00cc206409d805a027204fc02d013d028601680a0824b010409240bd807e02f2101c0430405081602182048403010c10041e180620782217c045085d10c602284308f1f1dcc3c746018b9a18023e7c9030f9d21e648188788017233c00547ff919e1ffa3ecc8cf0fb1214e46788c28f6f23ac3db484d91d6214a404c8eb1011209642688248ff321343fc4881914e2202431c8a710c51fde45387f6918f236446543f791b20fda456c8d911ad208e476882290ef23b443b485791da22b241fc83f10ad231641f88c6911f20fc4474873907e21ca42ec83f10b9227644e88c4903b227440e480b913a202a400c89d10011ed647887b48f6723bc3d9480591de201237bc8e90ded213e47386f68fa3239437b47cf91be1bda32fc8cd0cbd0fde42783f680bf1f4402f47c98f9e017a3e3c7c900bd1ee63e3805e80171ee400547bb8f76002a3dbc7b700151ed63da800a907720ec426890d0f15451e34f85cd228d23de0b783970dea1dcc1cc865d0de2195c3c58891920a23dc448856ca2c71dcc8b143958eee0e521cec77707390e5e3bb839687371ddc1cd456d8eea15b22f0c5cb0bc117962e585e48bc7172c2f145e78b96179a913c04d244d48960239224a237012488d5187808e461a8eec5d523b9459e34e9166a3fb1a3c8fe51a1809a4682849c77f2125469e12991a6a1f7012487d4607846a181a884c23322114436025910ca2ab174c8aa510b806e442a882c04d220945860249160a4671ab48a051018efa440287ec77f21f9084e0258212842b012c10a42178096085a10dc04b043510fe026843e88870134221443d809a10f221dc04d087511060268440a0fb013483e47a18ef61e8283dc77b20f5086602582188af71df42bd45798efa15e21d8c77f076115fe3be857e8aef1df42bb457d8efa15f20eac5d903a910162eb8404818b011c06246178baa185a098c049026104ce0248132826f012409b4135809204d2061c047018502fe02380be8183011c0604119806e0462097c049025d17ce2e985f28bef174c2fb46158baa1852309c5d50c2518462ea86108c1f175430741f7807207da20cc03b0831105e01d8416883b00ec20e441b8076106a20fc03b083d0ea63bf83a887571dfc1d543ad8efe0eb21d7c77f075d17d62e985f48bf3174c2fc47878ef21e1a914c047245148863b89220a42300e490845f18d1a17c28f3c69123cd46163be91849193012c464508f8076423a3d9c7b3001548c605f8091012619f2917c05f02221f943e4522d8cea098c1308711245713fc2808028a10f19d43398099228521b635386008f271dcc35684bb0f26421c436522981c64892913c3ff0879489604980c0a447011c02582c0a3e3175410891f0a4431dd43b98c88a43f01342a6521d8bb219d40fb8288a43711cc26084baa4331cbc3988c68a4270e1c9095217870e04ac1b651cd8aca473290ac5630aa1484e1c2807ca423019400c81f6a41f3bdc72084b51de948367469059096a4152905cfa91cca12d47d552098092012c1b852078b9a1aac39b9206a40b1a1c38a824d2409481e0ff8600a40b1abc418c7711061480e409829ca4031c5434387858ee21e128ffc5d523e147f601a803b09ba12c28fdc5b9037d47e601b803919fa35541858d8ca3ef00d401c828ca3eb0efc01b803923d31c9485a494d806e00e44a6872523d1423684683eca3e709348905097849a425a8f8c6310e7a4772133c2670cf944560fc82c9053920c63c29115106121ae46c886aa3df06d41f651ed91fe212c1f551598ee245643c251eb86021c428f1c72523c547a617883c10671479e01a803905ae)) (q (ReplayFast.packedGroup 6 0x50a615682dc8a9315042a48710a84f08dc10b510b829e442aa12c1f7220608fc30843a985fa09841d454238c2e4954307542189a2132c563541f8d2a104c2fc541d8d3a0a32a0dc0e701de12aaa0cc7530ebe1c42a0bc68f09c2039425646db8db61b4c33e541588fe15eaa09c4fb0ad950461e9907aa81f008c0fb540d8e820daaa05c56d112e242c9195409a4ce1e2a477c5cd11dd501e8c2867ca80b054409854038e1e15c484183b0a36308ac8d854018b361e829ffc15302694ff647d88ad0d894fee27e854aa7f315c48bf52ed8e824bb29fbc69705154fd623984b6a5db1dfc97653f38b2e44029f8c59724e54fbe17290f4a7db1e2c9f5c65707294fa63a4860ea7cf0bdc1d447d1918e1f425cfd34105c22e7a9f2c467083d4f8e317876ea7c310b4919890910d612da9efc16f26194f762168526a7b7476c1f553d98ef61d1c9ebc2ef0e214f5630c82c90d8d4f4e0e48212a7a311fc2418418a79f08fc32353cd8e0e0cca9e5c1f50d2e0a1a9e4c15f278f03b40df53c585ea045419a53c3851e0a2c0f4825900514f0630d85dea77f1c143b7527984ae49e29dec741070643e29ddc71907721e129dcd13d0f154ede0ad8568a76b05e495bc4fd215d1d8634b92b68eab040c08287610eaa1c429d9c30b03b54ec609993af820a040c38853ad8d760afa9d5c023003e037c0a880bf041604ba9b2c15526c94ea6330866f095512c6258866709514e9e17982f907194e9617e8261075d4e8e2fe8202a7431a5c2f9539f805a03543dc46058c0a10f29cec6690cf612b29cdc32902314e6639585f88fe321743f853978d721e8240ec7c9103a0b428d8c0430062070c8d88203100a1fec3dc862303b94e5607784f0a72703a4277539180f601dc2b4436f86de13c2985c07726154e3e0af81bea71b1184220538b8cc219bc256521d8d3a48729c4c6c123314e1e85e938590820fb29c1c191051146c6018861f0c3646c29c0c07b00e613ba9bfc0eb05ba4df603b81bea6f711343e5537981de13bc9bbc07b05b9229685b88a526eb1a0c38c83bb0f094dce177933ea6e31d2c35d82110c214dbe333867b050d1ca634d84a38e521e1a1b7c49b094619f21b3c36f0e0e0d9a9b6c69d095d4dae45c87d0a6d3041c3885367839a07da3f4c5eb03ed1f6e02d805700ba076c40087e90fb6000e088800301394d9629c8130a6c71c8c2f9536186b20d3c388535f8bda106a9aec20526b720143fd535990021fa29abc33f038608129aac6970cfa09b42f953538b8213ba9a8c08101794d3e04380dd01814d36386870306d94d2e3bb93490f1b231c41b89090f194d2637686f3268f1e2c9a2d09d07294d0e11d81f6a6830b841ba830ea67f1d041b4533d81d643528c0c03b23014cee2c7858918e54ce627e854ea187430c46f5337a3a6177a766c6f107293746017803300623b326bacdd11aea17f46f0533586a604d2999c7c9113a18aa998c72f22ae451446c532f821600a2996c24d053d4cae04380bea653070c0ed53279a160c346b153258836129a991c7191685443e8598415221d4c8601d803509554c7e12690cd219e0e6298ec2f116d94c6e3bf82f721614c6612b83aca6130bdc984531782a204d298ac0df018530f68b18c3c9ccb069c732531390460c42988c25d259d4c3e34492d2a61b0b8c1da8396a61701c416e530987a24c1e12e83b0a60b048c39c92faa60748b41d45301820204c297fc2f707a64bda97ec16516d94bee1ba82e1068d4be61c192e2a5ef095c1e183a8a5eb048c1a352f3836a42a2978cbcb09822f02977c70f16d94bb617b8710a5d3226444b890112164ba2975c65d07394ba63c8878f0cae1bc41ce52e78772237a972c6af0f214b8e17790f0a5c30be410a52df85de0e0c19952dd84a60a2a96dc25305854b663958710a5af034405052d58d7a0f543d052d38816179a968c1f506714ac61e082f124fe4ac2967c3c121f94b3659484c1166d4ac61e092b0a16f0eec85b52cb84760b72964c4770d6212f2963c3a50e21239e17388e68cbf1f0c32f52358e5648d2962c0bb09794b0e91683aea4d31c8c93452c1810e00a295fc73d0c2d2bd63578af4a57b1ab486552bb824610b429552b9829e04ba473c899112e240448588e70cae432a95bc1f50be54ad63a48610a567173439b88e2a5630bc41d552af81761ac414f52ad83423cd21a4c2e70691486e05d86b12435213e4278528a557045c03e515f82461ce427a915ea55319ec14552a788ee02ec35884baa54b0b9c1cb52a382aa04d2940c30f173f209437b4219846e0862583cb070f5a2e7a93cc1f51185428603884f0972f0bc419a4b6d87864282583cbaf172e4a043d38bb124f2267c4ce859316fa11fc939857b0a0614140b2817902ee00a45b6909907660ee458381e904aa230a950d08b22c54a7e7a381a51d414a762e385c11f914a6e13f867ca53305440975281a5022eba94bc1f50d2e17e25cbcbaf0b122e5a94ac69508354a4e0bc917ea4f349e45cf85bb0f5a2ebc2c98b7d251b11fc9374b9fa51a2e7c390858f175d4a460bc90aea51f1a6c944528d973e4a045d7858d16fa4a2e34c9289879e1e1a943c3a307b94a1612b83a8a5070bc438852818b1e2e7a93fc3af04ba0f8293ec69d015e12c293ccb9724f21eb42c48baea4f3168c93c87a3175d) (q (ReplayFast.packedGroup 6 0x443e34a910e8ca7194c9a450858cc64212ab9c6b92ae555ee35090caaa6f118ca9b51b3809246caa51c14529454b662e992d8a95f033ca575487843e521a9d1c22527454ece11493b2a4f30f0493c529d8b764a721fbc5cf07ed55460aa9550aa8308fcaa0460588c21812251c3cd09451fa611f87e8a96b08f4a5a5579829e530aa58c4672961537611c94dca85f170ca175329843e4ca2a31c66328c552263319488a73705649cd537387064dca477c6a911dd4d460649350a66b054c99a486d8e5e21b246cc72f11b1235e11a88d68a5b0ff429653d384664f4aa16c45b285955de2329464a72f1d0c9cb52978e564a5aabac45d244d44260e49108a20b116c882483b90764482ab9c743284555c69b4809702fd55be1da82cb2ac53a060d28e80aadb0eec16591ed26e955ae1e993e6aa570bd4a955569a296465c0b883aea4cf499c86555679212559640a92aea33702bc2e9847f215612bc33e817302ee104c8cd5563a7b65292ab0c2d725b9557e16d9212aabb42f41ca541f8e5607d4461941f04b2095401482f5022a0ce2aadc3cf0d2555663248651268d555e3a58616aaab0a8c32e84bcaa3b2404a8e55538c721d820b0c24102c1554629d8132aa9f23844138344a9e7105ca79841aaa9b1d2430a554b844a1774aa4c1c303b9551e0258029041e04baaa2c0e32429550e2af854caa8317b40fb553f8d221b92a9ec0e1249954ee36084eaaa7319843388286aa6f00ec07484a100fa006c20c55358e7e1552a99c0e3017d340e1218d02aa63025c04a867caa5f1224a69552d81da13c2a95c2f3005154a6074819eaa4f1a3c33e417b82f600a28d9c15123654a0e3bf9282aa4b2db4873908982ea05c48a142a7854e0384844513fa27e1b22a91c2cb0d8d0b1622e843c857b0b1433882bcaa431a9414f551f99522ecc57d8ca50e4f18bc9b846938d261c9aa8ec90d0f21546e482909b254954662bd857d09fa1692750cea10a4a3a6aa8bc1eb03a94a5694a84ac895312a425686952859545617b923caa27542c0d553c18d024f02a88c0df2429543e27e950d8b3615daa85c7f71215542637f836aaa0f1a0c9dd550584b202628bbd1771ddd540e12690baa0e33a8483a84b520e1149e216861b0a4d540687d94970e2153fe0a98353025d53f63ea94cea9f75184313536982124da2a7cc49329eb0204a7a54f780ee01cc0df54f58192027aa79c6950be553c622f807ca9df1d643b290fea9db1f34a75c88b0ab953a642e805ea9cf118c2508416a9cb04040ca54e38d82139aa70c0e30181537e3ae8751275d0a3e00e80c0850b0a14334828e84db09b433e47f1824a1fc421854a982be52a2a6ec60b042d536e233841aa9b350c40fb54d7802e003c23191b2a9ab21642188521026917ae39285eaa5b30bbc96c54d387f2116c20b54d188ca15a2a56c0d52959533e041809ea99b091403e54cb82be037c0df54c9846e0e32a63d3af0261531622f843aa98703e4098435586aa0d2c38850e1847e43829bdc04526f55306007801700f952fe0e683008657003400a807c86370cac18d8710a97b125404f542f88d250baa5dc3fb083152e62348533087552de129930aa96b0c6c0fb432d82320c7419687108117022c046867ca96714dca5554b18bda10629afc46726bd52be04094ad891e027aa55c155260152a601a80e500f9529e23485c109e152961da88de8e531ccc1ba91a90f150f2e1e58728a38b0ff420e51c3a94a470c2c791c4a94b16248e142a7854e0acc33e54a381ea0c2c08845eb8bd6440aa50c043089a17f43e4949f90160812a4ec0270046106c03c8118a93701d4039841b2933009c0fb54978a7e041409854958202446aa49c441088601d401080bea18301d4860549189de13a492ec68f095d432622d925c9a0703bc8644cf599ea17f46814fc19f82235c1b582169afb52446be83e91b1952461f283e71af1523e1f28d8ea91b023c8a154898cea5222a45c3831bbd3556024804b269935460238061058e0b7267ccd551aa236341868cf899cb032c67252898d361bec9445489851a5204145547f86120514088547ba8f6373c2278ddca3c351fc8f08d62a90f0c34994548581ba4caaa41c083013952062e985d9268535566aa8cfd060e33ca6aac30906163552a3fc22b044a3532a3ec03300623562a3dc45708a63722a3cc1c3235d51de06880d91981000e3e587c70fae1f940015475805e00cc680547381c251c615782dca8df0ca46ef545d8d8651726efc5d30bb2377a40fd0bd103d51b62ee8d40a8d71c0c38585d50bae10f42a85457a8d6515c6a3546b8b5e16b46ec54698ba6176411f81f6a8cf350428a8d46a8cb174c2eb841aa8c701a403980e901de4212a2fd45f1a69518644e87c8a8bf17f46a1545d852e2072a2dd09b0729516619f8d0ea8af16ac6a25441806e5102a2acd631a160c2c6ce545388c6106aa28c90521360e5aa27c5d30baa019c0328646a89b36741f48d88a89735442ee8d90a893440c15f544781d213a2a22c21506d9377e11e81f69a47374c6ef85251a45510e122838ca88303ec0449142a87f174c2ea943d80f201dc323543b88d61b84a1cc0ef09dd1c9e3938786a86f05dc0b980288ec31cac3b054358cc219a41615433a20650c634b90b2a85f03b4274542d87f2106aa15d3af025d) (ReplayFast.packedGroup 6 0x5cc09747d1849a1a94173871b0b961a143bb84f50e721f442398c549aff1df41ef8d7f20114b7e39292dea01357bc8048ffd022a4714955c75306593e963b081f527961da431f864105aa4aac19848b18f5a1e9c165965d05920c4cb2d8c350792094c9e58ca50e36102c2c38c8910c6199cb2f83c915422a7c1b983e307d2566c2df85bb2bfe3e92431c2530d0a0a2c143809b03ae31542f384c308e622c44318496acbf1df41e482532796329438d872515422a7c33086630cce465463784f52cbe1d041c182ef2b360ccc38885bf050215c40cd565f8792094c9e58ca50b961ddc5d982e70e72553c0fc91b8acbb1eb457d565b8f5a2fe2b2cc0af24de4e74258828908fa4d7ab2bc24d073159561e480af273a4592b29c4fd0e2159462cb93faa8b706841f653eb87d64fac421865128b5593e17d8028a7d70fac4238843115a426c9f586c6ac9b068c1f7564b8e961852b22c6a32c89592620d84b0ac8f08441b44e238e9608441b64e219c461234710564589861b12b21c3dd2ba9204e39a88e28c030a744098600ac6b02bc8189634a7b7093416593db0729569617995a4ac831ae43a18610ac7f03ec08c563d88ca105ab1dc1eb050d58e601095d4ac6f0f2434e80af118647dc0cd819d03ea07a42e3811524de12c423e914b00ce106a818c3c90376045cb0a4edba0623b6ab1ac69d0ce24e2ca0e91f72c69576634e8015012a5764a0e963583de4342ad2c2552b4958ce333867b051958c69a7819a895312c422d84a8ab9f573c0bf562f807200d4142562982fe03ec0cf507b8d7a0f5c83d5399a73258a42f952d9a52e1d8496c83fd2c5158b626c841aac574a5c3b0962988ce105ab13c6850d0230a2b12c02502fd4b4639592d0ac474dc465445438d1e150a848d09321222db2b10c18705190c4e3d78312ac3f07a414643138f4e0c4ab0ec18706520a12b0dc10129fd58661fd8486a063144c28c9030ac2f2ebc1658ab69e570f94742cf2f034a3a1276ece811f3d3b6e76d850f1db93a067408f2aac2b02bc0cf56138a2a3e32b08c3bf24ed583e09780712499583627b960b88ee15b28b9c6a322e5582673d9607834a3c7ab02c3d504ba0eb2ac0c5790af61c3c33d83aea14b1cac8524eed8a323bb2252c49d094a19f2983c3d5260d224eaff86c886270f0c3d68cab15422a7cb0281652526322427b83132c062a8454f92931912095c93c9167118632941648c5503d21a0435184772ad215b49378895097e22b436443138f5a0f0c5508a9f2526322427b960502e205945b1871f2c062d8c5508a9f2526322412b9167118602bc164823b2b0231540eb951508ee2ecc2b6837505c2224c44c882310960c4c1f8810d035e067ab02c3c30f5a2a8454f8257075e45fc17882ff1912581c08c81572c0a066ab03c19d2c0b02bcb01c587186958068108ffd07ce3e62ac0d1272b013b7e28c8edeabff130c62a55fd8cc219bc25355e986ea4d04af483eaabf70fec20e55f988ca106aafbc6a50d8d57d639e8610a14b1a5485990a50be507b60f68028aa2b0f44a8a55f387f6105a93fd27f075557c602f887309a957be7678ffd0a261dac80655ed8be617dc22d83f90d2a105aaf5cecf0a264032af4c8211085579e22b94faabcb056c08c55e3809a10e401455e18cde15faaefc4bf0961577690a82bcabb7055409853ad84224eb2aecc097011212b2aebc4030a0d23d647a867b0af5575615f9187058d574e10582c0a2ab455410a55d1896212b401d914aa4871aa421692430c05573e0108506ab9b1dd427b88e0a14b07b485251dd9172180a415c24d05ce07fc1a2829d102a20aa88ac6b30dca44548ee55cb83f20a729e6c6f9279949d612a9274ab930bbc0f495b8ab8f054c09855c58d760afc9ea8610ab87186436355c184ba43f2adfc6ab0596480aaded237018a02441d755bb8e66422c85e878b0cae4482adcc25b04160752adbd37120fe11848d090ed0af91bc690088f3217a422c38a868724b20e6437895b58cae1e2aad9c6870e2a17828a6c70f05ea45342bf55b18e4a0cd408b873d239a01f431a876eab5f0fb40d08342a7c31a949f055adab5250dc2bc857b0a0a56ae2428028ab53140c2418576a6db11fc057936cab4f095c17888c303d2095c8b388c30d3a08ec16e803900c255a4a9255a583d20752ad1c69d015e0a2c142819f273a07bc08b90d189be4342ad0c483090a50dc014959f822a0662acdd59b0e1e15daacec33126de0a140c3857cab3715ec2bb86fd0a060ccc0f49436ab27564c3c2559988ee197c95755978d2255f612b8286a40707fc901957cab2b0edc12692012b274634890518b8d764dc41088619231556461db878511e642f439991210cae5022aaec8f30cae5572ac7c2530d2219f2ac6c16f0f221e3c32b86550dde425aac5d07f26e25626230843aab0f1e1440cc819114d544e35780bb2a261e2a9f8c4fd27e156160bc958385ee0eba9a1c69d283a4d0c1455581a6160b7408c81bd033d139627184e4aaff4eec8c692e6aafb186c903412180820482ab8c2f716d90dbe074836ea5871dfc96153038efe4c0aab1c6772ae1499e3419266a9430894a50432d82b20cb26a8c0651aa14d562e99354a45b1dfc91647bf8d5e1efa41dc7331075548e1da9562a83f0f24a0f53e18d06548a9a4c6ad27c1)))) (q (q (ReplayFast.packedGroup 6 0x43c3d383130e2e1a0c1db878511e642f4b2b912104924a9447f884b11f2208cb2d95fea0bf1b0c82f55ff8e2e164c2c48c1b169657fcb2ec69d015e4d041f581d705920a22b2dc1652cb531062c48c4095c71624571565b8b261624b1b8c1aacaf16245cd55ef8abe1cfc99c4be18e821c941c1876e86271e9c189810f0b122f842c995eeac9b1c8c3b753bf8dfa4efa923c2f1248d0c4eb1183130b7e1e9cb268257078605e447493a503362db423f8485090600d417f8a0700515936b1183130b7616fc08787a704ae162452b8a53183649bc1e180af2ad258ccb0a84b103d207aca4e56238b26043aaffcb9b06ea2d2a97ac73925e94b3e1c192df246a075c9698c7ea4ef0f84967440f8792103a901c73d0c1d47ae021803f0541294637f87070edd0c4e08787a70e2e164c2c49277062629448f595ef07a245d2528cbe115c621c617b83d125ed0c4e93b833d10e21a9416582910e821a0c189878511f623fc456884b0d920fac1f784bf06e606bc2e4855f14a249cca0a870f02f252ac1ef836a94a3553c5e248718d4a0b2c14886830b522f8460d8a5114aa480c3c288fb11fe205443588ad10964f8436483eb07de115c11880d902921f2c43884d501764abc150865d0496528425e520394ae0ecc1dd9203169549de93b95ff2a9e57ba8f5cac523d62b42affc68317c22e6c5718c1b2bfe1e1447f884b14a6295c1e19167081e0b245a5960386ea0faaaffca5314ae0ecc1dd840f169549de148927707c245d4af7431387660c4caf7cbc513ae27643e852778d4a0b2c148868317c22e6c93b878511f623fc456884b0d920fac1f784bf06e60dd40d785c916961d742b3855f05e20f049e281332b7a3caa93bc3b307762d2c1f09276abb311cc463480990120812431c4f510c556c61ba8310970f1a8c5c355a78c324dc2ad1c04b009a185aaccc67b051117d62fa8936a65b0b2c35296572c9a4cb2aa7c3c30625547e0bc931c90df21bc26a542987864a4a9f5c1c906d94f360e48214a5030f0494952698e8a4fea901d6352b4d47ae0bc94148beb1a5c2fa465f82f24fca189c1792b01043e3d787a70f5a2a8454f865f021e0c4c64487d188fe1df434e80af26da49bc2dd84df09b249ccad695a908361bf4387825503d6466c14485f303aa090ca14431386261e9cb2d87ad0fa247065b18c55209f4f7c459c839112e224e0b7960c8fa31e9c32f810f0f5a0c4cb2d904f1126322423f87ad15422a7c1e4840f24de2bec2dd87d12b35224e3d3865f021e1eb44498aa1153e0c4cb2d83c9283e103c6528afb0b961a04459504f8f4e197c08787ad11262a8454f83132cb60ecca0f8ca50b961a042078afb1166322423f936d24de3e962dd84d92b52106a207c0af20621c94129963722ca230caec82d305aa07a4868807d24de12c420786770ce645248a5952b0e221d4c9e248b398aa1a8c3bb824d2b31224e5508a9f059259541e485c72b45204e2e688128cbf1eb4655410f8f5a197c08747cf90161eea087c7a716c630d48f58c89021e1d0419e83130f4e596c4498291076a0b8c34287770f9e3294a8f87270d3e315426188b30c321d9c31f86c511aa44bc4778c6f09fa165c8ca92270a9522ce2e686970e461c7c5508a9f0be6075c0f595ad0b6e165c3b78c6f06e613d439a92808f9f1c7c7d291231156215c85e88d50f9d211e17c95b88f9f0ed41718685072a195caff86c4821f1e9c5b18bb306ea0c4cb2d91eb191230d44498291076a0b8c38f86850eee1f3caf483eb27d6211c4228843115a208c84d8311261a448408781650cae196c9f986c918de134c27a87392362553a3e7c7a716c647ac64487a717660dd4189965b186a0ed4171871f0d0a1ddc3e78ca518aa1a8c26188b30c3218bc3628ca911aa208c9598b9f8a1a0c42459c6970e460c4c3d3965b17660ed438f8aa1153e1ddc85985f329a6075c0f592692b5a32a41ee85b70b7617348e090570a122e7a3e7c7a717660dd4189965b186a224c1da82e30e3e1ddc2e5840b209e448c45588b3217a2094986831102ca14349f987cf0e7231ba827caa1153e1864361861b19521cf435d86110c1e0834a6995ad07ba16ec82751eb8f4e580a812c025004e47aa7d2c6190c36588a449c68515f60b2c35294a5106e22b444948b184be096c01448638e72238a3e8c37307064f6c1738bb28cbf1eb43d38c3515422a7c45883132cb6161c644865f10c61f44652486384a60f247d247d187921a143928aa1153e1c6c20587d106e64f146bf959b0b6e315435184c30d92235442b91230bce18640eb93cd0edd1f4612983c915422a7c3e882d305aa47348048c6f10c62ecc3a092f907060bbcae492df022a045cad8827502623f041b648638eee0b9c43150098efa1c9439f84fd27e6165c8ca854f02ee56a42a586732a561522431c71b0b9613d439c88e1104e4bd23e8c40b0e360f24b2f88628cbf1e9c189965b116230d42c38c8907921a143928aa1153e1ddc57d824d0d4a1f441b993c507be35fcacd85bb18aa130c23992af1b76197a6bfc485090654ac01481e906651f4657d86a507921f443b081f50c5e4b7c6548bb3238220aa3e8cafb079230d4652840b1afe4c2c3e8838325be07bc16e807507be107c81247d18d4a09345d9920319521cf43e88c6f0abe13f49f985970a9e) (ReplayFast.packedGroup 6 0x1aec87156e7899630c2b72c4cd096d4f563b093d527954bae975856cabb31a2caec56e38b961a24b6e56e1880e179ab6fc66f095d5b763bb86af049a231a5ffc4cb09a22ffab6dc4d116395b660918c5aadaf11643e5558d91ee4274ac650f5884643d244bc2530d6e0b5c15f46559202243441c889709f61e2c32a856cadab1adc16056d18d5e5b42b3ac2e72ce95b4e12982c084eb1d2435d861084cb099413a867cada31ab456b56cf81f65792b66c6b30c2518ce31987490d6610dc30755038d5e540ab65c421096d5b26053848109594b2634a914b259200a29fbc25727ed5b1e0a78132ad8b02ec74652c98826129a395c0bb259107b639581ecad875564a0456c18d764fa2b5fc6b30e9218b430756b7802e5adab5ec103026d5aee08c807703ed5ae62618c3aad1f5a3c8cd52678d42499a97bc13722c24bda990c68f26415ade0318118ad6b090487956b3807600d42575313a62623e2930d0b329a64982b58c1ff106a20a41a256af88e61b1493584b6a3bb4ebc09b487fa3ba21fab56d34f2a8a12b2b55c253279549a62cd9268acc728d451c868b0d0e598c60844ed89da4502b54c2e306295a9e40f8314a68f1abc1269346ad4b02c416356a3a80219bca8747c58d6211cc3e248b18d6e1df434788b0ad4319c4145569f8d220a22b4ec20b06d15a6e387964f090615fab4cc413080956aead495ab0aed4fb684590bd27d95a5e0bb84850afd5a5610595d4ad271ab43c556918d220a2ab47c67122c9180e3538602ad1b1074237568b81be0302b44cc231892130c64c5681ad022c8ab43c17916d95a162cd907aac9f0be4b2756838cf6120c24291f700515a065a684c3166159fe3a2871083db4e640f6431f863e1c42b3ec4fd0b3615fa9a5c6ad08e64d2ab3dc4c3186d50063a29400ac1358247c5566dacda2c541dd8be8acf30374912567785e205e493f46f78ee61bdab3ad5592b2159ce0bc9308ace31df435b90e28cb720d432d46f78ca61bdc47189010cb7241c9f646538cb6194ab37c3c12a2959b61db83b5169d59ae0c584aca2df1adc8b7558f8d6e563ab34c47f2a1d4dde03a9376accf1dec35e90e2accb136c20d5663a83e31c2a08d09b0eee0ed417186f311c148263a382f728220f4c9049402acc313d432654918792597a458c47f215e46142818505116219f2990c06f007600d403494912641597e16b965b84a6459284bc47702de425ab2cc3c905e2095ca9288c303d255a2b2bd5e3284559369b4953102fd58de1e39514aad7095cab5562d84a6230ab11c6812bed0e06177811707020cd2affc6b90c1d57de16595f6ab97119420f55c591a6234446e909b101e56e6425932cab5f0b2c35286c8a73300ec01c85f883db07b49cc54c38e8a152aa03c0a9033d043e3d7810ea5ef141485752cf89ba4a32959c1eb2b71453e12992db2baa4d3c863514dabaa082c8a750c783920a22804c47f0959378e3be817904ba501a643c1590231320e0bc825d248d31ae0bc83c10335310609685010215209641288fe98671adc1f047d187c24bda001c0d500050c462c985891835043e18887a72c4630cc3e8810e953712b4b1684ae8fa32a6454d87d08c9b0edc3b882e70e721934863878490c7218c617c6730e212b4622c94ec821f0c4408787a70b12321a52ac73f0e4a0bc4916924690c70bcc8a6450d879248d2207d52b0e210c4e38b877110250c4652a810f0e2e1a0c18983b70f0a23fc42588f3217a23ec40a88f90f4e4cb4188962310c6059420793f31bc60b8c28695b715a230ae23f941515c716ec9374ad18e2e1dc46078c2f102713d4409450d92921432207c3b70d061e1447990bd11fe212c47d8815265a22bc177840e8de7196c379839490c71a0c1db878511e642f447d88af24b24c3416f8de3081f478c43183830e820f2428692f925be48d408b94c303ae0db4711804b081e30ac617861b2b65218e2af93f1140e4022286c94b0fa22b42188c31314aa0e3c3d383dd2c460c4c08783b70e2e1a0c3c288f3217a23fc42588fb102a4cb457187a7190605949f9886304a6378c17183950cae310438b86830f0a23fc42588f91052208c47d88ad0ee20dd485b831103421434ad78347256607e439687392b8a31aa6f1c97d13021f445964863821e1c5c3418313076e1e1447c87a70ee2094c1e496371b3e2e0460782e710c5320e1db92a5188326a44d587d117012b8e08787a71292252c3e8859315a1295608787a72bfe1d0438b868306260edc3c288ff109623cc85e88fb115a20549678a552b962d2c99682e3261a2b8c1ca81650492195c8c58c8318821c5c3c288f9104623ec45785932c9a306a620ca5314ae0b2416982d507d61b1c8e683730c32186c3b7872318fd29560878313076e1c5c341878511e642f43d392cf071e0f7cae58b4b05c60e5432b8249261a059452a95ff0e8223fc42588f9104623ec45688af0b26306c0578c412c9a0b2415783eb07de1b241bc837b035e06cc0d081a30992065c875910b1bc55936057869d0512075c187831506e6043428c81970bce17142e38c7f2cb25932ae5c589021d4b3eaff810f0e2e1a0c18983b70f0a23ec40a838f0f4e4b3c1ef8ae326e6093416586a52b954b3e08787a72bfe1c5c3418313076e1e1447d88af0b12295c17791e30792103c9678c1aabff)) (q (ReplayFast.packedGroup 6 0xf247e0546da8da34ca7e0cbe107061bec38683350666056cbc5823b1f820b6c03e85612af15e2e38686fb066a35f4a6593c5031a06048435789aeda1ebc64e8a9f15425decbc3c58119115e1633a866305120b5c1ef57838cea198c14482d705b223228e4c5d30baa5e0a63fc5852ef631fa60dcc1b0b0a472260dcc790b22306aba0c6730cc65d02bbdc5d90bae5deabc1cb570c362d7267bccf70a2a3602bc0c6630df606443c3577f8ba61754bbec07500e6191abbdd43723095de60da8c96aeef06d464857758ede157c3d84fc18e0619d438686630baa17647e057738e061c3415782ab06d135f66be8d3d1a720f8c69b57718e061c2c2df85c50a955dbe1e08332aedb4a24bb34fc19f824d32bb5c3830cea198c6ef8286aed34f140529142a91b0404a465767821e1ec2bb2c46909dd180e8ab91450c055d8634b862f26c55cb6193838ca163593c85849c38c86191403e49bb93765d843d689c0937727544e185891375270e4e1847f2eca49ba4e1c9b32ece27344d8806100ce13ac26197611382270c02380491d3e3d140d2972caecf5d843d789c0aecb5d842e089c0aec316a403180670ad2270cbb097630b0226eabb1c4fd24e55d862c689b0aa6b013402484fd2a695d5e3a284fd2ead270e4e189b2aa9b019c03185689387270caa64fc788e64d224e1d55b0b6e018403389c309de3f1c3d589d49387270caa6c9d51f8f16dc5f9c58f1381270e4e187a313b1270e4e185b717e627040318061009a012c3b387ab2a9a27340df84d9099606d430d8fc697e72704026804b136a48cc3b387ab0ea2242430a89cd115a13643408bf2aebf4d2426c575d8e7a18bc30a47438d721d0cad1575b8e7a568abaccfcd0bfa3efa412c63124050c564128314a1c300e487051e58e664792babc049009a1552baaca19142e00a2b59c74d05f21c428c6c7230c5e4632a78c33f04094ae607c92b8a2630134a78512da26244b2b52c67b0cd25acab3ec17921255596b3e866f28010a860fc96a485370a8432b829aa12f447c23b824d02de425c2b683e72aca2252ba9c34712020f941cb48318d5e20c232ac7310ca95d462cc95acae9f068c74655b589f61954975839d120a56d2ba6d157228a21b2ba5c45d087d5d2630c88eea2571cd4895440f8e4a1df43398485081d30be3be8c2f0afd218e392877d09fa166c3a288632cf95d1e27a87310ded5d168c2877d0af215f424184850b4a593c3a3871083db140c282866703d95ac639b96b0a4db13dc936574381c20b72ba0c0a7095d454e2e5868722a648029a2c7152b2120c641897410dd64d12ba0c78b0dce20c2b9fc6830f095cf630b861107fe562217ec2fd04c20ec2b9dce831f460694796512b8d5244aab29c08900511bd63be96528ddf075c98746e98dea1bbc37483b72abb5564b61955d0f0957b63928039006e0cda0f6c48508fe07b28c6c7430d7257fcaf68610a08b4634b7c4ee59dca146482255558d6202ecaaa573583ae5cd2b9cc04328f150ae1e4942a90671a744195737a3b647ba88fc16f08ee43343f99151213615b437a911eae6b0b24a9c54238d66508aab0c6912ac15cce3e096f69c47388c1ef4b7b8b262deab98c3b728115cbe11495b2ae5b17042e28fc4ae57059495856e388e65b8ab8ccadd26e22e42b7fd0bd21163b363c8878f0cae3b32b23c90925c91e363b986ad08e61e32417c7ff105d21fe08d81f910fe14aa427c4f50ab2213ab1dc61b11dd213e3bb82e702461ce4427546182ca15b25fac61b2dfd2fce30d970097cb1cccb3a4bd18d3a2f425edc6ff0df2591a5e8d6352cb12f2602280430c052efeae293e0848f07bc12349c791f622b49f049c589f605bc2b64629a8c218a226cc9c517ca13643d68bf4938b13645fa8721251616345df44d989b2163c5f244d9ae560eccb968bf30d065c645e8810f0e62164c5df858917b62f243c58909115a27144e3928d26da1a7425f85bb09b21b24ad495ad0592106c12a963aae5b164c5df8589259e2f6ab95d71917a2043c3988593177e16245ed8bc90e2e502434192cf17e52f263568bc89f4b4a349b6941f1f495ca622f843eae4f0b2c8b957258e7e1dbab91c4bf251928fe3488a3ea99b11aca66572185c21c7c470571f85960fbab8ec6a10f215c6e30c9122ae33164c2c48bbf27e22f6ab8bc3752ad95c5639d87a0a8f3087ca3c5713826a04bc39f93aeae2322b441b570d876e5c329e5c25305ae0f249e5570f88ea231ab86d09b0f7a44843288784a2df1dfc8b752d38e364b4a990d6852b15438e3be90e28a871df42a151fda3fa4c82987c71b261d180e3978602abdf165caf751238e36448ab13c6832c4d52d60e694b4ae172b7457b842d15ad5c26435921aad630b9cb5891f2a29f16242c98c16a1eb0b5c8a740b988e6130c35184bb096e02d405c90f4abff1d0caff5171815e45c2b82c0792e0957b69e995eca44f489ca87568fac5e1df4b4757078b1a30d2b82c07109d55c0e3419258ae031a8c26586c4adff1a7c36256fda322205ab7dcfad034a3a2aa15c0af050943de3bd87450e22155487b815528551eee44e87baadf309341ca51738d0a45cab7bc1b50b655bd616b83daade70b5c16056f185ae54fa187c3b5061d5bbe1fc8418a5d7426c8a892eaaddb132c36456eb8d421b12b74c77d0baa) (q (ReplayFast.packedGroup 6 0x1da46e780a31bc227648518079265e276405190a300f20e3403387691bc2373c6c48329264d3626051838d0cea1c3433190dd1bba0a324ecd76d0ed201cc1208d89235a36dc1f38d4b13b243528d6c7691bc2373c33a8663048208f414487690a2a064c68550a38ed2373c6f0976d0146428c8d6932fae5a4c9a8d6c769265d428e2ea80a30bb2085c3b48d77235a428c997c159264f145468550a3a1460e328d6c0a30cd619d42ea80472de636c2851c6630cea47dc335807d05b654fc8d682869f831eacbb64db193562a3c0ff894a9a1b519c6784cfda8da352a67bc6750cc60a3263fcdb11b4a145467e48fd99ee3612271c6750e1a5e3a051d2890145049e65f84931b91028e051876909c6028c1c18b63070e0e14a45812711fa5db433585d30cc631fc68593271b6e09dc37295371f8131fe27180a307062d8c550812711fa51040c986750e1a36dc1d78c1b876a2fe2271c127014623f4bb686750e1a31fc1c181871a1a4cbc27190a304ee36dc1d78b1b87760edc58d44e380ce00d42718c1aa65f0e0c1c281592eda19ac331932f0dca03a4a608118a65f0e0c01a83730592039caaf92129a1b028cbb6812718fe190c1c1838502b204640c994c101ce34326eec035014a04548a14c7f98fe049c051976d0ba6175c1c283872a6e428c13b94db1bb9428e33586630ed21b9263fc0a311fa31fc6858fc19b9e1dac28a8de09bbb049c01a80a311fa36dc1dd83b70706358e33586730e1a198c58d89812a493436bb580a2891f19d4331828687e732ec6d2848f1b59049ebb680a3024e522c1c183730cea198c14482c905ae31fc1f98bf915f6548c5b14c7f8ed2028a1f9c12701460e0c331867529165db447e828d05125e0c6638d6323c21dac37187af1bc20fcc0a581471a96063c68543f391fa37846ee845501aa35dc021802d01460dccb9c90eb0e321a2c1f94b2d821a067a093c3c30cea028c331948b0519028e63f8fc10146355438686fb1a1a0cdc99780352ef6049c5b18b4b015e162c596412791fa028c63f8fc11afa5db46aa8d0d265e00d42ec85d728aa428c05480a50052049c4e1532f81463f0489ac6750cc60a22686cd7d0cea198c0c98288999b343466681a51a4d428e38586750e1a198c2ec85d70512064c052818b265d3f0663f88fd2eda3f0485186df1a95428e9c183e50dbe36727e0c3c32eda028c8514c7faeda17542ec8fc118fe44d29c1c6df1b6d44d60518d552eda1c0c33586730cea1c343318369226a4e0c1ef91f72a494e0ebb682d71f8144d60c881852ae25e127e0cfc10cc6028c33a82869f83028c33a86632705364e6ab8d8f061633fa4ecc66b0cc6171c37240a38e061bec4ec876f28d2028c1e486fb0701028ebb687030df627643b786df0c8651a401c8d550e1a0f2419a8115014527664ec80391aaa5db433586630ece1b943d7948104e23f024ecd76d1abe27646b2c5c32791357e38186fb0dba1dba4ecd76d11fa276436e86e32899276636e8d4a91fb5db438185d50df61864bc489d90ede155c3d797911abe12fc37191351aca364c64b93c91a7234dc1f1920111fa1f042d94d93aeda1bec30c87030ede1ebc6b280391aaa5e2c23487030e1a174c2ec81f72206518c03b836d2a9206fca2f4d658e06186437d876f08d25db437187af0e1a174c6c9910306da55242ea8d652ef1364e37d976d0dc61c34bc98d8387920cd26b2cd9307d2360c2fe8d649b27359c2fe8d92af2706bc1978d7ca35b00e433a8663051607bc074807ca26b5db438186fb0c3227646af87af0ede4f24bb687030df618644ec8d5f0dc65e443b79577289651b41f48d4f9a9e17746c04d5faf225db438186fb0c3227643d7876f1aaa19ac33186e52f1a055489a9549235a55dc6af51ad807208ec8d64d5f8cd6198c30c976d0dca1b042ea85d91abe31fe11a8c7e9abf512c30c947b067a464c6af55498baa175c29c843ea26b1c0c30c89d90df61dbc33586632eda1b94bc681552f221ebc360833d0baa176403a807b088a1584232845f226a235c0df95491abe512aaa4d78d0e1a1beca4082712af20cd26afc23128fa51b40a48d4d008655246af8d5b01b217f431455498bba070c6e48dc701b252826a6cd4d0bba35ba89ac66b0cc61864bb686e50e061c342ea85d906d231fe16b821494fb174c53e8c7ea1471c0c38682d705b209dc464978506d1028e8a186630bae4f0c05190a293b3198caa4948b2f125e4433a913513b200d414451358cea198c90083b3050d2766aa48383291623cc85e97930cc619ac33a89812446252ca52913513b15e4ebc986190cc65db4335954907061b94a319212af271864331976d0cd655243d786e52f12019c60dc4db2ef6306abc8d76d2f12174c3d7858f19215dde231946497e3174c5408a7d0cd619cc3868663076e54945f8554985920dccbc4976d0706557caa487af0b1e29aaaafc5d313022a041dd91eda3da4802aa4d48b2eda186412086c10ba61ebcaaf8075088a0b5c46491e12f2218ac46087fd2eee435469995491a695e46bb6978907061ebc1b9866b0ce61c3433186870e2a54941f9d76d05ae0b241f98b5117d6548c57643f385925e4458d83bb07e55e4616483b707e71e1447f884b036a0fcaaafd55f2ed95e3e84483aeaf1b1c0c38685d50bb20dac46b934caf17) (ReplayFast.packedGroup 6 0x174c2ea844513b226046e749d9888a31fc22689abaa92371a19ac70d0df609c419a9480905b34040a282231ab2070c1858201100a20b41be480381e648ba3fdc223135635640e189d91b022abc3fd8d41100a200c1008d1d06ea2bcc07c81011a0234bca5187e70ffe4ca2579c33d067e4a6468e47fb955e35043fd89ab1ab2070c99493b3060e34040c78da4955f0f940688da504ee32fa53fc2af265526ae4d58d8113b3035c06983e31a8232fc0c88da493570dcc38686fb04e209cca408da5197e0cd41f280d51a8237240ab85c72325260612186df0c8d25fe1f48d809007088c19f8200862342b48ab41b98196035c66a40a39b1e06840d18cca8007028c2ea81b9175a174c5d480030c32200c1d9928917661a1c90088fb115a0c4416486df1a3e2ec2188c6750cc6028c2e981b917524a245d980030c32200c1d9920111f622bcad981d7051219cc38580af031615f41884803814606e44d489ab0cc61bec3c38bb309c62dc41db83dd1b41000e05181b90baa2eb42e98ba90006186c5d887ab17661ebc5d180a3135226ac4014003814606e400192891765000e05181b90ba62ea4343871512fe0ecc90088fb115e56cc2ef81d71302028c2e98ba900061c3437d9455218a2c2a4c0c407014619cc3318193198e12bc24a8b8092ff028c0dc89a9135636dc1db84e316e1200e2c2977b173506e64c083c3037118ae2ea85d9046a085a1bbc15f232507866b58d388373043c0dc928900061c0c37d87b10dbe1dbcabb82d7130206e413889d90146174c57983db1b8a355c2ee8db88373028c55781b91a4a2fc41ee41b99a3236243358aaf130219cc33181b9021e0f045a885851bc62d2a0dcc9d913024a245578d191b12028c0018d8d03c206e41bb8ca083c3186400187030df63774a3e41b98e1a000c6d88b611bc2028c6c686190e06174c37d81e112fe35e4118876f2aee353c6c084532ece29fc36087af266606e464841e18c32000c38186fb0ede55dc0c786190ba63dd467e8d371a66350453f845303c2200c3fe88c50f8e0b3c3154b61a3922d843d7858f16a136c6af6897c92ff0fa406b822f000636c46ef8d9108a637844bf91c91039378600180a30e1a1bec6c683369bbf1c0c30c86fb1bbb55dc3b74db18e06186400186fb0ede55dc33a866b244619cc33181932ef612bc1884d8f9a1e069c6674d8d8cea19ac2ea90d3237136264c092891a320f245b14d1997e234626b6c0370bb2175c04780fb005134963358675057e2a346e24d1986ea000c0518ca187ba363a557caaf17e30f0c4c04aaf93b2028c4c0800307b6363c1ba83c9155d2a362ea85d90472085a4c0c9811b42000c6c68bf119422a348fc84e2951b028c0018a8d1b1a2fc44be84e2951b1c346c685d50df62a32650c0a307b92fc6024804b1a31260600185d319422fc400b80632422260408c8cf897e332849448bf1153e2d8c1da84e317f12fc61dd8bf09a3f1a7c3634d139a2634942fe8d1e9ac71c34af686fb2ed1328605185d50df6000c386833321a6276433586751942011c4a582c125120b5cbb34ca180061c3437d833513b219d465083af1ac61e041db8ddd158a5584bb34d6393b2328494480030e1a57b437d93c52286028c2ea833321a60cd44ec86750cc62bec052908705160abc95c8d8f1ada0cfc68d4ca18146175437d80030e1a0ccc86983352bda19ac33a866301f6450c0478d6319420e3c3c383dd058e2bea650c0030e1a57b437d833501f6450c05185d50666434c6504d6ba8b234d26b1c0030e1a57b437d833501f6450c05185d50666434c1db8ca1811e028c335867521122b145aec3dd058d2a36199833521a64ae468c49d9814617542ec8291043627641ed8d6d03fe358c5468da1076e4a246544a8d8baa17640518291043627641ed8d6d03fe000c6c7837516ba2a341e68ca8951b175405185d90522086c4ec83db1ada174c0ff8ca12b2a358a4ecc70d16da17542ec80a30522086c4ec8291014617546d881ff151a422268ccd19067e35aa6b1c4d903fe2b126adc7370d5620aa686c07900f60e3267accf51a152a066a18a7d9a6a17f46a543258ba619cc2eb926f0839000e192800293b30f846b643258ce6174c2eb9465083a118c9374003800627641928dde93b35db42e989d915021eac3d78ca514fa3242684c50f0a32342263fc45308b2372a4ecc9d90146356c6a68d0d18fe17f42ea976d021e325c3d5858f1951356e2ea85d9284d3436bb687af1f8201346868d5a9ac317542eb843c9ab7470cbbd8a6b0b1e2a7a686c6730cc617542eb82c5094d33ce21e8dc698ff371c2ee8d5a8007000ca3780032eda1eac6c486750cc631fc371828698ff19cc3318cf7030e129c5abd185238523f61c68241050d000ebb687ab0ed6276438685d30df6000c19c8c7f16ae23f46ac8d01061a2d8c5f8c97d076e358a47ec5dd11f92d5e65283bb16ad23f66b0851519e5000e3b5976d0f5627643b480a30baa434c6ef830311fa1b8c13982d728f619cc33184ab1966000c5f88d00800751d45f88d6f1b9637240218225028e000a5f8cbf101461c3420587d11bc132ce65f8cc30a2a32ca47ec6750cd6198c3b4976d0dca0a2c074876b1b1231fc47e83e721aa34325f8c5d3194a2fc463f4de1986a2f141db8c7e9b131ebcbb649d98ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x143c0004cbd8baa175c2214cb388ba51aa5a5cb4b000206e465a8407198a330c65e85b91965330e000840702be32ca65ec1b9196a32c606381be969733140dc8cb502ae031c000850f23f6330a0dccb4b01a206e40658cb128ee32f415791c69697036466381b91696031c53f8dbc998f17640dc80cb0baa331c66888d719b933460658cc7197e338400081b9111233b41398cd10bba015c02a8cd30bfa189c66f88c099cb015c02a889d0c4d337e3fe954a99ab012c31581612f19332e39982e72b69331e0439187037132fe2ea85d705892eb615780be911311ac44441b983724d3c5d64cb78dba13ba657c4490f9932866cb83e51b592e060708b8098ff15442cf4bf1a9fa1f1a5d8c5d30baa357c323443f809210fa5d6c0d701a232da5cdc045008635c25b0d58d18ed2d2e06c8ce4811f021c047819c9303174c2ea8980848b09148794af3865e51a2192c5b9271d00060009777064a0002546c7030df61dba4ecc151037d22262e985d50dc246d23f5c6c10c8d1f8e3ce85a289ab1a1c38a91588917376c25a8dd2853305449804127809204045cd400180020a642db8dcc8003000414c85bb1b9900066e587e31a820a642d480011a0217542eb8dc90b92115406c87eb1a5e076c0c38cdf197e049ca7a87dd10e6135425a848b1b8e276468e47eb8fc635045a582990fc635046e480d91b9611540a585a90002340465f81270106027c24587d71a3a2224abc85210ab91f8e14c85bf1b99128e60c816f17850a660008d01053203e40a787eb0fc626ac01b977b094526ae381870b12ff012402685508fc71fac6e68537053334743f180011a0219cc38581810afa19cc33186fb0531128e01b866322860464ba084a323851fee99d8c950b0232023f5c0011a0255e468e87eb230a06043f147eb8002340433986630df61fac6a08299831a063c14c47eb80023404abc848b1a391f8e2458d40853312bc14c47db808e4b023ecc6e32729122e0008d010342069469781db19bd10fe07c914285331e1c8e141db808e35b2088c5d50bae5d2a086c7d5290500060008b611b22043411682291b020cd46ac40018fb237245b08d91028a000468e80f3053232fc21f81110fce076c3ff80db15e636046b7978d0c5510fe5b08d9106160c246ac827d1b490a660008d1d01e601043ec8dc916c236440a2810d005e32bc33585d30cc603540ed811106060c2c1848d59066a440ca348d811ade4d346e7947b0dca4a2419f86c321d62e9440e8baf09160a64149915283b703cc0208dc916c236440a2802f0baa175c3f187e70fd61f34222947b0892371c21f8521024a0cf419f8a8d1add00063ec8dc916c236440a2802f0fb625fc3f387fb0002337c01f87c70ffa26ac6ac830b0222001c0ed4b9b8bb2175c01a965293571f646e487fb005e1f6c5b08d91028a000466f803f0f8e1f544bf87e7009217642eb803913560c0c08880f101ea00a46978089197e049ca7a49ab96c2043419a8d81007e36440a2802f0ba6440ca348d6f28ba373a000c7d91b921fec4bf87e70fb601245b08d91028a00bc2e989ab1b0200046ac8039291a34bc07a811106060c2488194691b4a35bc6e7827d105a32fc3ea8b70800325fc3f387d91b921fec3ed8b611b220514017830b0222000400391ae935701245b08d91028a043419a8d590616528c0888d2f01e25234035953d2ee604ba3fdcb611b22031c06d80cf01aa03646c08cdf197e35043fd80871ade0aac05f497f8fb237243ff897f01b6033c5798d8119be35bc464c235055623224bfc7d91b921f6c5b08d91028a00bc38186fb0f9a01146e3897f08be11843b7497f805e1f646e487db16c236440a287cd008a35846e347db888a115422489ab1b951f665b0810d0e1a1bec6c18b611b221f646a0897f0fb634bc07a8b611b2205145cd81110fce1ffc08683351ab217542ec8db911ae4ca46b747d996c2364407687d90ff635bc315978d02a22aba3ecc7db1a5e03d45b08d91028a2e6c08887e70fb236045d68b71197d2eb66c08b611b2206441f18da497371f6c6978b611b222ec40a2810d005e174c2ea85d90bae0c2c1848d591b4a0cd40fb946904fa360403d8dcf197e034ca4187d726f633ca3edcb61021a1c3437d8bad0fb60cdc5cd94888fb71f6c6a08bad16c2043433a8663066a06141454b9b8fb62e6a5d6c7db030635023edc7db01962eb23edcb611b22051401785d50bb20f941f48da51b723604138818b11ae356465f8d6f0616070c3ed97389763174c2ea821d046208b46e78d810dc211ac3234badaa8a337a5cdc1851a812d863b58b6097030abc9264b7181a6520a5b0c5131b952d2e9a781a319bd2c2e24980a095e7372406d80d501b2360465f8d41032209cc6d294871ab100269d185fd001210c2557c5c7037d27662a28442905f0abc889482d808608943e347fb8ff627641b987030df620b43b7437d86fa20bc0ed49d986e61c0c37d815f0edd1fee07587fb0522090c36f82dc8ff71fec09c8149029a35046e5882d8b8a464a3fdc7fb105a27641118043155e09cc65f802d0f8e1ee43ea88050402001404e4aaf80863564a3e81c3248120b6416833d067e4ae468e49d98ba617542228981088a373ca3d8c7f01de1b8c9a9482d86e60cd4416833f1a3a34046ac830b028a51d402187fb28f2) (ReplayFast.packedGroup 6 0x42d24cec03b26d9258e8ae890710521abc036800f00220cf4109873312c61a1c4ce81ff23c9258e38b83bb2811134e2698962933b00ec2f891ff14e1258e1a3800f078a162449889630d5e0eec39482c90c470f0cb1744d3868e47d41e2c58913710d1e38b89f280570b84659400f801e00dc01a802b007200ec1e2830323c6094c8f3929723ea2dec4ce89a3152629e44e887332af61a8434082e71212241c48688af115a20a442583c9283a58bc19889fd05920dcc96991230d920fc41a283470c46134c09e9738933b0f148fa91e723c61c9400787171962292c4e595911339292e1e2800f23c647d401d929704a6292c479908b2af6260c4ca83b7079200dc01c962f06620b24539c37323d9292e38b803500725cfc2c983b3076e50744d749f38e660edcb3a496ba3521e421e2d1e712d60f14343871b001e00d401c803b04a6334c52589f307761a742588785051212bc25f88fb059211fc4568a730d421b22669c593078927ce6698cf1001e292c4fb861b26ea27cc4799371211655ec4c44cd399e21a1c38d800f0b26292c1dd878511f623cc456908b23ce334c34e89f72af626249b8915713e533c6343871b0b26292c1dd878511f623cc456908b0c32003c8f38cd30d3a5c744fb4cd3a3ce094c007803500720a241648cef19a627da677c6a10d8d334e01a803b096212bc23f84bf0d9a29ce2c48a44949700d401d89570d3a12bc23f850b8b12258a1e2c50b078a479c4b5800f16f62a4c3508a4b13464dc430c8a7312121e42539c681006a00ec45788ad22461b14aef89fc94971cf435d871b0b96003c39982e1226e24244838905115e20a4ae691e5149607e4b7486112e3627f21e2d1e712d6176c036806f0c8e0f145bd8a88878b0f14285cb7b12f10f161e2850b076a334a285c3c5001e1cbc8f3896b0e362dec54989d10d02186c17186f70cb6215c28585de878b479c4b5806b00da29cc1c683c5006e00ec54989a30c360dd476f903294e7097400786a70e5e25ac01a803b07a2455c48488af117222b4b1b8a930d02186c8a386c70d8a448c0fc82c9097e27f49d482be92d729cc604896a94e730245398cef16f629e2677c00f19db1a84932937499cf1a8434192650f09337e154836c99bb01049184cc38d5a5022659c5cb237529ce8f38a72996319fc3438683273229ca51ac1a31d1128be0d38f14937f3ddc1868f968a3b3d4c7328f0a801f330c51a800f0f4e1e8c28e89bf0b1e274228ec3d52cf9003e51a87a70f4a1e8c5178cb10f4e163c035800f025e1e8c3d28069037e00e401d8a93036a14742cd84fd196649cc3b3875d294e27f42fb84d114f2102c7da451d80d601bc2b4851c996301ac03481bf002601bc1eb9685196210ec277858f143a33560da920a945f1e9c532803b26da164c4f3451d934614745174cd396f62742664c7170c9928d63d387a3199228d42c48a6499931e8c2c785811495330e5bd8cc2998f1c849474cc3953e00ec2c98a0526da16245294cbf92fa0bbc6d84cb38e8a4ce228ec123006e00ec2ac8d211d5a3cf428e884e969710b488c43c5878a2d2a658c069001a0302604c7231811155621e855498c71d3439282ef0de9302634b939896f70f3c5a54b5385c60ee4b614b4b84a61a6c8fb4a7f8096011c33d866f058d21bea7a84b510dd29f622d96ee85570aac16e462b855608d4ba145b5a6b2528a0f0d10d25b6084a0dcd067096a418a003c1b90002001c0f08d0f031a146467741e1800e06e406385b5031a07843158d45019e333c53f8d3e8fe31624590462b8372001c2da818d03c2061c69380a30ba609cc0008407031a222467e870d030e19d40c983af1a7a198c37d87870baa23240888cbf1502045426c8b530772327a0f0c0070b6a06e40c6870d0cea064c33186fb0f0e1c0c2e985d51a6e033406d8ccf1a8a044465f81151a86123ca37910328d20db40f0916514fa2dec5d545b5800e06e400085b50306146467845b5800e06e4385870d021604442da870b0e1a042c3ed8007006a031c33997810afa1fc406780cd0c56170c2348b4b1112335400084070baa1fec8e197412286013467a851900012d2e0d38d288fe30004088851919911f6e68480008c57069c69845b58146349a088c0350bb2175c3ed40079696034c604800719863612003ccb1181232cc08885b5169603240dc80c70002101c2e985d51112331c003833d0c5643546878ccf1a8e352c5408d430a4a34fc63182af28da4934138946f0329001e66385b5169603240dc80c7000e232486a8cce800f331c6588889181232cc08885b50372014c02b8055018e000466990d51a8e34d45408d4307ea149421887f110b6001ca4f4cd3998e16d40dc80c721aa343a663ccb1111230245464cb38e061c2c6598550996330242da8b4b01aa06e406380011a8a37640df81570a2a341a604cc09169603540dc8d4502be16d46584c09818e16d49c78c08997b000420385dd1a9a512c19f8d10981311a42da8b4b01a606e40638d370dc613ba2dacb4b0372302465e85c30b6a352265ec0d5037217146a24c09969603540dc87030e1630242a8854f197e16fc6a24c099696034c06481b9000232f46638cd30a1e00042ea8d4719ce36142de88891192348c6ba84951811334e000840719a319cc33184ae998f2d2c06a8dd91987)) (q (ReplayFast.packedGroup 6 0x1a8c25b428d8e4a5dba0e5c15324a65c4a037c72505ea0ce2036c4d109862f1a035c2850516072c0fb4069801a4344937403b830e06347a840398d1a18e49b1403786d6235c1b64035801a01248e8401180421204b649453095d003e33086710519003600687a500210036007806900da0b7401a800c80230f14006806b00d200ec036806f252e46ac00882c9006b0f24b174011878a00d44eb8011076e0034181803714e632fa01bc011006a0f144eb800f129256544d44035a3ea0032008c50b078a2a7c006803b252e00443d28a928023142c007894505961b04007806900da0b74285800d23c629e4008850b078a1b040348037007601bc50e810f09de299426590111da614543b390168023142c4d1806d001e00441098945078a2a7cb208a890c3607fc7f4400d8a16003401c800d006a276c2fb89f7001e24a4341891d26ea23ec45695af0996279c3d38920807327f401ac00f00d201b42fb82dd006a00e434e96a50511004e4e39374801b003c006892d0bee285c352850b143a1a2c48e83c526ea0b2c47d88ad0d9213440878a0c801b003c2fb800d1282130c351850b128a1a2c239806900de12242758921123a004401c806d0526004c14a88fb10d622b425b86c50842186425c95ff042a24f42fe8fce8027247401b803900763f7c779830b205e1da4490800f0076247401c8fdf006e3bcc185902f00021dec008801300da01bc83485dd2bfe590421d8213069a1d7c29e45dd801e0044009803b00da01bc10a843d127a3fcc2fe9060852b1a2c38c8785092a0a5225cc00f007200ec30c85dd0be90a4e00785f7001a2504261806900de122427580350076419c24a8e36801b00342fb850b15261a2c48e957f139601a400785f700da0b74311400d80d201bc2fb848909d6003400780bf0072130c14984b9017639d225cc5f70972003c034803700da0b741658ed2897324742fb800f00d201b418584b905ba0b2c7ff44b9897217dc285800f00d201b416e82cb181229e43b485dd203512e62fb800f00d200ec03682dd05964042149c4c30d0a01a403785f7091213ac48e8037007200ec3b8871905261e1414a84951fbe0c347794295806e00d401c8dfb061a384a149c4c30d0a1ac4239806900de17dc24484eb1242003400780bf123a004403688fb11e621ac45686c90d8a186414a84b919c610843e295ff0526085473c429589861a140078037002200e40368295052e1f146b98dbb1a0a3574109835106163652490c3c50bee2a64007891d00d201b416e83c5001e25242858a9f26ea23cc85e94a50c46275a48ec5f712e6003c48e82cb00d201b416e83c512fa003405f892112b602ec3ce8e7c9243003c48e800d00d202fc2fb8973059601b416e8e7b0176256a2fbc3c50bee1e944be472d85c6529440f830e8bef142c1e285f70f4a2a7a2fbc03b078a003c01a87a5000625242c98a050d1e1ebc4b38a6b11e6160485e8a53294a11fc4eb90e70d9e12aa285c00f00d201b41e7962f0f560b72269c1ff225506e60dc8e94878b003c034806d0e5a0b742698921078a1cb4549850b0f12003c034806d05ba1ec41658931007600dc76885f70a1e3b52498c3c50e5a2a4c28582cb0f121ec4007806900da0b741e285f70a2600ec28c90128bef00d401c803b0ece1d742e085f7096229e44fe840b124b124c8084921878a1cb4549850b001e01a401b8035007601b416e82cb1bea146470c482b85c64d1a396c921078a1eacb178691059247dc36f86e30e5a095c4e8472d8f56142c35783c5001e00dc008803900da1cb44bc91e30662084c4d1837323fe1ccc4158a888e5b142c12686af078a0b8c1da94a5268e20dc396872f102a445454449218a161abc1e283b3079e2484126883b1346478c4bc951d11bd24861e291de8a17003c2858941078a1eac4a2450b801e01a403686c105ba0f144a284d3879e58ba1e2c4d30d8224844b189251242134c341850b12ae24c423f83c49263134c490871712620eccb9f88fb115a1a0c492869d006a00ec25584bf2b5d24c634e8035007200ecb1984ae8a17248449891e300764db42854957877220c2492c00f126224948f1891c924b003c49284d32a0e23cc85e82e30772248434e86c100d200d401c806d072a09244ab49319242003c01d89830b124db44984983932a134c3418989126e260a4c4c98909a5265649084d30d82258a4c4c2cb1242134c34186a1006a00ec8ae8909115a577c3644963801e01a401a803900da1a7412b895785ba0a22490c59312ae134c36089890e2e2484933495789a6478c2c9895712c62414b8e496389a61ef49ba494da1165c7249bc3b7106124861d9800f00d201b416e962e904b1acc4124831849a20c2269c93709a61c5c4b1800f12421abc0368011042600ec2f891ff132a2664343872f09aa5cc41dd894d1305258e4b191e312ce23cc85e908b001e267449283b71d99267684592e492cf00ec2f887af12ce0eec900858f14b1259e2c7896692c71a448ec49378b2627dc2c4899d1489134e00784d30e2e01a403682dd13e6188c4e544d389a61c5c007806d00220cf410991ff127a00ec2f889370d0e27cc8ac89250766095c34891f689a7134c38b803b22ba24143de859312c617c44dc89af12ad26e623f91fc935f1c9401b803913da27cc90089af0766) (q (ReplayFast.packedGroup 6 0x284c2f2c5e514ed29763d78a908bcb1aa401980310f4e2a74397878b121222bc38d85e49427186450d83150e4618e454889f193e2284c4d04a4197e223ba509c7a7153a458c9988905084210b48a88a2d1276292423b8a131126273a509c03300024c6c17b84f325fa15b24f8ca1b062a1cdc2e687a7153a1dccabd9331120a10842168a2d127629248a884f72c1a224cb908165139e4c744bb49978246456c865496fa1fe57921a0c87d09ea0c4c1a0852a92771cfcb284919806600bc2ab855f0a3e13d451646f3806200bc1dc96a8862b1bcc18a90a7150d1bce18a83cf150d0c5618a858f14b90c5618a84d9123235ac6c843158e2e0edc6ca8a6f062a24ec4cb896f049a284c358891915061bcc52088fb13ce27c2520cd9514de24645204a83876e3654537899712de246448088ff14831e1434589f19a8227c24cbc3b7006200bc38c94a505c65a9a18ac031005e265c26c83b7148225bc38c82e3062a2a0a520c99709b20edc6ca8a4114dd3656343920123a63652520c9191a82164c4f849979232265c4b78d971ad629026cbc3bf1232162c5e889f0932f00c438c83bb150623e4411934110e2265a541c3bb0e3200cc00087852e7e1a2c54189f12ce236426cac03100661c542f34d918b12290221fc3bb076e2c32006c00d087d363e006908889c700342714d8d801a5dea4e1c00d1385218e00688629b130034ba8440f801a103a6c2c00d2261360e00690b09b030034ba24d7f801a3e925e8c00d17a135e600696569aeb00349644d73801a593a6b8c00d2b5535be006969a916300344584d6d801a48226b5c00d285129560068a549ac700349404d61801a59626afc00d1afd357600695e29ab300348524d57801a43426a8c00d2b59353e00695a089cb00342724d4d801a566a6a5c00d2365351e00695689a830034a0f4d3d801a551a69bc00d2a55058600681609a6700348cd4d31801a4a4a697c00d286d340e0068d029a530034a014d27801a4f0a692c00d27f1348600692c29a3f00349814d1d801a48aa68cc00d2459344600690849a1300348434d07801a4522682c00d2425340600691cc99eb00348db48cf801a233a679c00d232d33c6006908299a700348554cbf801a45fa659c00d229532c60069142920700344814caf801a3df2014c00d005101f6006807c986706046194925995e12544924caf9c3a123470c4c338f4a061497c83e10306558235ac6b5186531063bd967e981344ac5f8d14524652ec614891c72d892eb638587050e121bf48ee42158d7a1ae410a4b97801a11a48c74b7b80f612840f8841e942f1a4450b49af808a26ba54fc77524d92a661e48d6295271cc4ada417b80625ce204ac09502f51776abb85dc8527130c1494a8988d62ec253cc687268929ce337973c94e31764b594a6b8e4a4362146c2f1051929960708bac94b30bec62043818e4a0e0252bc725172d294e392928294971c949e24a458e4a4f62199c725066528762cd97568fd31c943f44a178d6e43d2506c6952d1d281e398925a940b0f04b3b49fd879256724fbc72521ad27b635196e4861f0b8c18749e78ee257624edc6672d05275e1e4961c93a30f24b1a49cb8ce6558a4e3c04b1aa11efe39987be937300342368243236d26c61fe94da935f036465749a98f7a426c17193bb0ca20e524d1c3d70d7a4b6a4cec7312ab926561b88369020a571a0bec00d02fa19bc8a648e982f223a24bec5810b1e293a20cc7210f0d098613089af0832281a4b9c58f14d910662c68a6c84c3098494689a312e6265420c84cb13f21eac2c78a008833019c4be801b135e10644ca89a912e6458c48587c1133a143cb7b499d80c601840248f3b034a26724d7d28d04c126a64be801b008e019c4d4841b1d2126a613080471d3e169427e8407135242bc25881870a3238fa4d4c04712e6265474f85a513461ab413091631212242c43587c10976197423895191352059485d8179136126a602684fd0092262c3a685510aae5bda4d1c58d12e526760df8fb493331be437e8550932b25f44b9858f143e26542c689dc932b098400d806708fe1a64992497d92e6163c4be498988fe05e4a8c497d92e609844be86930b1a260e9468a0092fb556c130801b00ce1ec434685f10072105c13e900892e725cc13049798e7e1542262c473098a02d425d49738036019c4b9927d08361a54057900892e727a4663859314d1252694689e884c3011c02485a304c2252451c8a0f12ae25048b1890522a2258c7288967834258324b1c04d009206944adcf41096a3d124abc06300c206fa4a4c06300c206fc2c08a0b128b011c02489410b5e3a7c0d28f4492830134023893d9f8a39b425a8fbe926316ac7e2426194da160452b417b801a09840bd492d8202583a19bc725066d24a629b92a292431d7c3a993ae923b037c86a454782a6525c9b0812f026a151c9d748dba322236a46bc00d220e45b245bd2290186030427784e901221adca9347d9801a53323e2c02d17e11d963408683174d188e01680d50f9117fe11e8329281e4e6a2fbc44f006603640a487c68beb00b406487b88bbb056c23285690eca1d643b694ef065a4e6c27f94f28a7b0e1499f450b8e821dba25cc5ff116e12da1e2c36725c20daa19cc7530ebe4da217ac4690fb10a5635188ad10d6130cb57429388e6) (ReplayFast.packedGroup 6 0x3c9a700ce791c0138767e0879d1f9d038602380e09bdf43b4aff451d8a3a394a6f3cde701a2036470e4de79c0a03547c74de59bce39840648e048197032c6f780d5019e37926f7ce09019239a2065c0d101b2032c6f74009889a00227bac1a51cf93b167628f751c81037602380dd00f93f3e5178ddc9ea33d4471d4de781a2032c6f34fc18a3a37727d2c48929e93e860dd81bd00f91b364a389a72a062a82365c6cd0c921b2a332c6650cee12b27cfd2010e2a4cda6e6c13f1b993d4e35d95a29e53050c7a94dbb8d8250846dd8aca9e233ca41f48f109f2f11248394f87809a116c03e4f7f8ef604c43cb93ae9eef012c7bb4f7d819a034c6f24f7b834a3d227bbcd370052072486d4f75834a3aba7abc1a51c053d4e0a3813b1e253ab609e814b1d593d460d28ea89e73069479c4f4d820204ca79dd4df02613cc62a281369e431a5c77fc72321653bee36087b09de7063414547018e121c0423684610a953bc63bd866d0cca1de43d88edf8ece1b9276ac6630ce612aa769c361025d3b467cf8f9307c63e9a764c72506461c42748ce911d9208bc1108fea9d933a447f1822520053a461118231045a3fa273cc22504623dfa700cf8704463e82186c309061a3f5a2fbc03f1c023cc479c8f33010208c4a5687d50bed39d60aa8d849ccb400481a86c3206d396e39889969caf1d242a84e539dfe3d4c0d28e568a3b14740d181a11c9928be71f8a2f0342394271fcf57145e39b270cce47096a3c82563cb1d158e2ed4ab78c009c27101469b4e0f889e102c8754dfba246215c32d4423884612da6fac8d52e0137b635493dc999732cc89d4cb782de332a3ecc15d01da1f6242ec5d3239d0c7e392831e8013201442c80088fbb11ac65b442f888e0fd425a94af085e21743ee46078392181c02584670bda099465994ba9bc74ebca024de182be15a24cec2e3076a1c644ce490f876a243a6efd1a307da04f40a58528945f068c5174ddd9ca63d340d28efa9bb70b246774dd989ea1ce495d4dc7803e371a6e9c1d1042d373e7da84951c1137360a281491d4d16762ce9058971f1ccc3978731171d0386070807c9b971e242d1920c9b93012402583669b8f00741804c1f8c36307a6e2d09d2e3936f6025823900f936ee57484c315a936e638d85e09b6336949788be69b4b01b45dd84cb1769365e39983449b2b3e647bd830b1d7936460128027060130ae78181a51cb52fc6778830b20592f965b282e116192bd638c83b917c92a7e7ed9021153b0c2c7704a87a70e4c32061c0c50186007c0398212950713ec84b4a7785c60ed41ca4a6f8906103a52ec4f7212d28eea8d957a943701c41c64a13a0963bdc1868fe094071c7c171974693eb01e485049f18f16427498649eb8d4e1a8457a49e184aa545a4e4c3fd083503fe2be80ff023126de120823d050926b6079947e935300b406987cc931f42344534987877226a24bbc04b039235420bec25d26120f4453f817c92c3174c391871092ab08c4b9749518d2e4d8a4a1c2ef0665246e0ad94d092331e2cb908904922f5b448f88b88922729f48e295cb0a95244611993cc921f0fbc8ed88de91e30efc98e825705e24b4434b81f52c41182630490d290f323ec47988ff102a42f4adc48778d1a18e437248758eea5c3a40fc0ef2876105427747a9815e58cc93747298942029c6ba451f8ea225ba18bc3170b12147a379c66f24dd1afeb8285c88bcb08f41c6451f862e179418a803300021bcc48b859313c236543d48a3b136e1a543bf810f0f121a9c28f83c304ae459c46182c90f5e07ac3948d47131e19f4a8a86be8f531c5c48b8d951476350440f89608de70c5443a887710f223c438b8d951232243c48886f3104623e49dd95070d161ea240fc6f3103e244a48cc59313d5244e37982e310460e5447c8651277524462c98954921f00b4018802f07921d840fa962b1c1e3b24320863f003602a408b807c91e31cbc3538d9522ae24144d487172e622f94b61868b130e0b7c4aa89eb0706143243cc10f22ae241484d87bd11e2059461548778e2e164c4d6847f10ee456408748778d0645c44e4487582f235ac2c9891325de4a423d4ca030f5227d242fc86b258917961d983b70776164c2f289e1122e25845e889b68bcb17944878d3112a11796a8f89ad122235fa28fca3b12c249e44db43178f5a0c5c52e855f145a155c18a851f10be286c18a855f145a1cd42ab842d13e227ec2f2891910ea21e488c45e592361c6c38f8a771a8225da28fc4f5006600bc42b8877225e179428f8a770e3e25dc50d97490ec1179638d93c0862f0c5450d85e514de28b418b89a1128648cc087494389ea10b439a890710fa44e218bca1b062a17945378a2d085a284c0168031005e1d045f0897715061c8c3b787a70f5e0dcc54e8a91246624244838861104627c44fd910f0e3e0c3c18b89cf076654544a180af22ce444c05d8dec950729dc30d8a5c94df297450983151436173430d8a770f4e2a743b9872f22c62424483890510c245444f889fb27e2292427b8a6f13425c843b0897694df208c18a87230f4e2a74397873f0ede0dcc50d891b0b9a00c40178be112ee5834449871f153e05944e7831705be0ecc69049f1805a00cc24bc4730d0a130c24b45e594360c542f2831514361ebc548872313e1284e18a8a1b0c32)))) (q (q (ReplayFast.packedGroup 6 0x147c87f81e900511e5636082150f2a43049c88e092e2a271c0ad856900ce1e8c7528e131d8203ec08c95a51aa2470a760c9c702b643043ca86c127223a9416e81bf20f64a8c10a8e092e2a51c43b58e909d4b08543ca89c702b615a403387a30eba1dac3bd908520e6147c6a691c28bef0b7c2fb904b1f8a0f9481a45f78d8236c47f483b50bed3a467408e3e9c270aa416e4e098d7a0b748314795842a16dc3ce90c10ed61e54386948921e2056c0df8da19b42523c69f47958b6e43043608e0912363e3c2db8e0902b615a40339391218236143ae877b0a3e1e5487f891b0f461dac10a81bf2386357c0cd81770ae2384c3884e098b6e271e8608215271e067a10ac7a7042a38244e392890ce61c2c05785772385382610a89c70b6e4a24057818b16ad271e3d38215138e4a24abb86730e16198c36090c10aee5d9425591c29a2336348e149c78b6e4e443ce82150cd619d436083c91a22271c2db8e089ca734bc8e14e099b1a167a702d07b288914b676085191f763e343618fb489371194af94283a69e147210ac7a70506062c10a427f88ca0ff4a79421585061d743a8849b042a4b5413f83fb8d7a1dec34e96672c9909fe24d8751042a0a0c8609215030a1b04bb286bd0eba1dec9b4907b22364b54129818902ca4e443d1876707660fec790827f0a5a0b2413c867d2c9a15d41e487111d8a0b7c2fb851920cd17deb1386c11b623fa45ff83970e3a42f492c88412c06402a296c767218248543609765030a1d743b583c90a59085610a86c12182126c141875d0ea25d949c590c10f420e8c3609765251a272c9374215a1821b04a53939105ba126c3bd8283031206143ae87510ed61d9c10a879b07462a0492683fb1e420f2413f852d9d223824702431fab523e2213fc27f04d60c7c2ba964c842b430436094a727220b7424d877b050606143ae87510ed61d9cb8a93970cc219c4144852d1e420c7c3878215267e32c490a85f6996305547a645f78d820b741e483c319623a942fb8f750d863a7a658cec71f8914b69b484652b9615a4938876103d645540aa871106ce0e94a5f449b85061e743cc849b0ef6094c860921525b609e433e85730b3d126e3ce875d0ea20a0c9c8876b0ece430436082dd1ca61a749c890c10ef65d942968f21093612aa296c69d29661dec9b4852d21921c44aff83a519620f24a5f901d0959394e1418189218248548608283030a1daca59877b0ece1e641fd87510eba4e4436082dd1e42126c13594a70f3a0f247488e051cf217dc70ec3e91cfd38166f38ec11c0a1464729449ba6d215cc80e95d7063d0a0e3ae908305061af43cd8f95290a064428e42838eba3e54841826f0ef60a0c33e90870f3a4d3c86081910ece09dc360849b1c3a38fa843d08304de1dec141867d032209dc84396790585126e24d94a6a10f521428e4215839208527d9cfb321d53f667ec8e5d0d86400e79281a11ec13f46860938e9f1f5d94258426784f2099a748cf8f1d223f441159002a10743043ae877b0792147c9c781969bdf495c6f7431f863e3f021fdc4652b96105c4a883fb04d53e560aa90829ba71984338866b063e0a22617cdd30e1a19ac61783a32e29374e3bd87111f2a0e94af09714988708d46e94c1d84d209ec33e4bff97fe310c5ff84c31839421633186750515420e3bd813125461d1c9d750738cce4aa2831c6612d413dfe22f844084d709ac94d4a8182aa3dfa217c0011502333c6a28d43085e32d2830c69d095940de04980c4a067403c1f48fae9fbb3f74aff432ba9820cac0bf502d8d7a0b02812cb2b16421614591435babfe0d6c7eec533272d2fc65f88fdca0172e842658b889d8f3b1cb8a938b20150a0626584d116e509b6140826ca03b199cacc5017859636ea805c6c11fd236c46dd8ff38596243a54ecfe91b622a746dd4ebb9d763eaa7b7c2cb076a401275dcff3204d3ae67d5900b07d2409a75ac1a31edd0c261848eb51d720c1c75d5013832e09dc0cc4fd59faa3b3a808c68327fa3ffa650ccf91fd232846a24fff8e325cfa54ec2cb153939de0228043007e39da54ed523076a2a747ed4fe3803e3f8a6fcc02f006600b46fc4fc1a9b24d9c7e04e099dba0fa47ba4de79bce38227f9c3e520793fae0d28e889fd31b04b4084cb2db53dee1f4902c9d4b3dec7524f8f9d223e3a6f3c0d71bcd38266f380db01a638227c4c0212c493dc61d3871086b7590486f81d106b60c0272ecf7103423d2270eca2f1c3a39743618fd89c0b38147c44fe3804605fa658c7470789042e0858cb09fbf175c8124e5d9ef639727eccf6f03423d12788cf111e4539160208e449e37010478d4ec7a72e1af483d923e9d833b1c7604fd783423da27eac3e91db13dd67ba8f249f2b1dec3cb839f0e213cae054807c9d2308bc113822d1d223f62729c6c11f761b0c2738fb49c0b38147c68f071f2a394c730802d027e114c7954f8f9d223e3a7e7d53100513f062ec87109d2350cc7484f8f845208c47ea4ec79d6e1b0c7634f7987ae0d9a3efc175005117d62fa87df26a13cae3e580810fae52f278dc04500863c6a722c043007e391260fcc1f1839149e34f85269ca7010472949bf809608d403e4309937e0c241858f789d033cac74049d981be276273cd6071c8e3dd43ce8e7a9cd316c480e4e53807e390a2fbc1a50bee) (ReplayFast.packedGroup 6 0x31043a2859b143a30bc2b085632d2e460c33784832e2a35cc77c83d884f3470c727928d06b60ddc72786c104f21ec43bd86bd06420a0c15783fb032d0abe13c86c10f621af4141877b0ac61d741ad837720f65c54b8982af18550a0e36085610f621dec727818b05060e92190c193064212c213cce4f06b61b04985919304f249bc13b83c907861cfc33b866f08fa12c4afc87232c9a25bc8094b878d3e2e1a733c47d2c913966af28196854b0a94158867c9c9f1b041ad846928710fd61fa8447086138fe71f8e671e1e069c7aa4e3f9c7e39640d28f009c7f068c0d08e4e985728bc6158e3e9d0b0f248814d6fad2e35ba709cc492d8a2baa6f9c001080e4e4c7dd4ddd9f623ce46f94d799ae60daa053cfd91d2100460538010932b1c3c4ca477988921de25e8c3c917a1285e00f8a1696173a147d3421b81aa2c2a10cc2190435358611a8e12945f05945174d5f8d0e3e7a01dc1930075351e39a9242843f087c9ab46f1876e1bc2699c1431d592d4e23e96989277157c49d42f58b820bd2431ca1d10c529663208f5891af372446b486f8d2e34ca25cc6a909711f1606887c48ef3035443746998e322d4a1bec22906f918de3a48d788aab1c946af45358d3a35821e6c67b1a8d0f1e26c861b17dd0d6e3b5835b03121b041e687b1078e103e27e859b0af10f1e360835b079a0f1c7788193064212c48e143cd86b60f1c778873f0c6e1e8c0c491850e1617542eb8561079a442c2d18554878f1b04273835b03260d6c360875d0ef23c7c3d8877b0792147a1adc35b03160f1c88083cf081e470a296c27d03a9103e1ad81911bb90f1e1ad8191078e062c36087b107f74d3c29b879d0a390f1e3ae928e86b71b041e38cc707f6025e27e873f2b5254d42bb840f0af2025c339877d0ac21d9c3ae87b126d23e546c1835b244e43da1fdccc7078e1b042cd87b0878f0f1c1e791c2878f0fec1e3869d20110f1e1e7875d0ac61d9c1e381bf00c201cc0c294cb035e0fec258939d0792418434e8289293607ac6598a590a5a1a647a48f5b0b1214d45a74f5b98ee22945a04f49974239962c48b928d33163c2c08b99169214d61ba8e648a5b14b433285610506418423e8f8d0d821ec43b3873f0a661e747a48f5b1cf50f1e1fd86650ac20a0c9c5852d0d820f1c0cb83a58e7e1d743d8936902fe0e8c1d285352e290f1e1fd873f0e421a6425683c71396065a1fdc5610d824e4c1fd4f8d8ac63e321fdc6c107f655dc7ddccd109cd0fee36084e70786158c9e386c10e7e0f3c3d896690eba1b043d8819707f61a743bd964d0f321e6c7ad900e9f1b0124b8985311b0537166e283969eb70b2c7c7432188ca51943b3875d0a3e0cbc1908f8d04fe31023bcc7790e7e18dc78fd57719a139ee78f8f5b034e39ea4bec97d14d2162451c4fb581da13ba7cac77f258d3d2615e9263247e44348848ca1004e53ca78ecf411e9217f478e4f8f9f1e16042c78ae09f1f2b7c2c48aea9c2f0a5c70b4f8d879a1ec2252d03320550ad6203800105760ad42524f7fa26e44f46774f7da0b2417c8074e219c42124c24a902e9c6f3df4717848d1c6d3df6249849520cd3dd63308669057d3a467e68f930d863f126e7ce911b9d3dbeac183e09df30b54169807c9daf3b5c77c86c31ded086e9e9821b05e60cca593c3a707b92c96592861b164d3d660f889509e9b4ee43644f07979a0ed459c45f983d617e20e8c1d12861397672e8fcc9d8f1a0c89f973e9c133dd47c94de59c12379275aceb51d3d3b068018f929d4b11a42584e9189261234703428d91e24f3c1464e79864608fc9b34e758b22160c5704acb95d62b7c2c58aca9cdf15c4ae74dd38ce219841448dd3297d3986039838c9c8f0ff42834ccdaaf21472051c0a31999382606b8f7c9bdf1a741454ddd815e065a6a6c69d04aa0a22650c6612dbd2a761118fee95033d9474481a71e65271e7378f59034e3c5a3cad34f032d18de39083cd12dd183616595208bef37742fb81a30342391a2fbce61034e3c1a2bfc63700f914b6abb827a850712c40108481252909ee3318673094d02263ca80af0111042e386870b021509a669b90f0842b03e4b6341d189362172044c795042a1dac0448187031a07449a795791d2107463ca8089030e1e740c69579050502263ca87a7218215fc0b282150ed61d443d186c1294e02243b3875d03a21dec3cd8e091e423f44aa69391269e3a9429682c904e609a413d91271c260cc48b5907b19420c7cb268d2f0bee0752296ce810a5915fe10a87950f4e1dac3d186c12182529c044875d03a23f449c8934f0afe449c83d92a31d2115fe6be8a811d210746aa693910d825c5433786bd224e3f4475d91c31b7607440bc8d4d1b623dbc7f441d18d824c642bf8db10e1e3dbc8788fe881131b043d390c1294e4e443ae87510ed61d9c3ca82150ef61e743cc80890baa495caff96411bde09b46f08e75138e074475d934f1fd24b6c1848dbb059639e20e8c26904f61832044c77b1c123c84760818301121dec704954d27221b047bf859f02f215cc2b88d8d138e3f0420287111a5e09540e895d5153a3aea760cfd103313a960aa81311502008c52594d919413826ae5849b26a9271e87883310e1a09b23cac7a7042a1dec3a8875d138e056c48d856900ce11a43ca869d095619ccb19848108fa)) (q (ReplayFast.packedGroup 6 0x569493a833305ae461c8748e129d230edc2c98bba9ceb4d3cae94e6787163ab272ac38b071233ca6cdca51066533ce27084db00f912961c88d310949315e12a8028894b16942524a5ba6c2142a498d60107c63e2a1b5ca5106d512961c88cf31aa2296c6cd8d51004615d472a866f04aa56a4348877d12621b8c143897720e61b74371934f015213a4a73807b0be20b041ef84a50ebe1d4c7e0493198ae24c47e44e558aaa1d4c5374d9b833606649a795791855296e12a877d2b1e31141ef8a5a99e711fc348877d1aa202bc12a8d9a98af16b42d790748db74c2c92243918f62470c1c8877f22ce095cb2f80af1186067cabc86db079a33cc0f581c90fa217fc448c74106d91b6e36d926e8f1b11dc44896928dd33e9c2d6904c87230e44374878d0f62315c64487310f1e241c43e90bf084230fc412842d1901315e2c083908f1b160462d46e98b1e0e4672a83910dd21e345f446e9a39639642c48c570dd2470c38b864d17262f841c087b10157190c0554e558722399c72a8c5f169e31dc64e873109f60b8c38f86f69cab162472a8b40872359b473383910f61399e5f48e598b122f5a1c8d221076e317c63b8c9d09f61cc43c79553120e241464791510b961c6c4718c490722582a72acc57133a31e270ecbcd09822f0a52dca5b1f5d31163678c449c2f440cb5f90d29be71d24a114dd79c2e37aa6e6c6cf2bf9372e00f8847017d366e25686cf0cf9361e0008495091a3302638c001080e02bc66848b781c622da622c6d70cf931067f18f8902023f3a617ce75159216145674b619dfa39540d28f4e95ab11b423486e494b716bc82c4207840e0b02459c4651d491fee0008453088e375a3c6cb6119390b6652d840b13d1025e16c9289012d131e646840b18410b662638561012e0b643d29465230a36340c5806104c2334427442d98786131c2b085630f4a1e341bb82d905b60f2413b832b298239623c6c09700061fec26346ef9b0e0fa46cd44c7812e19cc26385612a1e37cc1308d8c898f09e4377878c812f0f3c45987a5078615842b18097098e22cc1d982d704e2245c49a803914d226ec536920514b522ce56a827911664ed474848b3898e09e456a88b3193259a473348b3898e09e45f385610ac6025c56a8c990e2e298445989f3160e318c5a68ef9130e2ba448292e495ab0f0c56a87a50b46025c1bb8c2f0092011c00a801702fe30aa617c5610ac6025c48b8ad5898e09e41e7878d98ea162464c44c787861e343d283cf0f1a1dec04b85630ac21bbc27e859b143a460cb4b866f09063be4a0084c707b11e363c687ab0f1a025c16485630ac20ecc56a837705b20b5c16d891701c236141ef804913762094617909902ca1472617ca8b036a0c4256ac78d012e158c2b089170b1e2a8248bc2d905b601f23c6c3cf076609e404b82c90b1e1e32459c279185d1e366558bf707f706d4b7f9168812f0fec3d283fb0f461e3413c8c990b12025c63a478d879e1e3404bc3fb0b361e9404b478d87f61e94377c27906b51a261eb93bc86b7163c1ad44c78eba360a1fdcc410f560f0c4598917098e13f43be8c4107660fec34487170dde458c48285931776261c1e48b228ddf2f1c5fe89f30d162e0c8ac8831188a47c456a46898e7e15846118be918921a24575878d192a455c48488af0d22563c129849b1b9617c4a238c8f0dde0a223c6cc23104a47c429994d307ba17c4829840b191d1a2623986ad049a02ec6388c950b9a455c3c689050d12426c6478dcd2df131c68ff882503f2108415196fd09790fee48b84c707f6327248bc8b3276a31c462084c711660eccbb18533104a245c347847f0ac615841d992b702ca062c84c84ad1376136427084d500fa29645f1491797d232548ab89052136245c98692a5169e318c5d04dcd85be2582638c8b3276a131c6208c4b0d1e22cc23f83b317d65d8c29b92b702ca5ab40c2967107be2bb4b0480bb263e1dac70e491782ca4ada263c8b309fa31046388efb036a163c2638dcd113e422c453916322ae1e4448b8c509b9b155c2d984bf02f2372c2be44c78aae163c0da84fd04f20ecc7788841113e0fbc1f685b301b608b42c684bf178627fc4fd8c031b96131ca8c857702ca06240c285372172373440e4efb98e222cc27e8c410d1e163c9da81b507663bc423f8557113e16cc25f966b215d3bc684596ff22c62f32638c3c318e23b7e2c797069b97199c3378ede98e3310445983b3256e05942c781b517f2315498f967115f522ce1e18ef118820f3c3fdc3b31b9622cc61d8bd718ee1c5c4f98b931472458c48291c30ff6261c6388d41168122ce1d98efb0b122fa445988f69b97158c2b085570b02372c2c78c3e9b9706d48b1890b0f82163c2d98a4f097e470c34780ab2d921b9435986b72bfa0f7c06291051b953bc61e78ef123963272780c7730e5e493c8ab4efb9892162461d47fb98ee135434387fb106247c456f40ab8d1e18e44e184e101560aca778c58f2f0d3ab61c4807c931f0dd44c74e919c9e3264733c5931841393e2c6858f186130be6178caa98830f3c3d84c2f8b1e326a1fdc593074b163c612435b8b02321213cc279251209e472786730cc6000420384a71df6543c8e14321867e2de213cc3cf04f10ace73384ac855f5d3c7b442838566444a13cc35b0d8209e427e875d0f62) (q (ReplayFast.packedGroup 6 0xb646884703a512461408886fa8a8b019c03084e884731e9427341db8002174c16c8d8d0cc6062c20c91c2824f151409a411182222a340ed8a89047e222438186750cc608e4093828884731c0c0888a8d03b62a2403287a70b76363c11c934d19fd123e0c38cf687e700042e989df0816289a0edc5a90e1a2bcc0888a8d0f5e50fcbbf944f0e06123c0ed94412c7e0ccc87083f311fa00042038d45196a373c6a18779199d23f600083e50a1e36621f9c001080e0fcc6d68cbb19b21de46d4448f8e0604443d387af151a2bcc38690f128d233dc546870d21e251a4a27812709c6123cbc683dd1b411c0e0888a8d0f5e513c57986750e1a198c3818333047e2a641458a4b1a1251cc6d04703822233f433a8af30e1a0ebc3d3910b19d235f2088caf30fb651bc67b8af30fb6061c3d787030706045408892b901451c0ea3781590cea198c88588fd0cea198c1c287030146232414347038cea198c381828699ff0f746e04cfd95e6066258ec66b0cea17542ec948b04e6509c58e4af38fb606243ed8cfd0f4e1c3457983c916da442c674d78d07ba34fc69681a11a352bce3ed8cfd151a2bcc3318ce90cea0a2267ecce90fb61ebc0ac83270312442c67e8241248a1c0c46480a28e071c0c386837128e6028a67ed46f226933a60c987da99c3011401f8ce0963b46e41ed80011b7e145467f44a79b262c72245c48b19d10c8633186730002101c25385d31a72343c67e8dcf064234d268acd151a7204fc6874d15827a052468a453f8e9a3bf429f90f8a1cb1d1c87c436387be0f741b196d2a06f1df48724f098b464adc2d24e63a0c60a14839912503ed392681b867c96c32d847248e63034e3c22724c1a3034239228a9c77f04ae1b6433e514d8da2099a863c6ff286252d2841cfa31e5a06847b150779d0641ae79681a71ec541a63479008a0cb59948424f9788ae11547cb427984f202227fec74d06d93f4e8108f2d067e3fb214fc6af053d3b3e7678ffd06163f4a54ec23115393ca60e790c69d4f1274b0c47499fda401414b8e82887b15342a78749087934ce6998f2921060504753501fa03e41a483b845320c9407e22a844f08ae41aa7fdc30d2be93f9e7f3901f04423fea7f3c225045e3f9a834c45108b241a26b0c2731ac20752568c22f15a1452e2b1856100f93b663178efe9d97104c9d44e4b808200fc725457f8e6646f4865430d8c6a15fa183c30d1d960c1c76c5143a512450a8a4c2372219451e12a8d1ca28b11542ae513fa27e5a028a1c2570d36418c839867ca09b41342928f2ea27f16a47f492cca277118c7da4a1b80e6286a035c69d00d52d2e39a8b4aa273426c53b4df5a25e193c6fa513185ce0d1288ad51d2df1444e26096e6a1430b2485044158e4618fc20a44ed89f613b2150c6a9085a21ac45c84bd054244aa884c6bb240543de35d82c2a1eb0354af850ed8e6248cc86fd0ab12093c062e68f00a1bb5c44ad750d985de0cda306c24d0c19435e0a993b0a1a307e49b950c5897e5b2a861c77705c61c7c86144b3915a205412682cb2b5e5b742599520a17f08449b950b583ea5d8243fc73526e621fc9de50b391aa57da858c42d052529fe242848314fe00a2856c4572be10a563428294a15713d484444b9885a12e2549c2e31525429e0fc912aa14b046c29550a383f2428605882bca13b13d49b5509785924b6a846c73d0e464f8a844c71f2821421e39c82e711c53f5ea2887909da33f5c768508588fe4972836d5bb06ea4e122fac03f0be91d8e3b18fae9faf3f5c81183e9200d372683684e69af337246bc50839a663ca4761410d805a04343e34ed58002101c76a4d299a5215f2737c9f5278d04260848e6e9cc334344fa8e6109e141b6b339378a0bf01e403884ee9c1b38347d6505194ae3e241344f679ece3cd40d38e8a8c7b475412994488c7718f431d807ca067118c938502f8cce19bc372502b81da43527b4ce8d1ed2069c79b50138b1e16345004cdfa81a1d0466f500f8e823bf2801c4671b793aa60a081471d5140068148fad07d240327f7c2a507bd3f5e1f383e520013d5e371930a9e0710643d847639eae3f5c78147578ec61d5c3884fd9a0c654fa7e7c6690ce21b927e6c559167d0d76081835d026d24c64988fa29f971d4c3af8153298d3ef695580fd28313eee37187b09eaf068479b4eaf83c60752706d2ad1ecd265e3988123132e144c7574df19c1a3d5c6f84f9f9d1a3cdc0d28fae9f2b07bca154ee5a09a144c7734db19b625a041dc96888bf31a5c2fc4ee39dca143c2898ee29f1b107c20e807b29313bb677690509f17542c0d44f5b89f611dca054f599f963ef27aacf2103ed3d3e23184ae9e9311fc273481f903e139a78fc75b0e9e1c42539c73d14e5213e2e5871b109d0f163a083c486cf08441b34ead9d5a16ac2d68faa9e1f11348364efd8e4a4f5a77dc2f906d93bc65c7878e93d727ac3c841e583ca0cca756d0570b5e3eb2752cc2d261e327a103c25b040d1e1e33482c08df731c48e14391872231c41c886fb0cc61e1c8e18d8d072113b635084ed0ad90e4685383909d2355e49de44a58e2e5cfa1c8c7b1072234c42524e7583d600e2252c4a5072216946a890411c2709541ef83dd0d6e0b5c73a9560894b1294b3683910b4a384c6a881e904aa230c7484e138d22354400f82f303d2) (ReplayFast.packedGroup 6 0x33da68dc6d10cf93456171871907724c4ca834d13922e1a4412b83c32b2e0a2c11f8f2a98af241c453449f84b2315a24cc49f093219f2688d24d1615343e8948b4a9a170f24b554c278d161a1c61343698dfe0da2684c7410e4a2a349de4cffa4e2258267ed2b927fe43c267cc8fd2452469a67bc1e906651bb6b6e86ed226d33a6391862f0d2e4982670c3c114ad33661db83bb162d33460b887de999f1cfc68e88f499970ed45014cc5a09a4122088c11120c5330657082cb190932f662982cb15ad12e639a84b88003000481b453f800214fa65dc0011c9132d6000914c98e300048a94c638002435a3abc0010ead31160008fee988300046e44c2f80023f2a60ec0011d912e6e000900e971f000478f4b5780023072597c00118892c760008efc95e70004a0c4acb80023ef254cc00118810a9600082a4951b0004a6342678002099a136c00104d909ae000826a951300046654a5b80023cea529c0011bc5181e000860692df00044b7451f8002147a0e5c0010395151e00085468673000419c49218002248246bc00111ad09960008264916f000445b4a4580024d824fbc00118c50a9e00082a693d300046c146f580021bd24d6c0012e2526ae000916e932b0004b384981800254c24b6c00121c5253e00096668a8700042a148fd8002563a47ac00114a5022e000808a919300049b448898002537a18dc00106350d560008354865b0004196486f800254022a4c0010a9120be00093ae86df00041b747fb800248723f2c00114891f6e00092ec8eab00043aa47c5800243fa3cbc001220d1c4600090e68e1b0004877467d800219f2385c0010e211c0e8ab8c508df702c425d46e5826e04d400e807101811a96000877b0f2e3dc233ac6b72de119ce42994ea8cdb00840138483120519ae61582af2da60d841ee4663805e20722ecc0011712318c59c45d785de0db22eac2cb07e1174e19e812322c23c522d7cf772b49159694f8fc889c74dc426c448f8cde121469e8610814f30aca3980a68917000452d44619dee1454833442fa1da31b2157c2af1f5d0aee15d83de883311848d043f38d5e44521cecd2911e90d063878d6e866b1df4437432185ce0e7216cc3b7213109fe352911684f71c144ca41db811a3a9a0b0c6fd04fd04463368dd282171d1c702400d8e720d02003cc2f1595000e077846902c1000600380010b8a042a000c003000e255c00189ab009a01240038001080e171c2df827b0019042e0018957000d003669183f2800700340038d6500050036003800301da00340858a8d26fa2a22085c00d000e40ac001400d8006171c00340038006003433184191b1a123a001c0070b8a0034003810b151a076c4c080792326042c546800d1b1a076c4c084610dbe001c1648001080e09ec33184190c321c342e985d50f4e16fcbb880030222522487895792f1a2e3c6c386ef2c4e3dfa088c273031a2a649a78cf9091604442c48b2e83b7198c54680070cea1c340ed90f128d20a1a0edc6750cc63bca088c0010ba62cac2058b5482170034003815d09c636340889193001a138c6c681110ed2001c3d385bf021652245f08cfe82170904003870d04e606340c180a513ee042c19d8dc082230004203827b0cc610648e186630cea1e9c1458663000e19d40c68b1d050d00360068097000e028e0af85c5218206fa006c007031e1f6a003c11101460b6403080070dc61704bb240078146076c386800d066a0ccc13981110ece0b640258321009a1fec0008033007a01240038d150f8e1f540238ed5085e15946c392d713d216bc66045658b6e3a0219ac00d0146076c088876705b2012c190804d0ff60004019803d0092001c68a87c70fca5adc19a44a7876a25ea19acd55009a012c024870d0ba6175419a833719f2253c4b68971197a344c6ce8db7135a342a247c001080e09ec8e14321864208c41128d66864336741118d7685b3003416c86630832363437d42d98222076c051800d0ace15943d384e31df20f7c6d040a3822200343b58d7c801b000420384a70dca129c0069289091d00362ea85d70222025cb94876705b20bd43b584a7032609c42db81891b0e003446491e12af23454bc6832111121c0c4178d2c801b19cc33a8099001a028a253c2d90002101c253827719a1129e0888097094e55349448d10894f0b6408882f50ed6025c13886730e161eb43d385b70aee09dc0cb8d87094e28042c489e4894f1c3419b85d50bae5ca46c794ab242e5e3424583dd094d0b6608880970bb20b6423493b702220b6423485d9012e55342b481550f8a1eac3358d108f8b044404b85d905b211a42b481552a9a430433594a68dcb064c668466b8002101c668818b2e82042a247c18916ad0b6616c81110cc619ac3728001080e09ec2ec809725121ec40448e4f091d1c0e000840728f61f1466246efa29e30c22ecc1110b6e3524088876b0b6e1bba04bc55f012d131e3719438891f00042e984c685b31d9c08841db8ed6044600084070ba6198c2ec85d70222123c546870303b623f45798a89083209eca2b82d91ca52bce3868077047e0cccb1f48fd83b60624381488999c223245cd448f83b651bc3818189091d076e38181111112067c33181110e06222420c8c7111fa076a444d2890316000420386730cc612bc44488fda0263442444c0010ba6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc5718bc2867f1ab434284c308e6462cbaf408f8efa4d3c19f82d5230e485c912808f0336055c07f44918766124412982d72ac24d3c8d24491876612449a79237262a066a248c4910f26217e58d8c1a8f274b3c2cb86ad07760ed45618bc317aa02ec23992330e621e4c484848d10d63a1c25e90c9085a209426c44918b2e36346b784730d5a000424886b3076e1364588885f154935be58d8b6299b727543c48d51003e279c1ef8ac316c30314b6249e784aa558435b934f1b3117de5b78733257a241c41492fb260a046caf78bd480031e246c780a9014a35bc1d980c10002354412a8d991b260f7c1db96c5154900063c48d8f015202940608d8d0efa1a4400088fd04a60b5c8d296d30ae616fc1ee835106c22d841f185f68003165c356878907660f7c24883b7154a1e4405d890919b6279c2df8ccd04920002666cccd033112462398b19167e2ab49198731017624243c98cdb09225b726c9cb3916c636342398d931ade0ecc6a88d99155a0f7cb624d998d220b5cb6981c9050d364e356866f0d6e1acc8ca8aad16b62cfc42fc42d2466217c4844d8f9b1a0eccab08d931b3a2ce45b18aad0d5a36646c7966c9b33364c6ce83b32ac22ab459c8d991b1936761d995611b1a0edc5878aa50b2259b46cccd99246e0f7c05d8e89092637aa6ccc3b303364c541ef85bf2d89364e1d995611b1a364c1db8b0f154a36642c8966c9b330eccab08bb187be16ec5d84d93897e0eccab08d8d16722d8c55684731b262d3c1ef80bb17621e4c2cb8731167d364e59c8b630d5a36341d99561155a363e3c89709121136363488d6f0766363459c8b2b16c611fc057965f251a4b3c3568aad1afa59b466981650f22242c0da87f72199363621f8d87a59e360e2c7966c9afb1b4c8314d77887e2caa6b7c97b076e254a2f5c5eb0e15336695c819c941b33645af406ba51a4db423180af270250e4506806a9acf20dc4848ecc9a8b3eb48cc905695c711fc57192729a733ee474a81a51e7d33467d58feb1e6530763a6897f13d129ce58791731619256e3ce8faa918706640ce88b381ca06fa443d299262e1d14417453b9a7214ec951481fa08a1e12404c59b01111f7e1eb90be89db11d4276477982024a62386c5ed136230720e0c0f9026655440e0461382b655e495c80f9221643ec2988b1c8bdf05642f244c782965b5a1e6c5ef08dd0cfe142906320e618f20e0c531065903262358dbc8143256c728405787860f3412b88c303d61a748b3805500ae032405780a08193459c05783c3033e1b8c8cc40a1833e0acc03c919280af0f0c8b38257118607ac05784130232527403c84c7096101561e6801f04ae0f0c9d284130d3a1f7c3869167230e230c0e481eb0382009c11d80af091216a43099615221604640ac949d2bca01e409c84b109ba03243238a730bf614843bc80550b763a0202ac0551f36143c7ce405580aa015c7358f131f0653d419f822310121f5a02bc55d00ba015c22880a11f023c343eb833f10110156446888710161f5405094f500aa397ca788e428ef31de4703850f1c151de63bc83e51c4e143c71447799bd206946ff40c980f2032421d92b52ae9032609c8e45078616ec3bc80c91d0238047d940c981a2032473647799c5e143c71c46138786095c46183cd0fbe4e9400f9167230e0724013823b015e06f40dd81811f42355c258935f1f0e184c3d781bd03760f0c12b88c322ce08ec05784b11f0e22cc222848908260b74a8a812f0b520c5c2df8d450ef204ec40f85131cee3fe483c907520e2089487a481f8a2638e23efc3c3079a459c1d48257118607ac11d80af0fbe4ea4a4d82b10da20b723efd16705620f0c12b88c3047603bc36982dc879b0f34209c2ff02e22db21e6c0af0786095c9a183cd224a230c8b3823b0d3a1dfc209909316da0a9417b86b50fbd104e05783c304ae4d0c66883cd224a230c8b3823b0d3a1dfc0ba8d670052597c1528413247a12ac37f881e99a30f0c1e6912504ae230c8b3823b015e01a40dd8ca10336104c6684d6782e205d43ef80290da63b2a3efc3cd26160b7408c80eb2836065420987de85830f8435a82c09ac730d46168c03159e1cbca894d55928e24cc2c5892a9a9306e4907851520e11de67288e031e821de47a24d459dea37f477b87791c81350e86981c9221a480a300c6ab03fe180269fc46326da139a69cc82f223521e61db88792e7d17ce3e2939b0be52946024921e8917294424592489a6b20bc09b4c0f897621acb234c0dabfe2442605c3d72759301e7849414980b093486690cf23ad2ede39f86f4973f1c54b9f44a5876e129251dc6852c8914fe1c1853e8aff0b8c1da86a106ea56ec51d857f1082516a58fc16f09ee4baa4efcf6f07591b9e3738c0d0f5a301a373c6e71a6a303a373cb9f18161b9c5db89df19ce1c6458f46e7973e302c1db8c050dce339a602cb9f18161a8434187172e61277e4ef83b31a6230125cfc7af180d2c7e69c8b1e90331ccc3b8871905c20eec1ba88190f0a1924325878b120e208c5cf88e29a7b559c95e4d3993be358c602c589180933f609b810319f90ee61dc96ff130e23cc482909e980f34e46034d358f461e9c69a8c06997749ec65d4d39998e34d62c78c0c9a5b07a46674d298b9a1cd484e88ee9a4705947eb4bfb89a2132c5fd4cf785e6) (ReplayFast.packedGroup 6 0x124032806715361cf416e86170c2a18643178769083657f4b13817f09863c420bfc92b2bee4a844684121809a012c00d8067150a2a5c39e86170c2a18bc20d95fd0b2627e205bc04d009602dc9ba88fb11e622b48459233151e2a6c39e894b0c2a18649f040b780c20134023804900ca2a2c54d82dd128e0b2c70c8f22814306e43d381b9198e011c02480a1143e283c4ab8c2b016e26cc0bc8585141502de0248047009a30ac5078743142a012c00b8015071e05fc50e8a09016e263409185d31e3a3d142d887670ac902de023804d0e86285448a804b009241ec49781b51f8a3c547c28fbf1cda07f40fd84490856033c05b8120814306e41d380a100c601840df894481431d0c0268047009228e452f8a1d144a10b40508e9b024602ec4c9907b12690e9e663856b12f906e666381b90b122774026804700922a84050894115c60e9c51849418b0229a21d3c477009a011c024923309f624148a8856d145e069c2e28ea08373331c1d381b9149d15362168a8a83732a844ee8261009a012c0238049014254d451892330246241c4d3887d0372155c3b38b4b2c962a2a1d3c261198e27745518047009a018c00b801b009202841d385c50a9a41c451185070a26048c292920f132237545cd8118874f011c0268049002e00544a08c2b12c605fc6758e9b1d1a0e9c2e49543009a012c00b801b1446141c2168b8f0ea218545214aa39546043a571c04d0092550a551c047009206e42e28c2b137705940bc82d9137506e602680470036019c2e490710a1e144c0dc920f0836105c0c686952011277600b80150032006c5108a1f1546283c2c48a0b13ba1ebcbaa49dd93ba282439887170d421a0cb98954f136527769f8859313b92a8e2c78a1e95371cf47a948a9915240522ebc3830bad22461c1889094e7013402586b32aad285e0268047009238fa506c6a32dd9279e27e877d0e7e25824a9c6951dfd236e0cd96cf033d22a673e84b52031204e10c8fd28c774c3455146018e4a34dc38544df8d3a095433e41e5803e34dc73381e4894f1a7433e8259228d0d8e39b82cb240e18048978651216507c626890dd294906ae38f881282275714ad74001811e59b42a982730226023cb3681f103560f7c1b184df0d6e3c1c1da800086c709cc0d58113011e59b40f883dd07be0d8c78383b522c62cac48484c310d60a4c210907f16b63f1c49d8b3e86c709cc08984a7011e59b41d992cf06c61e4c0f8408f84e6044c1da897b0c7616a41d988a9011e01ac27348a984e6044c1da897b0c760ecc1b1827302260ed42c68b2a8c771e9408983b50b1a36322fbc6af2281137e1da8b5e89834d9c5c7408f84e6044c9468f07098216a426f808f09fa169483a83b51f99137e13981ab251a3c1c260855722c65ccc485408f84e64a3478384c10b52023c2fb44c184e6130426f91128bef41d482b85a50c761ec226fc113076a3632047c2731e0e044c2d483b30b5a16ac13084df0bee169431d8fab011e4c5474480bb076a2ab231dc77d07ba0f7c47e82d7090a120c817875b183917de82c8e131aa1137e2d487b08357217c5b1411384e60ecc58c8bcd022659b40da81ab10be1ab43c8890b0fee137c2c68bc289bf2f344ea8c0700d626540b290cd158506ae13981132cda17dc0da81ab09fa166c93996970472166c5e68b191f8a53dcb458e9f01762b0cb428b6f06ea40d40ae838c835709cc5ea81ab1786044c2c6966c835709cc089966d0bee2f340da89d50766137c4a78165158602ec0d585590ff222a42d945f7897e4a3470e41138226154e3c4810e822709cc58c811303e1137e23f869d015e4a340358d7d19a509ce26f83b707760ecc2c98b0d0f2609cc6c144df8f12137c21f8591021e59b226fc3b70776254c1d98d8706c5124605d972711b60f321b1c06b06c609546c44363929e0d8a1e6c6a308e6130c25d4363815e4a3426f91652596507219fc6ad0176303a047c08f234d09ce0f883bb076e2c3c0f883bb076e2c6c19f8aa512a609cc8b18491121228344568683059656bcb918a72867f0edc1dd83b304a6023c58791a70d5a458c50689090d0622b41b18a73067e0b2458882bd286a0a1c2cb897686c74a342a9965a867f0edc1dd8b0f087e29cc2618fc7059243dc26c41f183e20cfc1da8d6f1672094c1d986ad011e469c506971d121222b41b18b3f079a2cac94696e92cb612fc5ad82c92692193c36443cd898645cc7e382c921ee2d6a1b1d3f1232a2cac337909722e50cfe19f8b39067e2ab44bd8d6f03e202ec139859709222cfc50692332222183219fc3b503e109ce6a8801f16c107c658c8bf913aa0cfc6a8801f03e22b0c5b08f0683e3275458c833f1aa2095400f95a907662f3450b808f0bee2fdc10588472d2a2b8c15e81eb0cc219bc5e182731535044e42f83b507763c1c1d9879317860f7c12983dd13aa1df45718bf70d2223f416b95610d6e279c66d8287090a120c2b9856f13b602a49a783632da616fc2cb910303e235ccac584430332044ca60870b0c76139456a83cc95c75c74484886b0526108483f84d9085a24ec5ea479387be1df423f869d188a596a19fc3b507762f342cc885f0b2e2f549198909115a21ac40a85f7076612445fb85bf067e2b0c05d9727059654845e1972321290cfe5e6859717aa094c0478ccd0ae2)) (q (ReplayFast.packedGroup 6 0x6e82e85b120b100663508f4c802f1a045fa4015802e00542dd8019008e01240fd8c2a802f331c00a803d002e29a400a806315164f1c02540178036005c090804d12d220644c9404d80c600549e3804d003604843c480151032012c3d881b9133501360318015278e005c090878900961ec40dc89708037048400a803d0036013400c878900c64f1c02589c100c34c24848404b824200643c480150096011c0248a17036a1ec436e89c70bfa3c1472f81a71e95013600c957109b1006e00b81210772006a01ec061009a019c0e3401b8b1e25a200bc01703fa006c00a85450792459403080670da613ba00dc1fd007a04843c4804b008e2d740fe803d0242006c12e873305ce02844a3858f126902861269347076e028212ec9a71326248c2c2893713221a0c345899f0a86262a0fec03d02421e2400a804b008e092433883c904a60f6c05081fd130a248c1db8fed1d063eec14b900483fb0484399803d049219c412980a12eb6006c1db82e710764d1c353893e8143013402589d5128e269c173873322ba4d1c4848907102a20a405b92bf014102de357829d07c6365a01ec019078204843c482f1002e49fa00cccc7007a00640bc897c8033006401e801b97e6275200cc03d02ca048400a806100ce006c6638261261a2404486915703fa13bc3c4804d0032097453980b70d9a37cc378899d144d09860b2812105b225ea12ec25305ae1adc91141fd82422a2c1dc89708037006c090806582ca0b6200dc03d079629a41e481210f12005400d8067202625f434e936d08361d8436e8f02807b1eb40fe8015007a019412e8a3080cb162400a806504bb1704528406582ca0484511817904c100f601e817902ca0484032825d0b12282a12ec1212466242448288ad0f7a0a3409086ad002a12fc327847708e6279426e8a4726ea56bc364896512660b241e0825d22c90a360909233120a454400a84bf28264d2419f8a43153624ca032ca4f1eb6287a01ec1210e6207f40b28015008e0124032803d13aa287cb49890521364c344bd83c9051a3e7c6b2832a851b04843988a1f2d26242443586ad0f12005425f804d07be0f743c9907f14020a349fa403d83fa04840b28789002a013402482d9137626cc919890911720cac1ef83dd20fe136401e8c0911de10b430c8f410b8e0694bac432b809a012482a8f370a4a4172032c06300c20194033832a851b153450f4261936a0b6451841fd8b7600520fdc01500c601845574121821e04840fd87ab12e62a820fdc015024229b4030806709e2163c55087212515071e41284ee8373013402586dd2d9904863d3812082ff061cb4841218f4a018400a806709dd005e3a08016816f0134025862d2d9902864a38a8b03fe269a01ec04d008e45ea00bc04b0092175a00ac03d04c200f4050879d016e166c3d280150112005c50781b90986252200bc06300c206fc756401580c601840df804d002e005400c801b008e298466a9754816f02dc01e878112f902de05b87a3007a098205bc0b7007a028454b8a6902421e740bf81b980c601840238049037e33420bfc4cb143d048601e87b0816f00f43d28260807b028405b810f0b7e16dc00b80150032006c3d687af007a2a5cbaa8589148e165c515842d142e05940bc82d9139900f68ab890522a2242445c886b024205fc527803d143e23bc518873f12fe1c3c449960d25fa275201ed157121221ac0bf8a4f007a161c500403d8bf60c5c50f861b14f6186427b801b00ce1c8c4a994f3080e455c4829151007a005c23b856d02ca06e451897252736066413e81968373187c3109157120e21f448488b910d61a9c397842d169644ac29584bd13da0fdc2ad851101ee02143e38f01038e1ed20bfc597143e28c42168293130504863419157120a1ef448488ad117222bc35385fb0036011c032806702fe236443696eb0d8e112416481b92c8a12d4090965503f6107c3238e970a1e3a8a090c2c926ea012c023812112b21bccb6941b9a6ea06e44ae82c9003607eeb2a962a83730b3c9ba85fb009a012c024806500ce191c0fe92012b660f9c0bd8f1702823d620bfd157120a1ef430c861b03fa186c30c9157120a1ef49ba81b903f6165c146876102fe162c4b2428d80c6018403280670b1228f20fed37512ba1d8450841fba6ea257c3b08a268373186c30c9157120a1ef49ba890910d6006c033842d052605fc3b0841b24fa27ba0bfc9590b124a344b240b78f5e02dc3d387ad14422854026804b15361cf430a86191432287c49793e1227a5c7205bc0a1016e05fc2a985b7151e1eb43d78a8b150a06e4676897083732a1434186ad00ce1c5c2c48a430b2e28a439881232e62266c26c8be107060a320bfc0a10b6e013402587ad0f5e2a6c39e86170c2a1984338866f0c3218bc3b4810f00c2019416e817f037207ec491893914f2249c93783c311d235520fdd1631212241445788ad0f7a4f844cf8a7514f256cc90089cd03ae0eccabe41b9952e29ec4d389470d021ccc1658f7e82ff0134025804906da1c3c17782f722c615444848905115a426c3de817f13aa251ca52897a82ff048451589cd133a25d2090d3e126ea247a05bc7af01421e9c3d6810f0d5a04840bf8a8b0d061c5c2c48a430b2e28a439880b72e6225c4a8f84d882ff043c3d680a10b7e0184026804b0036) (q (ReplayFast.packedGroup 6 0x1ff407a8cfb028e354c97180511b5e2034462805b1b6a119c2f69541004e106a0a3c5d10b960c2c0ef40f580a236bc6c5833d0ba217340a18d690446081440688c500b636d465680f51b460414885414584860a32082c9430e821c3207ac051010b143c6d7405b8b9a172c11884590c4d0146656815500a2021407a8d6906ae362c971805b046208a411686fd020a36d46a98d7b08da36f488181c90c0e0b542f48ed922a903d60428223044a362c3b68db4810b0374042805129560662042c08501bb14dc6d94085867a17442e681431ad20814403804300a233ec0178155195a173c14c8d2b01ea1ed403f80850106335c65c80df017e576c01282fb0a32368c232963d01ba0ad429e414386c2367a09ec2350141027e29c8da7008a013c02c844d29d1016e6568223046208a46b48db51aa60d7c1b285ea80b3173c2e685210a72369c226843080a7170c07687212a5901466568612809f17442e68059009e34ec0a18149027a33ec6c58d1700a20cf41ab910b1ad24d741ac4051809e34ec09e8d17028633ec0a48d8b029636bc09c8cad0381013e147804f0ef2345c09d818119f5013e147804f1b16051409f8cfb2572345a027cd2b00a633ec09d8d17028e36bc07a8051009e016409c85d10b9e027c65c80e500b622fc40287b3010a335c4ea89db1ad1016e3b68db500b601644eec5cd0b96189a04fcd2b00a633ec0a38daf0eda36d407a8051009e016c02c85d10b9e17342e580830f6a23043134053851e014c028804f195a17442e7818d1972020c95c8d17028203dc6d787b30fa652f404f8da3092617742e18daa86b317442e589dc851f014c02c85d10b9a0cf41478daf028e05040a68cfb1a2e362c0c080f906ae0d646958d69040a201c3ea89e893bb0c0c19489dc93d332b40c68cb90106027ca5e84890926368c6d5903306590a3e19e8051009e01642e885cf0b9a0a3c68b813b19f627b46b48205100e06044f449ed851e345c09f8d8b06a2367a4f4cd2b01ee1ed404189e5831a32e24eec1df1aa50a3e19e8051009e01642e885cf0b9a0a3c66b89dd01e2040407c8d2b19f602140a287b51b16201c1ab82051ad1277619e805b00b204e465685d10b9e1734a02936521f614842988da7163a10c442d880b040a2772147c05b00b204e465685cf0b9a037c147940526ca43ec29085311b4e2c74218885b1016276c4eecd6906ae362c885814519f5276e2e885cd04060814148833d017e007488d49d581be08dc1ab93ab195e361498b942722924fa24e8cf511d79273639d88c8815b2454129869d1bde0a1c05681ef008d271e47a8b1d07b9270e27e93fb0a8e15420dbc37b036e0fb24e0c73f2ee921962828028901f02ec16586a309962834468880f10ca447495749b385ae094cb4f485f90be35ba23dccc7136611ec2c48bf89367162466391c088f7015c4d9447988f211ec3d949bb8402202c31149b98786565a4d9c587136526d66638c349367331c2c48c34934f07f418d499f84c605d41d647ad8b1a164c3d387a317d11eae27e969700290f3e4cf89a70f5a1eac1e749a7933e2b1456189a70f5e2aec8b189050f7a2b049ba8aa50b12164c55e86471571269e55f858f1585267e3d38abf0b1e1e8c561420984123aba4cdc6f92a11264e28e82af292e29124c8c2552c3d0cae010801d014a0caa4c6c4cb16e5262e1a88942930b3ad47e24983ac52066a4bfc3b52bd125f63e288c903290d9e9b8876906cd25ee164965a92eb07f434d49738b463b424b8c2ef0e4a55e4546835921e10dfe1bf81ef12851a6e3a68b1c879f0f3c34d8f0292d31f1408c49658ce21e6c87e49638e7a33a2395c55f0b91092e957872b0176133412594a10535257e0d891a307e1134e0ff84d3085a22ec45e91910f8655524aec3e72385188679a879d1e8d07ce32081f326c50156310805492b3210c1f6495788aa1164837495382aa233a4a5c15514b5252617183b507e5251e02687fa8c031f146434015802a18020f2c01503c9129e00a84a680d700540354055802a015202bc01500ad127e00a849e928b00546674941802a344a49fc0151a5919b600a866c8007005400147d9802a1f6249cc0151ff50c3600a830c926b00548a5439d802a0e72499c01520a124be00a96b49257005472a4927802a399a1c8c0150721248e00a8cf2923f005454c40ab802a02aa48bc015122d245600a8ef8868300541a04903802a5742134c01504d123a600a8fa091b300545444729802a1ca204ac015012901a600a8068919f00545cb48b1802a52a23a1c0151371091600a82448e4300544e146f3802a29ba0f6c01503d91b4e00a89e88d9b00546c04647802a35fa310c01517a1187e00a8d748baf00546b945d3802a276a2e0c0151ae1156e00a88b08aab00546b54553802a295229ac0150a69153600a85548a8b00546ac4511802a355a278c01513a1139600a8d5089bb00546a7442b802a13921fbc0151a810cd600a833487cf005469843cb802a34ba1d3c0151a050cae00a8d26852f0054692428d802a4602130c0151a41097600a8d1e83fb005468e41fb802a34620e3c0151a0d06e600a8d048243005468040a1802a33d203ec015119d019e00a8cf080c7005465f404d802a32ca025c0151205012600a90f2805300540144047802a01f201ece692031) (ReplayFast.packedGroup 6 0x40602e8b2c81f34d3c06ec05d1a7600fc07c8d16819f017469d803f00a6345a02ec0331b4603246d784651b5600fc68b8041009e17442e7815f00ba34ac07b80cf197200b406a80830f6a1ecc3e980dd19ae037c023821d0f8e1124a67952f1b4d037601f81a71a2d033e0198da3019236bc232805d019e126cae592710d2615f48e185b91b65033e0198da3093a49ba02ec0c91b5e060467d802f1b5600fc68b8041009e17342e58183197203543b5876700ba362a064cdab019234ec06b80dd019e115402785ab00a222142ae40cf805e00b44f28cfa819336ac22a85b1019233ec01780cf01ae013c447855c819336ac01f8d17034234ac0c38cb90192035e0198da3007e345c29085252192369a064c5b108aa013c01680cf111e4512042c5cf0b9a149421840338066021203fc09f1a7501766da82312bcd00ce019851919f5014e0d08d2a806701fc01985cf0b96014c6da8453081a017469d81011b16032401f8d170082013c2e685cb000635ec11780d729f5040602e8d3b0b9e172c03f80531b6a114c206848907d235ec24682f51b5501762e585cf00fe014c6da8453081a063424a8cb880a7056c03f85cf0b9611b402e840d091204046d583a71af61db46c583e900a634ea080c5cb0b9e01fc02e848d081903262468daa80bb056c2e885cb00ba113c2238dab1b4e027c69d80c901da201c87080d98ffa07746a9409f807e345c0d081a51a56551466b407f806600fc68b885510a2202c04f8d3b01b2111402e8451089e114c6d78dab1b6a01fc67d80e101c603e60d28cd680ff00fc68b80410ba2173c07987b3034a01fca708cd681c300fc68b85d10b9a056c1228dbd1b1653c46b440d9813e34ec41f8033019f00fc68b8041009e06840d28d2b19ae367c5c08d7b01ae017c1168221045e089c6c58d691b6a354c0e48351056e495204fc8510066027c6d7851500a233ea04fc84d0fae027c6d580cf01be039466b94af1971033e1928db2813f057c42a880b0192214442c889d007e345c2e685cb01da11a42e180471bc20874290862707ea36d46d387d91b7a027a064c03f1a2e1734228844f08a6111c6d78dab1b6a369c0af80ed01921f6404fd0e100b335a46c5821f1aa5014601f8d17008217442e7818d030232e4695808301ee1eca01fc051257233ec01f8da300b214546d7405980a2052201fc05100b236ac04f803f1a7616c40a48dae807f033c6958051257233ec01f8d7b195a4c5c94c80250046007408180d91b6a03840808d8b04d21ffcaa087e701f1036602893170a42054401f8d7b00b236ac2e785cd0b9608bc22b86c30c4a22fc42c8db30862049c6d3409f80a24ae402c8dab007e35ec2e685cb01b24c5c94c8103013e214c3ff81011b6a08bc22b86c30c49040600e8023004a33ec65680e11b1609a411681472a82354a04fc05101b24a64081801d0046009498b80cf1a564ae467d8cad0fce027c6da80e11b1609a4aa080f9a946354a070c5010ead027e445805101b24c5c29092b919f600bc01f8d7b00b236ac06d804f045e115c04f855d1b5d036601f8d7b195a34ec1f48d9f1b162484a7f40cf80a24ae467d802f007e35ec02c8dab01b6013c3bc924b292a458469d8d8b1b5e14842d8822d08aa03e4446888b100222744d787cd028e016c6d380431aa636d46b481c929b9016602880591b5e033c69d877922364ae401294e70339033e02c8daf00a206bca4a911b25720094a73819480b3014495c80dc807f014401f846301c2362c0678d3b02a2352c1d3821d047636d46a980591b5e016c46087fd028e4ae467d405982a201446568059111204ca067c03f01c2362c02880d9042a33ec0808daf12a632c410e823b1a56033c6a9410180a2036410a80dc81b300fc0708d8b00b236bc2d680d880b305544a983a7043a08ec6da80591aa50386120814281b300fc29080d901f211646da83a70252038207cc04f0ab90386028844b01f103662ab803f08c6036467d8521195a2234400889d00b636d41d386e10252040402e844b028e369c6a983f90c0a52c4a5b849881b31484077804f029e24bc1d380471b1636d410e823b1aa601646d780a188b219cc02d403f814200fc06c852101c234ec6d58daf0b621154080cdaf00a2013c2e785cd0aba221442c843101f3369c7988db2810f021c53240e19b5e03e406ec51319f503660508d3b01b2335c06e8101034634aa06ec051026d036606c8cb9010e29946cf40d980a2085405081370136539201fc0a11a76052c6c58dab00a232b40aa8465007e36d406e8755026500fe0aa80d900a2013c2e885cf0462115c09e8d530476011c07080e719ae32e401f802d273e020404f87b301e204ca09ec23100a200c404f8cb1042a34ac67d80cf8b6a051a050c14b1b1601440678daf08ca1d0c050813d1b6a2a7411d8d532546016601885cd0b96016404f8ce510b5033e07581510296362c6d5804f0ba2173422a81c1137e011c6b4821d048608ec0218db51aa6016c01888bf118a227402f88050c46033c1018cb919ae0a4499541c188aa054402885cf0b9a119c22d8db51b4e016ca6a88be829701446568241039505264948db280a301441a98d9e8287118c077803481eb189c6da405180a236bc07a8cfb028614546d141439b16050c6b48223067a17442e68205100e)))) (q (q (ReplayFast.packedGroup 6 0x1b8c1788b6d04ae05fa15ac041005e200a14cccbb055d0a3e272801f04b65a54105866f232a09ec2bb428d9c5a1b0c71542738d82417a134c79d2a321f8a122c2f92d39090e34e82b2848333fc20f42298cc21e1a111ceb11ebe14547ae41e58752398a0bdd34f057900ce12b8229075e034c98e8707031a0bfc17b870f2b024e940f280e5035e4a646639167014a00a4111957d13724dbca9c869704820dcc0ae8d0d21aa5324a2186110b8a153c20f85c70f4e101480f83e108425b4c058810f00663bc4485890d0fee212c0d683f102f62c1c37781230b0e31620bdced70d860b3c09d8a131fc205ec7fb4241844655f434b936f137208a49d28257075e0bfc06980a50052459c66382f725321bfc98e87070e1e560407281af0472153c3b7861927ca1014210824103760c34019c10f1de24cc4482890d0f7a212c0198b0716b242dc6534033806632042c38c2c80674dd42c4803316410906ac091c2847317149c742238452459c6639581044606ec8e1422384ae08a41d782f7263a08cc06986ff0e0e1c3c07281bf0b8a1dbc111823f051a04f2119c15d0bc908a60c180d283cb034c0c1931881a7079410282572d22034c3b587b10b8a3b420f2c20504ae5a4406987b103ca1dfc9fb8285296a08a412b83af04662bcc3b489b711d205d40bc841302ba06bc0b282052d2237bc06991c5021e11bc20080290a0e07a421b838d2a2a38dc4f58d63120a16243de8b2126ea305a0f2c2572d2208cc0f285c9040a08e20f2c1e5263a060452b41e584ae0a149fb90631bde09040f2810f04660a2c33f80d30aaa3e3488181bd037624e412187170fe22494710803307c64562121cb490b0e2caa0f2c25727ee37bc1208233040a034c20981bb03ca418c1429103037a06ec49c8f8d035e05940c095112da6090c71b8d6284870eec7714241840a095cb48823981a61ec2119c2571bde5a4411485c71cdd08b639e90d284533b4412b93f7050a1dfca5a83af06724e6c0cf4223847e1dfc47a84c081a3407c53e80d0843f05d44a2839084131de495c819e840b095c0698def0f4e25720f2c119033905660ac963e8037006c7d741df96be2fdc629842f1955070e11281c313750776221968c82ab0774484915702aa31a20eec8af117221b464f912318590706080849e82bf11bc474415b897e4d220aad2330e05052e2b883cb250e0be438541498ee61ccc48c4147adf63cd20a1ccc718b504f652c8f210c7e23a2099c61b1efd04a67d68f0b0a4a3ea2093c6172b121842082c57117350406281840480a702bc02940f98efa270a07bc777210d03d63be87aa81e7009c0f240f18b7608e2073c3c9065503863c0827281bb1c2425340d98466350a06bc77b110d034e3bf914281a3112c4ab40cf84aa0822064c683184d028629a8056813f0354707409ba0ca41a2042c0e71ac1020e132863c81031d7428f407f9dce1464823405d82ea00a202dc47b191101666248c77223e2fa2029c69d009a3d3c9374051860e2a7a027c6f906d1012603e8183050900fe2e38fb48067161c2c98c8080631b044fa4003800633ec01885131b5d00c60188cd70066368c02e8463195a027c45b85c31a7500c602e803f1a2e00c40018cfb01e6012465c80410b9e174404087b70fae027c69d8fa5285d01260198da300ba1284231841f013e34ec52c88b0800700cc6d1805d08c617442e5804900a2000c65c84a101d20324a73841f1aa60094af2876103ba4d6c0704003800600cc6d1804900ba013c6da844d1b4e0fe4a5c8db2809f0144024815b0066368c02e84630ba2172c027804701c208fc06c8806809f016c02e400380a2012401880331b460174231803f1a2e01040278053100a000c6bd80d30f92227402c8db501c2016e076807e80b301444ee40038092056c0198da300ba118c01f8d170b9a000c07788cf137e08ec02c405380a20124018803f1a2e010402785cd0b9622fc3dc80d101a634ec6bd874301e901460198da30092056c02e821d119e35ec116822f044e362c6da8d530bda17fa024cdaf00a2012465c4051807e345c0c6818700a634ea024c05d0066368c04d80491aa6014411e80ce80a3026c0248d5301ba00cc6d1803f1a2e32b42e885cd1b16020c0288db526be17b401383fd07f239e4b5d87e91b4e1c2c082844b010a182442d8d69101653c2028c0d70062013c050805b0b5a22fc0288d3a810700c40198da3007e345c02085d10b9e009407880fb26be34ac6da80830f76016a06ec05d0066368c656821d019e362c118822d044636d46bd8d6926be009430340cf82b24e6c07d94d7033501260198da300ba118c0248227045235ec6c580ef125d012606785ad1a7606040248d2a819f035c02780cf1b6a11640508d8b29d600c40198da300ba118c01f8d170082013c3e689a9018e24bc6bd40cf806201740198da3007e345c02085d10b9e17340678d8b01ba34ec07681570302400c6958d6901ee020c3e7821e81bb027c02e40cf80ba1f6403f40498066368c02e8463007e345c65681a11a76069c6d98cd70b7a22da018c0331b4601740178cfb0062354c0168cb9019203a425085cd062a118c5bd841f00924232064c0e908c6056c5bd804680bb0374067805d1a76367c5c08d7b019236bc0198da31b6603e4656810119f60fa46c585b70bb9) (ReplayFast.packedGroup 6 0x1dac03d409585ee1f6c9f383ab0a060252025d33d069601ea020ccc7006a012c3d2877d0ed23f3c81795850002010405f88fd07bd02fe3af87af0efa1d4c05f891d01fb420c2a39040817f0e1c3be899320ee294c1a78bb6811740f42d5903e8083331c3d7803500961da47e7958500020e1c0bb804111663f62020c7530efa1d7c46487af0f4a1dac1c880f909fa29c46ae910515963b8a01ac04b0f5e1e943b58769006a01040bc8fcf075a1ad4a9f406388ae116478740419a1a49143688c7100fa054c03184830ae615d421e8390806b012c3d2877d0ea61d7c3b48035119220bc66380011a1a010403e96f521050106282902f0af900d602587690cea331c04580011a1a012c3d2877d0ea61d7c3b5876907b640f4821903f08aa03f480280db045e00d41808af30dea318c7968041028254fc36086b3229246847f6903b0bfa0c543144035803e410c802822f207a036c81f84551a1a286c36086912a7e0a1c0f186b3017e08cc2f790d3006a392c6998ee10e92198a07eccc70f4a0f6c000876b207e022c6868a1b0efa1b4436c892f0cfa3b842e98e7527a2145481c408b81fa095404540fd998e012c3b48fcf248a054c686807d00021e943be87530ebe232407e83db210503f633d8669054a420a045c77d06022bcc281849e80971ebc3b5804b0f4a40ac1c8404b8382286c36b877d0d9e046433e804b0f5e1e943af8bb703a609bc07e808b29c21c4418083dd1d06041c081906a84df09bc27440fda056286c07e84e884df331c27e9291000103f60e984fd25220c0407e81070329070602586e30efa1d4c3af876b0ed20e140dc80e903822edc07c84fd069a47fc88285f11f820a120e0c04b037203b43d787a50ed60e4208cc04b0f5e1e943af876b08fe120c24284e901da286c2eb807b87ea0e42025c75f0ea61ebc3d2876b08ba03e42d28cc70ed601e43d884630be201ec3b4804b296a3d54b43802302320004771404b8dae1b8c201846308ba1b8c3a9875f04de1df480e969f00960702137c07900f60e3403a819104de062c27283411b9607541a882ae88070a1c12a84e4865f1d2c17792e32af2388c87c42b9a66a55e49714037870600dc1e492e2843f100c282821e806f0e0c2dc832f070207a40f7869105de16f486085691b0a2094abc8741281a0db401b891105722b522dec3830b720cbc52583810f4a1d0434882ef0e4a1dbc1c886430dbe2504a02818d281a4b741ef45b987060f244a145b585f24faa067c2f9019d16c646592370ec504262dd84e481f7066c0cf810901f516b636886d9130115761058efa8a9f0f741ef958b108e082c1b68769037207ac0ee454b83d229aa206c40d0d5a157c2cb910102ca139401183f908da56a427e91950e9a152c2a7811b025615742d695748abb17240d78f8b0f2110363d78cc70efa13f41fc93f1085e197c2cb9101081a00048ca847102ca11b4389855d09ca008cad4874d12c257bc064812b0f0a456447990bd0b6248e43788b328b6313642d6c75b091d1576663874d179a2ce46019239106e2404457890d0f5e25846298c4f2c4e1bb48ab840b0bbe2b5cad38c508a7b331c2cd873f0f6213f495b847f282e1a3c0c181bf271e435480484af02a21f742a8908f0edd14e60ba8b6c8a6f1ccc97d4045808a01042954359926258041ac83e920090a2e68d828a8a6b121424186d28a63286c86a45259a1e44aa28fc67b0cde121424196950bae29fc282870a8a0f1c1c3ac90f089c713d438d80f6875f166c1d744c185ce07fc355912c894f06d420241338e5e04ca250d4d31db112762e686a710e911a629d84692bb50d4e1a98f9889370ed40b78a868933186c694447b83620dec1f6446da7e6165c234c40d07e9119613a96c1041a3572229c4e3079d0ff61fe8fb70a263afa025c023003a23240254451990a2fdc57c8a5d18a5113e76092371c11112e0f589e10dfe4e82223c2450f2e235c12f8028886b1c7c928443182de2a4a217c9f707f110ae09a813700ee00940118213024d103638782f9020e1702202c2e709f605bc97587f3215108261048cd887fb143c28c8ec287f357bc3d7859727e24fcc3bc94950d7e467a1fac74d0de90f8e811879d20410ebe3a295a901e90e9e1e4837f06d340c434e80af0a2226444814365ac6233321afc3f7168d0d661b983b307ca24c21abc6bd22650d4e73f81a51e4d0aae39e8614846b08d4155432b8a621a6a15ac047071a111418182b4801300243dc43258d824dda18cc72506321c2a185c63500f201d435d9109127210d41068028860f06241c842f58ed2480a01ec03d1f2503ee07d832c857b27dc4b84261921244da10fc485005101960328ba90f4e1e8c5ce858f174d01966638ba700ca16245ca406580ca05942aa82d916d501962aa8b6b00ca2e7438b93f3170a2e343568731076e5cc4673868b174a4b3c5bc406580ca16145ca406580ca2dac2d4878902f216446038b7880cb01942c88b7880cb16a43c48585172a019460341fb8efe1a6c17883af21fa262c0ea817503f903ce079817f8716045c52b40f383f60e240bf864517c21e9417887af00f601cc079927f14ae060410f41fb85e21c943bf82f50e7e07ec1308bb70e1613fc491877f02ea0af217ac7a5085605fc9e38390857b121c597417f85e205fc3b590f082ff)) (q (ReplayFast.packedGroup 6 0x274428981468083144c7454005998e01ec03e875f0efa151c3a9837105f60be438782df067a1dac01a860107661da49b8889714fe03f43d8857d0cc257bc2df85bb02ca34cc00281b9242a57742228e4501963344138895100823dcc02f8f391d1d017e112822b1ce2069478c4041998e1ec418b85a900be1f1c43987d50436377402080630c3613646e2810e80c7331c26b859303bd0106663831700be231408793330c4e455c6e28907078e0c4c5e74005998e225c3d883170b7616fc2d4825305220b7c03a80c705aa110414494b50bb601040028f9700c6416a020c0412bd5001678d8d3300be1f1c3dc88c50faa201404180950c4e0264875809d000a124c1008fe4813338542fe8e1a812b387c10d901a810734cc78d87c70faa2074041828d0436416a041ccc71e3634cc02f88c50c4e1b0c82b8ad12ece13d4780851b1dd501f603d83850ebe1d4c3be80350c020cec1aa80f1015201f43ce808280fb01ec1a88385006a0cec3af875306961df41aa85030ed61804282849f00fa0f2c0c285750132075203ec07b06a20e1401a833b0ebe1d4c1a586f50ed21df41aa85030ed618040788075087601d4a0a927101520dcc03581970af6007c03e80ed01be19bc04a953f1c6e352456340f18ebe1df41aa85030ea60d2c37a8351070e1dac3b481b901e206140df85c700d61e9c2df941508960f7cadb81dc81e3140c282849f01e215c4035852d032d03c63b585030a0a127c3be806b03aa09f40cb8575013309ac3cd82bb020d01ee3af87530efa180403d80f10e1e141424f8111013201aa088c75f0ea601ec01a80f10a0a127c3be84fd185e1c3c50d876b0c02057408883cb0aea15c408c92151f3d04e677484951bed04661ee879b07b209ac0ea82b7020d04460ae813900ee1df407884fd185e1d7c3a9807b1a1a1dac300876902060f741ec87a70f4a1e74148894f1cc230ac72e9271203e029c15b947308763c6c760822f269e37e46f3881c82071e5428e40f18ed61d7c3a9877d0ed22bcc081815302ba34340788dc714361df430080e907ba1e7406081078aca144c7624103806a1da43af87531a1a1dac3be8af301e24db430090c71ba201ec50d89ad29920e34922821d020615f4464818b0796061424f81111a665a7c90a84eb1c8a3794103901f07b21f2cb048cd10fae206c10d8dd71bba1b0c16841038cde407491296d30322062c1ec851c81fb1df41298a7f04ce0afa07cc2f909c903c603d877d29e6105ca5f88c9215d03a6776850f0a263ba2072ccb52d3d02662f294c903a902560cb857b2d16022e33796d28107140c3be814b0ade09a42df819680d7140c282849f0796087c2728029014a065c04c85bf1239019e03382fd073a0ec4241848505fe00a2024ccc71b61010611782211fe100d603580490f4e00d40ae919311660a1201accc7008256a43af87530efa180402487a700d60f9c00080350ed61da43748ee329e6343422d907b24d2331c3b58373185e331456c8c5f167655b462e4041998e1d7c024877d0a8e166c3ce87530c021e9c03583e7000200d43b58769020615c4579808302ba060ca88919321aa466403a8a1b067a0d34b2084410e92392c81e8f970081020e0cf934f2e7501ee3be85031fbd0126663875f0ea61df430080350f6201ac1f3876b00924fcc0ce819901ca16fc0ae85c714a619b42bc857b282a139438786670cf607542a78287046e532428f91268093331c01a87b100d60f9c000877d0ebe012403a8d0d08da30bc03d80830ae248541aa973a810701d427288471a2101ee2df84e5108e0f7c820404980d601240ac819f198e00d43d883e700021df43b5807b15e615c42e480e903720f74820407b998e1dac1f380010efa1c3c3af87690ea62324245934f02ee01ec2eb8b272e7501ee6c880a9037101ae66383e7006a1df43a9875f0ed208f404a88c900d61ec40bb807b039a52d486394bf0bae139434b8387082216fc2f99407008d01ee663809500d61d4c3be875f11920f9c000876b0ed22bcc37a85030ae24e6c4bb808321020f7c9b88443198e1dac01a823d00d61ec404a877d15e615c43a9875f11924e6c3b483e700021bd4281897701060e1c0459081079601ec2e3846f13c21e4c7c6407b998e1dac01a823d00d61ec404a877d15e615c43a9875f11924e6c3b483e70002020c1c3808b0b9214442318f2100f5022e02388e92a521722041c3dd207e144c770406b8ea61df43af809511924e6c663809502ee1e9c3a9877d0ebe23240b283e7000200d43b5876901f215c42b9879d0b361e6457982df296a52fc1a68265010601ac42e9641018a03c41248749079e1ddc1cd883501162b6457381ab155103e6663875f0ed602543d383e700021df43a984e512ee073437a8c2f13c203e486a949b1dc503e60cf80a9242a2c2a04ac0350ea61d7c04a80fd01f21664081c19902ba230a07ec77d0f8a4e6a07cccc70f6216fc0cc407b998e0f9c000876b00f50256663857b0af2087c0e4850527361c3ca0a83e700021dac4f0807b9f1a3b8a025d5810f3a4c62020d03d208640fc7128fdb1fda3aa40e14035998e010401a87af0f4a1df43af876b267a012c04a800101fa1d7c3b587a50f5e1b4436c804b267a1df42d6807b069e175c07c8483054d03e699e973a817f10cc07c407b8ebe) (q (ReplayFast.packedGroup 6 0xa0c5e28bb50d5a1ccc19e80e5079e0a5c5e086832af62424456873d05c2163c2c48bbb17720fe437384f5000257dc3928619046a155c72d42e185062f1407282ad8d061c5ca04429781ca1ebc145c58f17750a0e3d38bbb0b1e039211ac0050edd079e23f842f087d078632081e726c5077634882f10a72104c12b931d07821dfc39292f90fb64b7c0c3893f2bae0a2a09dc0a10562459a077c5e9034a1ebc2c78c78817f0b84ad840a9806e11b200ec025003a04b46bc40638b8630942c982b680bf10e472b401592360c1a002c75f0ea600140ee801500c61dac1e4805f0f3a166c07780a9030e0d92054c01503ba1dac3af8753000a018c02f87a50b3603bc05784e701524d3c3cc879d07920e0c11a876907120e2c3be81990ae215cc5798b5705e6078409d405f87920e4402f8bb7033e066417980a9079602fc49341dd80c6001414187a507120e2ca8f83c909ca07749d3825503d2569486d8297033602148c44297830e43a400797148507005403180050ea61dac1e495a901ea0e4211ac77d0a8d03ee1e0958080bf1df419387c5065a13f41c8401580be00141c4838b01f60ecc00a85bb03bb13949d381e926de436c4eb857a802b03ec002876900be1dac3af875300c60e0c3be842f18c61e9c1c4838b0b9208d4077934f0152029400a80270a060784565813b93a2144c09d40158f4e172411a83b3085e1df400a857106c9057e3be8865002903ee002805f0ed61d7c3a9806307061df42178c630f4e057c2e4823501de4d3c07d415f8b76057c193832913ae4dbc2bd415f8b7656a427283c90213007c01185ae81f714740c5973a81df1df463580fb064e0c642b8819680bf1dac3a9800500c60e0c21787af0f4e0e243be805f05ba449c07785c9046a58441e480fa80bf0014323815f000a0e2c48a87690ec21dac3af875300c60e0c3be842f18c6042414182b10d7613942dd81dd0a062b2c02f410982be00143b5875300c610bc3d382970212172214bc383046a58443be83c901f613745ab42358efa0f744e383bf052d057e00282d50ebe1d4c1c1877d085e318c03187af004e007cad28015046a0aa4156815f16ae099c0cd85711f3d057e2b78575185501ae27486c880c70c6c3a9800500d61bcc23f81ed2bf615d42b7850509fa12143be838b07061d7c4d6815f234241f4185951f07b2018a0afc5c707121dac3b4815e86371d4c002806b0de6087c2b784852d1619bc33d866707160e0c3b488b3232640aca8f902f08da5c541ec8f29205901ae002806b06360e2c459919307124e9c0f48a6b0a96063c142454b879206722a2c4b10a8a272218dc00500d60e2c1c493a70b7e152c2bd406b800a0e2c3a9806b0b7e1392035c77d1166464c1e48285065201ac18d42b58ade1bca09dd057201a3cd47f380db02760ad2228ccc708a117be6638d7682ab331c0aa45eb998e270202dccc700b5016666380588bd3331cbb345e5998e217a000ccc70001023e663808e8bbb331c66045db998e32f22ecccc70bb10d6e663835a8ba3331c72745cf998e3a922e1ccc71dbd170666396888b7b331cb3643c7998e0f1a2dcccc71f1d16b66638f06800f331c0034565998e402a2a7ccc7204914d666387648947331c251452d998e5c6228dccc72e1513ae66396d889d3331cb1344d7998e585a24fccc72385122e663921888df331c8df446d998e1ec2231ccc7191d116e6638a4c88b3331c5244457998e2a4222accc71949112e66389a4888b331c4d04443998e27fa21eccc7175510ce6638b6e8807331c5cc43f5998e2e421edccc715c10ec66638af6875b331c55643ab998e2b721cdccc714590e366638bcc870f331c61c4385998e2ce21b8ccc719310d566638c7686a3331c533434f998e298a1a6ccc717a90d2e6638b188683331c4e9433b998e273a18accc717bd0c4e6638c808603331c5af42fd998e2e8217cccc7169d0aee6638c94856f331c64e42a7998e2ada152ccc717110a366638bb284fb331c5f4426f998e317a135ccc7184509966638c48847b331c5754237998e3142119ccc715ad08be6638afa8457331c634421d998e31ba10dccc717f1082e6638ca8840f331c63641e3998e2eba0efccc7194507566638c5283a7331c57c41c9998e31520e1ccc7195507066638bf68373331c61f41a5998e32220bbccc7190905766638ca682b3331c54a414b998e2c220a3ccc716c505066638b3e8273331c5a44119998e2d6a088ccc71805041e6638c308207331c56740fd998e3062078ccc716fd03b66638b2a81cb331c5e140cb998e30b2063ccc713f502766638c7c8133331c5784095998e313a041ccc7185101f66638b5480f7331c6334035998e2fba002c005078600d2002c0350efa1d4c3af807b070e0e1403e800509ca007c9d38af30dea30bc13d820b00c6061491b8f9e80c703147b440058ebe1df42a3807d0ea600d430080050322062c08140058ebe1df42a3807d00f60e1c3a9876b006a1804002834d15e61414281856f0ae201ac24f8197041607242df80e521aa464c48e902b00ea35345408e7b1ece49c480b85130b5604e461040058ebe1df42a3807d00f600d43a9837105f20bec03180fd0d7a0012031c75f0ea61df43b580350c0201ec03e854706e21c3c031877d030a16fc2be85350d99018e0cb923700bf) (ReplayFast.packedGroup 6 0x5720efc1c10d5a081c398878b120a426c3c4802103c60a44a5280bb07be0c0486888ec80c31e24010806103c5034e855830080430cf410381df03861e9c1b88021038210bc069915e80430cf40ef81c30f4e081c091802107aa0aa41b881b503cd0aa6b5e9161260d079e19e8f0b26220c041ba85311e4d008619e81e703be070c19e820702460082061c3c30551008635c81d30e761e9c0ea842b017610fc72880c501860084093443f8f3a167c726923700cd077e19e843f0382077c62b443f840e10fc3c4833d140a4ac40bb816509ea1ce43c681d4887f081c1808435a60a20a462b41df960e081c0ea8829069207e443e81230e7213d46ec831b0a5605740ef84212eb910be0b781770f4e0dc421786bd12da1742069c0d3110510be583820703ce46343d381df109e0dc2208d3150b6100262268008877750b484691048213132c25c8df511dd009e0138108876f06d413e4369876a0f3a1b2c4d1099604421abcb07023a2072199c00f046d0cb62f783b500190ca63a5860e828b06ec0a2417d82fa26aa183c181060d097e3ce907482bf096c12f815e85b7003cb9f424783f2049a0fec27d06aa297411e41fb8dfa15da0f4c723046a18e423641c791fe243484f413bac0a0f541ab9511242a286c1ac409f84ae1dfc34d81fb03d207f2036c54f0b1616445a0400f813e003c036846c81b30bc4b08813b0fa101b612380d900da0774036824705e2027c00780d90efe0ecc16d95c1256230cc34888fd05ae49d40e342db80da091c178809f0fa1071e0e38af312e50ac602b849e855b0b6c51f42a9a6fe00ca04fc09f048f01b402b800f01b2127a099c0a1015e3282069c7f925e5027e007806d076603644b280198142127a007c7a700da003c02b800f01b20eec2c987f0801f1ebc03683b3003254540078055013e0ecc0368a57071247a406c8055256205c40ba877f0e4a05fc4d687af0b1224fc07782ad0b26453c27a8b750d42265a04fc06d0766545495895c102fe1e0c06c818711e2034c2c482c9056204ca007c00f0032036403683b323d254549588175013d003e03683b30032545495895c102fe1ebc3c180d9030e091c194805511e2275c2c4800f059204ce16a82a901de24e42c9914f182a04cc6094247876601b417883332a2a4ac40ba80d9013f24fc2d34019876601b40bf82f10e4a03643bf809f00320cb4123924724ee21bc0ba874107064b7c2da89450b4d0cb60b8959e848f095c036409f85e2027c3e842098c7e104477f409fa5f2060498e401980da0bc43d7878301b21dfc1d98b6d11e214e402a87d10b120e045cd838325f24b7c0778593229e061c27991c5127e304c56489e30dce0b2cb8e80d312e21cc448489072a7a3b746f88019115e21f469c89552346027a070c1b1023e06a206cc06d07660f9a055c58f164501b61db80ab00da01be2c78e5880db082403680e1076e0ecc1c4838b07061ebc19683f70d3a02bc27883690a220accb2a84b12d924e7408a806f26ee50b423380d92c8508661fb869d015e00444c1420981c20ecc52580ab076e0cb41fb869d015e00444c889830b8e240a072c3811a1102ae1b287af06ca01b407083b707660cb434883f7015e597c946936d0022264404d84db1afa50b44e484e5004a03942d282090c6e086426d84e1125623340558047122e091a15ec77d07020af21b2c06d01c211b432383b7065b164c006406d8f4a1e9c03683b70b1e2f9a06ec501009a0372036c7a7076e01b4006832d097e163c9468e5880db0cb41db87a700d90cb638b83b70b260034070868307660cb41e795af11aa215c2c78365015e1a741fb942b20e61e9c0eb84af2dc22f8a1b2c69d015e0fdc360937705661e9c9bc432d8d3a02bc4c8877b0e4a1af44a38115139a0672070c3b707761624070432789ea1cc421a431b8b96138a18ccf2d0f3a3cba185c2d70d6e1d3ca9f42e19f463a0cb9d81a3233e3d8a156c59306d21b9a14bc6b90ed257d2145d6131d6d0a0e3af854683cf081c58381d303aa134c0ae40e181c22c4a072c9f70fca1692006c00d052e2f02006c0e50e2e0a0c5e281e70dce2ed439886a10d0650242c48bb9001a2d941458503055a1364ac5843f03ce1b9c1418bc501ca1c5c39886a10d0650241d9858917721df40068b65070225c41ef93bc855b1c1437e86e705062f14919890710fa03942c48bb9169629042ab861904690a2e072858917721df40068b651736039438b8283178a079c37387310d421a0c17041e785062f14072800d16ca163c2c48bbb177246544fb8b0d2e3a24143de81e71ffd0036072828b067a2ed415684d905062f148ab89091172241c072858917720fe4373842d001a44aa170c43f28110ab65da830b01ca0ab4586871906322f0419e8be505c20a0c5e286ad0e661dc418d86e724665024482864b09ea238218dc0e50e320a0c5e286ad0e66330c3c5864f0d0e24245de886b0c5a5afc862867486330a0c5e2926701c90ab61858283178a2ed4356873301ca0c641568bc086330c2c1708283178a2ed435680e5219624143de920127962ef2185c0e5076616245dc858f1776000439e872505062f140728733176a16245dc877d0e2e0b8435d833d0ee20fe437384f52466241c4b18bbd0b96238c16f870b0a06049c10684e507960f742df836485c3))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9c0108135026e01e40388025087613bc0ee4171a5fe4ae40cc92ff02021e7403a87a700424584a4a919f02e2150482f81dd807a22a459882652e2e2e0a0b8d2ff0202586ca4a916125721e7435294c3211e3b8c1fe83e51db50406b3e80750f4e0ac203ac7a70e761c9417883c12a3e259403a825d0b3e1e8203ad51f0e7623d439292ff0f4e0a443bf879d020226b4792844f020206fc45993c700ea037c73e81a71ec205d40b8818119c21da42a2849e83ab132c25d41d3804244fc00783750ac900ce1e180328387547c0ee40158302005206cc0d900ad0706b0881e482ff0ed4836408f84b6023a0aec00f1d8d056e0079158813f0efc04f4159857233f2068c55701a1049e00785ac820f003c26a401d8e9a007202fc4ff00bd03ee0bc80fa82030f040bf40db801e2e7a069c4830201032687d848e811f007cb4a4055acc60d52010c0550b1e008202ac0c9160e023c0ae80210e2e16244f980548193036c064808f02ba00840698b47133a015602a8bdc81b70324047815d00420bbc1c185890042003c8bc89050f7a48042868c7a8193056404780210b123162047c55502ba05640478bd30e62036c1e780210e2e1e3c00789050f7a164c3c28bc10c9e4a34b748bcb097e5d7a047c127020e023c0ae80db02b2008438b800f133a45e416c890502ca1ef42c9878524020324adb8aab159a0fdc57740c98c9e1df4010815b0c8e03243a092d882b72cdc5948b5902b64a32093c15d01b60564047802115b6164c373896d09e20702083cb0702ba008438b89f30042003c40c9587162e1a2c3438bc107ee2fb206dc15d01b6070c2fb890521361ef4083812700424b9c59b800f24020fdc6264127820e049c0ae80db038600842fb8909102a0934357829102b21c5c05d82a303f20e3c1ef802113e60b64583816504f642ba083c12702ba036c1c781c3004217dc482909b25ce242440a824d0d5e0a441ef81d301760a8c0fc859316524dcc08341d38042164c60041c381b605740ac8021126e164c34386e718ca0fdc0e0c3b91679036e09380210b26023c14880db0aaa4a345d88bca82ef0e0c197415d821e023a0acc08f021e0084007808f0e2e10342c48159120a426c3de8785240201548a7865118f62f7453b835e82b3103461e40558042023c02a914e824f1e9c047410780421c5c2c98b7d13e6036e2aa8bc081a71624010408f811e00842c48c750b26308423f877d08da1e6c3ce84df09c9023e010858918ea164c610847f01a62f9c0838c9b01b6023c64941078f1211b206dd36d080e1cf401096a30d72432430783350c3232340078d5e811f00842c48c750b26308438b85cd011e326cb518c5d188e13d421687350d52003c3268b0710fe2d344a790c315d1023e010859318421cbc353808f0d321a1c5a683f71919023e353872f00421c5c2c48c75011e308423f80d32e622f9a069c1790739023e2c9802080c31a74830913b095d0086010837100c20d6a010c7a7038601840bb81d522c624148a8960d004201840bb80d30382075423b87a70386458c4829151020a0c04486884b120e20a4484886b0d5a023c148845702b2059498481e30e660dd48f292fb034e068425d84bd07e2112411080db06ad041639f88f50aa613cca3040d38f4e070c030817702de4ba444981d4811f0184228806102ee161c02a810680cf0ed491d406180ce0184010859708d9019e030802100ce0fe42364067804244040bc8165004227dc18080610386075435681c105c600047eb4061824e00842cd84fd00c249cc083406189121742010c06102ca081c0ea80210386019c7ad817680cf019c0bc8060804300840f192ff00cf07040ea820700c2059401081e300ce074c04781771f1213ec23b958b138a057444a87350f1a070c35e83d704a60a82047c06703a607040ea808f06e21e9c3be820700c2059401081e303861cc435689f10602572408284e4811f07540e085a9036a11b4103806102ca00840f183d720f600142b887e506024c3441b883911721fdc0d4811b06ce3de4853815c80cf07040ea820700c2059401081e303be02ec358824d03861d1c541817700ce0dc40da90cd263e1fd404788150fca034c15185030d72091a033c1d503be1e9c0e1406180c2070c03381278f4e0dc2033c0610386019c0ae812706020754103842d0e6a00840f184f50ab21c7c88c887b25fe50440e0412780ce16040bb80610386034e103802103c61f942ac84f305de1c940ae87470ef607542928ded03f218641c1823512960db2033c0d30602081c2ac8061038616040bb802103c61ae403381c1036a1d1c3bd81d5000a049c0e983d7048a0d9c3938bdb0f2e5094abc94051b29019e1e98066824f06d4a528837107221ac3e0921b0b665c8c08340d380c2070c2c081770042078c35c81b50b521d1c3f283830fbe35b428181d3038209340ea812701761ac40fc820f0546087c40b87f7232206b490d811b020e4394134941480c3075401081e3040e01840ef81d301a607e41088c0902b9034e03081c10d5a081c398878b120a034c10386ad0e621e2c482915100c20704483887d2136077c0e981e7055227140bb877d0042078c215c2ef0e822e6c1c184f3214a0db2154c02103c6081c32e8a7706020bbc27a852b023622420f3c02103c6081c210842d20fe) (ReplayFast.packedGroup 6 0x134a26ac1b504663fcc1fb838489a7253c32786490ca2075426984b7066a59a435c851a89a7219c84d8a7707ee0eb20eac64f0c92194416580bb255e5bf40ea4493854a0bf40da8493129e0a9c4078ff30a6a0fdc0a544938b1a03c2243c7a703c6001c243849304ca0d5413e81fd112641ec44c84b912024f7c17c4493892616040dc4493836a001c2c08315093e124c83d83a107b60e0c177880f0d02143404e4493800e0c540da84b909260e8225cc59f0ef61f8c29f44938ef61af41eb801c890f0bf42c0840287430e841ed890f027111c64fb808917c110de26287b88473132c351886b115a12dc93597008127024c2898f3d1d26069c7b540939c7a3aac0d38eb28123024ca99809106a5037e21b926281ab1d8c06f8f68805b00b406a8493299e1f5441640df81be055e0df8157047245da1ffc00f19cd0656050800703cd0286050916702f20ffa050c179032a02841ffc1df093d0e7604383d505460e748814093812654ca0f5c1eb0c3d0b8611e80bb04c9070e912848700420ffc17040f3921222b447883c32a2a03cc04e83db2c46070a079c90522a2242445682f716da05941e1951501e6504c276864f08e25bac25f926f097103ce17b84f50e620f0c5b681650f1e1e344829151282611c423a811100ae03cc93744b9abee040a247c17907bd12062d28f9e88d31634006417381121e9c13c80070ef612041d7859b22025b3c0b9819f269e12143ae8468890b000458544818f4e09e4240432b8e4a0cac29d44818f4e127c00382190901120e9a781870a39120624f80af11b511b61d7800088cf1e740f344659c2253e4739445d8f7a129222bc7bd05b71c5c16d40dd840a1d82047c7ad079e253c006401d8ff6023c2cf848108fa013406e85d715e60072054c9f70151100675c89d9133503963be89f707920392185c77d0746091c18586f2841b0e9c1e48a4a80bb1dfc39e872511920bc438586bb221257d4200820d00b905ee7ba817b25b91146078837501d9113e09c837508050086b6a8020800f1b0400340618d8201820bec17d00410c2e1858020855b0ab401041c38386008201bc0370041112633a802080931b04024443f8d8218aa079c0f300410b061608020807f1b0401f442f8d8217aa208c9b900411036b4f802087c71b042f443d5936600821e9c6c11a890efe3608d3e875345f401043a399f200821d0c6c10bb90e7e36085da814f1b04053409b813600821cec87700410dde65a8020810b1b040424371a10a00821b7c6c11cdd0d9e3608c4086bf1b047a4435b9cea00821abc92b00410d4e5978020865f248c01043098d821702180cdcd00410bfeaa9802085eb245c01042e19c2e008216ec6c127250b5e360977c85a71b04a1e403980720082163c63300410ae641280208563558401042a9a7960082151c89700410a864d580208517156c0104283932a0082140d491004109a636084d684bb150c010424791fa0082122c6c126f1090e360930a844747c401042218be2008210fd1ff0041081e8d38020840b18b401041f78c7200820f3c6c108d90796318802083c71e9401041df8f5e00820eec6df0041074e36e802083831b5401041958da200820c1c6cf004105c635b802082a31acc010414f8d22008209dc68f004104be346802082031b0416e408785ae008203ac6e30041017e270802080971044b624019801e1e745854007800e05e41e1804a800f017c00c87a7000e01d435e80a080eb1e9c02b80af22ce0fdc9bb93790485017e1ea83c30f4e006439d802107524c6412b96112ad64a1417f967d010e1e8403a800702e204042cf8fe90276485c16982d5058e267c49a8c4300521194186805f0ed2054475d410182e2008400c87a726325844ab5967d0efe1cec04380750f42001c08081b5025e053c50d828321aa04ec90b828119a1053e39d87a1250a1c3c37f956b2c22095c1d487a70b3e04ec90b82d305aa0b1c49a8c430ede4234305830d03ee31fc0a8814f061105c600c87a72c2255acb3e808700ea139a097c101036a1cec00c93192c2255acb3e808700ea1e843d3802106ea2294097817106ca256a0b8d4f70306070499e8377204e16ac814412f9cde39847cc4101aad659f43d3802102020d545c98a33146e003c7ff837507c623e447f88a50ed21dac414884b036206cc821903f260a2b441f54101804200643d396112ad659f439d808700ea1e84003928505fe095c1d4810105fa0dd44cf95d50b3e139c09d85c11886409c6ae82f482031e9c0078fff0b1623fc5bb884b06ea0fac164813a810f1af40808087075a161455341018d7a1e9c11e800f0f324102043c6bd004206d42c08ab3114a0f6a03ac3a9250a0bfc46c401980ea0a449bb87a70032584402b939525fe1b6c043953d2616104c097937f07860d4c66881d305c1006604387a702f21e6c00c408780ea0a4498592ff082604bc3d3937f07861cec3bf931d16da424c3ce8c2b0dfe021c4b4819480eb0084165807481871d7429d407585221e9c080879d018604043ce829100ea3b0470483a3290a081203ad2ff05224ae403a9485125a0f0c0ca4075a5fe4ae4080879b0f3a01d43d3873b0efe00840b8839f04f20e8c1d081df03c607742a4908f044607941458f9083cb068c73e41e3a572078c22e836f032d078e82f919c83bf)) (q (ReplayFast.packedGroup 6 0x7661581790312045c242401980321e9c00e80218aaa0f7a00ec4e5003e008c09880710182576c03c85c9003204dc1b0933504b6211c0108271003a022c2bd402189ca096c011813700320f44aed95790b920d7499a8159033e0004010808500e900868038fa707d2408a00ed5a9031609c40458021045207eca9d84af26be142a00cd57909ca008c09881372bb6054c2e4828f003e01c406080792b523d5c00c827b24e6105c0744019855e45d44bb81cf21b20004820818b081a20cca9d4013807a1e9c068824301a200643d3803d001e078c341800700da3ffc47d88ff102a21ac456884b003a0b2cabf80132b5e5c7c0da81b1178e26f41258bd6803b001c3bd80db079e1eb435e83d720f6007400640db801e01b47ff88f3217a1dec9ef80db01ca1af41eb907b003a2fecb5c8c1081cb2b7c2658ad281b701b40078fff11e642f453b865d0cae4f7c47d886b0e320574164858f15be30ec37d89a280db001c3bd80db02161af41eb907b003a01b206dc0db0e2e21e206dc0ff1629034600c87a7007a078c00380db01ca034458a808f01ff075458740d181fe003c341811302160f5c4a794e3207a0ec44a794e307ae03fc83d880920ae0014813814d037e1d6c3918bdb009e042482d80d1164a10fc1648277046245cc74485f51c5506fe83d880904a60f5c35e873b0ef608d428f861904ce1b14605869f0d462cd2085c58f155103fe25f928d1fd103960f1803d0f4e006406d80e50c32003c7ff88ff109623cc85e88fb115a001c341873b01fe042c25f928d1b4a55fc1f78dbb036a41ec9b88809046a1c8c2c98c1e8217001cad786c9011e195c53b40ff81ca186438c80070d060b2c361808f24be0594085835f077e09cc9c482dd01fe065a085c0070596023c341871924be0594164800f02160844044880909fa06fa108c73b046a1bf43ce81bf82ca15e2085d565207a00140448eb90a164efc0c88723009e15f4742901c82130f5c83d894f1346001440494e30802142a072c00f1ffe23cc85e88fb115a001c341873b002603940478a770cae1b1436384bf05924a346dd83d720f6268c0028f7b1f6220244ec836a81cb004c0078fff11e642f447d88ad0d060394003808f14ee092432b86c50d8e12fc164928d181636ea072c013001e3ffc47990bd11f622b438c80070d061cec3bd808f24be29dc0b282490cae1b1436384bf05924a346dd86bd07ae00143ad8797057e03948818bff05a60b5c6af8969037e3654b4287670262383428a8fd481cb001c3bd808f14ee195c36284bf251a042c6dd40db83c600643d3803d001e1cec10880890b26036c0328723046a18643178b8701ca08e480840e595fe2c0c58081091609036e06d80e5047312fc946898d16ed039600388f3217a08e447d88ad0d061cecad786c50c3208d404786fd01ca42bc4a781650c7508e632b86a316ce29dc57f42118f4e00f427e859b24e608e2072c58f16ed00663d3803d03c61dec00c808906561dac3b380e5075e090a072c0970fca0bbc7fe92df0d1214bc60640198e4a1e9c01e800f03c6001c39d80e505c208d430c801916d208445df894f15690066170873b078a1c3c379950d036a078c170803d0f4e09fc0728725001e1cec3bd8d3504820efc1e488b700323e8a1e2c1e305c200f43d380e50e4a1cec3bd870b0a060904a7183bf07ee106c9b642e183c600f43d3824301cb2f8430c80e5097241ec17083b188ae234a072c3b10f3a03921d8c73b07620f2415e43b185de0e0c1b683c912ee4b7a13fc7250f4e00f40f1873b0ef606bc13f838305de2f8430c83b113ee294c9de836d0f3a25dc86c818f13150ec600784b920f60b8446e884b2e3e16e2170d3e10b7109fe3d381e3271200f412082438b1e3992120d28d0473163c108c59316ed00f63d3848703c6001c01e81f184fa0e340ea808e807b121c0f18493007a07c4231868104725a1410882f9048211c2108d68504de0f5c35e871b04ca1ddc17184990576094c99082112c7109061eb877b0fbe0b4c684423984ca1a8c11e82e10596183440887c321362374a5282f92b8611c20f8c2650d461cec3bd872307620224137823509ea186431782bb085a1cd447788b5117622f484488810f860be4215887f03f20f5c13f823c807b078c24384930e761dec11c81f10e4600f4085c6bd07ae147c8ea403d8e761c8c1d88089046a18bc9c6864129c606d43bd803d0f3a042c00288cb105e04c4529824324160f4c800410b800a0f1201ec73b0e460ec404482350c5e4e34a7181b50ef600f407c80050e761c8c04482350c7e1904317877b048217e4085403d919620bc0988a53048624f41cf803c8763166c07c89e683e3078c24384930472538c39d84e90762166cb428913088204442ec81f10465110626581d520ce040c2058098876306d41d885590b1a1b9a1e9c559070d0ec604494e304be1634088425f8996097c1e94239929e1104b3481b50e76111c26581d5075602642ac84f50d02149c2d983b11146228435c88ad0472426cb80865d14ee186423883ac83ab07544074447888206d41198ff3070a1f9423889b126d91106b3484d30882135440787230e7602241d582350ab213d430c862f1bda0ec2220c6950e46105439d877b0d7a0f5cb428727000a1104223850316a5134e4a784d50996) (q (ReplayFast.packedGroup 6 0xe001801f0016065498e400b803a007c00580f10e661e2400682ff01061e3c483802b0206024c18d86e68127094c0a78087050e07bc93a82ad126a024c10b83dd0545024e39282c7043e079449380928057002c07887330f1e241484d89071052242440a801d23e61efc260802a803f002c07880ed000609ac00f800d036a05fa015c1f90211007600180e88017000c3c481e700060074076833d04d6110c06381b5003e003419689490ca65bfc1fd81031082088c0db83ed01960de48ab86a70e5e241448589f121361fdc0b3816b14ee093c193908909f21edc005881b0fde0b4409280cd0359007e001826b0aaa160407e401d8006127c3c480a88007000c078801f03be00ac07680e501fa00642db801d17c100ae01586e70e62007c00681df00d71a8486f878a803f077c00180f10166007c076800301e202cc01586e72e3a241c43e890d10961cc4a8f84f512be59bc08180fd121222b443588150d42031c07988f100d6092c08840b3859602ca00fc00301e2007c059c8710205007e01586e72e3a2434425801f07de06cc350896b06f60de42d48443018e0a4406d80670aaa03f2033d71d120a454448488ad0e6213eca09878d0c9e57dc85695ae803f0c0c00180f100561b9cb8e890b0fee24148a88909115a205435087310b52110c06383b3003e545407e810301b613ec16580e128261e3432e864f053a0a7cafb95af044a02cc856402b80ce00ac076803d01fa04143c8890522a2426c9ef800d01a2036e3c481652121034601e80db01f9019e01580ed007a03f4082800301e21e44482909b27be21c4006402b800603c4015966f007a039407e402b800603c40ef802b001a00f407e80e32b1900ae3c483c101a2027a001c10500561b9c01e80fd067a000c865402b867a0414865890710524c14076811100ce03f4a8f81df001a038c1738d230055019e3c48cb708ee019c00641058d5a0442033c33d120e24144149151260a504cb9580ec8007000c37384fb120e20a4078873302221e340ef816500564c14076402b920a426c48488ad120e03c439983c9263a003417380e306364484aac808304924f52001c90522a2241c414890910d603c4399873f0abe041407692fb022211dc0018421097a069cb06400381e21ccc033800d0786241c41492fb023624143b9855109e65c840158002820b241408884f722a215ac078873308ee1e3408284a28213087c06540e387660e3c007832d01c60424078811f0d2e07d4b1590b50412032c1b181032d56245408b838b0661047e078957b121222b44578733071e1e2427480831efe57dc6dc82c90206075c1298285050e0f749a794348213003c07180f12af62414483873305ce0e3c19686190ec2020c2e5871b0636573437380fd01ff00f407440e3871e0cb4392800f07661e2496f838303ae07d4274808301c636e44a688aa81d31e240f340e5801a05bc97488930221038e30c861b085e05dc06540dbac1a0442015d151071e13dc22180c70eea03c4399802b02ca15b432c8149077a03b441e88f101061c6c47082e905d611e2015c0f10e66095c27b8775248e2db406d82df0e3e00ac780808312c6032a06dc58701d903460ba826313bd033e39e8234819304ec25640c5896212a4a168f870cce07ca05fc77b0d7a1fea053c46b0fd5024e3b7822d1b35022e33c825904aa25d2042c503005101ce1b2830880935c8c024406d867a004a034c26b19922dda024c1e3000e369403484fd075e166c7f485790e3e059402484d109960444341925e80d3078c0038da500d20c2438b806d09ea1934009406dacf61b9a034c1e309a2132c2c7811080933fa4171830900921c7cb814045851a100c1fa84ed01e100f62cb80188047144c05f401f87660f9c000401d821e1a8400c86190b2e00743428593003e13d4398878b1212241445788ad224628ec677809505920e7c2aa838d2112342c1c2401f8c320e1c51d88d511a2215c84591232d2601ec317848a803b1a8400c85970ad616a437387310f1624143de82db0c321a84398878b120e13d443e8045121222b445780c702221654520889b019618bc27480832dd633bc38d85df0bc21324266850f044e14a408f87ca80331e9c00c84e5004606ec00e83e7003e4a64a0282bd21f603e49f8910113ce157c0c0800112263b8a00fc4e5003a0f9c00f8001000a33da00fc01d07ce139482083dd07be1d04002855c803b0064272801f2d16008cad483b3030a06440c7941527e615e42bd94050cce077c2e38005007a0074a628419277d00f60de81e111d2048431f93be803b13a48e28e370dce171408780931a921a8439885172812044200cc0192bde00641fc812b09ca008c07c95a9232a13f43be872b171e24ec06482c480331e9c00e84e5003e00640628c2b091e3e7a00ec4e5003e006400e80c100e6038c2e481df0ece00f40538762807b0064272801d003e030407185c9000a1d442ae876703be1e9c8c38179007a01b41ac403da50e3df200ec01909ca30ac7cf8179003a211c036401d807a006427281cd12ee30ac0bc8f9f003a56a4000806d1616062476292b3019e09c40458069083a146469c403d803230ac0bc8f9f007a0e0c036c7a707b900f600c8c2b02f23e7c27287a707ba211c3a085b4803b139400f8071018200742b3800502c5) (ReplayFast.packedGroup 6 0x8e23b92af067e19441258cee80271e2424480450b0e13aa006c1392c1a0e12005c373085d001e1f187a707c6004c19e8007001600341e48023005601240478005052233dc52583d90062538c81e402b87c60034003806f001a0f8c003802b04f9008e00683e3000e003c13e80230057160418a402387c6001c006800f03e100361f18013067a001c00580230766003c006802b149633dc34e80af07ee013405f8031007e12aca169573005e16e41f2824d00b2075404a95bf066500fe00583e3000e292c67b8013067a013405f83d9271209141ac403180260cf4003804d017e0f64946805306ce00fc1ac402b80160e241b983e3000e008c007800d07661cec009833d0d3a02bc4c8802b04260a5c002802f8b720b2c6ad82bb0b020c4a015c77b0d7a00bcb2d402387c6004c173833d000e1dec00583c900460dcc3b4876b000a0e249ed81cb005600340218845108620a484d92f5254a05bc018404387d647bc164965b047900c639d877b02860f6c01886bd005f4cf4046402b86e6004c341802b06321c5c0d0970d12b100ae173802a8047002c1e4800b0e4a0f8c009833d000e008c06b92b92c2a010a011c00b0e4a0f8c39d80230ede002c52583e30026001c3bd8cf7005e1af44a380438006164c006402f867a49541ec8fd28047002c1f18013067a001c3bd808904f21d9c06185610ac6008c017800d003e0cf41ec8fdd102500be38b800b07c61a0c00982e72b265c3492c8249108605941f788630592459424f402387c606bc0b9401f879202b2005c3e30026002c173801f0d06003c011871926ea55fc4c38375114a497cac988f9104e210c68a81b1036606841248657049e208c1f5802f06864bec18782c9059a010c39b81d72362080c4199011100a000c26787b880471e9c01180618b26000a011c00f0d06004c01180490226253c0854023801e1a0c173871724b205bc2c78b40803f0f8c0058093003e1e9c01182f900c2160409c4061815e0be40da8013067a11fc4a7966925ee4db403083d90112050486481288047004c1ba83b52ade008c11e81b523de126c1d088452cd220a4055402380260ed41ba86bd016606d424d837523de21243e08845104606d44b681b909961c7c01185b281671af4059896d06a902ce827826481570dd4ab793050755002e1f180930f4e002c13e838d03aa160404783148017004c3d680030156002c2c78b148017002c2c48b128157003c38c93752e2e0dd447c88ff079e208c42582532cb9024e00383e2804b1324012408d815e1a7439283c9132225f44a34079818a480a036c7070e1e1bcc2be40318d3a02bc39283c901ce50ac4c889a72e49009623b8422803f003400f85a903cd007e006810f056d003603687a700e609f417e800d04de00c4024812329c6024c012879d003d009617e826f0246538c0498089011a000c98b895b026e009409a807908761b948b082fd04de048c132809301561e747b240ab8ef628d40d1879f079a338c74c8d3510d2148c38980f681273d148b093170dca2612046d4e31e86458498b86e51eda3f0c0d18e9c80e7163400140318f4e003403983550806050c275808d006204d42ac80890c4102361aa800309a2022404690750f3a415a046c559028501ce00680730f4e000c2c1826e80e7004c00187ad05ce1ce427d800308ea048c0b789c5080a4bac44c88272ea500363d3800c80d311cc23a81b8801b00342cd849e801b01cc00694e3206a001424f400d8026000c1ba800d05f2161c1d78354801b000c2688375067a1d140da849f0b3613f4236800d04f2460c99c926906be1bcc95c94d3070a118412f400d8b36000c26894e32095000e0018069136a004c19e80c1001a02ac228400d80d2023413580c1001a000c4da80130166024c37391ef1086426c9528165081e128a060c00300d203044da40b380d2000c4da80b3001a030600381e281670e3c19680ab80d2023400189b501261b9c3a2849f0b3603d418f88628127000c03489b50126001c0068521011a09ac00981b502460cf425380fd009202ac0598f151f8a00c409a40b38156000c03489b5011a024c003800d04d6004c25380fd00920cf4091852106de4c5c7a240ab800601a44da808d0126001c006826b0026129c07e8049067a06d429094e312b6119c98b801e812701a400181e313690236001810e81070f2404940698006043c0348003074901a60f187a7000e003400982e70d06003c0348165005501a624f8007001a004c19e858f00d2103c373406989ea01a2015c71724b1007e0918f328017166400c40038006077c001800b0786095c15687890aaa053c3bf801f048e545404392dd011a4dbc0ca92b1212603040ed82c10442440a00fc7890016000c05090908007000c00ec71707fd002e00680030016003c0e389011d9a24143de84a503bd002e005801d0dce007c4fb849e803f000c00683b90155007600e80030b1e2ff200ec003001a48cc48287bd094a000c006800b077214842c780371645002e005800d0006007c57a801d1646163c001401d801a000c00f81df003a55ea00fc00b001a2bf41dc80028017003400187890792002c00f8b770b0a079c5ba877d000a292c17f854d00ca091c34389371561007e001800f03be1c5c673401d88ba2412005c00d068e000e00183c9003d)))) (q (q (ReplayFast.packedGroup 6 0x12bc6509229139619aa016c6190d421e44486884b120a426c48488ad0f1233bc36583ef0ca21a1425f81af036a000c94680250b4e1d9c2e4402585f229dc13e401f802e004c3a0800b000e0094165971d227a007a012c3ad079e280c1d5401f800e1e241ef861919de1b2c33f86850d0212fc001928d008a00bc93787230c7e296433b866f1396169c4748298802f004c30c800b000e1a843c88909102a22b400b8023059657dc32892af024d005e00580130c32011400386a100021e4448488ad07661e2400b80031476049a00bc619015e58b4b2d85a704760b2416a86cb024212fc25881450b91004e003800b00260cf400f802326e2122c00080250696050409c811902de005c2768002804b002c009833d003e008c9b88007091600041da834d062a114c018801789f61a843c8890d1096241c43e890910d60ecc3c4869d015e596c09385a711d60b246a38477004a290421693490f1a257c00b402386d20eb200fc00b0002001c00f834b028204e45418126803f0b2c3508791121a212c483887d121222b44358815076a0cec1a683150e6213ec4af8023024d004e00580070d421e243b9801f00260a4416583df007e205445691eb2e3a241c482890d10fa426c42588df08f65c7c1f5833b069a06cc1b983790e6200b43898723009e266c881803503f2046cabc84f517e2172c340829b1d9e01444718529098e56bc0588277060a1f5c232402d836a09f40d9833b000e142c2ab85b7003213d40168315140e019a01fc8371212237c8a0834c8027001c005801f007e122c0098260807f0cf49b8852d14060f3a009c0070016007c2459137120a004c015c48b09b242ac1154013800e002c00f848b226e2434425847b12161fdc482909b117221ac430833d0d422f24009834d073656344f88a77049e09440a1816502ce422427984f9215e1ecc3da80030fa61f843f6812500560c440d682cf059a2dc405e87b90812125a015c1a3079a0e1a009c0070916002c00f8013005600c6001802d999600b2017c09d2b1a00d2016c587062900ae00380af091644dc486884b120e21f445c886b0d421e242d3806b062a0e3401584fb1a8e11dc0128a41085a4d24391910f0f1a377c00bc02d1c65004e89b890710fa24144568741005e4a3425f8017215600d41c68723002608d2017c86b000601ac858838c805700d4b1d838c803f1d04350834b028256348a08d670272241c482890d102a22e443e909b10964cb41d693710232007c03e963b0709007e08c81410e4608d41c280138aae2d2a005c3c90016007c009801f0792002c1c082ef0e4a001c35087890f2224244568383246a10bc30c802b061a079c0de820d06b213a46ed402b803e002c00386a10f121e449b981f90e4a0e0c21786192e9a0f2496f81d705de48d45258cf7121222bc1bf87eb00a6173a00fc00b07921c9400386a10f1200ac1ef802f13ee1e4448488ad0706292c2178619003e000c51d8058803f27dcae4825307920e0434e83a722ca007c02685a30e023112017c0070d421e243c88909115e0f240ac800b00560f7c12982ef0e820e0c96f8177246a0db466f81d703f245940aa85cf0c36180c03d842d012900ae17783c90e4a4c74a8f84132cde1f6c29c92f92b7a027c0c3818102b2169c7238d391be204cc24a800280273a4497c400b800e5c74483802b0016186c01780030062004c21e858706360c4c115803d807a0112009c0070f120124017803f07ba011401586192e3a242443583c90e4a1cf4009842f0712017403285c711d216fc7be80df064901960cd81992572120a02ec38900063f8c02e96c104260aaa02ec421052601662c381b88027002c34080070d42172c3b9971d121200bc0018069118e1e2401f83dd00620f2467e85a720823cdc1c98012809300ac30c8725008a00642db80ce808b03a4003403f805e000c015800b0c36186401f4031805e000c015800b0c3618643b080072e3a24241e48031007f155401f8587062500fe00387892c220f8402e931c806322b445783c7071a4c3c39e91732e6a0a52017c00b0d02172c01586190ec2001cb8e890907921a843c48773015e03640178031007e0f1c1c684770b02231c13e8249043240c4278916501d6171c03c4043ac1a0e3201fc031000e5c744829151007e224c152403f8062001cb8e890505ce2c7a018c02f000e1e2406c802b0016186c34085cb0c325c74483882912121c94201831506261ccc18d8143085e0dcc0dc9131096607e413a83da805f001c3c483c90d3a02bc4c8802e801700ac30c8761000e5c7448283c90f12019400580030d3a02bc06c8991006a0b9c58f809d005f4a3427285bb03cd002e003802b0c321d8403287332e3a241c4148909115a0f2439287890b0e0274a8f83dd006a0b9c017809900620b240bd81f906920d14005807a806345cc04a402f8596093469e80948057001cb8e8909115a0f2401582c9059600bc01883f72d56000c51d823280630f2404c965b000628ec04a402f800e5c7448488af115a00ac01782cb0592241484d83c90f121a04b7584bf0062000c94680d922ca596c12483cf07b605bc1904031800e5c7448488af224500be16483c904d2596cb55800322460192015c0070d421e2467786cb0ca21a1434084bf00060fdc94680d9006a019404e816f2175) (ReplayFast.packedGroup 6 0x20c01740238016008c0038017003215540418beb16d2206458a4023800e005c01180318016001c00b84fd0efa00640b8838f07ba0c2c017c3a3040e4d3c1ce4021920e0c6c1548462803b0a0c0014019805e008400e8019000e00c4019855509b100ce0058c97001e1df4418868b0d0e000c645847f24de0cd433883528063002c017801d001e0064018855517d609340198c910e2a1a1c01a9593174500d6003801f00163244343957f16a100ce005800702a2037419a8b5100061c64171868b103d00c6003803102a2003c0a7855500662f8c06e8205066a2c5440c8b6909420ca2019d20111e6422c8b18bc68063054400788310d16000c9b68335285a0ae2017c00b0042007400c800715da2b9c01683cf005e2aa406e8ae514f202a455a402f80160ee4576402d8aaa0062010c019004200b42aa83ce805b002c010801d15da041c572872f0d4e001c34c82ff1551008600c855500320074010802d256e0182016c00b07be00740078165246e00b405d8e83001600740b283df246e00b405d8189012e010471d402d8016312c16c8bc68043002c00e800f00321694010802d01f60f7c1e49040805b002c2d2801d003215541ef804b178e30dc4ce8b308043002c2d285fb0032318462580bb085a008482a94931d1900ae17f8be2803b006400e80238aaa09f200ec00b056e08f43578019000e093401182fd05ce457441d801d1212241c15d88151052087c0fc80b68047002c126838f056e001c00f85bd004a0be441b8ccb105609bc39782bb0572087c21c820f04ca0f2c95b800b056e000ca6982212dc6118a00fc9f7006d00760ff82e70d5e09348ab883b1212241c40a8829016d00660038017803a00240058019003e1c5c00b858917ae27cc01b8b92803f002c1aa826f04fa008c65b843102de0aec17e82f90caa05dc1d988f6803b007400f8355001209f401182bb04ca224c0fe88e704460bf2011c27d02de13dc397878d04c9007e00f8009002f005c2c483b917ad007e38b80090b122f5c4f98b9300aa0f24045815b07020dfc1568c73058e011a00ec00b0033472c15b40178b7a2d04ac68b1480273e7ca5582ae801b0f74005c00703c5002600381df000e078c00385a30142002c00482f1000e1c1c37f80d904ae0f0c156814f0efe424404382a1056210440199225014a30ac0e18d348013001c004400b800e0bdc004c0a116d9001e003801d000e00243c4800b00064a340f385bb0031002e004800b001a000400980070f120f74b8e890d1096241484d890710522424456886b0d0a005c00f814b088a112c1fa82a5086611ec8b98293269648e41668427049e059c05c401f803e05041c2834b092245cc1e68349075a0b24851401fa60a15fc1a64017807a0022006c5550013001c009971d120e20a448488ad10d6002c3508789002e148400684030272116c22c81b90e66479497d857f023a0c5406c8003092213148b98a3b05260b34004400d800e1e24009801f000e1e24009971d121a212c482909b22a2241c414890900160f7400693df071a10cc39991e506ea4bec0fc802b0006259c011402b915a21ac2489173079a42841e7400dae3a24148a8834b02de003200bc00700265c74482909b120e20a40058017005600b4017814b196e0d2a017d30527be10ca016c14127be0d32015c0070f12002c009971d120e20a400b801f81b2161c0014017880613ac29b81388027005c00f802f062a002c09c83b5000e004cb8e890d109624244358905213648e453b865d0372011401583ef059e0fb41bc83730abe16a40b3824f0ca211ec22c845b12161fdc4568521067a1a840188003015e00b4b7584b715a21134086929d1c6900c62af85a90e9a148419e84c314760a4c30c8ad1084252849df929d20ae15447fa812d02563b4a015c1a300560f34001402f800e03fc009401f800e1a843c8890522a2005c005801f2b1a224c093401f8016005c00386a10f22241427b85870006007c2d480af121a212c48587f722a2242443580130a420cf41a0833b06960e34021871f08ee05a40b6855f0056008c1b9837b06f200b495384b709760f3c21080b520fe13642148f01084a4fba016c003097e133426484b119ba43aca7683bb035a12d4718402b8abe0594057869d0e9a001c35081af0346065c25d84bd221612fc210926f0cca5b244cc847d12d21f1401485d70c0201dc03888e50aba0404794401f802e160400f402387da17541f883b312f6008a00fc00b000e16f4ac6827c802f002c02b80030b0e002c02b800305ee5a1c1e1951507b612440dc40138016001c00983c305ee5454b43805716da000c0b280170922016200bc3ab09da0f6a009c0070f12079c003800b0026005c01682cd059e0b2400f86190d421e44486884b121222b4482874100625bac25f802b251a000c51d8385071a0e1c398806a805722b430c96eb097e094c148909b117222bc19e80350006133c01f847b009200bc393831700562f24ba687b9100a08040e282e5093a0e5418a4049915a5bac457871d091a177a01fc34b2b1a04e201ac619015e20cc0eb84b1080e17b42f1802e8063001c005802d0592094c33f86850d02000c4198035005e00c42f6813c806b08fc94696e926da17b40534031800e002c01682c904a620cc0578789005e169c39185ed0962)) (q (ReplayFast.packedGroup 6 0xfb437582ed00fa194409f801906fa179a006c00721720e1411982e304463f5c35382368013001c00284fd0efa002c3ae80970ac600ac0408a7105be1394461853302ca0ae41cb8901121a458c8ab82368007012c00b800b000a0c541db834b0efa13f4000898f08660e348b1890b0f82000c2ab80970ac200ac2d982fb08d212fc0134003800e002c8b1890b0fee001427e83b7002e1cfc02e858d00064adc93981650a7a06a408d8979285a0dc401d83fc800b001424f804b000e00140058023001a00240a1831519960a0409c400d800e00140218009027601146e1800d0306024402f8157005100360048045000a010c00b800d003616c4009400d800a002402280171fa20132004c009000b00140288064800b00343a0801d02f2000400f8015004a0124002877d01f213947728767129600ac2da8160804b007c0068741004a01243be927301f256a44b0841c803f0124016801f002d00b600e8179000200343a0877d0dfa15c4012807f12de0162012c0070a060f2c2ba870f02f200143be83770316053c1238f29008a4cfa006c01d000a0094281802d006e00c400080330ae2003482990410a3206247774033806200940068bad00920352018c0250e1e5a1a016c007004a1c1437e801d000a1df4110803500ba10544b78de106b600b2015c7510eba1c2a012c0170092007e9398072803b00cc0328007000a1df423f80251736140c04d8037003e0072012c0252a3e00143878503006e00ac0188050806f26c4afc93be806b001c0fb82210a0658f49df4033800e0bfa016c5030a0a49c41e58729032d002e011800a8057001c3be800508fe0cdc1b8801f860209b200ec94303264362007c00703be005c007800b0b0a016a007c011000e18640ee81f703ca07040278009001e02741898139062a1cbc38e83b505c620ac32d955907b6215c12985e103ae0074144400f803e003c8ab81070ca224145a1913917b1007e5a283b909b1003e39786a7001e50240839322803b027418981390e5e0024057831500060ed41718dfa8017001c005802d006a007c00e804100720bfc0eb90d300561c7c0108037006625fc01f82c9001a0ea2016c007003a002c0a881df12c6005c19a8581005900ce015800b00820dd401b80552d61007e12b8253007e007c0158007006e007400580410e3e00e40eb83750e59007e00382ff003b0084003800b002200ac01b805503be005c0208375003a5cdc53b401d800e00440158037001601540ef801700ae007401e824d005e00fa00ec0070016010402385cb0e7213d4861858d003a00fa005c01f021e002a00fc00700a60a0c00381df002e06d40298061006e00fc00f89f7256e00ac0b28c05006500960249272803f001c01e803f00a6077c03080370eee007c01582e3294a20d40d58035004a0124272401f800e077c00f8053800e00b4027c1df0097160400b40299f3e247c15740278d3a02bc15987a92d9207aa008c0270792001c0a78029000602bc1fb89910022012c08b811500a6240c17a8f95065d012e0a783c9015e26440ce804b06ae24ca025c9030cca0ce452540298052009c244849e804f009c014c00703bd009e0038027002e547c392801f00522edc39f84fd001a01b4179831d06461bcc0c089fd009601d47564029829e0454a8f83c9006200a4027818d13220ac42e993150afa54140424029822a045c1e480a3123615a43b5819b08be33dc05280d3005100c610a818100b200348608030804f0f2401384e5000e012403183c9004e1394392873f046a0ad403280af03a60322032c073002d018e1e4802709ca141c15a800700970bfc272804b00920f2c2b185330ac2034c17a841f285602bc06481ef065d01362d48043009a16ac82e400b8016018a030c00b1311017600581e880b7002c07740158016005202cc00b060d015e005805a80ab002c2f240518016301a027c00b07210136005859c8097002ca8c404980161692023c00b08a9011600583de8087002c2d0404180160a3201fc00b045d00f6005821c806f002c10d40358016082a019c00b039100b600581a48057002c0a34025841e087a011c58f002d00862aa80088033101c205936d0005005e0058007003205c400b877d00421d04111802b056e0aec0168463025e1c8c0fb817d046a455c482909b00460094124825d03a1008e3be8171163a140c0af8022805b001c0108017003e002c01582f90032001c01080172ce609f4171871d0b7a0adc11182bb0e5e1a9c1a7835122ae27c437b93ed121224140b2816b02ce22ac420886b21360a2c23d839500060994127930f09f2448c0ec87b30c3a10da015c019000e005c2c9801c80471df409781ed0cf900860058007002e008c010802b005a2e8c5c58b03133a15545b4402d801600ac00780210046001c00b801902e200b45a88c610e324c1441388212682075c2aa808704a60f541ee934f058500b60158021103200b41a38b148057002c0108023056e09bc17e843505f100860058023000e005c00c8c8300560adc13782fd04fa0084453402b8016001c00b80191906008c38b803300562facb308c608057003c00380170032320c4f995870d0e00aa019c00b000e005c00c8c8316d22e8c16c816505160182018c00b0b4a120490a80d4804700c4011402f80160f743be800702e2) (q (ReplayFast.packedGroup 2 0x5fc01782a6801b005c22791ee800300041da81388013001c001804b002e002cb7f889f0012003c09c81b505c6252438f83db04460c4c7808449097e14242d94009802e06d400280170016000cb7f88410e7e002402e800d02ca4adc039400d9ace22bc19e800d22c62414485909b0fee0e5c91c83990352) (ReplayFast.packedGroup 1 0x381df00420044011804b00060004004800b0006012c00096ff1082001423783f3001a004c00b800b000a06d4007401388de0fcc01783ac801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35058 : (runProg 6 (evenMask 217) (s35058,get4 s35058 0) p35058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h46 h47 h64 h78 h86 h96 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35058 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z7640 u47 47),(R u1 Z9 1)⟩,⟨Z938,Z4508,Z938,Z938⟩,⟨(R u65 Z1700 65),(R Z5659 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z6755 u31 31),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z176 1),Z3722,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1121 86),Z4692,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u117 Z1907 117),Z5830,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),(R Z6989 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3880,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1282,Z5318,Z1282,Z1282⟩,⟨(R u121 Z2125 121),Z6138,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),Z7181,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4312,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1423,Z5453,Z1423,Z1423⟩,⟨(R u46 (R u42 Z2349 42) 46),Z6462,(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨Z3158,Z7415,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R Z7688 u31 31),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R Z4552 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,Z5689,Z1765,Z1765⟩,⟨Z2673,Z6831,Z2673,Z2673⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3759,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R Z1154 u31 31),Z4732,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1963,Z5856,Z1963,Z1963⟩,⟨(R u53 Z2808 53),(R Z7028 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z506 15),Z4194,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1320,Z5355,Z1320,Z1320⟩,⟨Z2189,Z6213,Z2189,Z2189⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7231,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u15 Z706 15),Z4361,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1475,Z5492,Z1475,Z1475⟩,⟨(R Z2450 u79 79),(R Z6534 u31 31),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3263,Z7442,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3614,(R (R Z7738 u31 31) u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),Z4629,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1816 u103 103),(R Z5731 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u124 Z2707 124),(R Z6898 u47 47),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3794,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1178,Z5231,Z1178,Z1178⟩,⟨Z2032,Z6006,Z2032,Z2032⟩,⟨Z2859,Z7076,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z555 4),Z4238,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1355,Z5390,Z1355,Z1355⟩,⟨Z2230,Z6318,Z2230,Z2230⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7275 u47 47),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z811,Z4396,Z811,Z811⟩,⟨(R u78 Z1532 78),Z5528,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u128 Z2497 128),(R (R Z6590 u31 31) u47 47),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3337,Z7472,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3675,Z7797,(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),Z4660,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),Z5801,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),Z6934,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3835,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),Z5290,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2072,Z6074,Z2072,Z2072⟩,⟨Z2904,(R Z7128 u31 31),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z592 68),Z4281,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1384,Z5414,Z1384,Z1384⟩,⟨(R u124 Z2276 124),Z6382,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3092 124),(R Z7340 u47 47),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z890 u22 22),Z4481,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5565,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2582,Z6682,Z2582,Z2582⟩,⟨Z3384,(R Z7554 u47 47),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R Z7652 u31 31),(R u1 Z17 1)⟩,⟨Z945,(R Z4520 u103 103),Z945,Z945⟩,⟨(R u42 Z1723 42),Z5675,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2648,Z6787,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z206 65),Z3727,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1125 86),Z4702,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1924,Z5837,Z1924,Z1924⟩,⟨(R u53 Z2759 53),(R Z7003 u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3884,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1300,Z5325,Z1300,Z1300⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6150,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u121 Z2940 121),Z7191,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4322,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u124 Z1435 124),(R Z5462 u103 103),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 (R u42 Z2354 42) 46),Z6486,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨Z3211,Z7423,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R Z7700 u31 31),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4604,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1777,Z5696,Z1777,Z1777⟩,⟨(R Z2691 u60 60),Z6843,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3764,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1160,Z5201,Z1160,Z1160⟩,⟨(R Z1972 u110 110),Z5868,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2818 53),(R Z7044 u31 31),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z523,Z4206,Z523,Z523⟩,⟨Z1328,Z5359,Z1328,Z1328⟩,⟨(R Z2212 u47 47),Z6246,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2979 121),Z7242,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4366,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1495,Z5498,Z1495,Z1495⟩,⟨Z2454,Z6542,Z2454,Z2454⟩,⟨(R u128 Z3298 128),(R Z7454 u31 31),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3618,(R Z7751 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,Z4641,Z1023,Z1023⟩,⟨(R u4 Z1825 4),(R Z5736 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),Z6906,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3801,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,Z5250,Z1182,Z1182⟩,⟨Z2036,Z6030,Z2036,Z2036⟩,⟨(R Z2883 u64 64),Z7085,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4250,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1367 u31 31),Z5395,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2235,(R Z6338 u47 47),Z2235,Z2235⟩,⟨(R u121 Z3039 121),(R Z7290 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4405,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5537 u103 103),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R Z2502 u110 110),Z6606,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3352,(R Z7480 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3683,Z7806,(R u68 Z164 68)⟩,⟨(R u86 Z1105 86),Z4668,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u68 Z1862 68),Z5809,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),Z6940,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3841,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1250 57),Z5294,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2078 u103 103),(R Z6090 u47 47),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2917 57),(R Z7137 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z612 15),Z4288,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1389,Z5424,Z1389,Z1389⟩,⟨(R Z2290 u106 106),Z6409,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7367 u31 31) u47 47),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u86 Z895 86),Z4488,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u32 Z1623 32),Z5570,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2599,Z6720,Z2599,Z2599⟩,⟨Z3418,Z7576,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,Z7661,(R u65 Z22 65)⟩,⟨Z961,(R Z4532 u103 103),Z961,Z961⟩,⟨Z1741,Z5680,Z1741,Z1741⟩,⟨Z2661,(R Z6797 u31 31),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z213 65),Z3735,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1129,Z4713,Z1129,Z1129⟩,⟨(R u46 Z1938 46),Z5842,(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7010,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3918,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1311,Z5331,Z1311,Z1311⟩,⟨(R u46 (R u42 Z2148 42) 46),Z6178,(R u46 (R u42 Z2148 42) 46),(R u46 (R u42 Z2148 42) 46)⟩,⟨(R u121 Z2945 121),Z7196,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4340,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1453,Z5479,Z1453,Z1453⟩,⟨(R u46 Z2362 46),Z6502,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z7429,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3589,Z7707,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z4616,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,Z5703,Z1789,Z1789⟩,⟨(R u124 Z2697 124),Z6864,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z281,Z3782,Z281,Z281⟩,⟨Z1164,Z5210,Z1164,Z1164⟩,⟨(R Z1976 u110 110),Z5954,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2822 53),Z7056,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4222,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1335,(R Z5366 u103 103),Z1335,Z1335⟩,⟨Z2219,Z6270,Z2219,Z2219⟩,⟨(R u57 Z3011 57),(R Z7257 u31 31),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4376,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1499,Z5505,Z1499,Z1499⟩,⟨Z2472,Z6550,Z2472,Z2472⟩,⟨(R u128 (R Z3314 u96 96) 128),(R Z7459 u31 31),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3632,(R Z7771 u31 31),(R u4 Z149 4)⟩,⟨(R u53 Z1043 53),Z4645,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1833 4),(R Z5745 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),(R Z6914 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3826,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1205 u22 22),Z5257,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2044,Z6046,Z2044,Z2044⟩,⟨(R u128 Z2894 128),Z7110,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4257,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1372,Z5402,Z1372,Z1372⟩,⟨Z2239,Z6358,Z2239,Z2239⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7297,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4414,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1590,Z5554,Z1590,Z1590⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6634,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3359,Z7501,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3691,(R Z7824 u47 47),(R u68 Z168 68)⟩,⟨(R u86 Z1113 86),Z4674,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1871,Z5817,Z1871,Z1871⟩,⟨(R u117 Z2745 117),Z6946,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,Z3868,Z387,Z387⟩,⟨(R u121 Z1268 121),Z5301,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2082,Z6110,Z2082,Z2082⟩,⟨(R u57 Z2922 57),(R Z7143 u31 31),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4296,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1393,Z5430,Z1393,Z1393⟩,⟨Z2334,Z6422,Z2334,Z2334⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7395 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u86 Z903 86),Z4493,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5576,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2607,(R Z6728 u47 47),Z2607,Z2607⟩,⟨Z3430,(R Z7603 u31 31),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R Z7675 u47 47),(R u65 Z26 65)⟩,⟨Z968,(R Z4540 u103 103),Z968,Z968⟩,⟨Z1761,Z5685,Z1761,Z1761⟩,⟨Z2666,Z6821,Z2666,Z2666⟩⟩,⟨⟨Z225,Z3741,Z225,Z225⟩,⟨Z1136,Z4718,Z1136,Z1136⟩,⟨Z1951,Z5848,Z1951,Z1951⟩,⟨(R u117 Z2787 117),Z7016,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3954,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1315,Z5338,Z1315,Z1315⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6194,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u57 Z2953 57),Z7202,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4350,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1471 u31 31),Z5486,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2430,Z6514,Z2430,Z2430⟩,⟨(R u128 Z3245 128),(R Z7435 u31 31),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3595,(R Z7733 u31 31),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z4624,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1805,(R Z5723 u103 103),Z1805,Z1805⟩,⟨(R u124 Z2703 124),(R Z6875 u47 47),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u15 Z296 15),Z3789,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1173,Z5223,Z1173,Z1173⟩,⟨Z2000,Z5989,Z2000,Z2000⟩,⟨(R u117 Z2843 117),Z7071,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z546,Z4232,Z546,Z546⟩,⟨Z1339,(R Z5371 u103 103),Z1339,Z1339⟩,⟨Z2224,Z6306,Z2224,Z2224⟩,⟨(R u57 Z3015 57),(R Z7263 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4390,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1507,Z5524,Z1507,Z1507⟩,⟨Z2487,(R Z6570 u31 31),Z2487,Z2487⟩,⟨Z3323,(R Z7465 u47 47),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3642,(R (R Z7784 u31 31) u47 47),(R u4 Z155 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4650,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u4 Z1838 4),Z5792,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),Z6925,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3830,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u86 Z1221 86),Z5278,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2067,Z6062,Z2067,Z2067⟩,⟨(R u128 Z2900 128),(R Z7119 u31 31),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4268,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1377,Z5408,Z1377,Z1377⟩,⟨(R u42 Z2243 42),Z6370,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u124 Z3088 124),Z7305,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z879,Z4420,Z879,Z879⟩,⟨(R (R Z1600 u79 79) u96 96),Z5560,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6654,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3376,Z7520,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3716,(R Z7846 u47 47),(R u68 Z172 68)⟩,⟨(R u86 Z1117 86),Z4686,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u53 Z1888 53),Z5822,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2750 117),Z6965,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3876,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5308,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6126,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2930 121),(R Z7170 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4306,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1405 32),Z5448,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2344 u110 110),Z6450,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7401,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z917,Z4500,Z917,Z917⟩,⟨(R u65 Z1689 65),Z5586,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6740,Z2611,Z2611⟩,⟨Z3467,(R Z7624 u47 47),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3496,Z7641,(R u1 Z12 1)⟩,⟨Z940,Z4509,Z940,Z940⟩,⟨(R u65 Z1703 65),(R Z5661 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,(R Z6761 u47 47),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z180 1),Z3724,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1122 86),Z4693,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u117 Z1914 117),Z5831,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2755 53),(R Z6992 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3881,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z5320,Z1288,Z1288⟩,⟨(R u121 Z2126 121),Z6142,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),(R Z7185 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4314,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u124 Z1424 124),(R Z5457 u103 103),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2350 46),Z6466,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u46 Z3178 46),Z7418,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R Z7694 u47 47),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4592,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1770,Z5691,Z1770,Z1770⟩,⟨Z2678,Z6833,Z2678,Z2678⟩⟩,⟨⟨(R u86 Z257 86),Z3761,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R Z1155 u31 31),Z5193,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z1966,Z5858,Z1966,Z1966⟩,⟨(R u53 Z2809 53),Z7029,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4196,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1322,Z5356,Z1322,Z1322⟩,⟨Z2191,(R Z6222 u47 47),Z2191,Z2191⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7232,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u15 Z707 15),Z4362,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1476,Z5493,Z1476,Z1476⟩,⟨(R (R Z2451 u79 79) u103 103),Z6537,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7444 u31 31),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3615,(R Z7739 u31 31),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),Z4632,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1817 u103 103),(R Z5732 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2709 124),Z6902,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3797,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1179,Z5233,Z1179,Z1179⟩,⟨Z2033,Z6010,Z2033,Z2033⟩,⟨Z2878,Z7077,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z557 4),Z4245,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1362 u31 31),Z5391,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2232,Z6322,Z2232,Z2232⟩,⟨(R u121 Z3036 121),Z7278,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4400,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5530,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2498,(R (R Z6592 u31 31) u47 47),Z2498,Z2498⟩,⟨Z3339,Z7474,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3677,(R Z7800 u47 47),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),Z4665,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),Z5802,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),Z6935,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3837,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),Z5291,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2073,Z6077,Z2073,Z2073⟩,⟨(R u128 Z2905 128),Z7129,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z595,Z4282,Z595,Z595⟩,⟨Z1385,Z5417,Z1385,Z1385⟩,⟨(R u124 Z2278 124),Z6394,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3093 124),(R Z7353 u31 31),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u86 Z891 86),Z4483,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u32 Z1617 32),Z5566,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2583,Z6714,Z2583,Z2583⟩,⟨Z3412,Z7567,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R Z7654 u31 31),(R u1 Z18 1)⟩,⟨Z954,(R Z4524 u103 103),Z954,Z954⟩,⟨(R u42 Z1729 42),Z5676,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2649,Z6788,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z207 65),Z3729,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1126 86),Z4704,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1928,Z5838,Z1928,Z1928⟩,⟨(R u53 Z2761 53),(R Z7004 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z436,Z3885,Z436,Z436⟩,⟨Z1302,Z5326,Z1302,Z1302⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6162,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u121 Z2942 121),(R Z7193 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4324,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u124 Z1436 124),Z5474,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 Z2356 46),Z6493,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7425 u31 31),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3577,(R (R Z7702 u31 31) u47 47),Z35⟩,⟨(R u4 Z986 4),Z4608,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1779,Z5697,Z1779,Z1779⟩,⟨(R Z2692 u60 60),(R Z6850 u31 31),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u78 Z269 78),Z3775,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1161,Z5204,Z1161,Z1161⟩,⟨Z1973,Z5871,Z1973,Z1973⟩,⟨(R u53 Z2819 53),Z7045,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z529,Z4208,Z529,Z529⟩,⟨Z1329,Z5361,Z1329,Z1329⟩,⟨(R Z2215 u47 47),Z6253,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2981 121),(R Z7245 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4368,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1496,Z5501,Z1496,Z1496⟩,⟨(R u46 Z2465 46),Z6545,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7455 u31 31),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3619,(R Z7756 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1036 53),Z4642,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1827 4),(R Z5737 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),Z6907,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3806,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1191 32),Z5251,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2038,Z6034,Z2038,Z2038⟩,⟨(R Z2884 u64 64),(R Z7086 u31 31),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4252,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1368,Z5396,Z1368,Z1368⟩,⟨Z2236,Z6342,Z2236,Z2236⟩,⟨(R u121 Z3040 121),Z7294,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4406,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u86 Z1544 86),(R Z5538 u103 103),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6610,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,Z7481,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3684,Z7810,(R u68 Z165 68)⟩,⟨(R u86 Z1107 86),Z4670,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u68 Z1863 68),Z5810,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),Z6941,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3854,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1251 57),Z5296,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2079 u103 103),(R Z6092 u47 47),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2918 57),(R Z7139 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z613 15),Z4290,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1390,Z5425,Z1390,Z1390⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7372,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u86 Z897 86),Z4489,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5571,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2601,(R Z6722 u31 31),Z2601,Z2601⟩,⟨Z3422,Z7586,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,Z7662,(R u65 Z23 65)⟩,⟨Z964,(R Z4533 u103 103),Z964,Z964⟩,⟨Z1744,Z5681,Z1744,Z1744⟩,⟨Z2662,Z6800,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z214 65),Z3737,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1130,Z4714,Z1130,Z1130⟩,⟨(R u46 Z1939 46),Z5843,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2784 117),Z7011,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3926,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1312,Z5332,Z1312,Z1312⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6182,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z2946,Z7197,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z695 78),Z4344,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1455,Z5481,Z1455,Z1455⟩,⟨(R u46 (R u42 Z2365 42) 46),Z6506,(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7431 u47 47),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3591,Z7710,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z4621,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1793,Z5704,Z1793,Z1793⟩,⟨Z2698,(R Z6866 u47 47),Z2698,Z2698⟩⟩,⟨⟨(R u15 Z289 15),Z3783,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1165,Z5214,Z1165,Z1165⟩,⟨Z1981,Z5958,Z1981,Z1981⟩,⟨(R u117 Z2833 117),Z7060,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z543,Z4224,Z543,Z543⟩,⟨Z1336,(R Z5367 u103 103),Z1336,Z1336⟩,⟨Z2220,Z6294,Z2220,Z2220⟩,⟨(R u57 Z3012 57),(R Z7259 u31 31),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4380 u103 103),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1500,Z5508,Z1500,Z1500⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6557 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3317,Z7461,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3635,(R (R Z7773 u31 31) u47 47),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4646,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u4 Z1834 4),(R Z5748 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),Z6920,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3827,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u86 Z1209 86),(R Z5260 u103 103),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2046,Z6050,Z2046,Z2046⟩,⟨Z2895,Z7112,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z580 68),Z4260,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1373,Z5403,Z1373,Z1373⟩,⟨Z2240,Z6361,Z2240,Z2240⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7298 u31 31),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4415,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1592,Z5555,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6642 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3372,(R Z7503 u31 31),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3696,Z7825,(R u68 Z169 68)⟩,⟨(R u86 Z1114 86),Z4678,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u53 Z1874 53),Z5818,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),(R Z6950 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3873,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z5302,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨(R u57 Z2927 57),Z7146,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4298,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1394,(R Z5443 u103 103),Z1394,Z1394⟩,⟨Z2336,Z6425,Z2336,Z2336⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7398,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z905,Z4494,Z905,Z905⟩,⟨(R (R u32 Z1632 32) u64 64),Z5577,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2608,Z6729,Z2608,Z2608⟩,⟨Z3462,Z7606,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,Z7676,(R u65 Z27 65)⟩,⟨Z969,(R Z4545 u103 103),Z969,Z969⟩,⟨(R Z1762 u106 106),Z5686,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2667,Z6822,Z2667,Z2667⟩⟩,⟨⟨Z228,Z3745,Z228,Z228⟩,⟨(R Z1150 u31 31),Z4720,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z1954,Z5849,Z1954,Z1954⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7019 u47 47),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z493,Z3966,Z493,Z493⟩,⟨Z1316,Z5339,Z1316,Z1316⟩,⟨(R u46 (R u42 Z2155 42) 46),(R Z6198 u31 31),(R u46 (R u42 Z2155 42) 46),(R u46 (R u42 Z2155 42) 46)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7220,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4352,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1472,Z5487,Z1472,Z1472⟩,⟨Z2439,(R Z6522 u47 47),Z2439,Z2439⟩,⟨(R u128 Z3246 128),Z7436,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3596,(R Z7734 u31 31),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z4625,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1813 u103 103),(R Z5725 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2704,(R Z6892 u31 31),Z2704,Z2704⟩⟩,⟨⟨(R u15 Z301 15),Z3791,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1175,(R Z5224 u103 103),Z1175,Z1175⟩,⟨(R Z2001 u47 47),Z5990,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2845 117),Z7072,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4233,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1340,Z5383,Z1340,Z1340⟩,⟨Z2225,Z6309,Z2225,Z2225⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7266,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z797 78),Z4392,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u32 Z1513 32),Z5525,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u128 Z2488 128),(R Z6577 u31 31),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3325,Z7466,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3649,(R Z7785 u31 31),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),Z4652,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),Z5794,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),(R Z6929 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3831,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u86 Z1224 86),Z5281,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2068,(R Z6065 u31 31),Z2068,Z2068⟩,⟨Z2901,Z7120,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z587 68),(R Z4270 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1378,Z5410,Z1378,Z1378⟩,⟨(R u42 Z2246 42),Z6374,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7334 u31 31),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4470 u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1601 u96 96),Z5561,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2560,(R Z6662 u47 47),Z2560,Z2560⟩,⟨Z3378,(R Z7522 u31 31),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3718,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1118 86),Z4688,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u53 Z1891 53),Z5824,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2751 117),(R Z6973 u31 31),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3877,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5312,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z6129,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),Z7176,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z644,Z4308,Z644,Z644⟩,⟨(R u32 Z1406 32),Z5449,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2345 u110 110),Z6453,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7402 u31 31),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z924,Z4505,Z924,Z924⟩,⟨(R u65 Z1692 65),(R Z5655 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6742,Z2613,Z2613⟩,⟨Z3488,Z7625,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3498,(R Z7643 u31 31),(R u1 Z13 1)⟩,⟨Z941,Z4510,Z941,Z941⟩,⟨Z1706,Z5672,Z1706,Z1706⟩,⟨Z2645,Z6781,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z186 1),Z3725,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1123 86),Z4696,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u117 Z1917 117),Z5833,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2756 53),(R Z6998 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3882,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1290,Z5322,Z1290,Z1290⟩,⟨(R u121 Z2128 121),Z6145,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),Z7189,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4316,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u124 Z1429 124),(R Z5458 u103 103),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2351 46),Z6474,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3180 u64 64),(R Z7420 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R Z7697 u31 31),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4596,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1771,Z5692,Z1771,Z1771⟩,⟨Z2689,(R Z6839 u31 31),Z2689,Z2689⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3762,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1157,Z5194,Z1157,Z1157⟩,⟨Z1969,Z5862,Z1969,Z1969⟩,⟨(R u53 Z2810 53),(R Z7034 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z517,Z4198,Z517,Z517⟩,⟨Z1325,Z5357,Z1325,Z1325⟩,⟨Z2198,Z6226,Z2198,Z2198⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7235 u47 47),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u15 Z710 15),Z4363,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1479,Z5495,Z1479,Z1479⟩,⟨(R (R Z2452 u79 79) u103 103),Z6538,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7447,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3616,Z7743,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),Z4634,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1818,(R Z5733 u103 103),Z1818,Z1818⟩,⟨(R u124 Z2710 124),Z6904,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3799,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1180,Z5234,Z1180,Z1180⟩,⟨Z2034,(R Z6018 u47 47),Z2034,Z2034⟩,⟨(R Z2880 u64 64),(R Z7079 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4246,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1363 u31 31),Z5392,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2233,Z6326,Z2233,Z2233⟩,⟨(R u121 Z3037 121),(R Z7280 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4402,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u86 Z1535 86),Z5531,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u128 Z2499 128),(R Z6594 u31 31),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3341,(R Z7476 u47 47),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3680,Z7803,(R u68 Z162 68)⟩,⟨(R u86 Z1103 86),Z4666,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u68 Z1859 68),Z5803,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),(R Z6937 u31 31),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3839,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1244 57),Z5292,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2076,Z6078,Z2076,Z2076⟩,⟨Z2908,Z7132,Z2908,Z2908⟩⟩,⟨⟨Z599,Z4284,Z599,Z599⟩,⟨Z1387,Z5419,Z1387,Z1387⟩,⟨(R u124 Z2285 124),Z6402,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3094 124),(R Z7364 u31 31),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z892,Z4484,Z892,Z892⟩,⟨(R u32 Z1618 32),Z5567,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2584,Z6716,Z2584,Z2584⟩,⟨Z3413,Z7572,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R Z7655 u31 31),(R u65 Z20 65)⟩,⟨Z956,(R Z4526 u103 103),Z956,Z956⟩,⟨Z1735,Z5678,Z1735,Z1735⟩,⟨Z2658,(R Z6790 u47 47),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z208 65),Z3730,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1127 86),Z4706,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u46 Z1935 46),Z5839,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2780 117),(R (R Z7006 u31 31) u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z440,Z3886,Z440,Z440⟩,⟨Z1305,Z5328,Z1305,Z1305⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6170,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u121 Z2943 121),Z7194,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4328 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1441 u96 96),Z5475,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 (R u42 Z2359 42) 46),Z6494,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7426,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3581,(R Z7703 u31 31),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z4613,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,Z5700,Z1782,Z1782⟩,⟨Z2693,(R Z6854 u31 31),Z2693,Z2693⟩⟩,⟨⟨(R u86 Z270 86),Z3778,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1162,Z5206,Z1162,Z1162⟩,⟨(R Z1974 u110 110),Z5914,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2820 53),Z7048,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z535,(R Z4210 u103 103),Z535,Z535⟩,⟨Z1330,Z5362,Z1330,Z1330⟩,⟨Z2216,(R Z6258 u31 31),Z2216,Z2216⟩,⟨Z2999,(R Z7248 u31 31),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4373,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1497,Z5502,Z1497,Z1497⟩,⟨(R u46 Z2467 46),Z6546,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7456 u31 31),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3620,(R Z7760 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),Z4643,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1828 4),(R Z5739 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2723 53),(R Z6908 u31 31),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3809,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1200 32),Z5254,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2040,Z6038,Z2040,Z2040⟩,⟨(R Z2885 u64 64),Z7087,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4254,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1369,Z5399,Z1369,Z1369⟩,⟨Z2237,Z6350,Z2237,Z2237⟩,⟨(R u121 Z3041 121),Z7295,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4408,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1545 78),(R Z5540 u103 103),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6618 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,(R Z7486 u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3686,Z7818,(R u68 Z166 68)⟩,⟨(R u86 Z1108 86),Z4672,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u68 Z1864 68),Z5812,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),(R Z6943 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3861,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1253 57),Z5297,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2080 u103 103),Z6094,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2920 57),(R Z7140 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z614 15),Z4292,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1391,Z5427,Z1391,Z1391⟩,⟨(R Z2321 u47 47),(R Z6414 u31 31),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u124 Z3098 124),Z7383,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z899,Z4490,Z899,Z899⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5573,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2602,Z6724,Z2602,Z2602⟩,⟨Z3424,(R Z7588 u31 31),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R Z7670 u47 47),(R u65 Z24 65)⟩,⟨Z966,(R Z4536 u103 103),Z966,Z966⟩,⟨Z1750,Z5682,Z1750,Z1750⟩,⟨Z2663,Z6806,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z218 65),Z3738,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1132,Z4715,Z1132,Z1132⟩,⟨(R u46 Z1942 46),Z5845,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2785 117),(R Z7013 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z3930 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1313,Z5333,Z1313,Z1313⟩,⟨(R u42 Z2151 42),Z6190,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2951 57),(R Z7199 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4346,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1469 u31 31),Z5482,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u46 (R Z2372 u14 14) 46),Z6509,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R u128 Z3243 128),Z7432,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3593,(R Z7720 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z4622,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1794,Z5707,Z1794,Z1794⟩,⟨(R u124 Z2700 124),Z6869,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u15 Z290 15),Z3786,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1169,Z5215,Z1169,Z1169⟩,⟨Z1984,Z5970,Z1984,Z1984⟩,⟨(R u117 Z2834 117),Z7068,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z544 u79 79),Z4228,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1337,(R Z5368 u103 103),Z1337,Z1337⟩,⟨Z2221,Z6298,Z2221,Z2221⟩,⟨(R u57 Z3013 57),(R Z7260 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4388,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1501 32),(R Z5521 u103 103),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2485,Z6561,Z2485,Z2485⟩,⟨Z3319,Z7462,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3639,(R (R Z7779 u31 31) u47 47),(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4647,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u4 Z1836 4),(R Z5752 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),Z6921,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3828,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u86 Z1211 86),(R Z5261 u103 103),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2052,Z6054,Z2052,Z2052⟩,⟨(R u128 Z2896 128),Z7113,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4265,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1374,Z5406,Z1374,Z1374⟩,⟨Z2241,Z6362,Z2241,Z2241⟩,⟨(R u124 Z3086 124),Z7300,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z859,Z4416,Z859,Z859⟩,⟨Z1594,Z5557,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6644 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,Z7510,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3707,(R Z7834 u47 47),(R u68 Z170 68)⟩,⟨(R u86 Z1115 86),Z4680,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u53 Z1879 53),Z5819,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),Z6953,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3874,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5303,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6118,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2928 57),(R Z7155 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4300,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1395 32),Z5446,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2339,Z6430,Z2339,Z2339⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7399,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u86 Z908 86),Z4497,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u1 Z1663 1),Z5579,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,Z6736,Z2609,Z2609⟩,⟨Z3464,Z7618,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,(R Z7679 u47 47),(R u65 Z28 65)⟩,⟨Z970,(R Z4546 u103 103),Z970,Z970⟩,⟨(R Z1763 u106 106),Z5687,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2669,Z6823,Z2669,Z2669⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3756,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R Z1151 u31 31),Z4729,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1957,Z5852,Z1957,Z1957⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7022,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u15 Z499 15),Z4190,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1317,(R Z5352 u103 103),Z1317,Z1317⟩,⟨(R u42 Z2156 42),Z6202,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u57 Z2955 57),(R Z7224 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4354,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1473 u31 31),Z5488,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2448 u103 103),Z6526,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u128 Z3247 128),Z7439,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨Z88,Z3598,(R Z7735 u31 31),Z88⟩,⟨(R u68 Z1010 68),Z4626,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1814 u103 103),(R Z5728 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2705,Z6893,Z2705,Z2705⟩⟩,⟨⟨Z304,Z3792,Z304,Z304⟩,⟨Z1176,Z5227,Z1176,Z1176⟩,⟨(R Z2003 u47 47),(R Z5994 u31 31),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2847 117),(R Z7073 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4234,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1341,Z5386,Z1341,Z1341⟩,⟨Z2226,Z6310,Z2226,Z2226⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7267,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z799 78),Z4393,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1525 u14 14) u22 22),Z5526,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2489,(R Z6578 u31 31),Z2489,Z2489⟩,⟨Z3331,Z7469,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3651,(R (R Z7788 u31 31) u47 47),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),Z4653,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),Z5798,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),Z6930,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3832,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1233 u96 96),Z5283,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2070,(R Z6066 u31 31),Z2070,Z2070⟩,⟨(R u128 Z2902 128),Z7123,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4272 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1379,Z5411,Z1379,Z1379⟩,⟨(R Z2267 u60 60),Z6377,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7335,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4472 u103 103),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5562,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2576,Z6666,Z2576,Z2576⟩,⟨Z3380,(R Z7537 u31 31),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3719,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1119 86),Z4690,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u117 Z1903 117),Z5826,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),(R Z6979 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3878,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5315,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z6130,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),Z7177,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z645,Z4310,Z645,Z645⟩,⟨(R Z1418 u60 60),Z5450,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2346 u110 110),Z6454,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7409,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z930,Z4506,Z930,Z930⟩,⟨(R u65 Z1694 65),(R Z5656 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z6745 u47 47),Z2623,Z2623⟩,⟨Z3489,(R Z7634 u31 31),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R Z7649 u47 47),(R u1 Z15 1)⟩,⟨Z944,Z4512,Z944,Z944⟩,⟨Z1712,Z5673,Z1712,Z1712⟩,⟨Z2646,Z6785,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z202 65),Z3726,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1124 86),Z4701,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z1919 u103 103),Z5834,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2758 53),(R Z7001 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3883,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1299,Z5323,Z1299,Z1299⟩,⟨(R Z2131 u106 106),Z6146,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2938 121),Z7190,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4321,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u124 Z1430 124),(R Z5459 u103 103),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 (R u42 Z2353 42) 46),(R Z6482 u47 47),(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨(R Z3209 u110 110),Z7421,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3574,(R Z7699 u31 31),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4600,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1776,Z5694,Z1776,Z1776⟩,⟨(R Z2690 u60 60),Z6840,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u78 Z263 78),Z3763,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1158,Z5200,Z1158,Z1158⟩,⟨(R Z1971 u110 110),Z5864,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2817 53),Z7038,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z522,Z4200,Z522,Z522⟩,⟨Z1326,Z5358,Z1326,Z1326⟩,⟨(R Z2210 u47 47),Z6234,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2977 121),(R Z7239 u31 31),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4364,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1485,Z5497,Z1485,Z1485⟩,⟨(R (R Z2453 u79 79) u103 103),Z6541,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7450 u47 47),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3617,(R Z7745 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1018,Z4636,Z1018,Z1018⟩,⟨(R u4 Z1822 4),(R Z5734 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2715,Z6905,Z2715,Z2715⟩⟩,⟨⟨Z334,Z3800,Z334,Z334⟩,⟨Z1181,(R Z5247 u103 103),Z1181,Z1181⟩,⟨Z2035,Z6022,Z2035,Z2035⟩,⟨(R Z2881 u64 64),Z7080,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4248,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1364 u31 31),Z5393,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2234,Z6330,Z2234,Z2234⟩,⟨(R u121 Z3038 121),(R Z7284 u47 47),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4404,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u78 Z1536 78),(R Z5535 u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u128 Z2500 128),Z6602,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3351,Z7477,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3682,(R Z7805 u47 47),(R u68 Z163 68)⟩,⟨(R u86 Z1104 86),Z4667,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u68 Z1860 68),Z5805,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),Z6939,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3840,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),Z5293,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2077 u103 103),Z6082,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2914 57),(R Z7134 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z611 15),Z4286,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1388,(R Z5420 u103 103),Z1388,Z1388⟩,⟨(R u124 Z2287 124),Z6406,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7365 u31 31),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z894,Z4486,Z894,Z894⟩,⟨(R u32 Z1620 32),Z5568,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2585,Z6719,Z2585,Z2585⟩,⟨Z3417,Z7573,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R (R Z7657 u31 31) u47 47),(R u65 Z21 65)⟩,⟨Z958,(R Z4528 u103 103),Z958,Z958⟩,⟨Z1739,Z5679,Z1739,Z1739⟩,⟨Z2660,Z6796,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z212 65),Z3732,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1128 86),Z4708,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1937,Z5841,Z1937,Z1937⟩,⟨(R u117 Z2782 117),(R Z7007 u31 31),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u42 Z456 42),Z3910,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1310,(R Z5329 u103 103),Z1310,Z1310⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6174,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u121 Z2944 121),Z7195,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4337,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1447,Z5476,Z1447,Z1447⟩,⟨(R u46 (R u42 Z2360 42) 46),(R Z6498 u31 31),(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z7428,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3585,Z7706,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),Z4614,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1788,Z5701,Z1788,Z1788⟩,⟨(R u124 Z2694 124),(R Z6860 u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3780,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1163,Z5207,Z1163,Z1163⟩,⟨(R Z1975 u110 110),Z5923,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2821 53),(R Z7050 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4212 u103 103),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1331,(R Z5365 u103 103),Z1331,Z1331⟩,⟨Z2217,Z6262,Z2217,Z2217⟩,⟨(R u57 Z3010 57),(R Z7254 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z758,Z4374,Z758,Z758⟩,⟨Z1498,Z5504,Z1498,Z1498⟩,⟨(R u46 Z2469 46),Z6549,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R (R Z7458 u31 31) u47 47),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3627,(R Z7770 u31 31),(R u4 Z145 4)⟩,⟨(R u53 Z1041 53),Z4644,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1831 4),(R Z5741 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z6910,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3823,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1202 32),Z5256,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2042,Z6042,Z2042,Z2042⟩,⟨(R u128 Z2893 128),(R Z7109 u31 31),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4256,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1370,Z5401,Z1370,Z1370⟩,⟨Z2238,Z6354,Z2238,Z2238⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7296,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4413,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5553,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6622,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3357,Z7495,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3690,Z7821,(R u68 Z167 68)⟩,⟨(R u86 Z1110 86),Z4673,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1865,Z5816,Z1865,Z1865⟩,⟨(R u117 Z2744 117),Z6944,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3866,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1265 121),Z5299,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2081 u103 103),Z6102,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2921 57),(R (R Z7142 u31 31) u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4293,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1392,Z5429,Z1392,Z1392⟩,⟨Z2332,Z6418,Z2332,Z2332⟩,⟨(R u124 Z3102 124),(R Z7385 u47 47),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u86 Z901 86),Z4492,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5575,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2606,Z6725,Z2606,Z2606⟩,⟨Z3427,Z7595,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z7673,(R u65 Z25 65)⟩,⟨Z967,(R Z4538 u103 103),Z967,Z967⟩,⟨(R Z1760 u106 106),Z5683,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2665,(R Z6809 u31 31),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z219 65),Z3739,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1135,Z4716,Z1135,Z1135⟩,⟨Z1947,Z5846,Z1947,Z1947⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7014,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3942,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1314,Z5336,Z1314,Z1314⟩,⟨(R u46 (R u42 Z2153 42) 46),Z6193,(R u46 (R u42 Z2153 42) 46),(R u46 (R u42 Z2153 42) 46)⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7200,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4349,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1470 u31 31),Z5484,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2428,Z6510,Z2428,Z2428⟩,⟨(R u128 Z3244 128),Z7434,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3594,(R Z7730 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z4623,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,(R Z5718 u103 103),Z1799,Z1799⟩,⟨(R u124 Z2701 124),(R Z6871 u47 47),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u15 Z295 15),Z3787,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1172,Z5220,Z1172,Z1172⟩,⟨(R Z1998 u47 47),Z5982,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2836 117),Z7070,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z545 u79 79),Z4230,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1338,(R Z5369 u103 103),Z1338,Z1338⟩,⟨Z2222,Z6302,Z2222,Z2222⟩,⟨(R u57 Z3014 57),(R (R Z7262 u31 31) u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4389,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1504 32),Z5523,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u128 Z2486 128),Z6562,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3321,Z7463,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3641,(R Z7782 u31 31),(R u4 Z154 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4648,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u4 Z1837 4),Z5789,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),(R Z6923 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3829,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u86 Z1212 86),(R Z5266 u103 103),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2056,Z6061,Z2056,Z2056⟩,⟨(R u128 Z2899 128),(R Z7115 u47 47),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4266,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1375,Z5407,Z1375,Z1375⟩,⟨Z2242,(R Z6366 u31 31),Z2242,Z2242⟩,⟨(R u124 Z3087 124),(R Z7304 u47 47),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z864,Z4418,Z864,Z864⟩,⟨Z1597,Z5559,Z1597,Z1597⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6646,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,(R Z7513 u31 31),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3710,Z7835,(R u68 Z171 68)⟩,⟨(R u86 Z1116 86),Z4685,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u53 Z1885 53),Z5821,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),Z6964,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3875,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5305,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6122,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2929 57),(R Z7160 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4305,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1400 32),Z5447,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2342 u110 110),Z6442,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7400,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z914,Z4498,Z914,Z914⟩,⟨Z1680,Z5582,Z1680,Z1680⟩,⟨Z2610,(R Z6739 u31 31),Z2610,Z2610⟩,⟨Z3465,(R Z7620 u47 47),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3563,Z7680,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R Z4548 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1764 u106 106),Z5688,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2672,Z6827,Z2672,Z2672⟩⟩,⟨⟨(R Z250 u14 14),Z3758,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1153 u31 31),Z4730,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1962,Z5855,Z1962,Z1962⟩,⟨(R u53 Z2807 53),(R Z7024 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z500 15),Z4192,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1319,Z5354,Z1319,Z1319⟩,⟨(R u42 Z2160 42),Z6206,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7229 u31 31),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4356,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1474,Z5490,Z1474,Z1474⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6533 u31 31),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3256,(R Z7441 u47 47),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3613,(R Z7736 u31 31),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),Z4628,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1815,(R Z5730 u103 103),Z1815,Z1815⟩,⟨(R u124 Z2706 124),Z6895,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z328 u79 79),Z3793,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1177,Z5228,Z1177,Z1177⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨(R Z2857 u103 103),Z7074,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z554 4),Z4236,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1349,Z5388,Z1349,Z1349⟩,⟨Z2228,(R Z6314 u31 31),Z2228,Z2228⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7269 u47 47),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4394,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u86 Z1531 86),Z5527,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u128 Z2490 128),(R Z6582 u31 31),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3333,(R Z7471 u47 47),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3674,(R (R Z7794 u31 31) u47 47),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),Z4656,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),Z5800,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),Z6933,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3833,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,Z5285,Z1235,Z1235⟩,⟨Z2071,Z6070,Z2071,Z2071⟩,⟨(R u128 Z2903 128),Z7126,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4280,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1381,Z5413,Z1381,Z1381⟩,⟨(R u124 Z2274 124),Z6378,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7338,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z888,Z4480,Z888,Z888⟩,⟨(R (R Z1603 u79 79) u96 96),Z5564,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2581,(R Z6678 u47 47),Z2581,Z2581⟩,⟨Z3382,Z7540,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z175,Z3721,Z175,Z175⟩,⟨(R u86 Z1120 86),Z4691,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u117 Z1905 117),Z5827,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,(R Z6983 u31 31),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z422 65),Z3879,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5316 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R Z6134 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),(R Z7179 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4311,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1422,Z5452,Z1422,Z1422⟩,⟨Z2347,(R Z6458 u31 31),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7412,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z935,Z4507,Z935,Z935⟩,⟨(R u65 Z1698 65),(R Z5657 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6753,Z2634,Z2634⟩,⟨Z3493,Z7637,Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35058 ok35058)
