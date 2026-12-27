import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33797 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 7231970441589584003104) (lf 90117)) (node (lf 8338730055520019054755) (lf 1080981567373705302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 9372080995515052818484) (lf 13356277955) (lf 13356277955)) (node (lf 16108036264) (lf 1044959920468590648) (lf 16108036264) (lf 16108036264))) (node (node (lf 1384593) (lf 3441009) (lf 990899682509619256) (lf 1384593)) (node (lf 24741897609229) (lf 16107044892) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698520779) (lf 14630568026) (lf 14698520779) (lf 14698520779)) (node (lf 1144046262788145326) (lf 720652912501719052) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14026940559) (lf 86870479110174) (lf 14026940559) (lf 14026940559)) (node (lf 11216124826914795094032) (lf 139648580960286) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178595529) (lf 9371927891819419615318) (lf 132505178595529) (lf 132505178595529)) (node (lf 16913440948) (lf 6936768483318561112078) (lf 16913440948) (lf 16913440948))) (node (node (lf 14564139161) (lf 688133) (lf 14564139161) (lf 14564139161)) (node (lf 1107989974287270054) (lf 139649654702126) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1558312547588464714) (lf 1022407285433204758) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 3326217) (lf 882786897133862932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138823) (lf 3440973) (lf 990906277968871456) (lf 1138823)) (node (lf 56628003282983) (lf 139647037456484) (lf 56628003282983) (lf 56628003282983)) (node (lf 109964384813188) (lf 7896134307331279798330) (lf 109964384813188) (lf 109964384813188)) (node (lf 1958125) (lf 1022435875822960708) (lf 1958125) (lf 1958125))) (node (node (lf 1400971) (lf 3187075) (lf 972880879913992252) (lf 1400971)) (node (lf 103915728511117) (lf 1080977167783411740) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 9298086866831360507980) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057856721) (lf 7231979437793722482700) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 918828887084204039) (lf 14161207443) (lf 14161207443)) (node (lf 3959840787) (lf 9298140884738121613342) (lf 3959840787) (lf 3959840787)) (node (lf 6107586627) (lf 1022398488668962828) (lf 6107586627) (lf 6107586627)) (node (lf 1693417238545760312) (lf 882783598598979598) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 33537319477269) (lf 16107217008) (lf 33537319477269) (lf 33537319477269)) (node (lf 11585104751533025091626) (lf 981880382318870574) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 52232909873183) (lf 1022420480244023328) (lf 52232909873183) (lf 52232909873183)) (node (lf 3162391) (lf 990879889018322966) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1155205) (lf 3473751) (lf 855774095462613028) (lf 1155205)) (node (lf 7046832169) (lf 1144001175226662940) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 9372080998813587701818) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 1044959922616074328) (lf 7584194661) (lf 7584194661))) (node (node (lf 918828891447050372) (lf 139646903238663) (lf 990906280384790596) (lf 918828891447050372)) (node (lf 34637904994343) (lf 1080983764853276700) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 1080976068271980620) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 990873291411587086) (lf 974899) (lf 974899))) (node (node (lf 84023517438318590189256710) (lf 95666437783598) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 11543412780) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1044959917515800588) (lf 1761367) (lf 1761367)) (node (lf 16980549853) (lf 675621314274443284) (lf 16980549853) (lf 16980549853))) (node (node (lf 52231030431759) (lf 112159246549068) (lf 52231030431759) (lf 52231030431759)) (node (lf 33538661785629) (lf 1135002771931316270) (lf 33538661785629) (lf 33538661785629)) (node (lf 1777873) (lf 936838889090973732) (lf 1777873) (lf 1777873)) (node (lf 3195173) (lf 846759199626461206) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204817) (lf 3424613) (lf 855780692532379696) (lf 204817)) (node (lf 3959808043) (lf 98962892029980) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 138552290541646) (lf 14564270277) (lf 14564270277)) (node (lf 7584211047) (lf 6936642381429482881036) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842271574581174406) (lf 774706006252159006) (lf 1044956073117417542) (lf 7600842271574581174406)) (node (lf 131403384938639) (lf 8855220868584682405918) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781587041621250719886) (lf 1080977167783608398) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859795) (lf 6789122473134578204686) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 1144013270325116980) (lf 5972893719) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 98967723868206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 972895731106496662) (lf 1022407285298987028) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2089213) (lf 990888684977258516) (lf 2089213) (lf 2089213))) (node (node (lf 18144022470681) (lf 117656670355540) (lf 18144022470681) (lf 18144022470681)) (node (lf 69823216705583) (lf 8043708256622689763380) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798886) (lf 1044959919260631078) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178801) (lf 1044917583902130198) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155655) (lf 3309887) (lf 846764697184600096) (lf 155655)) (node (lf 55528894341157) (lf 1144031962157006934) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 117660227125306) (lf 14161600707) (lf 14161600707)) (node (lf 131957033337000) (lf 1022435875286089788) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 1646761) (lf 3391859) (lf 1044956072177893432) (lf 1646761)) (node (lf 33538124849165) (lf 112155823800348) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 835684) (lf 13893197963) (lf 13893197963)) (node (lf 62129722695761) (lf 7674638245168773726220) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11879587985) (lf 1080950781048127518) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849681) (lf 7896134291938117009438) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027432137) (lf 1135024762163871830) (lf 14027432137) (lf 14027432137)) (node (lf 974935) (lf 8560081961807954444302) (lf 974935) (lf 974935))) (node (node (lf 12550660235) (lf 14362001413) (lf 12550660235) (lf 12550660235)) (node (lf 1107989973884518550) (lf 918829988340924462) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14832853195) (lf 1022425977131155478) (lf 14832853195) (lf 14832853195)) (node (lf 3293453) (lf 936830092662407188) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3457359) (lf 8560262115688654241824) (lf 1204363)) (node (lf 11745435815) (lf 139646903238758) (lf 11745435815) (lf 11745435815)) (node (lf 56630151028807) (lf 9371873833230728282170) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941675) (lf 1022431477910601798) (lf 1941675) (lf 1941675))) (node (node (lf 42333143965709) (lf 3416479) (lf 882809986878046270) (lf 42333143965709)) (node (lf 130304812884133) (lf 6711574556) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 112157031825484) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057660081) (lf 7305793435686459179020) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 29139004465171) (lf 981879285692973100) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 1134993975838294046) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1022408384273760268) (lf 14430134419) (lf 14430134419)) (node (lf 1007675) (lf 990906276760911886) (lf 1007675) (lf 1007675))) (node (node (lf 1279055281669775372) (lf 16912523388) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 12685107379) (lf 8043744282121173909550) (lf 12685107379) (lf 12685107379)) (node (lf 69825364418591) (lf 1022435873407041568) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293463) (lf 990882088041611286) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1105927) (lf 3359067) (lf 6789194543922755797030) (lf 1105927)) (node (lf 12416524455) (lf 1144008871808172060) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 119860458373196) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 127558583386206) (lf 8389501029) (lf 8389501029))) (node (node (lf 81604190059559036492267526) (lf 98959536390151) (lf 8560262135479863541828) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 139646433263644) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104501263) (lf 981897974504915022) (lf 52232104501263) (lf 52232104501263)) (node (lf 111830139851395718072385586) (lf 6789077437138304417806) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671562903) (lf 12080685108) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025196665124454420) (lf 11543560236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 1022407284896333838) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980353213) (lf 6789122476433113088020) (lf 16980353213) (lf 16980353213))) (node (node (lf 10805829783) (lf 113258623828046) (lf 10805829783) (lf 10805829783)) (node (lf 11658617006051033448476) (lf 113261777895476) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 120960776274080) (lf 124805576376356) (lf 120960776274080) (lf 120960776274080)) (node (lf 3162407) (lf 990899680227917846) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598041) (lf 3359079) (lf 8560181059691454447664) (lf 598041)) (node (lf 11745468587) (lf 12482723868) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 819284) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 990873291277369356) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731791) (lf 10603446279) (lf 120960238469200) (lf 2214731791)) (node (lf 8781505959783715651726) (lf 9371756724247253647390) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 9372081009808703979598) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 7674566188674247294990) (lf 2007157) (lf 2007157))) (node (node (lf 3825475609) (lf 12482723847) (lf 3825475609) (lf 3825475609)) (node (lf 12416606375) (lf 102266258800686) (lf 12416606375) (lf 12416606375)) (node (lf 1108003719927611542) (lf 1022420479438716948) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162371) (lf 7010609506107596963860) (lf 3162371) (lf 3162371))) (node (node (lf 1297054836638023696) (lf 131948912214021) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12819325103) (lf 1080962874132299828) (lf 12819325103) (lf 12819325103)) (node (lf 62129454243941) (lf 1022431476434206768) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309873) (lf 738678306127511584) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3260741) (lf 855771896439357472) (lf 548875)) (node (lf 99517413499043) (lf 1080983766262743130) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530505150531) (lf 131953878499386) (lf 55530505150531) (lf 55530505150531)) (node (lf 892971) (lf 1022424880303865918) (lf 892971) (lf 892971))) (node (node (lf 2885787659) (lf 3539315) (lf 990899682778054716) (lf 2885787659)) (node (lf 90673421238057828838834188) (lf 1080976068271767580) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 16107044966) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992432) (lf 6936804511016068513804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1204243) (lf 1134993976576671774) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328744) (lf 86868264386590) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16174948497) (lf 1144034160576086106) (lf 16174948497) (lf 16174948497)) (node (lf 17114783959) (lf 846754801579950094) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698373259) (lf 14630469637) (lf 14698373259) (lf 14698373259)) (node (lf 1405154423310975000) (lf 7896134300734210031662) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16980353243) (lf 138003474464790) (lf 16980353243) (lf 16980353243)) (node (lf 3293455) (lf 1044956069761974292) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3260753) (lf 8560036937906308562980) (lf 1597587)) (node (lf 2751782949) (lf 1144052852743716988) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 9298122885732774887482) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 1044959921408114758) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 936853182406590526) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 139646433132572) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 963882477289128012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174948529) (lf 936825694615896076) (lf 16174948529) (lf 16174948529))) (node (node (lf 83417800140907063963435012) (lf 1080958476085460999) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 95669054717996) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369477) (lf 1022420478901846028) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056379) (lf 1044956069359321102) (lf 2056379) (lf 2056379))) (node (node (lf 34636831121431) (lf 17046741118) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227824150620029098) (lf 981880383124226094) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913288357382577569822) (lf 1044959918857977888) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3490079) (lf 747680007824130070) (lf 3490079) (lf 3490079)))) (node (node (node (lf 581639) (lf 3490139) (lf 8560118003799113007142) (lf 581639)) (node (lf 15637749925) (lf 95664357097500) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 138552156323916) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 7231763265011608305676) (lf 8389500973) (lf 8389500973))) (node (node (lf 113810124972175) (lf 229383) (lf 7969930297422576746566) (lf 113810124972175)) (node (lf 97318524510351) (lf 1144046255204073500) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300615) (lf 963883576800755790) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007251) (lf 7674521152677973508110) (lf 2007251) (lf 2007251))) (node (node (lf 118208171532435) (lf 98964972666932) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702859493557) (lf 8855355984270085161004) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038389123694614) (lf 936826794463068174) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529118) (lf 7969714097152671875092) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 105014166282391) (lf 981897977524863054) (lf 105014166282391) (lf 105014166282391)) (node (lf 139100906021037) (lf 12080414772) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859747) (lf 1022420480646676518) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 990900779739562006) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253511) (lf 3359083) (lf 8560262124484747264048) (lf 1253511)) (node (lf 11745452195) (lf 1144016568389681180) (lf 11745452195) (lf 11745452195)) (node (lf 5167996995) (lf 17046683732) (lf 5167996995) (lf 5167996995)) (node (lf 8523735087) (lf 990874390789013516) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473613) (lf 927828393583034398) (lf 127558113624158) (lf 3288473613)) (node (lf 62125695688749) (lf 113260301500446) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434513) (lf 1144034160575987796) (lf 62127843434513) (lf 62127843434513)) (node (lf 958517) (lf 8560009904213916385294) (lf 958517) (lf 958517))) (node (node (lf 10805780631) (lf 102263507681338) (lf 10805780631) (lf 10805780631)) (node (lf 16577454265) (lf 113261375242286) (lf 16577454265) (lf 16577454265)) (node (lf 5973385241) (lf 936830092997951508) (lf 5973385241) (lf 5973385241)) (node (lf 3449251) (lf 846758100114833428) (lf 3449251) (lf 3449251))) (node (node (lf 88521290481808) (lf 139646433132551) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551866543) (lf 9298122882434240004148) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243881) (lf 1022420481854636088) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227961) (lf 7674638256163890004000) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 882793494203629600) (lf 1138821)) (node (lf 810740302977712260) (lf 8926314596) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926090784102505085681668) (lf 7896125300132025040954) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811083) (lf 124809335259198) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 3424633) (lf 891816086621175868) (lf 13624254603)) (node (lf 95119232770189) (lf 963883575726948380) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 139654083887216) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194321) (lf 7969840193544191967244) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013707411) (lf 810742494416699399) (lf 12013707411) (lf 12013707411)) (node (lf 1080961228892078224) (lf 8043744273325080887326) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107603027) (lf 1144046255204073572) (lf 6107603027) (lf 6107603027)) (node (lf 7047159865) (lf 855762000834707470) (lf 7047159865) (lf 7047159865))) (node (node (lf 119859250970762) (lf 835589) (lf 119859250970762) (lf 119859250970762)) (node (lf 1531963) (lf 8855364992568851546158) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 1022407286104293408) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227925) (lf 6936696430122569564182) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3490133) (lf 6936804524210208047140) (lf 106501)) (node (lf 3288670245) (lf 927828389891653660) (lf 3288670245) (lf 3288670245)) (node (lf 927851487757353094) (lf 102261427306554) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056363) (lf 1044959922079203408) (lf 2056363) (lf 2056363))) (node (node (lf 112711552868493) (lf 3441023) (lf 7674737355146901635140) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 1080981565829988380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 8855419052257054507084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958547) (lf 1044956069225103372) (lf 958547) (lf 958547))) (node (node (lf 98966046916740) (lf 11677319173) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339638579221) (lf 837764095402262572) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308436063486623764) (lf 1022431474018287628) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1711436586065756220) (lf 6789077440436839301140) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 52231030448159) (lf 963882479369502796) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570860085) (lf 1080959575597547566) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832836769) (lf 1022420480512458788) (lf 14832836769) (lf 14832836769)) (node (lf 3277089) (lf 828744801116946454) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3342687) (lf 8560118009296671146032) (lf 1630343)) (node (lf 1400875) (lf 927840484519739420) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 119860592590926) (lf 14027399367) (lf 14027399367)) (node (lf 16980484301) (lf 990869992742436876) (lf 16980484301) (lf 16980484301))) (node (node (lf 113811198828687) (lf 6845333511) (lf 990910678565584966) (lf 113811198828687)) (node (lf 131404458762415) (lf 8043555122140730982430) (lf 131404458762415) (lf 131404458762415)) (node (lf 113813078204559) (lf 9298140911126400680014) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023635) (lf 8559964868217642598414) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 98962757812231) (lf 1253401) (lf 1253401)) (node (lf 134702859460773) (lf 9371909854331165917228) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441649815) (lf 124804099981326) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457101795695841518534718) (lf 6936714443421567451156) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12819095695) (lf 1080977167783411719) (lf 12819095695) (lf 12819095695)) (node (lf 138551150198956) (lf 139650057355316) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280612) (lf 936839988602601510) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 990910675344359446) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253509) (lf 3539307) (lf 990895284463042616) (lf 1253509)) (node (lf 12550758539) (lf 14362001436) (lf 12550758539) (lf 12550758539)) (node (lf 6107521091) (lf 131955757547606) (lf 6107521091) (lf 6107521091)) (node (lf 16175194287) (lf 6936696424625011425292) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436219409) (lf 963857190602063902) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 10604019742) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716465226405969936) (lf 1144046255204073556) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7852564565) (lf 7305658328797149446158) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 13691314252) (lf 12416393365) (lf 12416393365)) (node (lf 12819161239) (lf 11677761582) (lf 12819161239) (lf 12819161239)) (node (lf 119311374549144) (lf 138003474448404) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211529) (lf 990896381558767636) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 117656804687958) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 1144013269855141940) (lf 17114325151) (lf 17114325151)) (node (lf 7047258153) (lf 1022431476971077688) (lf 7047258153) (lf 7047258153)) (node (lf 3391803) (lf 7010591498306157215776) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3244349) (lf 7674692299359418548256) (lf 155653)) (node (lf 1351717) (lf 1135024762768031830) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 112162668904506) (lf 13624713411) (lf 13624713411)) (node (lf 131957033337000) (lf 1022424880169648188) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 1646737) (lf 3457393) (lf 990906279579484216) (lf 1646737)) (node (lf 33538393350181) (lf 16912449564) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 131956025983066) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 8560009903114404757516) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 86870344908830) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914660876304) (lf 7896125284738862252062) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16174948559) (lf 117654590095446) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 7674638246268285353998) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576596) (lf 1089620) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1107989974287270038) (lf 7600977388355065577518) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1558312547387064394) (lf 1022408384944848918) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3195149) (lf 8560172037099036901396) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3457357) (lf 936836689732173856) (lf 1204359)) (node (lf 10846892702916925472774) (lf 131948912361479) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 112163408068740) (lf 927843784531230778) (lf 112163408068740) (lf 112163408068740)) (node (lf 1941731) (lf 124809335308356) (lf 1941731) (lf 1941731))) (node (node (lf 1663115) (lf 3219847) (lf 120958896291900) (lf 1663115)) (node (lf 130304812916909) (lf 1135020364117164060) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 9371873843126332932172) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057856689) (lf 7969849200743446724620) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1466515) (lf 927836090164428844) (lf 1466515) (lf 1466515)) (node (lf 1482931) (lf 9371927861033094037534) (lf 1482931) (lf 1482931)) (node (lf 6107586579) (lf 1022399588180606988) (lf 6107586579) (lf 6107586579)) (node (lf 1024123) (lf 7969885230639977381902) (lf 1024123) (lf 1024123))) (node (node (lf 33537319477261) (lf 16107044871) (lf 33537319477261) (lf 33537319477261)) (node (lf 11585104750433446281258) (lf 1080959575597416494) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 69825364451359) (lf 1022424878290599968) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211543) (lf 720658410059857942) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1220741) (lf 3178841) (lf 8560145024297365651492) (lf 1220741)) (node (lf 7046897705) (lf 11543085084) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 113263388508236) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 15235514462) (lf 8389533805) (lf 8389533805))) (node (node (lf 918828891648401540) (lf 86870344319004) (lf 936856480941473860) (lf 918828891648401540)) (node (lf 26941189316623) (lf 1144034160575987740) (lf 26941189316623) (lf 26941189316623)) (node (lf 61029271347279) (lf 1144026463994691660) (lf 61029271347279) (lf 61029271347279)) (node (lf 811091) (lf 666610816484802574) (lf 811091) (lf 811091))) (node (node (lf 10256777027746147745798) (lf 963865986829303854) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538661720085) (lf 117659287601196) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721031) (lf 666610816820346894) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549821) (lf 8559964871516177481748) (lf 16980549821) (lf 16980549821))) (node (node (lf 10551960982613844549654) (lf 1080976068271767559) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 68723570810925) (lf 102266661453876) (lf 68723570810925) (lf 68723570810925)) (node (lf 14564335777) (lf 1022431475628900388) (lf 14564335777) (lf 14564335777)) (node (lf 3227941) (lf 990896381692985366) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335889) (lf 3457381) (lf 8560145030894435418160) (lf 335889)) (node (lf 3154468875) (lf 1080962874132037660) (lf 3154468875) (lf 3154468875)) (node (lf 15638012101) (lf 139651802185806) (lf 15638012101) (lf 15638012101)) (node (lf 8523751535) (lf 7010429357724455305228) (lf 8523751535) (lf 8523751535))) (node (node (lf 7600842271574514024582) (lf 810734803271188510) (lf 990910679236673616) (lf 7600842271574514024582)) (node (lf 7010555477762724118670) (lf 98966650126366) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074416656526) (lf 1135020364117360718) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1859763) (lf 6936696425724523053070) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 1144013269854748679) (lf 2214797333) (lf 2214797333)) (node (lf 9002857884217955877012) (lf 7600869301964008489006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068054) (lf 1022408384810631188) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2089201) (lf 792714904586289172) (lf 2089201) (lf 2089201))) (node (node (lf 18144022470673) (lf 117656804573268) (lf 18144022470673) (lf 18144022470673)) (node (lf 69823216705567) (lf 8855364995867386429492) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214755541699262988326) (lf 1022418282294476848) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211569) (lf 6789140497428692369440) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286727) (lf 3350935) (lf 8560136014899087638560) (lf 286727)) (node (lf 88253503491431971867082756) (lf 119855693725786) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 119859250413626) (lf 14161633475) (lf 14161633475)) (node (lf 909421) (lf 124809335242812) (lf 909421) (lf 909421))) (node (node (lf 7379454317793767374980) (lf 3424627) (lf 990896384243122236) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 963882476215304220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 16107044964) (lf 14698504387) (lf 14698504387)) (node (lf 62129722499121) (lf 7969786150348663422988) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14027071633) (lf 1134993975837704197) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833321) (lf 8043708244528061857822) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948557) (lf 9372081014206750490710) (lf 16174948557) (lf 16174948557)) (node (lf 8523800679) (lf 990893082621181966) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698143883) (lf 14362386518) (lf 14698143883) (lf 14698143883)) (node (lf 1515577) (lf 9298077843139431333934) (lf 1515577) (lf 1515577)) (node (lf 14698569931) (lf 1022431474689376278) (lf 14698569931) (lf 14698569931)) (node (lf 3162383) (lf 990910675210141716) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3178833) (lf 120957017243680) (lf 1335435)) (node (lf 11745419427) (lf 1144046255673950320) (lf 11745419427) (lf 11745419427)) (node (lf 56630687948871) (lf 963872580610719802) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958115) (lf 1022435875957178438) (lf 1958115) (lf 1958115))) (node (node (lf 42334217805837) (lf 3441021) (lf 7674737351848366751806) (lf 42334217805837)) (node (lf 130303739076749) (lf 6845792284) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 1135019264605585484) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145169) (lf 990899679556829196) (lf 16175145169) (lf 16175145169))) (node (node (lf 29139004497941) (lf 94566926286892) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532083) (lf 1144001175227252766) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 792710506875322380) (lf 14698569923) (lf 14698569923)) (node (lf 2072827) (lf 990910674807488526) (lf 2072827) (lf 2072827))) (node (node (lf 1279055281468375052) (lf 16912449543) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12685107371) (lf 9298122879135705120814) (lf 12685107371) (lf 12685107371)) (node (lf 69825364353055) (lf 124809335013408) (lf 69825364353055) (lf 69825364353055)) (node (lf 3326231) (lf 738672808569372694) (lf 3326231) (lf 3326231)))) (node (node (node (lf 122887) (lf 3391835) (lf 990888686185218086) (lf 122887)) (node (lf 15637749927) (lf 11677319196) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 13691027532) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 5460875833932270125068) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370651179753903570950) (lf 98965106622492) (lf 120959433162820) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169870) (lf 131948912361500) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 1080977167783460942) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023669) (lf 6936651389728249266190) (lf 2023669) (lf 2023669))) (node (node (lf 118208171548823) (lf 12080021511) (lf 118208171548823) (lf 118208171548823)) (node (lf 103915996995749) (lf 131952938975276) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151174) (lf 1022408384407977998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9335178535360133824700) (lf 6936696429023057936404) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805829775) (lf 963883578881130574) (lf 10805829775) (lf 10805829775)) (node (lf 11658900734476825231388) (lf 12080283700) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 827491) (lf 1044959919126413348) (lf 827491) (lf 827491)) (node (lf 3211559) (lf 882787996645490710) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598057) (lf 3408231) (lf 990906279042613296) (lf 598057)) (node (lf 11611234467) (lf 927843783054671900) (lf 11611234467) (lf 11611234467)) (node (lf 8560262142083443769540) (lf 835668) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927759) (lf 666609716973174796) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473615) (lf 10604306462) (lf 1044956073788506192) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 102265185058846) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434573) (lf 117654455763028) (lf 62127843434573) (lf 62127843434573)) (node (lf 1024117) (lf 7969714093854136991758) (lf 1024117) (lf 1024117))) (node (node (lf 5972959257) (lf 918836587491065914) (lf 5972959257) (lf 5972959257)) (node (lf 12416606359) (lf 837765195048108078) (lf 12416606359) (lf 12416606359)) (node (lf 1777753) (lf 1022421578950361108) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 7674692292762348781588) (lf 3195139) (lf 3195139))) (node (node (lf 1297054836503805968) (lf 131948912214023) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819325087) (lf 1144013269855010868) (lf 12819325087) (lf 12819325087)) (node (lf 7047274597) (lf 1022435874480783408) (lf 7047274597) (lf 7047274597)) (node (lf 3375413) (lf 6936723457217891975200) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 8560145022098342395936) (lf 286739)) (node (lf 99517413531813) (lf 1080983766396960858) (lf 99517413531813) (lf 99517413531813)) (node (lf 55530505183301) (lf 138550948364346) (lf 55530505183301) (lf 55530505183301)) (node (lf 909411) (lf 936853182742134846) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 3252619) (lf 882808887366418492) (lf 9597722763)) (node (lf 103915728511147) (lf 1135019264605519900) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 16912449638) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510795824) (lf 990893082486964236) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1543675923) (lf 1144001175697211422) (lf 1543675923) (lf 1543675923)) (node (lf 8855234388183685070992) (lf 1080950779504394270) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8855378520966094717072) (lf 9372081016405773746266) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2089207) (lf 7305766415188206534670) (lf 2089207) (lf 2089207))) (node (node (lf 102265185779850) (lf 14630821978) (lf 102265185779850) (lf 102265185779850)) (node (lf 12416622761) (lf 8043708253324154880046) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766861) (lf 124804636852246) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326223) (lf 1044916484390502420) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3342673) (lf 6789194542823244169252) (lf 1597603)) (node (lf 3288670247) (lf 783713199668314140) (lf 3288670247) (lf 3288670247)) (node (lf 118211393167559) (lf 9371909862027747311674) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859787) (lf 1022435876628267088) (lf 1859787) (lf 1859787))) (node (node (lf 81000834017453136398098436) (lf 3359103) (lf 990910678028714046) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 981902372551442460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 9298122895628379537484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8892402629997261095088) (lf 990910674673270796) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 83418980840614172431630340) (lf 1135001673023848492) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824083) (lf 98967589650476) (lf 12550824083) (lf 12550824083)) (node (lf 64327403610181) (lf 1022421578413490188) (lf 64327403610181) (lf 64327403610181)) (node (lf 2072701) (lf 1044913185855619086) (lf 2072701) (lf 2072701))) (node (node (lf 52229017165847) (lf 17046683655) (lf 52229017165847) (lf 52229017165847)) (node (lf 1548349) (lf 8855419035764380090414) (lf 1548349) (lf 1548349)) (node (lf 12913288357382309134366) (lf 1022408385884373028) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3178785) (lf 990888685111476246) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1171591) (lf 3539291) (lf 846767995719483430) (lf 1171591)) (node (lf 12416589993) (lf 1080959575597105180) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 139651667968076) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 7305550241306580729868) (lf 7315497005) (lf 7315497005))) (node (node (lf 113811198713999) (lf 1105948) (lf 990906280519008326) (lf 113811198713999)) (node (lf 105015240155303) (lf 1144052852273938460) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300559) (lf 9298122896727891165262) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007219) (lf 7969669057857863204878) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 963869285229969460) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 9371873825534146887724) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 1022431474152505358) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529086) (lf 990879888884105236) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014166282383) (lf 113258623959118) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971885) (lf 12080431156) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930430971941) (lf 1022421580158320678) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375405) (lf 891795195900248086) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384583) (lf 3391851) (lf 120958090985520) (lf 1384583)) (node (lf 12550791339) (lf 13690830876) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 119861129461846) (lf 6107537483) (lf 6107537483)) (node (lf 7449731119) (lf 675616916227932172) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957261) (lf 927828393717252126) (lf 5435957261) (lf 5435957261)) (node (lf 62125695688745) (lf 10603888670) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396576851988690042896) (lf 131948912361556) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566565) (lf 990882087504740366) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 102263641899066) (lf 12416393367) (lf 12416393367)) (node (lf 12416508055) (lf 11677630510) (lf 12416508055) (lf 12416508055)) (node (lf 12691760790363645214744) (lf 1022431474555158548) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3514795) (lf 8560136008302017871892) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 981902375437156438) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866527) (lf 981883681524891700) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047274569) (lf 1022424879901212728) (lf 7047274569) (lf 7047274569)) (node (lf 3277113) (lf 990888685782564896) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 8560172043696106668064) (lf 1204357)) (node (lf 810742502000967812) (lf 9060532324) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115943860034904068) (lf 918836585276473402) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 811051) (lf 1044959920871243838) (lf 811051) (lf 811051))) (node (node (lf 1171595) (lf 3449251) (lf 990906279847919676) (lf 1171595)) (node (lf 103915460059277) (lf 981897974504865820) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531337228) (lf 139654889193596) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175194289) (lf 990895281510252556) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161191059) (lf 11543814188) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 963857188521689118) (lf 1466419) (lf 1466419)) (node (lf 5704933443) (lf 1135039055815114854) (lf 5704933443) (lf 5704933443)) (node (lf 1693418338862825560) (lf 7305793436785970806798) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 119859250872458) (lf 1089638) (lf 119859250872458) (lf 119859250872458)) (node (lf 34638710399027) (lf 9298086850338686091310) (lf 34638710399027) (lf 34638710399027)) (node (lf 69825364451415) (lf 1022408385615937568) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277077) (lf 7231844335302459260950) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3359063) (lf 990893084097576996) (lf 172037)) (node (lf 3825541157) (lf 963857187447488540) (lf 3825541157) (lf 3825541157)) (node (lf 963880284776317062) (lf 1080966172667314234) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1663147) (lf 120960775381080) (lf 1663147) (lf 1663147))) (node (node (lf 774698310208405636) (lf 3473791) (lf 891820484667686980) (lf 774698310208405636)) (node (lf 1433647) (lf 1135024762163740700) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 9371927886321861476428) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 5534689832924518449166) (lf 958515) (lf 958515))) (node (node (lf 98966248267908) (lf 11678031918) (lf 98966248267908) (lf 98966248267908)) (node (lf 29140480991253) (lf 9371783753541599313964) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974708232082422267924) (lf 1022435872064864268) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1711436586065690684) (lf 7010438369321756573716) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 34636696838159) (lf 981896877879017548) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064438813) (lf 1135002771931299886) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810641) (lf 1022421580024102948) (lf 1810641) (lf 1810641)) (node (lf 3293473) (lf 7305757412386998288406) (lf 3293473) (lf 3293473)))) (node (node (node (lf 139271) (lf 3514795) (lf 990895283926171696) (lf 139271)) (node (lf 3154485291) (lf 98961684070428) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 13825245262) (lf 14564270279) (lf 14564270279)) (node (lf 16980484269) (lf 639588119208902668) (lf 16980484269) (lf 16980484269))) (node (node (lf 6420178585566483398790) (lf 138547391594524) (lf 972886377472131142) (lf 6420178585566483398790)) (node (lf 131403519221903) (lf 9371720695450234617886) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532684431) (lf 9371927887421373104206) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023603) (lf 6051252710184853962766) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 98964972814388) (lf 1677910037) (lf 1677910037)) (node (lf 6936804533563976614036) (lf 9371927868729675431980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1044959917650018318) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783935) (lf 7231862348601457147924) (lf 17114783935) (lf 17114783935))) (node (node (lf 105014031999119) (lf 1135020364721520718) (lf 105014031999119) (lf 105014031999119)) (node (lf 138551150149804) (lf 8855355988668131672116) (lf 138551150149804) (lf 138551150149804)) (node (lf 107598678076771388835266596) (lf 1022431475763118118) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522861) (lf 972859989193064470) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384581) (lf 3285391) (lf 990896383974686776) (lf 1384581)) (node (lf 6862972516324592599178) (lf 14630469660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107521035) (lf 138552827412566) (lf 6107521035) (lf 6107521035)) (node (lf 17114718415) (lf 7010483400919983849484) (lf 17114718415) (lf 17114718415))) (node (node (lf 9731956877) (lf 963857190736281630) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 10604036126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448525) (lf 981902373222563926) (lf 14027448525) (lf 14027448525)) (node (lf 7852564533) (lf 7674593210272011567118) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877013) (lf 13825064965) (lf 14563877013) (lf 14563877013)) (node (lf 16577454247) (lf 11677777966) (lf 16577454247) (lf 16577454247)) (node (lf 1794139) (lf 124804502634516) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 855765299369590804) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 117656670486614) (lf 11476967587) (lf 11476967587)) (node (lf 140200551768223) (lf 1080962874132447284) (lf 140200551768223) (lf 140200551768223)) (node (lf 7584161865) (lf 1022435875017654328) (lf 7584161865) (lf 7584161865)) (node (lf 3440955) (lf 990893083829141536) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3277117) (lf 7969840204539308245024) (lf 548869)) (node (lf 55528894275619) (lf 1135024762902249558) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 113262180548666) (lf 14161584323) (lf 14161584323)) (node (lf 15638003880) (lf 1022425979681292348) (lf 15638003880) (lf 15638003880))) (node (node (lf 1384601) (lf 3482023) (lf 990910677626060856) (lf 1384601)) (node (lf 26941055082509) (lf 17046683676) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 138553095848026) (lf 13893198019) (lf 13893198019)) (node (lf 62129856913489) (lf 6936768482219049484300) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879456909) (lf 86870479126558) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849709) (lf 918821192113684510) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448465) (lf 1080981565830103126) (lf 14027448465) (lf 14027448465)) (node (lf 1040503) (lf 990888684574605326) (lf 1040503) (lf 1040503))) (node (node (lf 12550660243) (lf 688135) (lf 12550660243) (lf 12550660243)) (node (lf 1107986675349635222) (lf 7896125293534955274286) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12765696389844703002698) (lf 1022420479572934678) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244301) (lf 891794096388620308) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3490125) (lf 8560226086891635212320) (lf 1335431)) (node (lf 10847144904496058220550) (lf 138547391594598) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112163609419908) (lf 8855364999165921312826) (lf 112163609419908) (lf 112163609419908)) (node (lf 2056429) (lf 124807723860036) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 3375485) (lf 1044956072446328892) (lf 1155085)) (node (lf 130304007577741) (lf 1144027563506122780) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 963882476215369804) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177937) (lf 990896381021896716) (lf 16175177937) (lf 16175177937))) (node (node (lf 1728659) (lf 94566926155820) (lf 1728659) (lf 1728659)) (node (lf 12550840499) (lf 86868264517662) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 1022405085738827788) (lf 14698602707) (lf 14698602707)) (node (lf 1040507) (lf 990900779202691086) (lf 1040507) (lf 1040507))) (node (node (lf 33537050976269) (lf 16107233392) (lf 33537050976269) (lf 33537050976269)) (node (lf 11585104751532957909034) (lf 1135002771931168814) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418639) (lf 1022425977802244128) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 8560009908611962896406) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1351813) (lf 3227993) (lf 990899681167441956) (lf 1351813)) (node (lf 11342766245) (lf 918828887084204060) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 13690896460) (lf 5436416071) (lf 5436416071)) (node (lf 7584194637) (lf 127558113624163) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 94566925828124) (lf 8560226106682844512324) (lf 1171471)) (node (lf 34637904994319) (lf 6845923356) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784527) (lf 9372026965513663807564) (lf 52232238784527) (lf 52232238784527)) (node (lf 811059) (lf 6124994650483552600078) (lf 811059) (lf 811059))) (node (node (lf 10256777031044749778950) (lf 95664357097479) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 93091568025198314593337380) (lf 119858310889516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775720983) (lf 1022398488803180558) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980484317) (lf 6051252713483388846100) (lf 16980484317) (lf 16980484317))) (node (node (lf 10551960982613844549646) (lf 1144026464464650316) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 68723570810909) (lf 8855274923874838855732) (lf 68723570810909) (lf 68723570810909)) (node (lf 1777825) (lf 1022435873675477028) (lf 1777825) (lf 1777825)) (node (lf 3260709) (lf 855766398881218582) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598033) (lf 3506533) (lf 990899681972748336) (lf 598033)) (node (lf 3959775267) (lf 1135006070465789980) (lf 3959775267) (lf 3959775267)) (node (lf 14564335817) (lf 14362001492) (lf 14564335817) (lf 14564335817)) (node (lf 7584211023) (lf 7231790286609372577804) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 10603446277) (lf 972891875030270032) (lf 1187857)) (node (lf 8781505959783715651750) (lf 7600869293167915466782) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071971074416623758) (lf 1144027563506319438) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1728691) (lf 7010483402019495477262) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 12482723845) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424645268) (lf 7896017207143898185774) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 1022413882368851988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072817) (lf 6936804515414115024916) (lf 2072817) (lf 2072817))) (node (node (lf 10625473221738958618640) (lf 119855693643860) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216607263) (lf 963869282075836468) (lf 69823216607263) (lf 69823216607263)) (node (lf 108203214782563297027211302) (lf 1022420481317765168) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244337) (lf 6936714450018637217824) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 7231979448788838760480) (lf 155659)) (node (lf 88255274414891845003001860) (lf 119855827943514) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 12483067962) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893027) (lf 138003474776124) (lf 893027) (lf 893027))) (node (node (lf 1138699) (lf 3473779) (lf 7674728343549600366652) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 981896874993221660) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698504331) (lf 16912449636) (lf 14698504331) (lf 14698504331)) (node (lf 62129454063665) (lf 990888684440387596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 1134993976442454046) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 9371873817837565493278) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027432081) (lf 1080983764853358682) (lf 14027432081) (lf 14027432081)) (node (lf 8523800663) (lf 828740403070435342) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698373279) (lf 14362001415) (lf 14698373279) (lf 14698373279)) (node (lf 3825639465) (lf 9371864819434403758126) (lf 3825639465) (lf 3825639465)) (node (lf 1126020867820241098) (lf 1022435872735952918) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3244303) (lf 972858889681436692) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3211601) (lf 1044956070567280672) (lf 1597579)) (node (lf 783718705347707014) (lf 1144046255204073479) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98530627489893313900199942) (lf 963872581550260282) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056431) (lf 124809335324742) (lf 2056431) (lf 2056431))) (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 891817186132803646) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 131948912214044) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 1144026463994544204) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145137) (lf 882782499087351820) (lf 16175145137) (lf 16175145137))) (node (node (lf 46731190542357) (lf 94564711235591) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466531) (lf 9372026940224896368670) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 1022413881831981068) (lf 14698569875) (lf 14698569875)) (node (lf 2089211) (lf 972855591146553358) (lf 2089211) (lf 2089211))) (node (node (lf 1302559) (lf 16912539772) (lf 1302559) (lf 1302559)) (node (lf 12819325107) (lf 9371909855430677545006) (lf 12819325107) (lf 12819325107)) (node (lf 12913288357382577635406) (lf 138003474546720) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3375389) (lf 6789149499130388987926) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3440987) (lf 8560081975002093977638) (lf 188423)) (node (lf 11879653541) (lf 95663149137948) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 13691043916) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 5903597691702104670220) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723237347941498886) (lf 229381) (lf 1044956072983199812) (lf 81605370723237347941498886)) (node (lf 91277957943849737030778894) (lf 138546787434524) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465358) (lf 8043744299713359953998) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056437) (lf 7231799294908138962958) (lf 2056437) (lf 2056437))) (node (node (lf 14429659287) (lf 918833288956182580) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447589) (lf 138550008840236) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 1022413881966198798) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 7010483405318030360596) (lf 2089087) (lf 2089087))) (node (node (lf 12819112095) (lf 963883579015348302) (lf 12819112095) (lf 12819112095)) (node (lf 103916399665325) (lf 117659824472116) (lf 103916399665325) (lf 103916399665325)) (node (lf 843875) (lf 1022413883576811558) (lf 843875) (lf 843875)) (node (lf 3227943) (lf 8560172038198548529174) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605869320014184452) (lf 3424615) (lf 8560226095687728234544) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 963872580610506780) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 16107044948) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 8559955859918876213260) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957263) (lf 918821194328277022) (lf 120960775340120) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 837756398820868126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523155985) (lf 117654589980756) (lf 44535523155985) (lf 44535523155985)) (node (lf 958565) (lf 990879888481452046) (lf 958565) (lf 958565))) (node (node (lf 5973155865) (lf 102263507550266) (lf 5973155865) (lf 5973155865)) (node (lf 12819308711) (lf 9297996778346138517550) (lf 12819308711) (lf 12819308711)) (node (lf 5973401685) (lf 1022424877485293588) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 7969840197942238478356) (lf 3293443) (lf 3293443))) (node (node (lf 10805829785) (lf 138547391594580) (lf 10805829785) (lf 10805829785)) (node (lf 17114325179) (lf 8043744285419708792884) (lf 17114325179) (lf 17114325179)) (node (lf 57731273498665) (lf 124809335144496) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424565) (lf 6936768493214165762080) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 7305793446681575456800) (lf 548883)) (node (lf 6641602578041397330052) (lf 1135026961791287386) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 139650460008506) (lf 55531042054213) (lf 55531042054213)) (node (lf 909387) (lf 1022431477373730878) (lf 909387) (lf 909387))) (node (node (lf 1155211) (lf 3375481) (lf 7969885255928744820796) (lf 1155211)) (node (lf 97318390292621) (lf 1144026463994478620) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386436) (lf 17046683750) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175194345) (lf 7010609501709550452748) (lf 16175194345) (lf 16175194345))) (node (node (lf 10134659219) (lf 1144001175831429150) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 1134993975838146590) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728595) (lf 138546787434596) (lf 1728595) (lf 1728595)) (node (lf 2023639) (lf 7674701296663068655630) (lf 2023639) (lf 2023639))) (node (node (lf 119857371824266) (lf 14630469639) (lf 119857371824266) (lf 119857371824266)) (node (lf 12416622745) (lf 927837187461464110) (lf 12416622745) (lf 12416622745)) (node (lf 16980353229) (lf 137998776385558) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 6493974572352735019030) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 990888686051000356) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 837756396002066460) (lf 3825541159) (lf 3825541159)) (node (lf 118211393151171) (lf 981886980059775034) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859755) (lf 124809335406672) (lf 1859755) (lf 1859755))) (node (node (lf 95117487743115) (lf 3383707) (lf 120959030509630) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 117654455762972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 9371909871923351961676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974965) (lf 972854491634925580) (lf 974965) (lf 974965))) (node (node (lf 810731505810817156) (lf 1144008872278605868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 7896017206044386557996) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1022424876948422668) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436586065756268) (lf 5903633724897170210836) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 34636831121423) (lf 17046757502) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064504365) (lf 9371927869829187059758) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832836817) (lf 1022413883442593828) (lf 14832836817) (lf 14832836817)) (node (lf 3211553) (lf 792716004097916950) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3277151) (lf 990896382766727206) (lf 1237127)) (node (lf 15637815465) (lf 12080021532) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 13825114190) (lf 7047159881) (lf 7047159881)) (node (lf 16175177933) (lf 7674485122781442850828) (lf 16175177933) (lf 16175177933))) (node (node (lf 113810124955787) (lf 119855693643804) (lf 936857580453101638) (lf 113810124955787)) (node (lf 97318524477583) (lf 94568603549726) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 9371909873022863589454) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056439) (lf 990874390923231246) (lf 2056439) (lf 2056439))) (node (node (lf 14429708439) (lf 981883683739484212) (lf 14429708439) (lf 14429708439)) (node (lf 134702591025301) (lf 8043744281021662281772) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1022435872199081998) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902398014) (lf 720657310548230164) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671546511) (lf 113258623975502) (lf 10671546511) (lf 10671546511)) (node (lf 103916332548268) (lf 131953475846196) (lf 103916332548268) (lf 103916332548268)) (node (lf 57731139018789) (lf 1022424878693253158) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391789) (lf 990906277297782806) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1646727) (lf 3457387) (lf 1044956071641022512) (lf 1646727)) (node (lf 11745452171) (lf 13825064988) (lf 11745452171) (lf 11745452171)) (node (lf 5167996939) (lf 14362116182) (lf 5167996939) (lf 5167996939)) (node (lf 17114734831) (lf 8559964867118130970636) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288604689) (lf 86870344761374) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688721) (lf 117658348077086) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901283135817486237712) (lf 138546787434580) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566549) (lf 738668410522861582) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877015) (lf 1080966174076698682) (lf 14563877015) (lf 14563877015)) (node (lf 12819259543) (lf 117659421818926) (lf 12819259543) (lf 12819259543)) (node (lf 14564384969) (lf 1022435872601735188) (lf 14564384969) (lf 14564384969)) (node (lf 3383707) (lf 7231979442191768993812) (lf 3383707) (lf 3383707))) (node (node (lf 2885984291) (lf 981902375571374166) (lf 2885984291) (lf 2885984291)) (node (lf 12819226783) (lf 98962892423220) (lf 12819226783) (lf 12819226783)) (node (lf 7584161893) (lf 1022425979412856888) (lf 7584161893) (lf 7584161893)) (node (lf 3309881) (lf 792721501656055840) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 8560181050895361425440) (lf 1335429)) (node (lf 810742502202318980) (lf 131948912345095) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 918844288368394372) (lf 9298077849736501100602) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 614443) (lf 1022425980218163268) (lf 614443) (lf 614443))) (node (node (lf 11476787339) (lf 3473785) (lf 936852082894962748) (lf 11476787339)) (node (lf 103915728511141) (lf 113256409186332) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 927853679062138956) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507191877809) (lf 846753702068322316) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237139) (lf 11543830572) (lf 1237139) (lf 1237139)) (node (lf 3959857203) (lf 9298122870339612098590) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 9372081028500401651824) (lf 5704933395) (lf 5704933395)) (node (lf 1693418338862825528) (lf 7674728318260832927758) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 981886983952547978) (lf 835591) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 94905178124558541550665770) (lf 9371873826633658515502) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909938719) (lf 1022413883174158368) (lf 52232909938719) (lf 52232909938719)) (node (lf 3293461) (lf 7305631311597431685142) (lf 3293461) (lf 3293461)))) (node (node (node (lf 303109) (lf 3408215) (lf 8560118002699601379364) (lf 303109)) (node (lf 7046766629) (lf 981871586225405980) (lf 7046766629) (lf 7046766629)) (node (lf 963883583378350214) (lf 9298239979323086733370) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9224444023323630321834) (lf 124809335472216) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 918813498284261508) (lf 3506559) (lf 8560181070686570725444) (lf 918813498284261508)) (node (lf 26941189349415) (lf 1144031961552699420) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523139655) (lf 112157031956556) (lf 44535523139655) (lf 44535523139655)) (node (lf 974947) (lf 5903624714399380570126) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 11677319175) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 112161729380396) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308434414017740820) (lf 124809334849548) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14020088513050675347516) (lf 7969669061156398088212) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 52228882882575) (lf 112159112331340) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860077) (lf 1144009971320258606) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832771233) (lf 1022424878559035428) (lf 14832771233) (lf 14832771233)) (node (lf 3326241) (lf 7969840199041750106134) (lf 3326241) (lf 3326241)))) (node (node (node (lf 204807) (lf 3375461) (lf 846773493277622320) (lf 204807)) (node (lf 3959791659) (lf 981883680853491740) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 13825261646) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 6051198665889813790732) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600770206283894702214) (lf 139646903238684) (lf 8560262136579375169606) (lf 7600770206283894702214)) (node (lf 96218744414351) (lf 95668115193886) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071971074416656582) (lf 113256543584334) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056419) (lf 6125039686479826386958) (lf 2056419) (lf 2056419))) (node (node (lf 2214797335) (lf 1080962875541815348) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759972) (lf 1080958476085919788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1022399588717477908) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114718399) (lf 990882087907393556) (lf 17114718399) (lf 17114718399))) (node (node (lf 855771900802154638) (lf 1144027563976278094) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564735) (lf 9371864822732938641460) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 1022435873809694758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408175) (lf 120956346155030) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646725) (lf 3375473) (lf 855785090578890808) (lf 1646725)) (node (lf 1417261) (lf 819228) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 139652339056726) (lf 13893214411) (lf 13893214411)) (node (lf 17114718383) (lf 7674566187574735667212) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715087) (lf 981871589245796382) (lf 10805715087) (lf 10805715087)) (node (lf 91882494582086001678942224) (lf 131951999451166) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595533) (lf 981902373356781654) (lf 132505178595533) (lf 132505178595533)) (node (lf 7852433461) (lf 7969741115451901263886) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416458905) (lf 13825515598) (lf 12416458905) (lf 12416458905)) (node (lf 16577454231) (lf 131953073193006) (lf 16577454231) (lf 16577454231)) (node (lf 12765696389844703002698) (lf 1044959918052671508) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260681) (lf 8560145015501272629268) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 117656804704342) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196232862) (lf 9298239976024551850036) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7584161833) (lf 124809335210040) (lf 7584161833) (lf 7584161833)) (node (lf 3473723) (lf 828750298675085344) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3309885) (lf 990895282852429856) (lf 90119)) (node (lf 55528894308389) (lf 1144031962022789206) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 12482936890) (lf 13624729795) (lf 13624729795)) (node (lf 131957033337000) (lf 1022431477239513148) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 1646745) (lf 3359091) (lf 120958627856440) (lf 1646745)) (node (lf 33538393350157) (lf 927853678659469340) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698537163) (lf 139652607492186) (lf 14698537163) (lf 14698537163)) (node (lf 62129856716849) (lf 7231916387398939181068) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940557) (lf 1080950780913909790) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849705) (lf 918821192247902238) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178595473) (lf 1080981565830119510) (lf 132505178595473) (lf 132505178595473)) (node (lf 974951) (lf 792711606051405838) (lf 974951) (lf 974951))) (node (node (lf 14698143891) (lf 1106004) (lf 14698143891) (lf 14698143891)) (node (lf 1107989974287171734) (lf 8043699246124900122670) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14832853203) (lf 1022424877619511318) (lf 14832853203) (lf 14832853203)) (node (lf 3260685) (lf 990906277163565076) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3440975) (lf 972865486751203360) (lf 1597575)) (node (lf 10847144907794660253702) (lf 138547525812326) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1630279) (lf 9298086856935755857978) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 1044959921273897028) (lf 1941707) (lf 1941707))) (node (node (lf 42333143932939) (lf 3391869) (lf 990899682912272446) (lf 42333143932939)) (node (lf 103915460010125) (lf 117653516222492) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 112156897607756) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177905) (lf 855760901323079692) (lf 16175177905) (lf 16175177905))) (node (node (lf 1220629) (lf 963864887183458348) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 1080950779504525342) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 1022407284762116108) (lf 14430134467) (lf 14430134467)) (node (lf 1007707) (lf 891790797853736974) (lf 1007707) (lf 1007707))) (node (node (lf 1279055281669775380) (lf 16912449541) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 12819341499) (lf 1144009971320127534) (lf 12819341499) (lf 12819341499)) (node (lf 52232641437727) (lf 1022431475360464928) (lf 52232641437727) (lf 52232641437727)) (node (lf 3277079) (lf 6125057705276382412822) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1613957) (lf 3277145) (lf 1044956070835716132) (lf 1613957)) (node (lf 11879653543) (lf 94564711235612) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 117661435084876) (lf 5973286983) (lf 5973286983)) (node (lf 7584194605) (lf 127558584336488) (lf 7584194605) (lf 7584194605))) (node (node (lf 43433863667727) (lf 98964972404764) (lf 972885277960503364) (lf 43433863667727)) (node (lf 34637770743847) (lf 131948912345116) (lf 34637770743847) (lf 34637770743847)) (node (lf 52232104534087) (lf 963883575726997582) (lf 52232104534087) (lf 52232104534087)) (node (lf 679987) (lf 6493929531958414721038) (lf 679987) (lf 679987))) (node (node (lf 118207768879251) (lf 837768495663366196) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025198314593337364) (lf 11543543852) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1022405085873045518) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980484285) (lf 6493974571253223391252) (lf 16980484285) (lf 16980484285))) (node (node (lf 10551960982613777367054) (lf 1144026464598868044) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723570745373) (lf 112162266251316) (lf 68723570745373) (lf 68723570745373)) (node (lf 1712289) (lf 124809335046180) (lf 1712289) (lf 1712289)) (node (lf 3309861) (lf 8560145016600784257046) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335897) (lf 3539301) (lf 8560172052492199690288) (lf 335897)) (node (lf 3959775243) (lf 1144013269854748700) (lf 3959775243) (lf 3959775243)) (node (lf 15638077641) (lf 14630469716) (lf 15638077641) (lf 15638077641)) (node (lf 7584210991) (lf 7674512144379207122956) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973581) (lf 10604290078) (lf 8560262142076933308496) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 8855247890182446678046) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071970524325265550) (lf 9372026966613175435342) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9224480056518695862450) (lf 7231844330904412749838) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893717) (lf 12483338298) (lf 5972893717) (lf 5972893717)) (node (lf 12819308723) (lf 8043591159733843034158) (lf 12819308723) (lf 12819308723)) (node (lf 1108004270018969750) (lf 1022418280415428628) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17047716080) (lf 990893083023835156) (lf 17047716080) (lf 17047716080))) (node (node (lf 10625473221738958618640) (lf 8926298196) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1432179320012783646) (lf 98962758074420) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1908841) (lf 1022424879364341808) (lf 1908841) (lf 1908841)) (node (lf 3260721) (lf 7010501426313609642016) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3227973) (lf 990896382364074016) (lf 286731)) (node (lf 88255274414894044227608580) (lf 119855693742170) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 12483084346) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 1044959920737026108) (lf 893003) (lf 893003))) (node (node (lf 1006739467) (lf 3506547) (lf 7969876248729490063420) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 112156897542172) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8043708269824413548682) (lf 17046683748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577312605488510992464) (lf 792710506539778060) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7674638256168252850316) (lf 1134993975837704199) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 797232803100295312) (lf 963857187447930910) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16174948553) (lf 1080983764853375066) (lf 16174948553) (lf 16174948553)) (node (lf 7986798679) (lf 990895281644470286) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698373267) (lf 14362402902) (lf 14698373267) (lf 14698373267)) (node (lf 3825639449) (lf 927837186387722286) (lf 3825639449) (lf 3825639449)) (node (lf 14832853197) (lf 124809334931478) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 120956211937300) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3244369) (lf 1044923081460269088) (lf 1335443)) (node (lf 1384489) (lf 1144046255808168048) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 8855401027962940342330) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958091) (lf 124807858077766) (lf 1958091) (lf 1958091))) (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 990906279982137406) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 138546787287068) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 963882477154910284) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789224625) (lf 990906276626694156) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46732801187861) (lf 94564845453319) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466515) (lf 9372080983420424912926) (lf 1466515) (lf 1466515)) (node (lf 981902380672499858) (lf 1022418279878557708) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056411) (lf 120955809284110) (lf 2056411) (lf 2056411))) (node (node (lf 18144022421519) (lf 17046683653) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325099) (lf 981880382990008366) (lf 12819325099) (lf 12819325099)) (node (lf 12913148743045081579550) (lf 124805307940896) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3490077) (lf 990883187553255446) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3473755) (lf 990893084231794726) (lf 319495)) (node (lf 12416524453) (lf 963865983540641820) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 131955086458956) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 6936615359831718608908) (lf 8389501005) (lf 8389501005))) (node (node (lf 81605370723245044590043142) (lf 1089564) (lf 1044942872669569092) (lf 81605370723245044590043142)) (node (lf 105015240155307) (lf 1135039055815114780) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644899552838074382) (lf 963883576666538062) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007267) (lf 7305586271203111387150) (lf 2007267) (lf 2007267))) (node (node (lf 10671546515) (lf 927840488210939956) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447573) (lf 139649520484396) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511405016791359471638) (lf 1022424877082640398) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826438225983) (lf 7674566191972782178324) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521357582479) (lf 981897977390645326) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021045) (lf 119858847760436) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859779) (lf 1022418281623388198) (lf 1859779) (lf 1859779)) (node (lf 3260711) (lf 7674737329858134196246) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187975) (lf 3457383) (lf 990910677089189936) (lf 1187975)) (node (lf 11611234443) (lf 1080966172666970140) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 16912449620) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 7010438364923710062604) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731789) (lf 918821194462494750) (lf 1044956074325377112) (lf 2214731789)) (node (lf 1450033) (lf 112160789856286) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 1144031961552699476) (lf 62127843434569) (lf 62127843434569)) (node (lf 958549) (lf 720654012013346830) (lf 958549) (lf 958549))) (node (node (lf 10268893333) (lf 963872583764852794) (lf 10268893333) (lf 10268893333)) (node (lf 12819308695) (lf 112161863598126) (lf 12819308695) (lf 12819308695)) (node (lf 5973385289) (lf 1022425976996937748) (lf 5973385289) (lf 5973385289)) (node (lf 3416479) (lf 990895282047123476) (lf 3416479) (lf 3416479))) (node (node (lf 10805829777) (lf 139646903238740) (lf 10805829777) (lf 10805829777)) (node (lf 105015911243935) (lf 8855401024664405458996) (lf 105015911243935) (lf 105015911243935)) (node (lf 7584161895) (lf 1044959919931719728) (lf 7584161895) (lf 7584161895)) (node (lf 3178809) (lf 7010555469509138186272) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 990899680899006496) (lf 77978150488493595035746308)) (node (lf 774711505958748292) (lf 1144034161046044762) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55531042086981) (lf 7600977394952135344186) (lf 55531042086981) (lf 55531042086981)) (node (lf 909355) (lf 1022435875420307518) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 3408249) (lf 990900782289698876) (lf 11476770955)) (node (lf 103915460059301) (lf 113255335444508) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124497688531386380) (lf 138554572243056) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507192074417) (lf 7674692288364302270476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220755) (lf 810742499852582956) (lf 1220755) (lf 1220755)) (node (lf 1080961229026295952) (lf 1144001175227105310) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5839167571) (lf 1135039055815114852) (lf 5839167571) (lf 5839167571)) (node (lf 7986683961) (lf 990896381156114446) (lf 7986683961) (lf 7986683961))) (node (node (lf 119859250970770) (lf 1089636) (lf 119859250970770) (lf 119859250970770)) (node (lf 101716906541208) (lf 927837187595681838) (lf 101716906541208) (lf 101716906541208)) (node (lf 138553297944780) (lf 1044959918186889238) (lf 138553297944780) (lf 138553297944780)) (node (lf 3195157) (lf 6789122477532624715798) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3424597) (lf 8560081973902582349860) (lf 1089541)) (node (lf 7046766631) (lf 10603446300) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 9371927876426256826426) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056395) (lf 124808529166416) (lf 2056395) (lf 2056395))) (node (node (lf 112711552835723) (lf 3408255) (lf 1044956072580546622) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 117654589980700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 981896875798642764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 120955675066380) (lf 958563) (lf 958563))) (node (node (lf 83572884127876) (lf 1144008871808172039) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339638579237) (lf 102266124582956) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308436063486623812) (lf 1022425976460066828) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 14020088513050675347516) (lf 6124994653782087483412) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 52229017165839) (lf 927853682350473292) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064504349) (lf 95664357539886) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810649) (lf 1022418281489170468) (lf 1810649) (lf 1810649)) (node (lf 3244321) (lf 990893083158052886) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3318163) (lf 990893084902883376) (lf 1368199)) (node (lf 15637881001) (lf 918833285130780700) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 117661569302606) (lf 13490512069) (lf 13490512069)) (node (lf 16175177901) (lf 7969633027961332547596) (lf 16175177901) (lf 16175177901))) (node (node (lf 113811198697611) (lf 8926298140) (lf 8560226107782356140102) (lf 113811198697611)) (node (lf 105015240155279) (lf 7895981169550786134046) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858267791) (lf 981897975176052814) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023651) (lf 675618015739559950) (lf 2023651) (lf 2023651))) (node (node (lf 7895918115861830975622) (lf 98964972798004) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 9298122878036193493036) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 124809334865934) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544365527102) (lf 8560009907512451268628) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819095703) (lf 1080977169192976462) (lf 12819095703) (lf 12819095703)) (node (lf 138551150198964) (lf 138550545711156) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280644) (lf 1022425978204897318) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440941) (lf 936831192174034966) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1187973) (lf 3506539) (lf 1044931877553291312) (lf 1187973)) (node (lf 12550758563) (lf 688156) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 14362132566) (lf 6107553867) (lf 6107553867)) (node (lf 16175194319) (lf 6493974566855176880140) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436088337) (lf 86870478979102) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 119857371365406) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716465226540187664) (lf 139646433280084) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389566517) (lf 6936723447322287325198) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780629) (lf 13691297868) (lf 10805780629) (lf 10805780629)) (node (lf 12013854871) (lf 119858445107246) (lf 12013854871) (lf 12013854871)) (node (lf 14564384921) (lf 124809334915092) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 7674701299961603538964) (lf 3178761) (lf 3178761))) (node (node (lf 2886000675) (lf 117656670470230) (lf 2886000675) (lf 2886000675)) (node (lf 17114325167) (lf 1080962874132430900) (lf 17114325167) (lf 17114325167)) (node (lf 7047258185) (lf 936849884207251512) (lf 7047258185) (lf 7047258185)) (node (lf 3359035) (lf 6936804522011184791584) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 7969930276531855818784) (lf 1597573)) (node (lf 1368103) (lf 139646903238756) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 927843783457488954) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 109412288176133264657432618) (lf 1022431477776384068) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624270987) (lf 3506553) (lf 990910677894496316) (lf 13624270987)) (node (lf 97318390243469) (lf 113256543404060) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 7896134317226884448332) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177961) (lf 8560136003903971360780) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013723795) (lf 918828890909671468) (lf 12013723795) (lf 12013723795)) (node (lf 3959840803) (lf 9371909846634584522782) (lf 3959840803) (lf 3959840803)) (node (lf 6107619411) (lf 1022395190134030348) (lf 6107619411) (lf 6107619411)) (node (lf 1693418338862694456) (lf 990899679691046926) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 18143888187405) (lf 16107044869) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751533025091634) (lf 963865983540953134) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364451407) (lf 1022418281220735008) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326229) (lf 7969714098252183502870) (lf 3326229) (lf 3326229)))) (node (node (node (lf 565253) (lf 3424599) (lf 990895283120865316) (lf 565253)) (node (lf 3825606697) (lf 1134993975837704220) (lf 3825606697) (lf 3825606697)) (node (lf 963883583311200390) (lf 9372026955618059157562) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941613) (lf 124809066037336) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 7969930296323065118788) (lf 7527046280383705464964)) (node (lf 26941189349391) (lf 119853479051292) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232238784583) (lf 1080976068271964236) (lf 52232238784583) (lf 52232238784583)) (node (lf 974931) (lf 7010429358823966933006) (lf 974931) (lf 974931))) (node (node (lf 10256524826167014998022) (lf 11678048302) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 33538930286613) (lf 113261241024556) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486509076) (lf 124803965763596) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1711436585663037500) (lf 990874391325884436) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 52231030431767) (lf 112156897542151) (lf 52231030431767) (lf 52231030431767)) (node (lf 68723570860061) (lf 1080959575597563950) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810593) (lf 1022425978070679588) (lf 1810593) (lf 1810593)) (node (lf 3178789) (lf 990895282181341206) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335879) (lf 3391845) (lf 990896383437815856) (lf 335879)) (node (lf 3154468899) (lf 98962757812252) (lf 3154468899) (lf 3154468899)) (node (lf 14027399365) (lf 131955220676686) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 6493920523659648335884) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 139646432673799) (lf 120959567380550) (lf 7600842263877932630150)) (node (lf 105015105872015) (lf 783713203426541598) (lf 105015105872015) (lf 105015105872015)) (node (lf 936862535504150670) (lf 1080977167783592014) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056403) (lf 6493974567954688507918) (lf 2056403) (lf 2056403))) (node (node (lf 3825410071) (lf 1144013269854748677) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759956) (lf 1080958476085936172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108004270019068102) (lf 1022405086275698708) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1148555360443678910) (lf 6936768486617095995412) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1318945) (lf 1144027564110495822) (lf 1318945) (lf 1318945)) (node (lf 34638576082975) (lf 7896134304032744914996) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563847118798918) (lf 124809335062566) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457327) (lf 1044956069896192022) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253521) (lf 3408241) (lf 8560145035292481929272) (lf 1253521)) (node (lf 26941055131685) (lf 835612) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980291) (lf 14630551642) (lf 13758980291) (lf 13758980291)) (node (lf 16040714415) (lf 990879888347234316) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879456911) (lf 86870344892446) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914795126800) (lf 138549069316126) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448521) (lf 9298140915524447191126) (lf 14027448521) (lf 14027448521)) (node (lf 16980549813) (lf 990883187016384526) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563942553) (lf 13825531982) (lf 14563942553) (lf 14563942553)) (node (lf 855785096216887446) (lf 138550143057966) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1558312547588464722) (lf 1022405086409916438) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3293449) (lf 990899680093700116) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 1080981567239487574) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 9372026952319524274228) (lf 4765294659) (lf 4765294659)) (node (lf 16108036296) (lf 124806918553656) (lf 16108036296) (lf 16108036296)) (node (lf 3506491) (lf 7010609512704666730528) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p33797 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a415947d790c2226c3eb523b9dc20d0475e47fb8ff61b2291cc2091b7148de1188de0a447488c036486d80da488c059482790da226c413523586560e02431c88510c548ce396873105ae0ff2918c6690bbd1dee449877b00d948be41981e710161ef2916c4f7240b4814036522b95ba0f84575520780da481c10552298de619242e5836106be080c1d985d90e6e489e430889b115548960b9808a85a70b4c11647a191421e82905c17d2415222645488890d9147fe8ff87a48f2f228c3cb5215a42a07aa911d2110ef148863db81eaa43f1fa442b8790a2cb044c0a04783a2ca1e0a288c5110115487664d83e116fd486e02a80570711486637d888b9136222c36448459126211290bc7b30f1722843c55215908a47fe44987b699b333648ff8cfe99b3166c2d28cd890831c3c2a588410bbd484e416921191461e0a907c155070948360bf920b8212022a904c05500ae0e12903c7c10ef11df6036877d108d48163bd8893105d480e186808a8f87224c3e15201943e288404541998302022a0cbc1990052065a8ffc59f19a547f66468651168d47ee182867905d147e687d86f50c1e1cd22c2c3a1100216128fbc525081210da8fac389070204740b98156900320044068852907f226c41f51378e5244da8f9c80d100121be442886e916722cc3fb87538e4a1d4c360839ca3e344b445246258c4a18841fc90f2a3df466431e517b8b9a45ea8f6c70b0cd21d428f5c0ff01b947a621585dea3371dd48cd51e78c0247961298396a3c702ac20b8498a3c311f425751df8f7247763be806ca3b71edc3f8c8930fe11fd642b87f4a3b3198c3a8487590ea187a453c657090e46fa3b7c76f114d475e1959182a3ab09cc31e51d3a34e18f28e8c0d909c5473e1369174a39b1cc413983f10cfa0ec436d875e909322d4424519b8e4e16042bf861523351d5e3928756a39719bc3ab51c98cee455a3bac723116622dc3ba876f114a212c8e451098e6244228e4c5810afe183c35c8734a2eb1cc41959174a38f1cc41f9875e862b1c542b44311862a020418851c58e620fb487951c38e2a05541c451c18e2a0e222b3c1550ac3159c36c8560a37f19dc31e51bd8912121401a51bb8e4a1cd48dcd181236f1c9438586690ea517962e685e4a36b11f48c651b38c9e1cfe37a873ea363174411648718eea21c430f473d8e7a187c45288b510e1214632b901d05620c1411647738ee621428d7c59f0e4a46b439a88a50eea2124459911ca35b167c23b866f0e4a1ad435c8751225615f28d5c8a9109546a6051818f091600d28d3c48308fe00d28d2c751225744ac42551a380620652205c0a30816049401a51a187a2196c158519f8bd217828ced17d1171466e35f8750a333173c2e88034a32f1c342d287509047221441151958c8e13ac23780ab092d464e3489191914e22a443f518fa1f221f28c6c65d22ad462e33191898e4a1d4a8c3c0d904e60fbc174518584e60ba28c1c71502aa0e0a8c0d169116545fe3728568a2fb226c436487390e6187a8bdc42b0bc921064378885108145e60828316a2ef187c427888510e945d61f583b0a2e7145c2a551718a4a1c540aa85688ea31c943a8516f83020e5a8b6c5b903b945ae4249169916a22923efc8850fbd1df643d877ca2cf100421c4365808a09140fc821886b70d6c36983648177010415080baa2cb228c3da411b81de079208cc11b02321b9a8b1c3250761458638a8156a0530c8c1c150258db61b942af501fa04a40a4229901ea04b11542289024a2bf07e410b515d80b2101c23e8436a2b7015c134826b0459107e2e7841ea03b091c12282b0a03736942228da6a02b405480e844320354056224844f2029456622b8459095d455e398826d0c79000600880010a6a10628aac0570492022a8a9c23f072104d608b817902694546134865d090218f28a7c17d03e1453602c845d0115452e0928041026d452608b83530269451e8a080bd0cba0ac28a2c3a70325450e23386ab0c0d450602080ba8f83228c3e0513f8022001c000806d085a1ddc40ac8a1102944f6284808aa2731c8c89c8581073e212435d913b8eea229439e51398e461fdc3ff87750ee62294428857f0b021ae4307873ca26f0e8c36385828ee308241e087708ff7222c44d87faa26b045409c51158e5e4452899c72507c6446c88787588ee3105c37c80ab0b96176c43087710fae2084148861d093121de412861f0ee621da898c67f09cd44be0c3818b006944b645a87f6a2571dbc45b5129886a00d2148c6530521449e39283e10ce209843ab910f0741441e2e586fb0c9a441a892c1550ac5448e1928362a2431e94449878ca23f1c54373511d8e4a19bc23b87510d7e15f288dc72507c60eec12e83a0a2330cac37351178e5e149488ac4870b19444e37b865107861cda888c73106560ec2886c725221944161cf86bb220944368868775114a1ce435a86bb0eaa0e7c887c8b70ff322a43fc510d8e4a1fdc459839f0d821d52148c0ab0521442e18e839ca2130cac13983b0a20f08242ed51058742184439b51038e4a212442587750ede229445b87350c161d42880c2610afe1b1c1d250ff8f16228441550fd8c3e22dc439c8a910e543ee39385190af943e645a88b2a1ef02ac0d450f5880e10fa879c7130ebd180603f8085063117fe2ff80890c01) (ReplayFast.packedGroup 6 0x4b4e41c88aea5a3100421b52cf8e6e47c41cf52cd8dda147c2b69228a35f19248d752cb915e1cd2964c0870a4a10cc2ba855f0ac24b1e08e9160a58b109c26e52c3878a1cda960c6f525014afe20c881300d94af62b6854aa577447427052b991364ade38d92b590762252959c889116d4ac613982eca55f0e2c1ae5229882e48a2956c09b01b54aae3b78896a55311bc39e52a78dda17ac38e52a584ae181a951c7790fa2088a950c7e90ef14a7e13983b0a53b4a542c0529b8136038a94cc7790fd20c0294bc5eb23eb192c8fa5229a45243ea94ad16b0e6d4a4e3288736915346ac3b788a8a523050c947c7a10ed94a3604d80dca51704740c9528989f64a1e23e84dca50b175c941c53710722192940c64f0e6949f6130927ca4e3193c938916b0e6949fe24385910b1949f61df873724f747c41d052799052213a938c51f24df11cc2be5265884e177a929c58f0b191cf63918261077e1cf2925c2550c0548c623b857ca45314dc905c83710990c0e3bc87e9060547e6292858ca3eb105c2eb51e984c20e928b2c0ff01c1452612d887489bf18bc26f5147880210ea8a2c7690ed944ee2b6871aa1f711cc87d513780a249c2436c03910d9449639192288b0b1ca42c2510187be440288ec05324dd442e197924a90831734420510588e644da45ad21b23e922a639191f890a3015c42848a38082451a450c7232209226e38791e89133167c88e48938b9a4992448c72524a5223e38a9124911b1ca48854887809a4592442c5cd24610b4e02b82d29107094c905487b8e4a44ea000c44d000121a60bc914890bf02548a245e38b9a178a1d0c7290741175e2e585d6826300ec09845df8b9a177a106c03d0419082e01e820a883300fc20c40b1807202c2056c039015902be01c80ae816700e40594143809a050a0a0c04d028105160268144827f013409f4133807604ca064c04b0191033602580cc8197012c06540cf8096033a112c04f0449088e0278222883700fc20d420f807a083a113c04f044d10be028842e88630144218442d80a210b23aac7250ea917862e685e08fab22a43ea485b9152217a3bfc8b50efd20ee45a8868906322d441d481190f620423e7c87b0f9d1f1643d87c48f0f21ec3c347e790f61f9a3c7c87b0f1d206e43d8830903321ec40d480f9126203a3e6c8930f991e9644987a48f33224c3cc480d912620623edc80d0fb520e642d8838904b216c41247b190b61ec23d7c85b0f5d21d6442887490c322144414859913622623f6c89b0fd920de44d883690af226c430480b90162162409c80b102520ce4058832903b202c40e480990ae2022403c857100d1fa642b87e88fa3215c3e847c790ae1f1a3b5c8a30ed51da645087688f9322843e446c991221b2243cc88f0d911e0644686c88eff221c364461f90f2187a036c78100d91de63bf806c8eef1de4036476d8eee01b200bc76d002d1dae3b58016a4ef105c32586f90932029415b82030bb5467e33085cd233d49d62d183e3073e1b1c39283a10c3a1b0430b875924e722dc425c8a9109615f28e5c72523950e76394839c874b1ca41d2439f8e520e7a1d1c72907451cd639187348e771c8c39d47598e4a1d622c0c7270b0115f6393857c8aff1c9c2bf45838e4e160a2ecc5cb0bb1176e2e585da8ee3194c3b8526380b2498a268c05909a149860299260a3d7014c8f5524d89fa49328fbc05923ed47ee13491faa2c301548b040bb820a02ea8b3c05922cd468613691a0a30f19fc8c351978cde465a8b1c73122c5457e122915e826b010c09a514384ae450a116c057045910ee02c843a887f016421f443980b210e221bc059086d10f602c843ca1eb016487a475f8e5a1d7a879c72d21e5085e02282168b1b1cbc2c640c18082030205ec041017908062e88200881b173c2064139808604e209bc043026d037e02980de81c7014c0715135808644d20abc05502ad038602980e081b7014c06d40dd80a6037205fc041017d030e02080c28277010c09d4215808a085210ec0450439086602282188437011410d441d808e1072211c047084510860238420884b011c21243b18e620ec2889c72322251d2e395874a89a7014c26952578e46495a012c045004948f632b923ca363015c8d8441f808e107a3b4c769002d49c607c8445245949be06d809d013f027c31e526d992e2dfc1788b4ca4d710ec2e784090dcd49a629385290069499e0188029091d499633485e089a70404269926089a31344931c4070871498604f80dca4bf09cc1f482e8a4bb014c02b82e6a4b71934104828aa4b30cac1f591c2a4af1c9c3928d12a4ab01642b052538cda1c2c3ac52518ba218d410c82b2a49f1c2c3868d08a01f19c43348bc09d4b3a947bc819f201d493633b847d09c5492e90d802f023a08b41c45249992610ac63d50b19f1e067c75b4fe99fd23d541a08ffc804b01cc01282189f0b3e2476184c11f0942b678c90b1098242b2923c021004606523fbc7230fed491687c885ca48709841f08671201b1c8c80652418de6192439bc7230e6d1f6644287d8a47f11dc87d51698cee140c27247398e461ce2885c26122150a4e149863ca277147c2cd857ea01b1cdc459d169116520a644288289eeb166c3a84ea1808601040238f75201a067c75047f7a2761fda2a9c5530dcd48f60208045060a)) (q (ReplayFast.packedGroup 6 0x50f693284dca8771cd4a1cd2ab0e354b2e3b98643259550de2ef871b084e15ac2af5435884e13a426e52b98cca17342f792b8a86719ec879543190762292a17c8ad10c21a3aa16c5250abd50ae10894069eeb1c347ba52218ef64882a14c21f24b1509e2fa871aa2331cc488c5425845a0e02a11c48709b94ff69fe85d8a8430c8c38a8382a83f03c417d80ad24221f8aa0ed3fd0e35506e38d9419a56a177aa0bd1890c2e0e72a0ac71d10b22202a09c7190a6d504643887d2a81f218c427540d904a1262a05c5d7092a20964128864a8131cb438987c6a7ef198c38285f527ee46228f0c4fb23c14abe45d88b910c621642ec871d04064aba9fdd3fb1175501e192912306ba05e409b540590b621faa01d3ab117150062fa85d927fa1c729ffc5f50bad4ff642d8896a5bb4b7444e535190c64d429fdc8610d214fe637b83b90e6d4fde8c7868ea7eb1bd439a4147805e00a40a39396a7e70d0410541218242047c37353f1812603ec8a080bd277a036c9f7c47d0cfe4f629f6c0fd27d7072c0f853e9a7c21db29f3c535022604ca9f2c6210c5e12ca25cc4b90c4e12c224fc4ad093e18f2917c0f7245e13ca3cec13107221fd43ce53e382ee04da9f0c7a10f9204fc11181ad0576036a90ac03901e61db2000c001015d01ae035806700c648542b9481d88d218123d5c81d0f55139629a83ff0831137e26f84e4a7bf01440268fd285fb1de43f482fca6cb02149b253dd827e004c11153db8c4218bc25a53d98cba4cd23cfc8130f3d4f5e08a8136a327190c8c953d588921dea8bfc71502aa45fc8e146db8c4e18ec15844a98cb61bfc3a54387893a12a431e437f870e1b6c1bf53d39392167c4f253d1824602541d4819aa79f048c37347c786461b9a0fec1fd043101a6034806500d6082c3e3879d0f124f36098800d01594f2e08b813686ef0ddc37353c98e2a158a9e3c09501794f160508194a6e304c49b88140a787100420e53c1865e00d29dfc08f01994ef604980fb01b91d4e87c912d0ea54eee37186d707094ee639493b710ea1ff445d8752a76f1af436293b5a3124ece887839ca25349a49cb855f02a244a29d8c24d0431464e8c98734a75f093c10b4015a3ba01b43d3881d0286005421653ad88a203dc916539b81264502919c67709fa11f432a84dd24664e6a9d5c8590e394ea62cd92f6a74f1dfc44a5287a44e175a919c67709fa11f42718655250e076491953a581d603a47f853a382f20d3c1cb4edf81ee03b476f53a18a6a296a7adc03b007e00f47ad528788fa13f433b928704ae181422e84dca50f13f433b86550d664a1c0ec924ca6f7114471c528788fa4a1c27186d70dba11f407f82d726f6036c8a38093096537767158ddd0bba3902919c0ff05ae48cc88e539f8f8e1de2678c51f0a2e33c29cdd39b0d654e7637786f117d54e6e12b845d0c094e6640587aaa72f49a42b152d58dee4b529cac70b236e4674442537f8dca158a165c2610595451e22b9146a6f7094c02c847d26f610d4219808b02e6158c370937f084212ca9c9c26b0c794e4642c88b8a71f07cc105538d853e085a9c5c6e10ac54e266be83431b954e1e1dd8a54a70b4e141da83b714854e1659b83c114d14dfe31e84e3052a4dfa9c1c74127031084257537f85ae03fc187537d878a290a9bdc047008212ca9bcc6510e754dde398832b223d4dd60bd813aa6e703f407053718f2e1e8a9b7c09503294db63388758a6d70cac1c153698dd61ce29b3c3c725271bd4949532d8c964cb29b2c07f062d4d8e2398498a6c304bc29e535f8e0a1d529aec1250a5e00b40ca535b834e04bc5f1521381e613e490980b0a6b3193c39d5357823a055a9aad10b045a00ac0ca53538e0a4c929a5c8530ee647cc45e934aa6a3080c2ec534f84121bec2ec534d87ca1d529a5c3e30eae1d5430b86c107494d261f29344a68f0ee444653458ce21d5a9a1c6f50e714d061c58382a67f1c1c445533d865a08b299dc3df23d14ce613482b4a66f09a4174533584d218f25a8c64f16a14cce324865116b94cc628c857ea65f19f41f8875ea65b105c2ed532b88ee19cc267532987521b9a993d1bd0c794c9639a91810ea94c8e328873497d31bdc37a8be8a64319c45df52c38dee4b0a98fc56d0a994c762b6853696a319445a851498ce6452298dc3c50dee1ce298cc0c70ce60b2a401c8030f3204c28efc77f114930f68ef81e497fb18ec15a44cd88ee031c33984cc978b2f145fe83b718792f161e283bf178947be0c8818f075e47ba98bd16b0b014c562a390dea6270c941af5311874e065a987c5c1261e3f6e7ed81af1e594c3e2e385c1204d4c36154863ca57b145c95e530b8f2e1dda984c60f0e694c1e1e7874aa60b0c741d1530384ba0e82980c67f0c794bfe2b5838b0e3d4bf628b8536a5f709b41d85205864a1b9a19cc83710b2222c29c83390e3d13d62298243240a13d297cc773117a1d5297bc7050dd64b7a97ac76f0e694bce32486f30e69027604e80e2a5e309b48b152ef812e4502976c21105614bae28c88a8a4a7120492952e98f5e06a2973c40508394b7e881857d0c1e185439a91810ea122a637a88a9220615f445b92dea5cb443c3aa52e3901a20ba970d0f90afa4b7e30a8750a5bb218c2eb52db8ad61c6a96cd1810e6d4b5e0fe8214a5ab04bc1e2853d0e6e) (ReplayFast.packedGroup 6 0x1b842b2930b1c0a35bc6be8d5d1ada35d46b085470baa341c2f78d049c0b1b8436786d70aca1b8c1b193891c1e38146c28e031c12151c9d0c53519d94e260d08acb1c4e39049c493a0a6171b8436786d70aca1b8c1b18da11abe36946cc8d7f290a36a42a3834317c902d632d86cf083e1d2c2dd80b486a700ec01f8d6c816b51bc1a982030716107c05a829f2616524c5659494a98703fc16b8316a92b29f453f8a810dda190438393fd254d524ea418d31033e35a2a41c1a129294c2e6d08db11abe34940d28acaa03f1a3418140b58cb618d420f82b528de0d4c67586cf0e96173c2ca85b7084652fca60946f06a6524c07b846b203e093c0228395011603eca62947b290651bc1a9824f008a0e5404580fb298a51ec01d8dcd016a4664088833502d60474a4c930b2985531631585d1045a0db499b54c382d604c409981a10a6a380aa60c02100de02f2a3dc62b0c661374a3d8d7aa97f1b5c370855f0c5618cc26e8d5f1b4e36946d49485194a36baa5cc35328dd33ae32d841f0d9e1d2c2dd8ceaa947528c09b4f5b87ee1d7a675c65b0c6a107ca5c82b51eb61b3c3a5809519d552f6027804b1a9533ae2e78439010633aaa5dc09301bd52e637085cf1eb610e422d8089010610fc36b862b0c6a1b8c18b94b929760b5c8e1928ca9770bb41b78562a9730dcc2b14f5b8cb61b3c20f874b0c5618cc31a86e31eb6094c2c884e301fe0c5c16b80d90762065aa4ac1a31a413d6e32d86cf083e1d2c31a8f5b0569520e70494831c81407e80f949308a6114472048cb8d1a232a6e6cdcd1bde08cc6f04dcd848208dc6e654939c0e38e46b9948383422b2a7adc62b0c66138c07d809319d7165405e441f8c5618cc31a85cf0cb60f4ca49841f19d606043a487650b8252a49fb9467072e01cc03d822f04a60924a3881351eb610e42718421012612bc05e4f5b9c8618cc31584dd28f638b47238acb1bda11247ad8da719c31a346704f5b80a200ec0b18f5b01ea477408981b30a9244de3d3814099c312fc01d8ce11b3637340b19136a8f735f46b98d651ac61a346b78ce1897e17746705467810201fc1cb51618586356a675c41f29260f4c36b86e10b9e1d243b28ceb27ee10ec8b08562a7ef021c0448396a2c304f48b08daaa7031a346f65161a9523d6c5658e469eb704d4a3c8041012a363c02a811d233133ae3a483d10c661b842c681970eca0f4ca4994a9083e1d2471e86d70dc2157c6758f5b1b55341e68185f51a0d3d6e0d6949307a652a43a4841f28de05ac723947b1b8e38b422a82a1007a08f40288ded1bbb03d48b04dc98bde3222675cacb1c9238c42a18a7889db19049fb441fa9260f4c31586330dc2173c32d817d28ce171c0f885c50e921d94a548397111e022412982490876137420f8e331c7e39046f58ddd1c561a3425f8ce0883f05f41cb85cf0112519c31993810c5618cc2e7817d072e022421d84dd03e251bc20f81351c6a520c2768e2d194b12fc2a18cc689db173c2118f5b1af638bc6e4816700a213b42a38d93039e35642608c5489db11446528be519d6331c10384ed0ef9520ea4a94831c4a14d46bd5483897e150ca4154959ade14d470e548397be327c54c9483199d524ea4985c5292952d60b881d103e1519e03b94669ad735ac29a8e10a92b52543a487651c7a17fc38c8e46a95b05dc09d54a7995217ac65354638a86518aa49d493292b1d246fe549387a609f4a4a8243296a52b40b487190eca2b2c3a494a7054e0a84a498d611aca35d401e85c11ae6114c34689a3292d524ea498dc71bda17041a08e350d1a2f52a5ac3d3292a1d24a5a54b7822e04e2a5ad375292552ce5398a77082e29f2a4ad4af292952c63c580c8a95f1d942ff54ad8e9236aaa55c45f290152a612b8605010e0e5aa37c5d128dd529e0ef94732925529689687eaa94700a405e54a194c217ac52f4acb9596527e2f78a7ea93b0d949dd549b82ba0502a4cc051009a3622a4bc0f5060552563a48e4699db33b42f58ceaa7171b5c9c554939c7a1c646fe4acb959617ac563549181a2138aa47c5eb1899523630e8582a9171744a44c2510431521e12882b2a50b192c20b9284a90b368c29a8da8a90704bc20b8d6ca903173c210525180ee0204083810d24a1232e16182fc918f231c465808a8943128422f841ca4131b5c3719208a8d7010ca354aa99b9635f41a08e0090272aa4556441b80da204c20d4aa9955617a4554547f94c629842f48a5ea8fb22dc3fc839ea8f736ac69e819f026a35daa3ccd3d033e35daa3bc5cf28eb118421054739b5634f40cf93751aed45863bd9160a5434a8417d54718302022c129818b849e0aca0c3c18b030e4662a37c24f043151b67178e3f0a8e364aa35c11728d302548cc5467810204240819250a8cb198c3829188a8b71174a2d477d8efa15caa31c451097e10b497184f2a8c31de43fa9152908f2064423545f82ea1564a2ec45b0af1516e1258604a8b3100421048119022211aa2bc48709c515762ad855d0dcd45863db81e886ef45841bb545583f20852a29c1052281514619882770761513e32e82b6a7ff1bb49ff544d9dde3e8c0dd9010a89703f495654498a3e15f2454c5190b3e22a2a23c773117a465aa22d2d90ea1226e2e6889aa88705c40ab5441a2d6160aa1fc73522d648c28e3c67b238d))) (q (q (ReplayFast.packedGroup 6 0x3d9299cc305267113362d084cc873b44b41ce557f8b3e1602abec8010745182e895875886ab182c30893b48333094c0cc417982f20d52abdc45101f21db2abcc107018555de32c874a86ab0d5408c557581264ef4a93c67f01b5211e33f92ac802b150c00a88470ae500562a184bf085900160288547002a00140019526aae702240418316aae301340b0877a813f09d4170809eaadf13140de80ceaadb19dc359956b8c4e138aab4c6570d65559e0829542aacb03fc95655638c6218ec27344a7820e129c9e355618c4218c4158555f8202037aaaec0a3014218f2a90c1072a41556e1938034aab319dc23e86550c7920460c780348833204420c52058e624812aabc2d101fe4472680c46f09292c7e2e786e10dae157c586c45908710bae1758b1f161a166459142eb85d633542d08d0085d7169c2ce8cda85c70bac31882e2aaab17343308870aaa71b443a55551a2c61bfc314874aaa7754ec25744b1a8b212c2aa6d54d0389553e07e928caa9b1ec445e554b805a00c40c955498da60e0aaa3c3b7073d55160819543812a4502aa0c70f0ada4ae2a9fc64327f154f63759444a1b73cb487284c121b554ee32e9141097154e687c9196aa6f10ac2f58840aa6b451c26f5533883a100420184dcaa63156421d53cf824a4f3aa96c08f2a5954be0738e84aa5b039c057552b853218f2a94c4bf2a09549e3d38142aa4b0e1c05e552388b6022aa90c4a50179547e0d681f0a98b041ca62551d835a4fc2a65c49108390ae61a094ca855f0abc31482b8aa3710ec2a081428f571eac21853c9a4d24f22a8cc17f29c9545e017822caa2b08b433c8606aa27072c9f84811902215ca87fd0ff09ed5446a4d91ffa3fe07a2a87c45d0875543625580bcaa17040c05e550982064502200c40108ae1072a83c71129c55416222842caa0707249ab5501811e039c06554ff8242055aa7ec7b503d553ee04994faa45f112c249819f151a48bc2cc8a8aa9f703ec05e436786e20d9c373491584a24532489c9151226022aa64c11729914f5602893d4a9f3006c011808aa9ef0064010808a8233046409b54f5888a12fc2794e05a422381295fc05107fe4afaa79c2570c0953c60d9949a826b0d3c09a4097812e026431e54ef898a06dc065446388c61082a2ac24528a953b60ec92aca9d705d49ab54e9947228f42cf8a40a9cf03ec8a054e58082040c04554e38cf61d7a254c3d309515386202842285b7136426d863c85a30b4416d863ca9bf00cc11654dd88ba498aa6dc7790feb1fd41c854d980660862a65c23b072153260bd8136800b20648ee8005085952be16a822d0056037aa50c4670c0528d601f844d23b90d561aa81349467290451a83e11465525615882b7020a02f2a41c85b10d5407680e82d307054e3e04d919894b751fc52b8a5b14be105c7134db38c6a36ca6ffc05300de0bb418b4df1a99636dc6f883431acd3386315863309ba37340ef8de31c0237e46fa8ce11bfd48de0748d529b670adca6b82b499e71a346d348138a6a204a675cd5f02ce36a2510c15b022604fa50dca1b236e28825fbc6d70dc6074c0e7838897eb17d42f58cc1082e33ca4accbf50bde2fda401d4951c4e112c71c47879b6648dc6e546ad86864e3a20fc6ad0bfd0f2e0b581631ae9083e07d809301b502d620f86350cb602d410782b7049a0ad2107c65b083e02d404086cf10061d2a05ac65b0d9e107c3a580b5041e01bc40180710046196c367841f0c6a1b8c2e882b729aa0862107c65b0d9e107c05a86350dc61744a68820f00fe04143c3420f8cb6107c367874b041e18d41a9808b0796200e2ca93c68797196c20f80b50d9e52bca64863506a61b8c2e8827d056e086419a835f022e05ec8cc808d0796200c4028e0f0e323822402c1a31a821c6469d48039be2068c69743cb8796383c3b28aca86a7011402082b6841f52bca6480b50cb61b3c20f874b0c6a1b8c2e8873300ea01f4041808701121104a68820f06a61e1e15b821927960d7a1e5c733079620143c38ceb1a8203bc05643538dc61b3c13e829f012a51ac1ae919902220d4c4ac88031c0236dc1a194a09007058ca65880307950d4e37186cf06ba383c6f894cb2941083ea68827d2906383c6f8824302d2536414f8095278e51ac6dc91990956129c1a994cb023a380c7038d850baa03dc026820ea9b34f2ca495483a9a206844ac93cb2905256637186cf04fa0a7c9e3946b06ba358425584a706a635f46b38d731ada08ec19e85d502d203dc4ac820ea9a318d437185d10d9e0ad4158946b29a1535e2e893b0a9ab04dc1af54c9a992196c367841f0b6e1d2aa69c0f901d6354aa68c35f04314f5e0b793d6a99302d432d86cf083e1d2c3b285bf299236a2a67c3fb0ebd53262df85ff2992367aa66c1712775532ea658d69067a3582a65c33f068236e2a64c7191b6102d6a5780b4a98f0ffca314ca58a6a3292a62c4a701794e7e2e7930a9b6708f411b8db2841f4e7c10754a3807e00f46de549588a6113c70f520783e6481a9e6c179279502d632d841f0d9e1d2c2df876501694e2607780f71a7138163cb93cc99d729f42f58a7e816b196c367841f0e96165432d86cf083e1d2c31a80b5056e33ac15882531c0a05e408294a2a61712ac2114e058dc6173c367836327ee0e5c0c081731c0a12ac20e4e058dae) (ReplayFast.packedGroup 6 0x1b2ad8c32d2b6159f613a8271006959ee2758d00acf3121c8e856038df21914b0191f48d0b105c37c85cb08e61914431882310ea47d43428494ac530c8c897822b2b620b8c1a69628acef0fd48c14825904a4d8ab3ac5cd0cd621d2b39c5250dcd59c63358870acdf2124b09566d8716460a89dc6ef227559ae8d587f92cd3160c30e83a0abc71bbcaf1531d8a2e4c72b33c6652ca5599630e83a2acc719fc243863cacc3105c9df565f812a066ab2ec42109711f6e2fa87daacb707340f8565989263e1ab2bc481096e577c257513b8e1244ea433d3cf03351f6e32385d910ce215c3ed88810516185c348512f891644bab2ad05b2bf63a6ab29c4eb0d1d594633285f50c82105c27593bf280b5014347557daafa584ab27c5830c32222ab26c70f111549964379264ac97517c26f5649843e0e2c1c056478a32199c13087290c8a584c80386bd0d8a58fab22c56d0a71590e12c8874ac8319ecb0b563f8e522134429888b23e6186c1d2563d88c21072b1dc51908ee160ab1cc729200f11cc8035637a05e3bc40de8fa4ac2f11f4b0b44b18972115c2585635808a010415756338cfa0fdc87956318ae257aa98fc709263d58be2848420ac5b13ec23e84b4ac0b105cb02562b8d8a21d2884c3db221158a60ea837eac4f420c2498e92ac4b519c8a7428f8156194c1475319810a01fc1875007a2ee584a7cdcf6f1d36067c80347dda632586c8d587dc9dcf3b9c0de8f9a9dd73e7c0de8eeaac473b8c7cc81bd201158860d29006ac3f09241cb55819dda3e840de902a9ffb3b847e081b71d953b860d981af1e213b267648ffd1f2e06f47704ec9ab023ee40db8ec8ac3b3cd47aa81bd1d794bc61e692f0ac3714642d09230ac3317bc348561789f6138a68dc67b2389345e68b85eb1a35585631891c4ac031be420b96012c271464b065611a6ca5752b07c863104649daa00c641280139b60d081a31cd958362398582ac17025c05e5609ab320652a4ad495012a0adab03c3d1239d581632085f5277e580ea028690ac03503c2ed55ff88fa4742afec0c503b957ee08280c2abf3188431784ae8807100c21155f78cb24782afac6f90c8217d428c841708e6175ca078582abe7199c34855f19e1e401c0d78fbeabdf0fa488451a3805a468aaf6c3ef2b6957ae036883309e557a60558e8cabcf020caf2c08703e1578e384856d0e3d5786124822cabbf041caa155c1a2be0b94176824d2b815066a0c871cabbb4f5c1b055db907621f295dc6310c6a18ec95d543d8bde50f2aecc17502ad575e78484c920d1575608481f0ab5356a42c655d38146025425a55d1a10a3d9c29a9080ab9f14642c15337856a53ec99b55cd80aa014c0ee55cb85ca47ac17655c98af205d40c0837eab8f444431890f2ab8b1c1c33085ef0bc24ad438e55c38e4e146444455c181fe0c62aa0c6ef2a8156fe1958525032214ac45a822b006956f68378f610a6a4192addc305230d56e632a867708fa493426e94e728b212ca8e8c67f23a10d461928189030a46641f7925923061c54115835124d24812882c47d0caa4934a7384b48c3f11cc30f887523e6213c88252739eea147c2cd9272aaef565c89154d58b2a55da9a8c5f50dda19049fd946505de22ec9a882b0a2470c94a6a811722464ebc1af54d5864a501c10b8085049e5352976c26b25d956de0b98156ab6b09cc8b155b3822a055aad8c27104560802ad7c6490de61762246c48d0069122e295848b0b1956b6240918ca62f11cc98b92f2ab57195424092532b531b8431e513d8a1a44f251ad3fb28ca0bcc17a88bb146a1f7c027804b059928d6a3288bb10c64efc45c885927f617d438295a10e3605b451a87f322a5466e2d1919aab4f19dc27155a58cae568e13682b0ab4317d4a019464a7f7198c32094650bea4fea1cec8a50c2e0e72acfc525111d56761369110ab3709a432b863c8b0b168c3ab87550c2e185435f8584a393195c24391c8aa9b19c42d580c72a9a1d62accc52524a5513e32e944f27620ad2acbc02b005e065294ec47325395046178825b28220a3aa0ad4150d21565604a80c0ab274e44a3255918786096c178911324b61f6c45852d9a5b24622288c50f0a21563e9fc91f1268d551e18e9546a3df1cc48f750fd8e4a43f20cec6370339001622380048833113420c558d84761fd295fc443257d37fe0398dfea9a3188ca68479d82ca1e7295cc70f25714e0e32c9382a75b05ac9d6526b80b249aa880c7292201562e03f93caa5fb1bd497e55898e0a54f20a3c079028d4ede12b881c8c27184c9db52298df248a2a77c0ed29dd545612595148d5b08c435654af81fe52ba272c44709c94f9e0b093e6a7e708ec9f95387876a4e1a9bec3c326f94a9e38392a6aaa3117421c54b1879e55429ffc711265d49463119250a77f19049ff4db38c4636ca44dc66b11354e9607393bea71b09349c6533381da4e9276fc0f91dbd2d463218b509127190c99948878e16224a442c15b110d21a6385888485a7091c16947e1808621a2180c0eb060252c43f0557581f655d2a73c09329cd561e0bb93caa8b3115ca2c54bb81f652eaac2c3f928654b4622b92d089a31164268516788ae459a8afc04522bd560e33f80d905d943f62e690fd236d06769e780a3033956060d781b31e19556e1f6911086530ca4aad4f65833e)) (q (ReplayFast.packedGroup 6 0x5e12996c6f92659179638585e4ada71954b6951f58df247d29a7c64d269d4fa602793e8a55f1bb495743398de20ce2bdbc0810c1142c6858902aaf6b18bc2c657b3909a214c44591f30c37186c1d153f989fa1372306c60d27f15ec663e876118f55ebe3b18a80af5b1d843b18c96af571d8c63c57a981b244c243bc46f10ed4e9e2e593a7284d5e9e64785f519314dc60899370af4b0efc52157a3860a55a2bd0c6630d1d4c9e33b9326af3f13c4265579da9f6138abcdc1a11e7d5e662e5864b2f295e5e31784b6af2b1ca4338826110e95e1e394825d0c8e21d2a13c6ed284d4cd63959334a82f5e1c2cf94168b0b49d4887858499ff16a467f579384d219e418282e4af23109c434578f8cf20b9abc6c5ef11355e2e1cc83d4af13169463957878cde167c3ac57858cde16943ac578384d20b9abc0c6910d1e55ec38d577f86b65df69eb856294d71694535577b906e5dcabbcc0c70b563c62bbbc3c12eeb096c178828ea4f70efc93d9716a657031c995577383424002bb8c35525b14cd633f9334aaef1bfcabb576fa3024bcabb6c6ef082e5072bb5c5a32dc61d42800c6ef20015da63218734a80f0c941b18117280d477e2e591df25e55d9e0978f8e881b10d420656f78902164cba596f68a6314c4a325765805e064aa82c8152a095d8e321927ca5eb4bd444b576184c21feaa46d48d074950762fa941d277d4a5e3779296aebf17bc2ef51d98e0a4762baec87b2eb744ac7ba57598cc63dd2babd55d03355d561d983a0ab7313f4adc562b87760974323962aaea70f74a325751a21e51923ebc64105e24d3c3eb925aaa170254a85574f87c25192ba6c3e523115bde32c96f6a8fb19bc1f185ab28fa1d62a52c31d04ba08241d194a506915d2e368858cae930c7438293b587c219c413093b4a5cb0f8c88d85a925c95d1e2929376ae8b55740c9574387c651f48c4574185e21a42b9fc5f50c821c1437788bb117214c443188592e7b176419b871cae7719c42d191a4ae73206c3f9573787c2591a298c5f50b961c1439286ef117622e443188590a62222ab9ac0d90cfe5cce8e8863b05d15cc606282ecae035c0431791f8ad375924b4047fb8ce611bc438461988ee5a6a1a3c519025e1bbc18e83b7068e160c30e86190ff60e8ab97c63105695cb632b82b2ae5722ac41b8538891b122c246858cae5357bc9f783daae4f0e0410f9722ae4b19bc2d58750ae4717ac44357218cae0ad2b38c5cd2ce1179633485e4ae3f06e48f65309a3561dbc98495ceae3b0f84b77571babde51441165719818e3b0a3f6c8af26351c5e11f9460868f0c74377884d10a61dcc41b87ed23e614e41a383a30e2e186c43c5717877e1ce2b8ac48123f15c4e1de9292a95f091ca57571187be563ab87c0fd01b90c4e12383129127224c39a53c1865a4f02b86d58b278d5c2e292872f0e864ca2b84c83711564a021a5c34b0dcd5c1e22f84dcae0b15a422d9262ae0701140218362a77319bc23793b8ae031c443af55b382de56ca87ec66921f9590e3b988bd231149de41188630b96192cb219276a34b469487d56ffa8ca4914b3056fd8b364b32b7dc321063e1da43df820aa697168c9a5857ea66f09a432b8305266d5be62cf923eadef164c3a556f58cee13f435946138e4a184ab79c59b25d55bc606c924caddf19c48c456ed8cc6190c96c56eb8e5e19e48a856e98e923d72b73c1dd01b25b6aa0bd12b24611b268ce85e48c27184c364888b23e622e4a0b46138c36184ab72c5eb254e4ad444356e3a2564cc2b70d34b2c355b7e0ee809b01bd474e02b87310caa19e4139822b030a5ac48e951d58cf247521a8c3512bd95b762d192eaab3719e4acd56db8ac615842938438acfb158c2b086df0dc214a429380592cf95b66396867d23a95b5e0c8818f23315abe27e96aeadab0eac31e510589fa4412796c0c70b4e3cb2b3ed67d0c795b4e27e96d188fa12cab65c13d2d955b3e1fc90f2ad9b0f44ace56cb871640a2947d28f028105e61ae817906c5219eaae8866ad930f4497d56c78872158299ac65b016a4cd2680c461084921de43b8d0097332b84ac28b9895cf2b9cac28be2ad8b1c44a6752838dde105c9419660a99f19f4a6752298a3248a2b61c3f92c8b05540ee50018a2e591273cce792006124c800531f8a2e4c7aae5d5cb045646a2b60c2730cf20c1492e923d0e5e0fa41728191031e08ac8cc91a92b355afe0fc82b2ad7b142c32a858f2d77120425a56b98b9a19ac23b8874a82747d420b9412ad6f140c8e8533f8b9a4cfab5ac715241d5ace36f86e12ab15ac636b832b07d6062490d818523315abe23e86770caa13749269459096602dc05c80daad5b05cc8f256abacde2292b54ce9b050a40fab17c4b52c5e12dab53c4fb0b9158aeb1583a2ad4b163c89756a388a61deab50c4171a015a7e09789609c2f19fc2714d6b9ad6385aaffc4fb2bfd5a760b28538a553193c33992a8ad3719cc43a5699897e177a298c71b0a624efab4bd12d10921464b3456958c760aca3e7c2230f9e1e9ab0cc6612c315a4e044822cad232a44acc8ab8ad1f07e4116568d8cc217bc38385e0ad171c44a16568987da4bc2b43c4fb09b95a16b4285bf0b76408ab42d0e90b8e40aab41c03b007e14f2b40c5ef0e0e1c72ae3c3ed2b8d556e136955aac9b1734b26567f9016) (q (ReplayFast.packedGroup 6 0x566c182826908da1b6c15a8203014a503499643a595fe1b4436786cd074a5bac9f78c85195e31821d2caff07c62dfc13083a524a63212bc3c70506a21ba432483bf264a0f8c51b52438c92490c5b95781877e29dabb9c65d095d5c4e37f971318dd2e8e331867117455c4e1a892f3114a43e48f68c6aa7231c148ec9391284d5bee85a81b51e5d5bce37f8c6eadc31bfc57f56af87be0e82b55c5a125d149de239866f2df249dc4275699832e4f1c13682b485031874140563f820a4f1a905c4170c924d8cb558737034a584c90591fc9d5702ac75555058cae455c23695cea91b18ec26c82ec90ef105c43b543d84c2186297fc4171f914ba694a923ea27358fc2be5133877e44e2360d6af2b7111d613683cd22e90e962d1933110a61dcc8f988bd074a1b049a644718ce21c942e5870d0a2e16a49a69133117622e4431979911164cb48fa847508e208f4b7d526588de16acbcc88bb269147f628c84170a7947be36886cb0ad146a62819678a2d71bfc3b351518e1a5bca880c3e123121b04a464cfb8b960ef4bc388ad248132be2cf96e098771b449294c398a3250fa60dc5e911352ce62d0943e964f17a48624b25a3ea489c39b4b058e46172c30c88ad25e52bb6b4c868e958f4d9c8f8911a958b21248969100957f22ac42c88ad10de1c1c37486d30d961784b24871c86a30d446344a47acf216ec88a4a1b88ba094430449c1875e47bca4a8211235126f6b09916b258125ce351863c86a329f41a889730ce21c14bfa86ff0dd21b3c3668c89116630344de92c10e721cd4625864323fa322c978826d07ba55648c48c5b117222a441b8c7f031a566457c8c752ee655324dec5cd0ce21c1439188ad114a43e48c483dd07ca4bc457c8b4723fa063412d887518fe11cc23b82211896316cadc8c8a916719c413083e1077e22ccb8b497392e6323a110c66d0e0e173428c87230c8617bcb6597fb0e6a464cbe7804f044215c445688ab057a21bc430861910ea20dc42c85df0d1e11e4b4195052f0125ce1a897f5191219b438386e90da21b2c3b18973191615ac2b686430bde31d439a855f24ca22b24b9c7632ff6322a43cd2ab25810d465bc963306a2323a30bc65523a90d465bc835107ba5fd41f48a7d10f2303cb8b88a521f2185a43cd1b7116e1dbcb8b8c0c86a32de4bfa86e90da60d4443c8973137a4a7c1d98739114a43e48db8c88937b1ba43678c392376190c32786511876306c33c8b3892e75fd443c8617116e1dbcb89971725821b3c3668ac5151e2afc52395992dd64fbc55a8ac72a822a7230bc7050dd246dc8c4861724f62b1243cc7052fea1d3437492eb0b3e168c2cd9309116e46dc50d8a1916490d466448b790e0a5fd437486d310f222a44b9929f07661ce445290f9232e26f40c68a0d14160d4467d49bd8e0a1ba439c88a521f25c9457c49738cd25fd44b98af907c630324b9cc0d0e0a22a437486d30da231fc9298a7d18965c5c1df864f1156562442c85a518ea224e8c192ff111d21e662d866916f21c14368887911260f8c63f9253181a5fd437f86e90da64bc494f91fd18962d1c53e83b30e6a02aca2288af03724ba2449c6e92fea2de443c8973137a09a457c8c7f2cf25ea42818427112622b443788690bde322a4dec6e92fea21e463f8af92cf2560c281821f2d96322a4b9c48718fd21e633487052fea1ba436992eb0b46166c43c8273253e0ecc39c9309114a21ac42496132b9e11b44b989c1160a32bc4de856692e71b3c3669559164d21e638297f525d6166c2d1887912e225cc5768567185921e638297f525d6168c33485cd0dd221e445688a522a221bc42496132b9e11b46258b278cfe57fc27d943d164d21e628c87230e6a1ce4307839b10f21dccae751518a06229442495cf08da474457c43598da6140c33b9457086a026c08e81d5032600d4a28827706b2080261ac707256e221a59ccc3522a22ce2592ccdd164a159c68157fb8e0e190c2f7943aad97190cb4694310e69153637486cb107e21642a696cb0e3d5fe607e80daafef19bc2cf87508c17166c305887aafbb11dcbee57f58dfe3232a01c70528064762bf9c6650cce2e7238bc0f90e2d5fc62fa8c7eafdf31b4bf6c5f518d15fae36886cb0b1a18bc3af50c7882e431a140c28109315fa6b9f91d8afcf43eca07932cafcb19ec26e528b81364a2abf1c45b08755f8694c823f04821c72befc10906315f763379272afb7198c93957d9890e5ea2bebc0d923a244c427f843aafab1dbc97952718b3649c2b99c7050ea145fe0ff838491074604960456782aa1c5433f80d907ea0774b99917f045608a4bea93970ace158c05084330dca0ba44418382afab05fc045845b08ca137a8bfc3f522fe470cac1843504ea4f02b99c0d90cfe042c0849732afa710042b357d1805600bc0cd57cf8dde190c97a913aaf9b44ec9c88f74a7bb149493f52078462481a3e6c7a50f9a4f72be5c08f01915f261509566af8f1b9c9e7858703350666230804700a603fc0cc52dda54e17ac96e57c58caa142c3594825a3ea105c4124015888e0052980c27326015f0e28f859924615f06aac8c62af7f56bcbded22725e55eee23988748b0b0f8c2c251d58e624752b8bc6f52e2d45463979150ac43067cb1056638e5e598abdcc5032b4d55be076956e828f01c40a357858e1a) (ReplayFast.packedGroup 6 0x289c30b874f06a22ea41f08b74975330c45d488b3156530c6b2492f30c2a309e4528c1d9092573a513c1450dfe594c2cd8c7b2ca6289c0a2859f0dfe31825d5c705256d289e0aa91ef00b2109c36892750c2e0e641a886ff0dd2289c2b38b6d8032006c0cd4a278e0a403c6498a258bd6506a30bc6ff0c2e32145b68617028a167c37f8ce317562db495586170dfe289c512856717812eae5b68617028a166c37f8d0896db4aac30b8b6d0e9e05142cd83510dfe17ac60e8bab19b257b4aff83cd19662d5c55d864b0156209260ecc1d06a217ac374942918693076368927496db1d3c0a2859b0b3e14641a886ff0dd21b443658b6d184e30c4aff8c1d181e17ac94b928510ba15ac41d97910abd185e30b8c0f06a24bcc32486e9241717ac33491bb07ba2afa30bd2ab0e9e051438283510dd2185c90595ed07de0ecc92088ad1156218c41b885925c2169428b95e318b2504caff8c48a4174aac5bb861786a21d3c37492f3115a208c30b95052416292aa82c6cf028a1d3c2cf835125e6229442486170dd20cd4456886310c222ac42c96b716fa2dbca828b70ad6f192438286630bea4c949df86910d1e509cad7871d082a08e407c857109e65ce41c8461786a21d3c97988a5109205142cf874d0dfe1b3cae789bd08da185c34187668c2f5984aff861718bd598662796b718855416adc86772a094c96b309317a44e4b02955d2ab2dc61d3c0a2870506a21ba498b856d0b36169428b8c5907d64bc497988ab106e216429b9427082e320cadc8c48a62f5b8c99283510e9e4bcc4558859115a218441186712c920f7497881450b3e192438286e9262e29e462b8b432416311cadc8c790bea5d02992d6e306a24c9497956e3828a0d4437f86d32ca6166c63d83eb2306470c1c5821f2dca324ab29c6ff19094c9633887051156229442c90f923120f7497052ab8dfe304c99281450e0a0d44605859b18124bcc9558892a64b19c41a883dd264a59263829537aede46223a7c74f16e654dcb79870506a22bccafed76f281954dea9b96f30e9e0d445b9818d180e1c14338976f07c24622a9bcc672a6e051438283510dd21b44365859b18ca05542b191ef0ad631ac21392b78bd64adc4345537828a319c2d18af2a81b19c4ba6474f8dfe31bc3a783510c921ba48dd8c6a8e9f0d441ee874f180e29dc1df92411156476c635474f828a1d3c1ee83510da64a7c1d9924118d64b6e2f58abe912317d4b29471787ba476a238d395236e109c45c855f10b24b6a1d2c3b3157e49020a2c351074a051444884710e0a1c5c337867118aa57fc5b9526588fa185a238c3a5028a1c14448940d0eaa0f743a886710cde4bac1a892650da2494c42c847111263334aff8ba88feb1fd43d4540d86a25dbc448531787d6224a970cc7311271ba436986d11125406642492e091231bfc0a28c6f112231ec1a89317190a0e9480c8c612bfe2dfc338975ca03315b428b866f20314c5e61d81449123051436892531121490e89597f691230e940aa814506a21bfc368888f23de15aca2c9391192e195444891ff8b6e4782448c6ff0da20e94447815523de109c2bb845b18de321428c89a90e0a1b4c63084770cde0554a0b857d07ba213c8c191c31052455426781ef2bf905161d283510dfe1b449218c5118de051464292292dfa15ac4478c7a828b1bfc9218c6f06a20e944488c610cde051463d856d0a2e4066a9b8c92828b31bc6288417035a1504acf815522e251647e590cb0b7216d480c90c301ee05748ff814491231bfc92183a5031a304c6378c51135a26a41a8931718f6159c5bf8c9307c22244922d245252d4c5e37f924318de0d4462886e90ada145c276c4ed250949d62b5888ea4874c5c1d2818d06a2490c93a83a50e0a1b4c365940d07ea486c62692c11156229423890f90ea2266c63b866f0ace3172a06d243281a2dbc60188b314e550361a892750e0a4b0445290f90ea219c45bd524386a21ba4603940d2f02490aa06c3a507ea592298bc351281a311498b8c66ac93592463551498c9a45221d2d6eb2e265b8c1d256ebadd60e961d286ff2e4747b464956eb874a1bfc6428351074a5c4c37f84ed2b4322e442c88bb10c647d489d90a8a64b1bfc6095275aede47b21d2c3510c920e94b8987050dd2568493a8c0f14fe4bcc99288ad115622941ee882308e243e49788c770ea22d24acc861523c6313293ac3510c921c1437492752c9347b48ed88b8ab435c4ca06c70525d60d4432486e925e64c9445583dd23b6320293ac3dd2649499645592f28e2f5dbc3a843a58e0a0d441d287170c924904ac488a50cd243e43aa83e315f542a6628959918f51c5e37f9713074a42a442c88570e2e1c141a88755116e1fe493285eb252e44ec57f8c5118f649d4acc8c84a5931b44365855ea4cb1bfc64951db90b245f41a886d30d965c8cb2492a6a1531c5c45c935e995f476c1c8454d890e5ee21d2c3a50a9a0ef4bd2471787c62bfa2a6c6ff074a2d341dd8a8289db17ac64943a5ae260d4437f83350dd25e1c1d2870515fe269c4d58c9707c64e449fd95a109da15bc2b8871688e315b428b854c874b1bfcbc38aff07c626ac4d383b307325c4c382874d06a20cd43748a83074a314420b8caf16fe0ff4238973b24ca31ec6428c61259210948544caf882e192c32b86cf0d9a))))) (q (q (q (ReplayFast.packedGroup 6 0xd4437486d10d964bcc45688ab114a218c4378859109247d489d8cbb196a330c28c87070e3615ac2af84270bbe18542c14617a8b2340496444fd89fa185c4e0c40f1651185e06886ff19361c5c1a886e9165513f60688c87138203441a886e90c2e0ecc27e83a50c922c04b558c628c2f2e2459184fd89fa185c31d865513821c5c1a886e90d9e1b341d2864925e622b443185d7081e12cc9f8924c9713270406883510dd22e241d2864918712e262d08b0096471c5c06883510dfe33a497988ad1156218c42c95af2276080c66a8b1b0e0e339258dc6e90da21b2c38d871d0ad60e2cbbf461793821c5c06883510dd21b4436786cd0d96556461d83a50c2e336c97988ad115622944378859109244ec66a95cf0c2a2c6c38394368c2f0d441d280d1138230ec30b8b2325e62dae23b8c268c2f0d441d28c3b25e62294424961b0c2d2cae32497bd0bad2ca632a850b14a12c6e6728d112c362caa528c4810b1e12ba4e0c3a50e2e03441a886e90da24bcc4558859227631f493a871b0e0e32524a2d31723e923661df8a848e9f1ba436986d10d9649d40aa83eb26821c8238bc3510bd6034464a461781a2321a2fcc3df24f9126e4e092f082971b4436585770296158a24cc70925790e9637f80d119350e6e0e5954e828b1bfc628412d8bea199c178919281a30e6c096814501a21b4492985a9074a311a096c61706a219243a78145073616ac38283350dd2105c9609325115a22ac4528863104620dc42c90f923ea4cb494b85f70bf200f424d812d2312185424c849501e613dc916882f00161f0c10591e311b104b63a7814507360d4430b92c1115a218c94b88af0f5e04b436983dd07c606e460792f1253e0ecc5a490f714fd126e2b8871f02ca14fa096c6170e9e05141cd85ab01a21c14096848709364b0445290f9281a2dc224dc0d1025a121c30b8351028a1b441cd92530b561c14afe8b82825b185c1a8864901a21b441cd92530e0a1ba497988ab114a43e4a06812d17121c5c8dd412d8e0a0e6c30b8351028a1b44068858d25e6229487c940d115620dc456882310c61d3c32492530b561ba420b932523ea4cb494b85f70bf200f4528812d128a2c6c24d8495015618548c483dd07c62dac9788b48963706b491680e503c602a407693c7255a16fc7264b0783c602a40d4412d8ae204b429f4b03a52e520c2384ac1a48a46da238c5eb10d10e6e1cd84710da203440c6848709761d3c1a883350dd2494c30b92f3115a22ac431886110b22c0c58396b715812c1e2439325252e324453f97b9116603645bd4b03981e4a5c6014ac1980629ccb3088b316dd289e4b3893b1166233a30bc6ff19261d3c1a886ff01a21b449298c51082e192c38286e90da61b2c2f58669252e4b74ad0918910ba0e2c1ee883b2e4d11c61cd86ff06a205143a780d10da2494c30b83a508e2318462e92f3244e4a5a1d2c3510dfe314462692f3074a1c5c45544718e9e0d4437f86e90da6192c20b847119260e9496e83dd2cd911c61a8866f0e0a11c497946178c2e4bcc4568863144e169463b9297188d289e62b84891885185e63085a518f511c645588a510b243e48c483dd11250e6e068874f06a21bfc36884710736185c2f591b7117622e44318859252e44ec9298b028c2f2ca458d856d146a494c58343a5874a0d42238c3510dd20e6c238864923762bea238c39b06a21bfc59483a58bd60e921cdc6ff15fe0f741a892f31156476c57d40d1828a0d4437480d10736168c238864925e6482c57d4471828a0e6c2d180d12dc10e9638286e90da21b2c238439b81a21c141a886ff0dd2321457b864919020e6c2f5866916ee185c5a28a27181657bc1f483a4944f0f8c1de92d88c2f1ba41a880d115ee1bfc6428c810cd2192430b8c0b07c646ea30bc3510e0a4bc41ee9536891315b451a439b8e0a57f2068c35101a20e6c37486d124ea1b2c0aa8569084e2eac640439b81a2289c1a886170e0a4bcc455885907360fd4449439b86a21d3c28c92f3114a212487c912d158222ac42c87050dd21b44244839b24ea509c38d85eb177d12261a8874f0a324bcc452884921f244b456081450b3e2dc21cdc35125e622ac42c88370e9e1c1437486d124ea223c29b871b081e105c2f58b890caa47fa068c14501a20e6c244859f18ad2b06338910089130344639839b828a166c2d28c5881a3289c3a7814506a21ba406880d907364934244856d0b36140c26f8427175632dc51ac41725824b4c97e448981a203641cd924d144e0d443a786cb0a06474426f80590912121433f83f5291a087c115843b00fa00d40a7902907165b9467e89bd19610e6e0688a270e9e0d44aff839b188e4c9463c439babfe12ec51386170e9e05143828351066a1ba42b6859b0736320cac9942687371c943828a350a2e0e6c92088ad1156218c430883710b25adcaf19413197128d628b91de81a3289c30b874f028a1c143928351066a1ba45d4856d0b36145c0688a351766198ca1393a7112e22543b790f924820e6c8c44a358ce222cc13083e1146a2b02068c74f0a2e15b451383510c92185c38287250b960cd437486770a0630c4338826107c2462445d88b90fbe5e5441f8859111611b489d95e306420c7c26e84e30bf2109c06280d501a2153c16682cb02be4f843f79152986305142cd8b769753) (ReplayFast.packedGroup 6 0x31b40d3812f17a9332e665935b15412f6e292871517d22f6c00b92050b9e17440c78191134200d25f4c05500b215a25edd5990a822fa4b488bdb198246e498d4be997d2193c8dd8c908a7f5b5cba3451d99aa2bf228dccd519b63264102cc790b522bf2054c58f09f612e2053c12f09da22bc3d781ab014e02a40d388ab106e22b443186f50c9e105c592932d25aa14fc11e8455040a146c28e816b228933a620b8eaa99b730441f68cda99c7466439780170dce14aca15803499b7335466d959918da5eb46488c4f258222b443192971915336e66d8afd0b4e5eaa66dd43318bd33560c68c1099870f94aa649879306261c04540c3817a030c32b809699770164a914cb98cb61d2a65bc3bb260532d610f9730996742447b78535213d328e1db85849877459c2b04c3588e61602618c3bd04ba0f8435ac6710d69309e32883c70e6d2ece0978f7e97570efc8864ba98702075c1c24b39833e3a52595c67b09cd2c8e28f9230963711f470b4b05825e3e2a55fd1b7233a221a51ac45908751d6638685a90eb1186638786189357145c3868612934f0edc98248938b421602439c0ff062d1fde3fb83a290b70984b5746b5a01a1ad435d93b28d6b462435a900c8e7b190c39b46ff8c961bcc39b46bf84a2085a30cc66b22f5185e28f859b0e1a4b7a2d6c4772afd13f637e812f069113b632792c28937025401a447ba5f2160218fc3cd063d11e63979672874b080c996439d8bca209c267435586aa5dc41ce873686b3026c0ee4351802e0114021836082f3005c0bc431f802e0c94b81849a859b12042974145877e5a5a00bc35106b2005c39e82cd0e1215b40a2831f25e622ac45288591092509c1d2876315f90e962ce9330863f0d4437f831f074a17d464b43a5828a1cf400b82cd06b20d4437f86e90a2e15b4384871b112a20c444e886323ea225c8d58aff18a216742a584272c3615f4630846d0cf65a1a18fc76306b1051618f8c3b0e7a005c2b6851706a21bfc37483a509da05121d2c56d0e12192451a873511562164a47871a863f0d4439e80170ada594c32483590e121ba497a94270ec6320a166c359059a005c384873d0ada0d44374876301a250e497942cd8e7a005c2b6835906a21bfc374958519262c8c630422188fa4fe2068c5f50bd6324200bc0d1002e0d6430c83f707f20fb439e83510dd21b44110831f06b20fe41f682cd06b21d8c1a886490dd22bf460885f915010b361ac83f90e7a0d443689325059a2bdc9298aee859b0f741ac83ed07ee19cc06383510bea192439e83350dd24bcc0969193115a22ac17a8863106e216458d93bf0bb200fc16683210ae20e9435f9426859b21bc3ef968d17120b32190c04f240d0c7e18f8763264a2df2110c6490a32088459c8adc84431464324822116722baa110c64904c22c12068c01706b218641fb83f907da03441a8873d264a192437486d104420c7c1908af7181617e453d432186a2192437486d124a6300c57785f914e50c7e5b7925316ed08862fa851925e622b4455886310c220dc42c83a504422dec49e866109f908862fa92f31156216428c8837074a22b443088630cce08844ce84fc81a30d643b183510c921ba457e8b7d182217e4bd740178dfe324c1a885eb0e0e0d6430c83f707f20fb439e80d10dfe0cd437486d1182626ac63d89a715fe2dfc3b1866d0bfe325c3208017190a494c30b90a9082e5944bb69605219e15bc2b882f305ea59fc2d640178cda098439489a7135617ac38385cb2c7231443a78c610cf613ec23e84dd084e28942ef857110d621bc42d95c310e622742ec831f064211e423d92a72b1a005a3a7c7291655186639e835901a20d442e586ff0d96538c3a797b118c25eb433286410bea5944b1990a916fe324c64287070e4e224c43788610c32467c15e869091271cf437f884f113a586c4498afe8e9f0d6439e86cb0ec6538c1a886d125e62afcb1990f30cbe2ea46488c5d0bea4c94626874f24a632023a7cb7b06a24bcc452884911562164324873d2c362c1457d874f17112ea696d83509713303c1308b7a957f0d641a892f30d96538cbd58c570bea199455f8c76963710542fb85d68e7b2e241a896f30c922c6c2e586e9180e2ea46338bab16e61cf453b4bab9636301c5d48c670d960d64a678af306a25bcc5c485a10cfa11dc324875f07ba44cc53b4ba997120d44b79864906b21b449298763188a31b4bf784eb0cca1a3cbea887e97130d44b79864906b21ba43658b8918aa538c53b83dd24fa58cc5b94b899636301a595c5a116551c5e2e5871710fa2242595c477287a1ff4427933b0d8e15f2591c709085619ac5124b1b96360d643b18c6c96371bfc6378b1b06a20d64374812d2d122d0258dcb7306b21b2c997473d8ce611dc39e48918cca22421acc0d106b231c24e3c66d0bbd20ee2e591488e43195c99c47178e525d82366c58f2cad178e31084dc89fb1924348868f01f256bc11c85d7082a00f44a295ea874b15c4b4e872086b345ac38b8351074a25141a883a506b2229497943599076034427e8cc30e0e271c4e28b2306a20e9438b86ff0dd21b4436786cd0d962cac65a92f3115a22ac43188592b5e1c6c101856b2592158c21385df0bc619ac336821f19462e341ac848707d22c6cacd83d8965744ecbea889696470e9427e871701a2)) (q (ReplayFast.packedGroup 6 0x37c45ec4aa9a29205bc8ce88050766449415091b9079a44d45ec86330c46173c55486af23be2b4c5648a9508c612ca564cac90c921bdc5928ab0a3bf18cc3118c8f1936192437992c3115a218c2eb840f0966314c5928c70a3732014892816f2371475e12391b0a24b45240b786e30d9e57741ed450182e207240f8416fa33a20140b794d72916482a0b7c203008a48248ce88050dae1b8c2e886cf224a0d7c91c9149049a05bc08a821723be466418291b10702475c0aa83fd0322026c2808c9b191e56bc42e88491602321c631889388ee224a91cd1252412467440285d124161afc12894d0a41718ac31186b30b76391a892c357233a1b8c3678c8f224a326a903c0450c6a188c15a8213020e022a901c2b307b1467e31a862305622f648cf8b4ea3ff129420e51df8ba201141269203042d476e2e79530a3af174416991490dae1b8c36794d722020d7c5d495b2a38f05c40f851b9854244ca8cfc3c32471467664785eb192933de2f58cf6a2931b5c37185d107060b4c9dd51338c6a188c1598305061644ca6e2c3411b8944f67148e1d092634da402c805071632642e89149227a0e4c2ff8767016a085c6e580b5169e32543838c8f0dda198432091490c5618d4ae29415043e0bbc178828517023504a7382e6a27b3264402913d17b251bc8a48c8f169e08242ff8dca9acb359429a8de6a2f71d246f6516ba702391a8b0c24b236144362e784629a23173caa848058bfe201252dc6610de6464a402cc991a221d9c64785f51b9620147238e010476173c3a485950b7e383c211833d2219201664c913d1a221d9c8b58c8f0bea380437185cf0d9e0c448b087490b2a16fc1ae95ef1c1e108cafd8db1270a201452d5161a2c232628b5cc990b6e458664785f51c8d452664785e9192945165c082f1169d385e2f496029a231b5c3718d1106ca0e1408e80452412466404a8045241246642e88d1104360d9410c94d71b661b8c36b8381074e026c5d48e1707f934462e88d11049a085c89ec0b50ecd44ce36b86e30ba208b41c08ba907f9447e36b86e305ae0b541c04d118dc61b3c688835f27ae4eec02b915f048a5342886cc8f192a26cc4d78c710bd238046f78db11c4e05a407a841528c144062e8829d219f093410b4d1186ae433c36b86e30ba21d9c05a8749042e457c1268381070a44041fa81db2f4e37bc6888b80a203021404081f107fa385c6d594e728f22a12679cdb119e6367287bc37905d1433e36b86e3219e0f348af83a70701433e02296b10c461b3c3b380b50e961644abb50a9a2be4eea0e8c1f1070207441c250298c66188c2e7845f201b12d42114eab823a4e3a2acc55909b9385e315863504520b9a280c62b0c66021c280815708661382688d1611bc133f619f8341207d30eeb4f88dc8faf096c3eb483b8cf2497a2d6c01726ed052e50a96b124b20fac8eb82490e2a0554398971b0756052c1e78397030205f441d81dd0ac21d1c16d414b87d6475c1c59259043e06340aa871519fa16b48e396cf0cea20ec0a58c812b8a320a41dc0871c2d052e3938a152d620fac8eb9259049216b438a814b26ee145419596c5045a1894b6780330c5e471c67e971b0766486c0aa839725e2344461d8e950b06213c3b988af0e722dfc5a68c611076323274ac47308ee310a0a5c01702960e5a2d6ccfd0b5a0fac92c91d704925c6c1d583b3142a5ac41c5821f031a1cc46438c951936571439c8c99114a212463889bd2c765f046294e1783025b6a67ec6ef0dd631ba2d6c3eb24b2475c124971b07660e2c10f81550b5a1c2cb728e950e3e15ac10f8cfd10d61dbc70b4e9587d649648eb82492e36225c3b783b31c2f1ce464645ad9926385c1f5925923ae0924b8d83ab07662854b58838b0e2a06340aa873119021c1439c88ab114a2164424871f0b5a15ac62e85632ab21454b068c4c9c2f32441f591d724b20924b8d83b307161c146498c891a3b1cf42fa93ab115534668f6919d0bc930ee89e962f096616dc61d4d11a976550c08196c299fb1794213856099f302940d54cdb96ee0bc45a24cd5806610e2662c6212ad528565ff95ef076605541f596c523ae0e2c92c821f031a331466a8a15141e285c38589e50dea1ce445688ab10de21642f284270ac215ac38f4cd5998a05541f58bff2d8a01f48eb92590e2a336cb2280d905c252bcb738767276e5f1466a4cdb998a010402385c70b7e12e466ac983135226f44bb4ccb87b657ba662c8cf17fe57bc1e7894907d65b345ff95ef1236260c0218045025e5ba4104899697ff0fac00e92592bc2475a5f1d3c1223d2f6e28f93a896a31b2c3688be8965743a479784c121bd2b4627d84de945f1bacbfd43158a4a0c524cfc7110a4a2fa248ac48716551ba633797328a7f01c403a85788a3b116c23284dc8a37011448a420599b6304428d851d19320634102451d8a3a34745158a2f0a7e3464568801717fe33e409795990b2233142458417084652dc7bf451d8a3a16ac64b852524fe317a28ec18d15f9146e6088cdb1932146c28e85ab17b60f740dc89a12b321c542928be9031e06448cc9747002e3354246803518da1ba4ace83b317aa313c4d18a81133e029c64546e9802e1ba4acc8b510e6a22bc3d78cfd086a2a845f183c5199533f62db92c899ab005c374945107661ce445787af1502) (q (ReplayFast.packedGroup 6 0xd946de8341119104562208451088a4bd47104069866a1e72012c22502e637cc0b28127004a03d407780e91bce34d46a792e100825f240298eab1be238946c392a303664dc2012c1731be604542e88069066a0d0419f8dbd1c060114012821b06ca0a9c13e8dd51a6a076c056808d2332047495b8d8683b71e143c487e922c104561178243047e389c6f386af294101a60b98df302ca0ae40f282491c2206b42e887ef0f0a1f94401806905a6375408a82bb2aca353c0db8e2480d305cc09386e30d9e0d846de8df302ca379c0ed80692bbe34d2034c03b050a02b47028919001e01a43bb41db8c6a188c0ed82b2900705cc09385d125c2379c401821b06ca09f49288dd505f60aec16192ad1a9d200e0b981271be6059401d86e30ba21b3c1af83910f3a1fcc0888009001a044c8ee885f1b0e4be469a8e27015a09f435f47ef82e61fbc6f942b982e637cc3db87b90fce0ae46de9161066a200a8b0c1731be6049c9708de7047e059401d85d10b9e522c10d83650432389c13e8dd501124f5417d8e1d058610e426b8d4e900705cc6f98127057236f49708de7047e1edc3f7c7f125bd1f2e44b871a85731edc3f88165057109260dc8e24844f12ec21642258b8e368a0edc4a71c4505ce0b985bb1c4505ce0ed8de70492375401d804f02e61f0417282330462368c0b18e1f044e1f2c70887ef0586353c15d82250ef620bc0ec929b097613da3f7ce1f044a089c94c47cb8466013c160822525311ea6081817d2cb51ab607e914e83b7076c187cda3046316fc71141db83b6353c1878d35011e05cc3e082491baa0b940278227242200ec0b19161033e36f4118877b0f6e079c0da8e1124120dbc6c3430faf9217449c68dbd049237540b987c11c060bfe356827d2acd076e0b987c104923754172879700a61f2c6de82ff1b46058c0ed80410126466408880bb1c060d0c0d0813083b700ec1248dd502e61f0417287cb1b7a08c4113804f05fe368c0b1877b0f6e07cc69a819f0f52380c0ed827d016a082c19a83d7074e384471281b903cd076e6de823101fe094c18782bb03b51f2e029825302e61744022946f042e4e341a6833504fa34d470181a51c0a056c7558d8685ff092417f47a985121ab23d1c17d2ba90bfe0be8bf72ba90b9670f85d101f203b40798de71a9e34d405d938d257a380c6de827d0d5909261138e1f049246c417280f901da379c16a8d4e844f110411342e585ca0dcc6c3811302b61fbc01d92db25210b9612491b105760db470883731b0e174417287a90f4e1fa43c782ff1bce0b546a781bb2f96033c69a84bb09824e3470e8dbd1a2208f471342ff849246c415d85d1047209046de8e27042e17fc13e868305fd05ce3d1817305cb0dcc1b68d871c2228840df8e24844f53cc40142258d061a342ff8e2682e7375402787cb00761b5c31586230ba24b7402a836f02e61d7c0b782e51c4e4be411b82250bba3874113822303e636f4022946f049e085c1a680b50ece477c288845b1c3e1acc710938d02ce34d40798776844f384415d82c90582353c6f380ff03aa4ab2112ce11044e089416083e103e6379c6078dbd29ae4bc46f242e59c4a384436b862b1baa18cc3708635228653cc20f8e1f08ba11a46f382e51c3a13742af8e210582150c25f8b90a5bb1e8c6c3815b0226050c96dce25254715042e785450a923884bf18e1ca41348246a7922381fe0b5e16b94eca41306f471250cf809e08dc3bb47ef809e01346ea83731b0d074610f87ef02120e2c36b86e303a11fbe1c594cc822b04540b4816d25b6368a08ac38b043e04549dd41db809e488a08ad0cf0fde010c11a804f00aa04548cc808d03b64b746d19209244736f4a5181f3254548262e8938d1a6a00e4911916083b7087c37186d707160e040ed92dd1b45433e22090cf1c4e200c2e092088fdf0e2c97087ee83b703a40778d4f1a6a076c16b809301ca036a981c5eb1c4d4bf622092f9219e389a97cc4412412112497ad1db1c394b8637186cf22020d7ca6b47ef9ada059411a8dbd03e60d0411187c90fde0e4296fc16507214b7620f8e270e324b6e2e28e20a57b024ca2952b78716087c09e93ba8177024c05d5161a2023794701827d034602b287bc62b0c6a43dc8b052ab81d203d46a652a789824eb2942c05300ae0bb293ec69123221cf293ac08503e1497e02185d10b9e026c08b8034a4b3067c6935245a48a0f141db8c40a48b2b4c1dc8a70a28b451464c520ba416369291cd23908aa114c7195239a6f63902250c5cf0941482e6cd85dd1b61482622784551c41481e69a8d3b0a6a34828efc6230c6a0d4c315808b061a55a490382b0a37352146af4deb830a06248cc48d9982a236464d4b258df22c926b2cd651bd5467623490cea2f74f5c8a450cf84aa18126f2c5d1219d2016142828922f637920b7c16f0eca20120b7cc9b191e1bcc3248c9502de0e2c97a92a6a26734c470184931c0d2c963248b24926b48f449a51259a4a36741428d989593085c1a682b495530b0c6cd416fa3721b8c0b786cf233a0d845548ac92412201489283d928d644ca8dcc16f0dc61b3caee919ca33f092c116519d936205bc5548ac9241218d431183d707b60acc892811d28d1449636b86e3074e0e0a564c6e30d9e0d74647919f19352aa60b7914915521b3c371835d226a) (ReplayFast.packedGroup 6 0x373c10b910125c24f5c80e41d19c0208fc11d8def1b9645ec97041318332232c00481db094248e409881d1033203bc01c800928b21e0c71841d1833200240cf81d11af904c60cc800902621e140cf81d11acd1e1600481db094204c40cc80ef0072232c91c94591bea1e0e028922082630024098871903a235d22b2d3cb1ae504c60cc88cb0012076c250923928b21c6471582430332067c0778039001201449ea878500721ddc3cb85d10b9e52042118089092202bc436800d04fa04c410b8dc48723516400441db801252ac0ed40b38f0602ca106cd27297234ba0edc0090b9e188c0ed86332019076e0ed8e47041a002437094590dae38b412485650f362adc2f58ab4841b0024106945903b60e440cc86e10dae09242b289191c6a18ac3118d770342382cbe486b322d631e2529c0f501de34b251ac16b02ba36324acc051009e375a48cc79b1c59232e0b581691bf5232611791b10f0d126e07b923684631b5c37185d1045a0b7c1c141998012066411880fd09364faa42fcd070bde17ac68247c592b217ac2fa8bfa846308c40cc85bf1aad076e8868008833308c400485cf1a8e118ca5580691b62369c2298d5f0f8a3494079885f03b605940b38d9f033236a20edc1db1b3208946cd81f31b6208f401e8047044a366c07f80530ba2173c04d8eab006a35fc08893e890bf1f146d881db0c5618d43118cf30d6644941598b5d0bd62d7a401c49108451fbe11286d70dc60e223e2d4fb095636aa0edcdb103b6367ca3b87191b51076e6d894ab1b4e1744127946f2972085c19a834d1abe51dc6d481671b56076c25594fa83b700ec6d0827d08a618d43118d25056a03cc0d28e05219e076c6cd4231801208c425d91672902117c0b9479d84660a1c161941e89c338e42608e308603023c180423184621e7400494ab0b9e002423180c50c5618cca2c84e10f8a38c23cec231018a00243158633084e1e7488694ab09c238e43e2ca9f0bd62a72357c6af24951e762138231018a18ac31984e909c21e7400485cf08c62a7c54e85eb1b611e7631984270c56031427484e1046200242df94771c86109c36b86e11c7a157c2a18a988f3738f42a38d8e8f2b05cc62b449b810e52021c8c5cf08be47fa118c0c5001218ac319820d04620e4404a952109c6459c0b986d70722092437080090c5618cc06280952a42138c8b38569273e011c24d800922ce51dc18745ed9c8638b42a48d8e893718ac31980c509c61b5c4e68d771c8638d46c781bd110a2c243d381cd1bd61e3c3af8e19184255bc1f0816e872300241c8902929010e4606280090c5618cc25084e322ce0e440b9c1731c6e13047174391801251dc8b386e10dae157c15c8c57061f51b418785430a8a3622187ce2b0a92363215cc1712a0508c6106804b018a002436b862b0c661b846d78d5f007608c42718da722ce03b42628da5203636aca3b8da90abe059c2a18ccf19a24e7c69281a51b421d2466986490de64bcc45688630bae17a42f6922c8493015408e82e4846312846d5420d8012074608b9481010e04da0b9c4c5099238a208ac45b23b5002671181d1001216ec70f400980123892034c05324bd004e2e78a34801303dc0048d6d022e5324710816b00d207a43db87f1022a0cd400993cd1be5045600481391ad901a60048d6d008606cc0db8d871a9e009602a8eaa802705ac1c88243047e389c20f8de6801305cc6f98165002600946f380691a6a04541188da301ea38940048e11037232bc0f44009802600241188da30342380c0128de701ea05cc6f980691a6a0594106885f022204747128d8703664a8ca88420d804a379c1188da301ea05cc6f98165035a075c0f48d871c4a1ecc08992a30f4253c2034c01300d200220e8c5bf1b4500960098009004a34d4034c19f061d00960b98069004a45240e885c71c3d01a600980091b460684be48e02804b00940b98df3024e4b846de83410026059401d914925fa536a012c04f00960922009c1731be6049c11f823b1bce4b846de4009804a387c0b98df302ca00246c3811300d234d408a8131002603e48a48de6822b05cc6f985d1066a0d0419f8dbd1c060a9c10d40698012361c08980251c3e05cc6f9816501e6004c0988335068252746de40138226013470f81731be6059401d85cf0f2a1e6c3d091dd08821114a8d8e1c8013009470f81731be60594093803b0dc61b3c02a811500d21e6c0e880091a9e012c3bb87c1057236f41b0834102620444009820b041a0b9469a82851bce298420f930285cb17442e7804109350ae60128e1f03a200ec08a81731be605940048d4f00961ddc90880690f360154093862b0c6a188c2e885cf008a4b846f382b9066a04c4088800d006a025469a80ad04fa1afc8af8e270d663754173868d0586294a15cc173024e4b846f3804b1be6059401d85d106ca522c10d8dd51c4e09f4465400980aa00246de80451d550026034879b0572379c0128e1f03a2045402a81731be6059401d8341026200240098eab0eee01043e08d35050a082a15cc17303aa447cab241d182e637cc07280f901da03cc07b8de71a9e34d46d181d10126073c6ea82d501b501a60128e1f0f8a01a407c80ed05ca379c124cd4f1baa089612381db85aa46c2034c03b004a387c08a81731be605948ee804f1baa00240b98df300d2)))) (q (q (ReplayFast.packedGroup 6 0x17c7e0971b050607947d182e11ce6507c0d28f41022e026c0e5819285c3013c7d8804b1dae0b547da828329f60b6e0279633013e014432e89371a3224ba0f2c04f1f62012c76b82d51f6a0a0c16d81e48507013c7d8827d05060b768af8faa83cb012c76b804f1f620b547da82bb000e016c02e805f1b2a364c17d87e90f76507c0f2951d1ce50b6e04f804b1dae068c7398fdd095a53ea16bc5d5044f10047e5409f80963b5c0278fb127be36546c9809f0106089c16e82e101a6498c31e422780963b5c04f80810106013c7d893df1b2a364c11382db19aa08b2113c09f0102013c7d881ff04590836106868d1f69027e9ef804f1f62027c6ca804b1dae089c6c982db03fe136c88e84d71fae01441168247049656147da86b31fc21a345118d191459089e06f802d00565a4c21c409f80963b5c0278fb127be36546c982dd05aa0b8404f82db1f6a18f406e94dd1fc2089c16b84d10d650b5e9ef846d13b243d4025804f00a25b145118a2d0cd60e72113c68d1fae16ec7ee420d8d06013c7d8804b1dae0b54123887283e711640f5c4d70a25076e16182fa83a32e040ccc3e316d105069ba8017023102ee395873107ad019e88b81552b3e03648b640658bd2502a031c0632186130485d40638992131485c406180c6171c031806101ca050405d806700ca550a033c1cb229d0196031806100ca050405d817d0dc617443678067271a0a841b191e48283002420786330c4612bca7d8e3501da355a05dd14900c6018402080e500ce024c0e593bd01b61b5c31586330c46173c2dc967d09ba579421d406580c601949f14067a9a635340768de880cb018c03080e50012103c3198623005202f42df84ae80c70094030806500c6369a032c02501ca03b407c8d471b3a0b5c3f74063894e36aa030c063004a018403285c30b6a36aa032c0f3004a17146d340618dae1b842b18063004a019c05d8065028201846bf85bd1b1d05066d485bd1c790196004840f0c66188c2dd84b680c303c4073802500c2019400485c71a8e36746d28199044a0ffc2a3920b086232c46818815082e210c2b940bb80ce018c07880e701e6009431586331b4e354c6f4822517ee1374072928c80cf018c07380f30012173c009950f1b16354c7198e391c6e151403493a11ae5018e0128d2500c634dc0338d3901da02ec68f40678b86019a05dc0631a6e009469285c50012103c69f8d230dae1b842e78d3b0ac61514a878d4100d2481c6764067a716004a031cd230dae1b8421380671a7e15a42a48d21022600241ff80251a4a02ec0d68141097e018c69c40bb804a34942e2854900120ffc030806501ca103c9038d3b161e15cc0de88431a3e2054113928c80cf019c69c80ed00d2347a033c0251a4a018e2de8d3c804b019407780e900ce018c9c48d1f033208946a08d2903b634dc2ee80251a4600240ed8d3707fe01a46908d3f036615243d58884804b03bc0318067271206646a080e91a3e089469481db1a6e17740128009008a28642ea8d2680c7019c07b81d1093602ec02982251c0e376c03185d1271a370ca3582ff1ae5018e07b81d10ba2019c9c68dc3093608946ed81f300a6010404991990222018403180e50f7e09249f08d8a82830184032814083a303a40e885bb1aad076e26b81da83a3129c02982490082024c8cc811103d6363c72181b303a107ae36b824900ce1b8c049822523d607641c441db8b9e2c320ccc4670d5d05060cc8140827f1f3c09f41d1827a018403280090976135c2f68e2d02820ffc0ccc7a7103210b2033c0f501ee4aac5298de9012653146f64009801251dc00485cf08c6019a098cd39033e35ca033c00903b6173c9858066815f17446e6938d0f0d019e05781d1046e07ac098819900ce06640f580af03a208f4098822f04820e44250806306e60832250d493220249646b043918c6a188c2e88db5159251ba106c5d1045a0aec1b68199044a08346b08d271b7636046a481b12f964484510420d8ba2085c88087211595019e106806700c608bc2e88d631b9a34a43c38d83033e51bc10b833504fa38143da81e7035e06c46a592231ba508360338063045e17441b98d631a521e1ca378217066a09f40cf839083a307ac057806700c608bc09881db033217446be820d28de085c19a834d04fa383c0d081d11a820e4670294fc841b018c0cc80090f0e23246e5836d057608e41b98e1b1bde365c0d882251442356c3d3878f2f964e7c6a041eba79a04c2057c131279a02bc1c88e2b033200240ed84a11c6603dc72085cf079635d401d93d50f6e108c25581eb1a7502be00485cf100600240ed84a103321e0c0ed8009094248e40988391015e08342b293cd1add159625093cd1ae612fc6bd420d83b60024250923902620e443c2819902d6173c01d806d0ef620cc3db81eb261600242508d391a6e53d469f41eb8332067c0f540af8f0a06640b5838b0012128402385cf2902108c03a808709564e24106877700da484441984f31c5234e42b2819f015e54b489f8d530a8e3aac6c5420d807600f401c820d1a411e164ac837329311e0e072849b2712024ca8641d180124e7c0ed41318012076c2e781d102621e0c9858d408f0700240ed81d10262173c21184ab1a761c6469741d18dae18d437186230ba208bc0e88241048608f411b8de31b6e) (ReplayFast.packedGroup 6 0x19450a83f529ee53e4033819a81531c540aa96da80cb00dc024808b0082011cb19806501ba089c16d96d301520b745948a1685bb010402396d30b4a2ca44e742db938a166c2d289bb235226da113c049011600dc03280dd003e58cc11389c50b3616944dd89b7050b10ecbec42278092022c01b806501ba007cb198227086e02a430182db050a0b742d289d50bd2275a16eca2b0bd228a2142c28513ba28a450b842b0b1e4382142c6f90082011c2d289cf13aa275c240858f0cd212dc32c865d13b6248cbdf9193050a3ae216dd2010b4a274a113c0370092022c00f82da81bb58cc4dc80dd13fe27dc503801f087627ec33486030bd2089c16dc47d2fad089e06e89ff0082011c05489cb13e612042c7818d096e25bc32c865d1406249c67d84c721c1037602080472da602a459489f2817f121cbeb40a98152166c2cc89dc815303745034065806e0fd4024808b003e58cc21d8065017e02a433f80d92f52558c174846d05de089c2cd8a0b141e45a43348e171421089e26f84e913ee27ec20b864b0df2502c2f4916913fd02a605f96330092022c01b8065015227cc06ec59f139502feb198049011600dc0328725003e10ecbec80a9139627dc4fd846f082e192c05f923d124e0374b38885d252d037612e818d12dd02fe4fd89f71396124402385130c0627fc2758b26815358cc024808b006e01942d289d3082e27540238b030a8615e430285eb2191019600f843b0082011c5038a29143e105c0328a172fb227742158ea9015224d405588dc8153277424880470a2628ac27590b880cb1be4325841708e616644ee80d909be140c2748065145500de024808b2c6653dca7c80bf006e244c06e867f090e23d41138157015223b447f841711fe23e400f80470876240c26e8503120e180c16d42d790f244ea113c8f50dde240c113890d015223b40c9864f2bde0ecc39b88ad10c64a5c47f4227a22e121c2c9933511da23fc47088c303261dc4af783cf11c5037647888f501ba24340c985a511f214942c8858d0c661c54b8595ee81bb1bbc2d288f92b3223b432781932bde0ecc39b88ad10c623fc94b8902806f02fc024808b2c6653dca7c8987006e037416b9599044e26dc2d589c485af0b5c2d585a7140d0b5e4ee85a91395089e0c982270b560b5c4ed864f0dea57bc1d98737115a218c4e9929713a90b5e11385ab008e16444e98193082e0fa478f81c1214d089eb19816f0506010c02396331876089c51885911efe105c50f42838e2a005c1918478844f58cc46e804312c230ec27683c5115e1ebc0c981a707d206dc0dc8ebe806f53e4a7b8049011602fc4c380372c660b5c14187150a4a089c93f819311ba05bc4608a312bde44641d9801712c2029c90042838092022c14181e485b717a485e85491f990b5e024808b017e02a4b1989c50b52089c4dc40a98082011c05442d5836606a2141c5a91315089e05f80490116149493f89a90092022c05f898729f253dc0c988cf2bde0ecc37a91170e2a56644bb864f0e6e22bc3d783e90086089c0d381ab03be06dc0dc8ea11d7e124c7bb85b509ae50b2113d59912ee0fa4af7899b025e0ecc37a864f0e6e22bc3d78399090e19fc0208227015606a40ef81b303723a841068e6f0a6a081475185030ab1089e4a492f11235083632191ba83e7005c191970283d709a432d835283cb58cc4d840bf8092022cb1989931362168c4734049ac6601244da409f80ae015437286d90711016e02b80530c7618bc17640498092016c4bf85a5131d017e02e88fb0b4a23ca02ec5a90b56273202dc05900ae015438a85690dca14941c483f500b6168c2d589d080b723cc2cf88fc8093016402b805309be19fc89884872ac6497417682ef07ba0fd4024850312124fec480404980b2014c26f85a30a06284c9fd8a0c800f013c02593df1f623b5c04f8007009239cc02e805f0caa457c02d8fab1fc202fc7da8285126224b410685d51fae128c7e540bf81fe0c4a02fd3df044e02fc7eb804f1f62017404f805f22be3eac0248e73092624844df82850baa3ed43518fe0817f013c7d8805d013e017c8af8fab009239cc9ef84590d521a849e18fb51fc23f2c14285d51259017e0258ed727be017c7eb810103e5017e02e80491ce6013c7d893df22be016c7d58fe1041a28744e185d505060b7a02ec0491ce6027c0278fb127be197432b805b1fc2017422c82831fae08344e1405d813e195c32e804b1dae4f7c9e18fcb00ba3f5c08081ea80bb4f7c0278fb1013e195c02d8fe10cba0124739820d0926270a024c007013e012c76b804f1f624f7ca5d84d71fae012432e82ab0cae3eac02d8fe1041a0b5c50e405b8496117430140498096539c76b400780963b5c0038e7301f60122003c00704fa012c76b804f1f620b547da828505b90126003827d00964e6c76b400783ca027c0258ed7000e39cc07d8093055a0b6c05f400783ca012c76b804f1f620b547da82bb013e002c003805b00ba017c17d941f0fca1f8c3f887c3242202c40248f41033e3e8c07e81cb229e3ee48a993f3066a3eac154945480934f7c141804f1f6208a4115804b1dae012402182e11fae040426b808b087210f42bb802d27910b86141849109260b7e9e18fca8507116422b8fd709263f2a0f2c04f1f6208a40258ed705be0b547da82bb000e)) (q (ReplayFast.packedGroup 6 0xb1415f82c30ff637647098d711b820db41a08df68943159425045c38c865c422dcc0411341159602089a109b650cc4a4801b1276190c1ee958f07da259a2acc3d72c6901060208763136113b638983ed2469136e16d89a889af145c18944c78c821c5a256c32b0711128602089b08523096c10483c10521018e0318f1d1e4212fc78d4391802e50221a9c12f0b2a3e421a8c7270c3d0b6e020876113610a1632682da80cf19dc2819422808f105c5d940418e0a0a1445d8861003601dc03d8067062e01041da8671008a26844cb86410bea1a44178891b008e58d48d0894912ce0ecc06d4285876a19c4a0696ef11ce0f844b38a1513163dd40c6899281b70c749da40678eca010602089a8809316240cd4047803601dc03d83d3062e58d2020c3b507220cac024868300ce0cec02081f306a20ecc1c58353130501061c8804909ae131cac884db0082128450588ff22a213b2020c4db00ce011c02080490c86198c26b82f1095a5da445688610d2613a49f28285003601dc00c81ad269216ac06d85a32c2e273a26dc4d70092198c17880670b1e136a263c0490cc6135c178806709b6131c2c78954898f254402484ad050a0e4400d915112a62ffc26388e289b7190c0208047097213a4349887f0ede444c4a444d780921a0c03383910676246a263c5a3269112b637a86f313cd12864a8959113cd0cee00d80770082011403d865d04da0c5c1594067876a12841f288e70676019c50a898b031a45444c944a180921bac1429464876b006c49d433b803624ec0248643095a0cec1f084a086770ed419d44b7825e40021dac96d2582229489683b5095b012432181f30766259c24dc3e109350cee024864312d60f8424d958f07660cea1c8c3910092190c00d894112da0f8424d958f076607cc4a844a1ab1e252224dc2610d690126024806688cf1bd42cf92e8809326840248390876b259c1da89488723006c5134049865601240f98351079a0ecc1c583538dea006c49d891b0e0a19c4328929325b222ac1f2885911ce578c5ff898a8093252402492c12226246c1c8826d06a60ecc9a140498e0a006c49d88a521f250344738bff0082011c233899713165b4c8a889771326105c02480092392246a1dac3e1268d0e4632a8657123d0a168c097688093105c02441e5882e3e0a03cc6630d2101268899227220d007e32991e28037079403c807700f601f400f801b114a43e48f6899a8037006c02486510dd61cdc1d995ef03e6126a024c91b247a268413481e5003601e403b807b00fa198c321828506a60ecc024428580ce006c32e8997264a25da024c01f2b11006e0f2870513520a1400d872500f201dc03d807d076a25244c3897712360e440248993119e0d1c4b343b593520a1400d81f307a6249448f84ad12550a164d4801b12ee006c4cb84a104120cd413e828507320ed41ea807b00f20cd41cb8043008a40e47ac859519f90a1600d899709420824142807900ee010c022807b00fa261c467812f2dd10e4632c8041008e0e42250c4a103e62522250c977096e131c4a483cf03ca01e403b807b00fa007c25093910eca25d2263c951079e25b225bc27d00f201dc03d807d2f16261c256c32306a20e2c37681e50e0a01e403b8041008e01ec03e801f09424e4438f89a1112a5b4c87c86e912f912862ca84ac872312042c984b6867707cc4a6401b894201f400d807900f601dc4c3401b80f601e403b807d003e079439284c709ae1c14377833b00f601f426384d70086011c00d8955141604bc3b88417125248f41c886091f05006e0f2870500f601e403b807d003e1c9400d801921f6213441b84db12ae0d1c097897120020654276ca1513ed136e03d807900ee01f400f90fb109a20dc42788630dde4a5c8fe812f12b50cee03c807700f601f446b88d5118e172c20b851921f65f9c426883711160cec29e44d783e60f3c5b644c78b221d9426384a900f601e403b807d003e0104022831909ae002469e8dc7100a105c49544d780f201f41418579095a43b2263c49100ee01f426b8269247a02d432d96630a26131c26d812f119d136e4ab895d2ca2253a26bc07900ee0104023807b00fa135c48b895719d2231a26bc043008a011c26b8417208a3dfc104812f1189135e02180411256235c268c0ab025e39a2263c0430082011c73496591efd128625081e50e9a236c0558933247a1d9a256c043008e3e3c251c5352195128603d807900ee01f400f89ed0086010402384a11cd614d475644a180f601e403b807d003e12840208eb6894301042db8eb48937444c39b83bd128d119e4be91971315118e239927288630134948439d84125efa1c8ca110bea282a189c5cb24310bfe321873a85c3193c94e42df9fc60d0c7fb42dd878252920f5c0d92ac6560a06ec42b22e5019e03c807700f601f44c3406586460d42024c3d103d500de3768a24803f58cc024808b00ca27bc06e8065006e01240458067003e27942cd89e085b7172c43887d324b50a16af78966803f007c1424067806e03741fa8049011653dca7c806705b503760328049011603749e980490116007c01b82dd087245c216ec0dd00ca012404589c90b4a278206ec0650092022cb1989ee80cb00dc024808b29ee53e403280dd003e10e48b882db942a066a113c4390ad10376024808b006e) (q (ReplayFast.packedGroup 6 0x199c3328661172d27660d281a31ea9141628284ff0115275e313862100a6016427346f98df21bf45fc49d5a9d2168c2d58a9a938b166c2cf8a98935726ac73d8fff034a3d324d5c9c5034226aa4e9ce9d1ee2067c80449d1a1263dc429a90a085130a242ea8b4686a30eec1a846298c52188494249cf9ff23f9c1a08f4c939753dca7c819a86a30974329835093933df41a0907e85bb04bc16e40db876e036a4e2cb391ed1270e1938216937f09841f083a0823305e400b8085049e04641af49bb8bd24d3a4dcc117032926c6376885710b2176438e820307160d724d5cf4d0346398a438c66710e124f637e831d1355095e128825706c118eebeb83f50c76249c11595829273406445245d78cd2198c9904407869a085214cc4050841025e0838299012e549213fc5f50c821bb42e5893d127226c4332876117021c94382840716ee11dcbfb859f11764e44a01886310c221d40b685d70bb25e8403c844d047209fc27892a0880f2dcc3b08b81136259445b7959916ea15b420349b7a31e22424d8c9b10ec22e024d8cb7113622ddc2fa8b7311f22dd44db95f516dd26de382859511aa13ec4c9840f28b2201426f856b2d4e073c2b049b18e0a4f745b98b750ada2014bb6840f11aa2dba3cdc4732fb513d607b871f0e361e6c27a49a9989e0bc45b747ab84e60fa402d87aa8f9b168c2bf413f8e1604fc0a58afa827f1c343858c76801f47cc458400d84661f343c680c9001a003c09f49a1890e445c253979c93370f849b6439f8d8e0e7a4cbc40129c234042af499391aa516438b46758cea1d8464946758dd619d457d85a12c661c4c62e867b29c647141ee8c0f171249ec53f4675ad9e19d43758993192231ac5b597689327561462e498b82da536a4c3c47328824a024c1c2452d1d25f61ac894c8a0f141ca48497785e257ca4bac7272f75257637a895d25a65da24b8c095032525be8f8873c92af19244ab924092db4f5c1b048418cd210ac2d2884092d70efc42d4967aa7220d24b0c03d007e1bec2ed495d8a325a0a4adc70d282d255e913895692b3197439784810b1e4e4c49a4957807a00fc37985da8033006475549558032338a4a9c0191975254600c8be2929f0064993494d80324f02246c0190919252600c91d2928f0064b524941803259f249dc0192d6124de00c95be926b00648974933803258a2288c0190a210ca600c83289023006440841878032061a498c01928e124be00c9128925b00649cb492b803249a2205c019081524a600c920c924f00648de49258032469a491c01922a9248600c914c806b006401a408b8032022a48fc7310e5e065a48dc6710c15245e746906b09264192486c2b504de09b40c94907874e0f5a247c0a3091d159e00c8566920719f411649018dea49ea439c66710e5076e07581da85bb1bec16e412d8dd604b2190c03d064123fe32596a09123190444848fd8dea5aaa140c611050123e633197cc8c171c3430548f58e4e50f2478c6f5187117e637a85f890db18e4436481390260022357c0a10d5d0cee275833a91db1cc4980419987ca0662473c6ef2639238e37c91fc91c319fca4648258c96209246ec6eb2d95236e37a930891af192cb00440d8a4e103246ac5952bed233e33197f29197005c98948c7802e48121aec01706b90d8e00b836286bf005c1af4701802e1c02003c04d000d23160e5944a9187058c91748c1802e4aba458c7292c552216376941290f3005c89148738c8e5042436c6292575210e39390068fb71bb43ed48278cca5e7a40cc017280d20561f29778900b1bb4a0e43478e4e0d1a401c70d25c91a1639386848fff1bb4a0047fb8e5e56a23f8c72f2b5500160b08004833b18cc0ce47ef807e4afa3f4c0571bfd1f8e5fa80088fa71914b3d4609a9de485c30447cf847e37723dfc01706c91eee14f9566802306f40ad81130a92004489b464d8c9a0f1c1e28b328f6b0f3caf747ab8032064431784872b951e9e73f90210926405a3cdc16b02d21c7a260cfd309823f5a3c1d2530902566496891f708b2116c8ac84b90b921974aa2471789f64a2426f957527b51ad687d940f23e91abe00c827710211aa618294e68d470f641ed83a906c3005c1b046a1801234cc2498e148d2700649e091c28c9b4df452a40118f1e206406580110859187e2ea853517cd18260db81e68c0700e4073876c8bdb55e405e82a5012d16e604197b68acb1c24332842b0bde177c41384ca8ab30dfc99e838289b7036433f83ef256112862d285ab163105060bd8140880f16949c843b595fa2bd4579954115f50cee237866509950b6e16282c320a90afe7828eff05823c5a145c64704b60bc414541f3805a00c40cd407d812a58249e3407b8ffe47cc3b988b10b06183c39d40778cb60abc15a81fb04310196203950e808b006402a922480871bd494a95ce8083133493c961a8037188431882b680330064032801b0e0e266a00dc38b003207cc1d984db132e1bcc0208d1d1341006616d89a9003225dc021891b003624ec4a485b92b22265a021c01b00ee01ec020831705b60cec2ac401d9e12418c164904c803312844be83b50b72136c32289490e461bdc39a84eb0c8a19cc03b807d0082128424885130032006c06f8949003a01ec45688a510c21a4c0218d510ff60af41168efa808713ac3228043008a) (ReplayFast.packedGroup 6 0x34e2156cbc9179a55045e5429b8db6138a0bdc2970ad616dc2e085c50ec20a6c25c84610af205ec69982ac86971bac95c42ad950628bc53f429b852e1d84156817b0af211a42e285b719f6352414d42ad852e1d842e285b71a66527c14dca7314ee2a0c16b8a78852f1a0c14b8d890b6e33ec72342978b6e17043b08d9329920a5c14d82ad278e0ed41a5858b82ea15e465e84610c5e358a1dac75d0eb6241c00b8bfe8697532414b8d870b8a0d2c8b787132c6603ec88583cd03ba25c21a5cd870b150a5e2db85c1052e12e423084b91a4e11fc21042978d06362434182972c66308214bcd930b8a17042db86831b2a53ac14b845b06965f949468cfb18760ed459c8a2b16be1f960d98f328b1758cc2ac42979b2a53ac6808d930ec217142e085b70af206041a582970b1616348d1819718760e9c21d8cfb2fca230c9468cf28b171b9436c8361120e0f5c3af826d1a3d0a5e0c0834b02b236546808d871b2617142e085b704fa1cb414b82a30cfa1d7433d92ad1a521f946c2434b9b2a53ac6c38d930ec21cb43418d070e0236646cd84870b164a341a58cfb0eb633cc1da4d9bab2e065c1e682189b3317142e085b718753656680853f0ec217142e085b7035a5b3c31086310566365461d8cfb1185361e0448d8691873ae487590f1219a230c7c84d95831a24d410883d69b27020c03f85789b1311a43038d87810a15e26c2ca7714f2358653f954114e93086ab993650af10a66230829897ff1cb43af863d090235423f2c68321623a946b08ea5142a2e2407487e4854707e4481429385460a4a1b4cbff184240cc11e905886970d2c1b44c3b98764082270c4e11ab536068ab88669af73d3c0d28e7c9aeb2bac1df8afe9ae339b474f819f1ee535be0d081a31ccd35b607d9640823739c40cf8f3e816702cc08d42db85b60afa3f2cbf9202a3fcc3bd87e505f60b041628edc9acf0edc1e28c129ac702dc05c953a9ac306e41da42b78c4618d415b4d51a79e0e9cbab4d4fa21625c26a6c295054a18f26a5c6230c6a0ad26a4d02d1d72068c8524d3faa7602f269dd6cf02ad34e681690a503423e4269bc39128cd2ff63138bfc9a6b1884b974d339a6a34cc7a947cb8de222243e54d359f36068c0d08e689a67588473f4d2f87e60772696d00b1eae06947414cbdad9e53aa593c5f50bde32f20adcb2702b534a622d843c852f0a5c9864d278cba12d2691c19f1cb1348619183609a3f18841594d1d8c821bb49fe94269a3309fc5bc4d1587da4daa4e4c9c920850aae155952a9a0f189cb4a4d05ac660fe42ac4d03abae41da16fc2df1e8a3d2419e8f4a99db190ca178cec939f273c7f481c124763b6a67ec5ef0bea3452676c6f70e792fe6028804f00963be25c4c03b007e00e47324369843207f45fc415f86d21b9c31a8b8881d303a4676415b82b63cd40af8f4899f717d46e44cf394563ccc0dc81b31f8d2ffe6108bfe81eb1a0c2ff8cf281d303d40744ced81d203e40788e7c99d300ec01e80391cb9338e7f78ff5037e3e521d6c3ad0dcd335656e82f115a933467708d849977026c2714cb19de23e940dd901297130ba48d8423b971208ec1219046995f3f247ef85d51f513296afc90f28ab31c4c2ac4a2d87f2077207dd6330e26024cac2820e812703ec0498a2d277930ee7f9868d205930e634183b4972f01345cb4c3189be121421d4be3807e03dc5f14b0f81ea2c3a529ca53161d2c9e0b18b2696bf3b443468ed896732d7c59c81b71f69294e07c8a529843090411c823f17ee40f25ffcbf717e92fe62e886e697ef0d9450a4bf58476090c81b4be38896488220dc03d0baa113c20d4bb38c061e2c9d24b97809e012c7624b89a07608f48444b6d80ae091c04542df85be0cfc1a08fe496d7012c76a4b5f96723b1a0adc16502c6056c7cb4b5d849a094c1ad40e981d203bc07b8e8881d339dc0798ff081cf03a407380f301da3932073ce7d01ce3ba2074c0ef01ee03a472a4b39835e06cc7834b2782d2057479c4b1987f60772587d3331dbe3c0a586c24d04a60d821dac3b515e12c0e2fa8af89593303c602889b18112a7e32186eb24f926a692086f3250d24fe4d48b3c923b24fc178891c953b1bac4c34a2582c62892529c0eb1dd128c622290dc88af016422b808a945b533c06f4a2b836e06bc7f04a29836e06bc7a04a27835e39ca512c16702b63e7a511c15d02d63cf250fc71306460e0250ec9232385286631186330965285e50b9057047240ea50bc23b047e40d250aca15142e09041199050942f2854824823720b1285611a8243047e4132509c2432d451fd60ad87f51441284615e9618801b0b0c00649f7888e27da507ce511c96394c72d8ca51cad074e0e993728023111425f801093ef13244fb487184c221c235cc65104b61c8c23b8673141e21d442788ad24621ae49914a0f8d861adca1f4a0da4fe1644aa94a0b8dfa4d82503c51f0b3a15fa501d70512590d2e00b834a93ff194461849fb822e4dba4fbc0e7002127ce126829d063127be57a8b010b362bda255c4ab278d27b608e95b682430484a2149e7802e4c1a3acd547221e1d624f2c42b111220f48b949e1825e08247ae468786b2066a24bc05500ae0dfa147c0ab0c8e09742399613109e214c41187d923e6125c147868711612776200970708491f3e0b487ce93b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17bc4348e6f8a861c6a26cc4d921e939b619183889cd71bac28f89869b9b0f846e6888c8e7f0efc321873e9ccf0f4465c4e5d9cba5e12711d10f1c45399611e922c9cc7025452995429cc33ac47c4819f20452766858874913a727644e94e5fadde397688789be93b3276474081a11cd525f6ae6897c9767012c5d944e38c6e138a72bc2430fe9189e39786270c5e1204b054e558a8a150c7ce479d811e1e72729c957144a3d42589c2ff26862c4a50cc009081e2862068ccfb01a2322a4d4c03b007239822fbc6e31bca0d8a20ac5f7082a26a222fc45f25cd3946313862f0d650146028804b1e4d211e26e884709bd392e22a845121d539060b081671e7538de82e8f110586414a717c6b126c938ae69a95689c4f28a47614a279d02289c72d41af9e323f140d790109c4b17d44604d81884a108c04494d8978b2f1465c45ed821a17b2083c1071b0255e22f6c5ed1a9a3606977838681df34d46c040b381de02ca711c3e123d1388684390f10e3243b270fd02b03423e3a70ec6592d752f16365954894df2f145318acf077229ba5f3c107278d112622490d08f8f005c3e346f38dea1bcc37b8be6946728cc1f28a4a9c371bac9a94e19988a1e6c6364e17968e105c59e4e158cc65d72599d385270e2cca26bcc4509ae312a709d5b31b7519363268a83169a0f045eb43bd877a2aa459b83c718250ef65348a43077a2a0a708c26b0069229e39788a69c1708440bc4e059ef641f41a090409bef1a646fb4dbf8cae46fa20dc00908361fbc6df4099a9ce0304abc809909c5380e7b1819f1d1d046e08d8fa09a0b0554682475d8eba3bb211cc241047208cc8184dff896a1a6431e44ad865612b41c14dfb83024792256c18128ce4fdc49184ac9bef1a9431e446588d211943594df58cee139a6f9c22906fd0c26029805909bd0c1e1838309011537ae185830d011525f64be83829bd3192447e4de787c6304a5d8d1b71761376632792d89baf1c9438592b323d9375632a96f4886b10d41104899a35a1ce4452884921f222626e9cc1107c22df2180c2c506013736887899a9b9700acbb242d1a4c20b4216cc4b508fe5972167c2cf05b218f26d1d5811b463f740d78f2e9b93052c1ea4dc788fa5f926e2c11d26dd37064a683829b7b1bac8c9460981ee182201bc707006d36ee7fe96229b6f1c9cb5c49a98c9226a268ac5a12655012605180488a0f19dc28349778c8e25da3c1c58f0f05180e02586028943167c25041db8466076a511c7131a29255e0b18a22844319dc1104407849e101a151c245054500660298018881b121420649338b1e24ca053c957014d36d639292769b4b1bb49d3493787d224da6cfcd9f2b0206e40d98fc29b4706cc0db8ed49b3f5bec8154d9b81160ca412b41d183a206641ef8c149b3301440258f249b2b0f4ca734d898e761bd4b95446188c254ca13dc26b04f50bee16282fa99770e9c65d42fb81d6033c90f82fa94a71cac1e88a5297ef18cc31584e294a7294c0cd436997ee0da26a4c7312651000e001949a9a0f167c8934bf5942a51545fa45e39a92341c2f14d85a80a17626b8d0e91d6e124c86549c59ae2271454d85a5156535c655e8ac30b322a926b6d3bd041e53eca73847d2669352668382b30c62137269cd02f1fea1a348114d2d950a29ec2cd8a78961f043c5874d279ec63e4c3468f889a4705a40ae8fb684f745fc13d4d1fa0423e1c0cf8eae9a0319043238b4686b70d6c10e4cf3805607fc4514cbd82024ab25afcb5f21a50a2683a82891d1932ee1ec83d7054e0d82008c0ed00212ffe5ff902c8fcb1f94b1b4cb18b0e0e4261dc1d925352f8e85895810366046a5afc4c91e512c3ea43808a8513416c81a828920c92aa61dd83bf1699110e004922117c6110c7144a53816a4f3a515caa91a8d230e32e82b485b71884bcb42bf961e294a14bc2db057e0a5c82f40938b8216dc461809314562d7c04d81971873064c092911496bf19eca2b8196833b515c0ce84e2945b565c9238195124e32ea515cd1b0125230eac28092859b416c1668ff286970d2c61d8e5f03463d7a1a5cfed1cee06947a34093a992024ca75834a8127364c04995431b0e14fc6c9834b02ea022c230846901261d842e285c10b6e15ac0d68cfb205a230c0c683d916bd230e25c88c28fcb28ac3f28ed88697364c516834b013658cc06f4a2d8d0636224e1c48b23450d2e51680931b26550c3b085c50b6e15ac61c834b19f6270a1a5c2c91a660d2a516c5c5145930ee0cf81a11d09308625c802d08412ffe7c8819f1d712d7e1a58cfb1a91162e2c58ff2967335c4696434b950629d453c834b14fd270e6798cb08ebb348c760458b9d1a067c7b043fb8c4618cc257435b86be270c1ad42cd83463a32164c3a707b10aae52182f114950a5e164904a83fb0c8c1af417ba8aa4b5c1c0409382f62ce46b685b70b822ce40bd858b0b8a197414b82ab0eb6024c0fe81810af2556c516846114a2065a0fec683052e05ec59c8d870b6e0aac3ae82cd0eb61d842e0853f0e0207f2166c65d052a45e48e683fb032e12043fd41fd8cba1cb4a6893cf03fa1b6c6b18d810532494a155c5b70b822ce40bd858b0b8a361c14b87132c66556c07d8a2d1a9d07f632e82ab03fa4bb449241fd843207f41558033005e0b343734b399b264f1c0bd43b599f6) (ReplayFast.packedGroup 6 0x1adc42145518c8a0f842a8846f28ca16c61f088bb116e5e543fc86c523d11546b7f8cd68a970f846228c491886311c28c895a89c72e1cbae8b8480f701ec263cc6318fa31c4aa08c948937314c6318c71191e13ac06dc5cb10ed01ee03d96f7076639dc5b88b7516e655045bd407b8b2201ec06d8d1880f716441db807b002e2f445e58bc72ca22f2206dc0db0952126a06dc3e104c2131c38280db1d8e2f1a263cbc918ae24f462a449b937e1ff43ec849b0aa22d0cbba8c468937310cbba8b3e85af0ecc1dd8cb91695027e6e987051cbe2df2007cc6318fa321c04f84772f8612a44278853001e2d3a062cb7716e23b645ba409f98fa321c5ec87091d0501ee1d983bb19722cf459f8b31098e2d1a032c6b70ef100de03d8c13006e561401b80c500ca027c2e383a080cb00dc06283f50cfe57fc06c84bb06124744b3c8cc509be2fdcb9a8637090a30c403285970742238420082ef0c765f8c0418089088208ac0a7960b2b0e2e243b3868323f60f645549655042e3c3c81f8fbf214a426c84f80f30096058473240c5806e03142818766818b031403d82d6859719dc06194fb09c5031601b80c50ece072c2a640c5806e01ec24d85c90b1e1d9c2a68067243a326c213900f249e462445d88b9116e1f7c42c87f90a96179ca7d80c50595152e9ca8d09227633d2165d00f05962e2c5d28bc115822eea165c9bf05960ecc1de82ef1c55147667e8d1689371d9c6c384870cee1534033851d2fc6537c0ec95c887430fd406c95cd0a96077216bcc9b18f62dfc64283e1123501ee01b958500f6305401b876700f631f416b849b0442109c67881ad190e31c42b683a10e120efc9b488db115620f444b88370a9e578c89d8e572001126e1df86eb18a6193c39b88a5109239fc64342d7877e12ec0d6857b00ce1a2421387090dd6314c638864f0a2e15b439b88ab106e20fc80084990a9e16c49cc8a2080f700dc3b3807b05ad100e20189dc85af1c6c3758705035a019c344842718064a044558837107e216460382d7181101ee3b383bf006e140c33b8683097606b403d80d92de20fd4b3c91d123f6165c61883d901323c3c2208e9b2136540407690fe80f701ec5ba88b318c901ee24d86890fa209841f088b300f6319a344c503061219dc2c787f1128e09ac882449b8d12126c3e8cbdb16ed1a261df870d035a019c213849b0fa24d644558837107e21645b982d78ada0b5c80095e30a2e1a242a747d196de126e1df849b1166193c6224689825e395a2a5c1f3023a18ea1d0c6eb0e120c74762931a813f0fd4523852d0a56027c31d407b877e147c03d83a0806f00dc3b180370a961a2464d8c850e7f31ec66c8c61288e2c8a344c54b0d121c6c61b8c331852236476e471b98162f6c60446898e361a2439f8c7c8e371c6c344c689077e2f6c44c8c568d13152c639854b0d1231623bcc6c30d7a1b1474085828e7f0efc63197c30ee622bc9208c8e8e37321c2a5c54b1936152c63d854b18c216948cb88b9107e31bc92484988a97152c3bc8c150e7e0fd4413871b18563064327873b115a218c607929718591c6e3e887830e35209e33c83b3266e0ef23e8cc170f07169433547798a96302460a8779180630146038883232d1de632a84810b1e1e0c28584b5297630142d28b2a8e37307c2448c228a971c6c2a5873f077e311c3278c650dea1cdc456886318ca31dc94b8c748e37152c39f871b18e2314c2448c8e8e37152c38d873f8cf21cbc32a92530902163c28587f10dc2566c25a827125de01bc4a3471b8ce61a262d283bf0cd519ce6218c550912316a335c6e90be346049b4454b8a962dd463e83bf07c226fc8f988bf0bbf1c14b77455187c239722a5c54b16e22e048cb88b70ede5c5c5b9454b8aa2152c64a85cd0dd64aa46298b29081e31c4b8b92d311cd152e3398261077e1c342a5455198c609841df870d0ce2152e1f096ef0ea622dc45287f9114100de01b8c7b192e324c630954118dd00de3b3803718125eac1df8c770cc231dc62b8989131a10a201bc0371822303c6029541180d132ebc68c80897b17bc51785430bbd00de25e8c9118be19ac2158c6d0ada00dc64544bd877e12f4265873f115613c642c80d12275132e63586eb2f1a50c439e44bd98ba31542b68a2e8853173439186430dd617bc383873d153e22b4455886f10c22164b4685df0d1e5a0438d8233085213c425e816d0ef221d43e8826104ca088a064c42b0cd61c3c2e6851f0b3211dcbe1884f109a20a4437883f099e132c413889b0a96154434484ef0be255c447a8db70f1a099c0644eddaf861dcc45793689db7426484a85451f753b66bad97c29da344ac8ec47cb863a1f2a763c64527713b16452884911561c8c28f964e9d07147c2cc8e83164537361db8dcc8627216437886410bea5cf41894ebfa5a64002758d5db2c313ab62a285431fa13aaeb69914704410e7e1cf96688fdb147c2cc87ed24611fde24397e48d8f1cdc45288490b0215fc30e86c70fed3aa61f08e5e8fdb1dcc3f642e18dee0b82751c3cf239d3a86af083888faf0f043eb4e9f8bea4d3a744c6f70c2d3a0e18e86f11d031ca4bd94e7f8a3e5832737c70d2482192445688ab288a21bc42c85eb1cde11c273ec5ef153d39ee32186eb0cc61cf4a2288ad115621bc42c8e729cef0f84ba889be9ce7)) (q (ReplayFast.packedGroup 6 0x2d149b38c668c370e8423a80be8be34de428f870d0b3624e21d0c0bf0be20e84305c57b0e7e326a2f8c0bf074217c41e28bc917b22f348d686168be302fc1d085f118c62f643f68c7c8be322645e48e8918ad0e861d084e30a970f140c68bce87430e84271c18d19090e860c682d7190e06342f8919718e50b5e0c68c5881b72fc41e08b56817f003cac28037806e003c05f80da83f703ccaf540db981230543b28c110e0a301c06d8c030a2e15b49418c0c81b72354207856d100a303205fc00f2b0a036c63e8037001e02fc06d82d7013e1c241a38bd903f6314c1a8d5f5191d0b5e63880db806e1d9406d8037001e0b5c1d080bf0e0a0d1c1a895ff0b2a07ec1888b6507aa2ccc5f78b3505e2416a1d0c2d7017e1bbc38283470af631e45e684a903f616fc62383a12e6e2dd216bc0bf10f61dcc45e859b2eba47b43318c9081b700dc3b28037001e02fc06d82d706a2126e32c859511aa58b4a73914715a10d4663c8c471686198c032c47306a20eec03242d7817e385463640db817e3194382859b1c3257fc2ca84a916e637345e540c59a322df205fc765017e031464140bf818a1d9464c8591222a1b443b282d70e0a3aa405f8b7c818b031406d81fb802e19642ca84fb11aa58b40fd94d481b7036c062849b18e615b428b8c49250631fa24dc5910952126c2a580bf18fa2dd438284e28aa30bc45ba454b8b2212a424d9595017e1a0c2c884a90622152c8a28b4f2bd2314a2a5c4a90e1a138c68c40bf891602fa271c3e12dde3aa445d83bb10c6385c9df8b468937164432c84fb11aa58b4b7b81fb9b2a54d2062c0db018a31cc2c88487222a1b440fd849b266a31f473b8b7487471dc463f40c581b60e8c6438517018a32021d1c591222a1b440fd85170e52126c1d18bd90e1215b418e8da5191d126ea5b859107aa5bdcaca94e11a66171465943a39cee1c342438517266a15b41d188d5081e20145bc43a396de4a0c5bc40db8746319c2c88487091612a424d97d701b5126e1dd8b408747319c2c8911507461b44aff81fb01b50e8e2c88487222a1b44a5b81fb01b619fc8e893350132171c1ea8d3281b7036c63841fb876632e459940db9cee2dca062cbcf0e1e1734394831d0de21e043bf8dd710de2254739400f806e1d8401b80c5001e027a064c59f2df21dcc45e86e8801f00dc00780c501921d9461740c98192301c2d29197117220fc24c842b181d03263b28c24818b003c60a800f181230148cb88bb10de5e34607400f806e1d8401b800f018a027c0d68c63190e31f44d780c91929031606280db0eca31e206dc00f018a138c26b85a50e1a1d948cb88b9116e15b441f91ab22e62c8c2158d0e818b003c24d80c501b61c6c2a840db8cc61a2462b40c5802e196c1e994d5018a036c3058c4718e636d463a40db8cc63164bae8c9f2bea333a062c7790c36331a007c00f098e027a007c765001e31b462f8c790a2e15b464880d11081003e24d87df001e1644254854b0cc61a0c00b83a3131e03145a1893507ea080c0fd95c10776191c63a862101b61f6c3a582ef12650e8e00785910952152c19a81ad0b4a145c41383bb04ba20f432c86cd081e465c45c88b7106e20fc42c87f907461aec2b6931f2276578c29d85fd0fe920f62a591971176208c8ca95411899209eaa08b488a97315c2a58c5b0e1a15b410187fd8bea34723efcc550ef331948cb88bb10de1bf6bc68c6a81b71ca46238b4318ea13ac12e80da8937126c04f876518f2135c27186fd0b4a1d948cb88b9107e12642158bfa8dfb138c26b86fd063a145c3948765232e22e499f8c9089af1d94636449b898e003c26b849b0e363194639963b0b3e3b4238dc6630e365d74aa08c808e3716946338ed12f85126e00784d70cc6126c344d75d18b1126e6638bdf0936333230dcc9d0f363322147c3bb051d182e2d29197117622dc41191ab1646319c62484eb11fe31fa26bc5910c16135c1ea8b332dee1c6c2d290a289af135c92985152dee0ecc240865b0b22122c30d86890189186e3828729232e22ec45b886f0ff201ec18e86f10c36222226bc4d70e373194623965118e9135e3828729232e22ec45c886f10c25e3403d831d09ae2244644460b8c160f54b7b8c5517922cfc621877118b5182e305865b0b225bdc240848b0a961a26153962e8c17315c3828c551886316c2b6976c8b634ad4b40455198e611dc2cf86631686476445d88b70ff222c2062c98f0189152e4bf80c5ab6224d203dd78d17a5003e03d800f17022dc433780c4801f003c04f807b001e138c1f087650e0a5bbc45b91ab18da58ec64144e38eca317a24dc705068d01ee007807b013f1d9464c407b8b2201ec1db876505ae005c5ea407b8eca027a007c8cf00f6126c0078b81119e0312007c4e3001e0ecc1db94d5002e2f62007c595001d138e1f084e30a96182c73b83b3076e535400b8bcc8a97152c1d983b729aa005c5e7454b87c209843a9889518e65fc489d44e39cee0ecc1db94d5002e2f2a24dc07b0936138c5ce8bad171a2ed45d38599259a2ef2271c8cf09c6152c2a896130ee622f42d8859f23b116c6bac8b908aa32e4cb288bae8a972e3c5d08b9f08de49ca24dc8cf0e5209842a58c530c8a126a2a5c261119e0f842a586450b621a242a845b18c8a0f843828c55231611bc2d84689ac8e) (ReplayFast.packedGroup 6 0x35bc6bd45239ed619b429141f983f233ca2bec0b50af91ae605a89508d133db40cf8e98801b3b8c7cc8feb001a3fb2336c19f1d2d186670f90a28c2f17bc2fa8bb68c031d2c69986d3012a0ec40cd45fb88a21df20a3c13b02724dd40a345f387ae066c04a8d328b330144ac283f902aa5b1438885992dbe17140f685630bcb1b9419b4599ab0a0554388808301025b6c8b78d048afb09b432d8d3517fa18f22a5d0a10a8e3f02291d0210e92400a17ec78f2a01037638780dc845727ac4f482fc80a308ac02845058ce22dc2115c7610455136e9c28b331785132e66d8c828937359c5e183bf17ad036e30c80da87df150c2a48fbc878319046c243a383e6125c0cd814f1b810e8602980591be90b8e1d08c9a85af1c148d24285a3b2313a09fc13f1891097e28f851918c904fe5a28bcf0746319a060cc5909d63122028c0bf045603040289607031a1d9409f83890afa4764b0395ef116e46ac45d88610afa340433183891a32097c34897f126625fba12fc2f10996336a09fcc6317b2321c5a78c9922ea57bc332847707821c9c12c9145050a323a028c22b0eca02fc0609607031a0fbc02881ef03da171c1d383a9075655140e581c90e921d1c1c4813f20e60c44bef91e71be504fe2be866307120bbc19b87030ea222ec45b886f2356097c17482e327b6087c09f425f8afa198c1c4825f19b612d42368580827f0b5cb468c8080a30fbc05f822b018206343b29607035a15f41c480510cc604fc3a888bb1a020344430807880a3030411580bf031a0fbc1c4876507560e9cb0381ad05de014409f94b713b2539c28243898a460e22028c3ef018208ac3b280bf031a15f433187490e8e581c0d68cdb04be148ca5b854b29ce577caa1849b0b72136c11f82ef1a4e014469c803b02ca37742fd90f089b71c1433185230ea222dc8d588b910b2136a2a5c7650a9615f663c8c832fba317a2a5ccdb13b2148e2cf859b18ad141617482e30cbe087c3a880d11176218c437888717a62d246488e9f1911136e26582f116ea578c5b944cb967e5be45a042d79d2a160212fc25f05ad126e96884af09064574041914087df02fc11580c1031a1d941f7442d9ece3fec0cf8e9287df318c63e8c87193211dc28f85990afa213c437978d19290e26bc48c58818308ac05f80c11d460e2212fccdb05e2097a1c4c3cf07d6514443c40c1817e0304115433787120e0c9fb8922858f3a447b28ff684c752dc6994229874e3a92060c18d0eca581c24d83eb03120304114831105ae10b419b85d704be0fbc39382c7178e311c62683c10a3e17bc13143378e4e2f646298b4f193245141e08336885b2f3c6418b4518920f0466d80ab1d0a1d2474643ef98f2118c62742c785e21c9c0558d2b1d1e0b1c2cd83c117990b5e5c08b7d16ea2ddc3cd8b6e84bf2d3c5a18463167908ae096958505ad04b616b80bf04be04b41f5818d25e2495c3b3850307de08ac64d900f18f62d346428c9318a22dfc2cd851f0b9a194c239825b22ee49ba115c30912761cc411543ef81323aaa19bc0ab1a560b1e055847310e504b612f82d7017e1cc449d8689025a140c184822b017e0b5c49d84cb07d64bc40c682c70fa22dd2163c2c70ca20f1c338825b066e2f6c9bc8c4718ee22b42e68974866f0b1c33883c70d76320437586b8813319dca73924d013104b61f592f104520fac978818d058e0f1c19b9379114a43e40968b7d2eb22dd2096c3c726f2229487c86711eea31e40968c74866f063435d8c830e1a39ec64042c7968a2f6c5a1422b84e6061406c84db045633144a7428b8b9a19b44ba422984e606148c384db0cfe08a411587e90c02141449391d084c70bc433386470de21c24a0a8691110221fcb2687d5066e0a2a12fc25f05ae02fc163818d190a31ec49d876707de132c807826318a10b1e12f8c9a84c711cc9398c8484bf0b5c25d80bf035a1d9c1f786890a9624ec09f84cb0e361bdc98d8617115a22944c48b7518ee2634623886f21f219b42ef85cd0c9e261c4ba85210a46098c12f82c70ed617842f288170be610b238dcbdb1799152e2a583ef0de61aec0c68b77190219b435cce6f18fd0fbe1f795bb22111a2605f82d70ece05bc265868918fa39ac62944cb8cee493475591b529cd0e861e28bd885af0b5c1d080bf031a321463d8763192e147c6308c9308ee1664bc6884b10d50b5e1d0963305ad12f633285ef15d90b5e1d080bf07e60b5c26592f10e361d8c25e8b4b18be2df42cc86b8899702fc1d082d709961c6ebd58c570dd65da445688610c862dd463b88dd142236da265c763097a132cbe18773115e4c6c5ea44cb8ec6317a25ec64313b61bac39a88ad114a21bc42487090a3e15fc25e867485af063463984cb031a1d8c641818d07e64bc438d82d70cca336cbf88a9e8e370f1c5a244cb831a31640c687630a96320c32184cb115a1cea265c86f099518661e283c71669133e215882910de133c65a86188c374bcc63f460b8c9e2cf2271d359268631121d0c4e30c16138c1d08c6318fa5f0c3b988af0be34bcc64743a189c602fc1d0861b0e362cfc62b83c70be11c6e23b88990cde0f1c9398b428c374bc41ee83ef0c36167c3ba91ca8c37315c48d8b7089c702fc27180bf0c361a260c68c868c3702fc30d82d70d121aee0c68c728d13465c45b876f031a))) (q (q (ReplayFast.packedGroup 6 0x8b2279c5950cb258b2074c0e919810e8e1d383d486171c546e042fd84da4bba131c5b305fa215205dcf6b1d2e067c801405194563672006c0ab1d15002e028800d017605546fd800b0d4e1a6c0c0c715048a567c2b186df0dc210b205dc051017617140e681628177002c00686a70d3601440c081550e2a052c8a4830b04c602ec1eb955d0e860e8c292848b17d22542185c05102961c540aa8181001600340829567278e0254185971503365f4429482950ad215dc4a9418180a205542db800b001a1a9c34d8051048a1c540a591492b3e223c36f886681431aa4a5d400d80a20034050959f22e2445c245845b08710286028871502aa02840c084f30b8a05f42b186e52c3e470a279c0510142060438a85c50e050d660ff96be83030734050c0510296055427980a12b9a0d640f984db0d260604b0f40a189e601440a5871502aa003400597d103b2154c13180bb07aa0f5c1d18657016a008401480a128ce4fdc4a789312db5154e0a581f30e2a0554b2f8095004614a439f856908b6519c21c924d278d13ce028814b0e2a055427981f312f913ce028814b001613cc3b283d689e7003413183f500a2052c38a8155001a002c3b2814703e65f440ec85f3012a0a5409185290aea17049078569233e55b421c44d59f1e069475b4301847e0c021adc6550e62120c13c8dfe801b002c028800d0eca0a6e14d8596801b01440aa800b06b61aac0068a190d2a195402895990b6e091444786df08590036028815500a216dcacc800c86b701440aa85bb001601446ea95990b6e158402c916700920d6a257c5b70ac1128e0b681651ed9116639896d4885b1c540a5886686b7195472884b285a7255c27942c7858e1a2214ec6330c4d002e0058051053a445c1ad848b0aea0b4c8b8435b8016567c02842d38a4a155ca2f8226853f1314916429d8016014414dc5b72b3d0a562b080591259091636586d10ac5075e7c784a321d905468718f870a6a4302077cf9121de14d486640e98bae46dc38586c88037392c22990ee8017002c0e480510b8a07340f781ed0e2a1794447400d8ac20164024400ba96e03bc00585c1001a0144699801b01d103be05d800b0b820144077890703ae1d0c3a3938b0ac2054426a87151aa10546028800b0b8203bc1d381d70ac211640f9843881df002c2e080510036136a074c1f317ce597c27d850902a25b1a005c00d0b3201442e493750aea15dc0778d332162347c07491e5085a1d9c6e4827d07a20a740f997d119d209140eb81d902b6039c38a83a3011a308420e924b17fe114c121829505a62e5c0058a130f4e1e34a77875c852b347c262875c848b4794388805081d3003402885c901de51cc9ba8d330aee15d43a5872b0e861d1c14a81d9074e043c1ea89cb00e603a41b889310c62219a074c1d702b634cc1d381d9021e272c117807307aa09f40f9874701d2162c68f80510e2a0e8c0508c2105662c3c20e824517fe2e245cb835a852b014400685c926ea03bc699874b02aa1c540a583590745086e2ab855281df014400685c926ea166407785c90aea15dc0828b6d2ace5f249e38295054a0a7c3b38cb90d961b443698b510402086c300892503ae358ca2c91ee843715d4018815128ea11fa077c74b00a200342e48575012a03bca33916f0e2a052caa193c7049e07cc1d1829a81df0254077874b00a200342e493750a8206b410d81d703b2056c15f87150296597c08883a32a221d021d1c74314a60f52001c04d0f661edc3d080030ef50b7e38d8b5e84370254028871502960e8a077c0ef0e96014400685c90aea166404a86b90436519c8b7814b22824f1c12781f3053732e436d9382843701442e493752056075c0ec821b19721b2c369920f06ca0b7c14d873a88ff2354257847f044d086e2e493752056565410d94d505be47bca2c88d50e751ae607780950e961cac0288743074e597c0f983d5004614a435c40ef80a257343a5800d0b9215dc2ba80950eea03bca33814b124607cc34940ef81de07745e294e68eeb014400685c90aee15d49e8877528ce28723bad3d1230601423a5c5990ecd1d06bcd8fbe8e3712fc2628f248e23055438a897c89b757340aa871509b50d6e229901e84370d6c10d808100564502279ca251ca6058479a444f89e61dd4873844f217d1aee73a819f1e8515ce422877b0ae6013c0258efc89e711443c0400b89e657ac417804f009a002c3e18fa71e6e4fcc7d6429baac20a6a26dc3590e7d08e6228874a82c71c5438140ef82aa0142006c5b700a21c4400694c100931c543bc401b82960142006c051029616dc38880512fa601440aa85990ece003405a85b700a21d043a287490e561c54447852900925d5cbe880ef2762006a006c4db0b3216dc02885610ece1d043a4872b0b7616fc0d68715111e051c37286e10a462e240b186892f8e5f4435d809b06b2039c38d83f504360c441a5878f175200349fb92a5047237723c7d45b06da2ce4163c719058d1c462cc87108f03112c22990c88eff13147914779812a052c39f4775889a1154862476b807600fc7c0474b889a4232344c68920091cfebe8892d02a2066a39dcbc917b2167c5e7471b809a012c76547118b2a1d9a381c15526fe460a0b1c1631e96059c80246bb88a2112c847466d809e012c77b416382d6058c7b645238a46) (ReplayFast.packedGroup 6 0x2a2200ac0611432002420786d70dc2173c0b08563016201a45fb843f061e02bc5458a99156a44f40b98411082e35546a980151ab102be058805100c202cc08880af279a4522057c5cf0dc21b5c2b1806917ee10fc187862b0c461acc9e690a90dc602bc1ae80da82231b8c2e886bf279a0d74a5b40b39a960adca5c91488163018450c80510d72165c0c3874b016203d40598de50bee193425940b38d720584004862b0c461acc565879b1b6238e46a08e491bde365c1438493036602ca07ac6e30ba21afc1de8363096502c636b862b1a9608ac91195650ebe1c843b340af9432002420791330fde383c5938cbe814300242078e071a6244cc909406d9aea28da030d46b04920f2c028878f001200fc36b86350dc6188c2e8806105ca044405882ef083e4e34b1f956706c6124413e80a11be240743cf873b046a01b441980af0d0613e46ed83211b8502be3e280f50fd9028637185d1271a0d8c082841f0dc21b5c2b180610f1e002401f862b0c6618d436e86cf04a64fdc93584dd061e04c44288305014202bc20d84311b1a14d46ae41318dae18ac3b38f5b22f102c637086d700a20b940888563012a01841e5878f001200fc207862b0c661b8c36e86230ba21b3c09886b301620d7c1b4813304320d94044873b24d61dec26e94bf28f6110c3db81e9001606849de8cd082670024371835f0d9e0da4311862b0d66018401f86d70c6a1b744518df101061f149358e0f1b6235f4a4c81a1088502c602882e5022204c41e586e3012a02c41b187c304260cd4311862b0d660b9436b87670ebe04cc2cb80b9026a53b40ec91cd032d04d637086d70ac6002420785cf17ee10fc235839529f104ce311862b0d660b9408880610f1e002401f86d70b9e1b3c2c781870e9653ec9e3819d01060db421c873b015e51ec187877708621e5c0998d8c816318d4a3780b082631b8436b856307961b8c2e7950f061e04c41af948b1be22f32098c5ff0d0601843c78009295253cc19a8083278e124427284f9105e1e643d281431b1a04cc6ae40f59b6206846be40b1a8ce228a028c05127ae01440af81352292286431a86230b2e52dc3a58357240501460af8a190ba2173c2cb81870e96060c08e8035011a006407383cb0f1e002401f86d70c561b8c1ec83d704fa014420f910106c20dbc1b989ed0ebe52f43c385410ece1a0c0588da71a8e0a7c6d740b1a97a1e3c004803f0eee48442078573240e02c405684930261014619a827d17ee039c1e5878f001200fc20786d70c5618d431185cf05660d3410982310d661d9c3af8379297a08d4174843f0a8201442b98d65292e536c3ef405180a203d2174c78f001200fc1e582350c4618ac359840f297e51eca6d8ce084631b5c31586e10c6a17fc87b86051a221d8c17380870abe0ff408f41838dae18ac0c183d90456488cab2875f060a1d9a115c6e10dae158c50c8009081e173c5fb843f297e0c3c20387a0830718d431183d907ae0acc109834d0462060a07ac3cb0f1e03d43bc822b1b39060e0c186e10dae158c004840f0b9e043c5fb808b087e52fc187846b0bce17fc3b182e9080f173c5fb843f02621e5439f415fa8d65f24124815f0dae1b8c65d838282bf1ecc1e5878f0012103c36b862b0dc2188c2e885cf080e092417285630222057c248858f0f021a0c359876329e652a4a878083066a52fc272954309f20f3441981970f7a06b409681e68f031b8436b82490ac61744203862b0bfe1d9c3af9311074e06b40ec8b19017e5784464873b0f01057e124878f001200fc36b862b0dc21b742e786cf29f64f1caca8bf70106020421c860502be1e1418795690f0e10c4a3d8d8d0a6a1df23f7c0091b7217547074235846a090c11b8dce846b380411a8de08fdb297c5308a6528fe296c53147e9a3da29fa3efcdf91bc61a3470047db9572169455047d5923a26923e8d4b300111f0e2e893ae8f6700946d380f91b391e865458ab5082e2a9a259c2b70012103c3198623096644cc6dc8a8f14ae0824522479f9b720c846e8479b9c12383c4098d688f0318ac31a82e7057e0f2c3c78009007e1e0461e87791499057e1b6815e82c328d40b0478f8012112c2268e3287970f2c67542e98dae1b842af862b0c6a1b8c3c7838305d2047a3c7c6d70dc2157c0b7862b07ba0ff4bc1821f06f22afc1878ab68f03002401f82bf00a252f41e58c3c8ef3002420791b88eeb0f9451b41338a6a04ca118c23127751d2e2e885cf0322204239fc009081e283c0cf8d448ae752f4004803f004a15cc3be878d1c7e38cca778d5482c336a40b08d7e8e77013c0268d82880f0a9c20344e58012362c7148e3309ca35ca38dc11d12e11c460118071026d1c0e6bc8dad0342383236dcebd034a3932364c07500e6181211dcce904761dea272d3e70f3e139234bc69712e507e60fc83848d77335457e46b9a92634946d081a51abd1aae75083828837002404591b102b252f43f7841b1c611aa6a3c8daa845b08b41bf4693a16e42cc38c907a8d131a5434f8458885f111421792e309ed00ae0158021005209bc4a746278d360a4a30fc3410c3d180622984511461117633b86b30c0a020c22e886c8be71c541c245d7a2b210e208fc157005e047ca1245b38d763e922cccf7b033e40422abc0950aa7055438a814b2b3e5f4414a41f983f2)) (q (ReplayFast.packedGroup 6 0x16ac337972505a219ac45d82c9075631ec628825b08de19e42678c9282872cfc6218c5718aa02ac2d4814283cf318c6298c71169e31f42b680ab0b4e3ad2003c00703cd04ce0998af286af2b541e38afe83cf2bcc57f8aef15ea122457c41438ada3ad2003c0b50002165c033854d0cee121c397814303ce026ca7d800707b2064c08b89d30b520b566048c6516862b1c63d40078b2e53ec243872f031e0b541d980070b520d2e5a183c718f5001e25d95ef000d0b5638282d50b5231946238b4318f64d0c05588ad114a22bc41190f90f5e06a40dc91890c2a007c63a42d58002165c0c794fb090e12ec397800711da18fc16a8c7b18a231bc646856d218d0b56ac4866918ee3224626848918d5050e0008067084e153433b84870e5e326c629814303cf195c8e495572a96543cab441438dd64a0445787af115620fc6388b4f18fa050c05587090a2e15b42a783c705a9050e638849918f9001e0008683255a559403f80e52796055c3b589d305a6398400382c90d12050c22781e7245a09047018ce2861f2e0442d8c1486175624335864f18850bbe6388c5318fa0bbc5ec425b8e0a1c945a68c6116fe3144329825b269a11bc45d967519250bbe0978ebf23650bb6685859d1a250ba658e859b16410b9666685a916150b4670989d2813b53ec04e91652e410b1e5178543053d0ade38385ef1d62271a157c5b1053f1c1c1124289a596224a125d1ed1921092653d8a7308c629e211ace272c3908c61178abd0b3a2b0a117c5a30b522aca07fd165000203fc168422b8b4633fa112c6612ebd02d600080b50b2e1d9c2c38391296d057e0af8eeb036e06cc76941e9ab3e04b20afcfdb204d05762e685ef0f9502d605a8a81016a2a0c5398a77026b4c9453e40bb8ada3e3205ac0bb0bfe02d43b381350b2d02d62cb800b0ece2bf40ae81e900161c4cb1994e3016a29bc1eb8b390b0e4a6c0af82c713da36ea0f4c0010b2e161c9e3808100fe34dcb1987130ab2353c0ce811e82bb002c57e87670b2e000400583ed2c6629bc1eb815d1672161c163836f1a6e53b46dd40bb8b2e02ec0c6959f017d079e2d981bf036240ba05dc5ff0175067600087012e8d02ee00085970ece02d4b1987130e5e161c1c8849b07ae067405d8b390d1a0d2c9b291e5058d067600089710e024f3a05ac7132b8e1c0405a4187981e2c444598ade830729ac5364173877e30420a1c0010285029e63889b317b2029c647416f8aa22d0a0b4d1912ccd057e38a856302a61c6c0c989d31356026c0dc81c102bd0586375976882bf1b6c771415da9f61c6c6dd4143835e4fc40674135800232c2099c56d15e904c651b83e314d10456141849a82230004ba340f5946e16a453c40db8b5616a454c40cf8b323a9a05ac0010b0e3522059c7510e1a29e2058c6630cde2a82057caff078a2b8a050c3e114d1027e2d4808d8b56315a034c4970615004e36c8012803713a400d40618ec2027a004c23f001101462c98e1c807f0abc144402597d2280a00cc32512a900562ca8992802714b449b400987162fd2001c3e30eb1000600a8009081e18cc31185cf0002391c009800307f6478428585d700c1000e00a80191a7a0094ac38002804b005471e8003001235dc29a94a70926171c71a4001802a00242078013004a0fec00040138b8a000a000c5ff0d06000c00a80091c7a113400c8d3d004a38d424980f309f220bc416880f2422004c00095871aed004e00c80032b0e005469e8e3d001235dc29a8167034a004a012c5c70005004e2ff87651952329c65586ed0c921cdc456886f004a109c2388012804b005471e8003001238b41ff84190a820ae448c4019aa16000a009c76302dd000e0018765004a170436b86e100260062012c003002a002420783fb0eca17fc71a8e431c8e00942498d3d29f6355c5fb84c50fc633742f78cde800701442e08002804b2c9c65f85eb1981000e00a8009081e0fec02885cf1b5638d4012803f1c8e390c03497e308b6045421c85411b1e12ec5fb815d0366000c0f394fb29921aa2001c15d0012112c01287b90006206c2fe84f680d3005472186331c8e002471a844b0c56188c71684dd07fe12fc03486830ec61acc27b842f02de20bc41585dd101a1e2c6ef952923ae08942d482bb019e355a034c0151c6a12fc7238009081e0fec2b5851d00d22c9cbf68417145e3372034c00907fe10bc2f58cde807f002400a8e350896009401f919d0bfe11a46f686830ec653cc302816f1bfa08bc1258e4302d2377c02787cf0b5648b2028c0510ec605bc00a86330dc201a4281858d1c862c7c1c44069802a1722009c0612efa004a030c0151c8617fc7238e3d0dae1b842af8e2d0a86217a028c0150bfe034472340198bfe00540048e3d1c8e35dc29a97ee802b16ec315801500a618cc02c84e70dc21b5c5f486c900aa16dc18789f913fa27342f584e0802b16ec2db85bf002a165405a86e30ba200643a48051279652dc9e68085042e0d72028c6b90fa100662ca80b52b2900562df801527ae00540308a1900a218ac31185d10b9e1ae41e58597030e1d2c00c811d006a023403480f501422b2c35983bd0bee379425940a19b6238e472486091ab501a600c8a190f1e002420786d70c5618d4371827d1b660d7c1b783730ebe0bb43b38683014201b40e88d6b0d42) (q (ReplayFast.packedGroup 6 0x2d62f78a2f053e586434780f928c50276003858f025a1d9c04e80b5190a1a0c24880f5162a1c14487890b163a0ba428c856d0dde5f7480c90e5204e225427a40f583c231ec00087052fba5d7430a867108f62dfc6f3926518c102d634180b515ee31cc3758705092216a44c8899518ce15b487290270c3622ac452885921f21ba427a40b5811a2f6c57a409d825a2c0463e8c9b0be222944248c870b3a0272058c7052ed5029e00087312e5102769988a0719dd001e003840f014e02742cb84012d162a0c3b1811503ce22b44558823106e02c43fb80b48163239c53c409d800e165c200819d000e029c2cb809d150a100420780b100ce03d455d8aaf1546259c47340f594ee03d445c88b7106e1dbc96088e7151503d60d48a78816302c455d8aaf159e239c41c889f227617bc56640b18e0a04540f388ad11562294411886f106e43e407a811f016202d43ed88e703d1047e38284872cf2137432f87512312047c4738a6d07c2293a08fcaad154e0b1c55540f5914a43e445688230e0a047c05881b1030603d41f18a3a823f121c26e865f0cfe28cc8c440b18162047c3a841b181621d5c8c487db0e1a07a208fc8bb116e208c3b780b5023e2a4c55187d3159d047e08a93f4816b2a2455687d3152d027600080070802165c05a8597031a047c0538705000e103c04e8abb155e28fc2b688e70b52409c41a90f910621d540d8931e813b029c04e811e83d32a2c3e98a9883cf1bac39a411f8002001c2008597014e103c5588a95023e02d455e411f8dde2b4cb8488e6822b190c3278a90803f08c400f8a40814f001c053859708025a2c08a818d017d045600381150002001c05385970ec6161c200968b03ce1c4cb1995c7238a0cac1c888b507560f6c31082a303d20acc255808100fe34dc08f855883d358cc9b291e502ae288a0f3c70100021cb43ad83ac814f165c0f480a7000e10042cb822b0ece35d45808067033a079a053c597031a001c20085970456095c580876700ce029c0f34257800202d2117c6792f4508ae00381ad022a001c11584ab01061092115c0010ece001c115826d0b2e162439786570c7a1a6c0d6818f121a0acc1e68d80845700042cb85890802019c0d69595045619e413991d50d4e1094041928d04b6461417383790ac108ae00095950b2e100403381ad253602d412d41e38b5231ca0f0c22b05d9067638a942c82af0474963942d02ad0456aa58422816b4b24ba34007800e1d8c05a4007800e165c08a8a8505362a0c53b8a730dea193c53f91bb033a04c208ac597000e2a14541809d14ee04545398a792582229487c81a9a32e29d208ad67914e61c1496088a521f2292cb77818d0141027604e8a7681eb16a48cb8a38813b03d453992c1114a43e43f4401f845e28ec2cd8a3c800f001c14d812c800f02d4003801f0b2e0274053c2c906ad02760538c9b000204540008c6f07660a0caf794b70c9a2f5c5bf91c9025e318404e85ab2e31029e0008525014e045400083c507660a0caf78bcb178e2d8496083e52302177a053c00105c616b446c401f803e2bfc00f80a682875b0466540a7a6d222b45798aef10c62bec94b8af8803f001c05a80a70b2e06a4628801f18de314433b89a10286324c73c81e1158232320f0c0011bce472414183da803f1c146378c6108de5c9445d88b710461fe400f81e11bce078a00fc657169a007c64641e38002304caa3828317ad07860008c610b5616248ea929b16fe205406383a71e21050e64981431176218c94b8c8c8353000405a80070b2e138c45787af114a44b487c88ab10b222b443180a70e0a5034b9281e1034e06a40f18c45025e0a0c5e341e380020294093872f015639e40f18b71167e1624acd41e380021cbc24386770a9a103404d81e307b20f5c32b88a72b360a4c19486b304ae11720f1c00123922d045a49297168d07863829725281a1bac0f181e10286313462e80010e0a1cbc34184870cee26844cc899d18d62decacd8b49223602ac60788ed0d4e1a7c644844f082e5f847434143ae3e46da046c5a30119029e00385971936314c0008283014d023638286eb2206466a003c0b50b2e001c0a1808d1602079c164c657076601b40578191031e4bc418f80190d360dc4486970d03f902360a18007016a0b24046870505aa315c6328c4705a231ea16ac5a90e0a165c16a8c6118de5c942b688b92ef6409a16ac0010dd61c1439785892b364a6c3399725116e1dbc9408c4505aa2dba168c8832e49023605a800702860b24177808d0b2e000439785892b360b4463d42ef8b2e000439785892b364a6c2d482d118c231bc5bf82d58ada3cb2168c66b0a0a0c2a164c65718c6326c62986eb250211bc4568c7d0b4e0b241d988d904da31c4b078c8e8593314c64d86eb25022294896859705a200043978589278e566cac58c7105922742168cc9b0b2e000439785892b364a6c62986eb2502229489682d105930bbc1e6830e8287001c0a18b0106ae079e5788aff0f062bd20a1c007016a565416483d9077a079c16a81430b5219ac84e90931d3a124c62842c984b64a3403f93cb03ce0b241d9834b0b52274a164c1430e0a16acb92866b117622e463d8c5118de3234431883710b2145c44295e284b7096c1a583b303ce16a44e993d702be15b45a083c718dd096e0f387050286) (ReplayFast.packedGroup 6 0x16542c880bb150a29cc51b8a8114f629dc33185a305ad02ee00385950b2202ec6298c4915de313c6228663016102ee00385950b220d443a285bb0e92102457b8c8318ce04fc2068bcf296e04bc05d8c730182107c63f97f1080217fc0f240c198b203042d58f88817716a405d440d84da4bc41ee935118fd04fe09f959710f110263a48745081a11cc2048afd083652dc20c8cfb0bfe029459c441f8e56137c812819d2d92488c2be441b84da4bc41ee935115f110362068ad5015610665798afd19f6209457c440d88e610262d185810ee622f49a491d9080f57bc5be440581020934b4c4351800e1644643806106a231c21ffc09b2abd0fbe76d83ef0a950fee281850f0e2a10e4a1642e589420b921e5cc7d0b4e318a015c1012519001e2dd80068003000401543ad80021a5a1d5c0010c4d0e7e000842c8723000422c421b8002086a1adc00106b50b2e00082ca871300042f643878002382a1bbc0011a99041e000810686d300046fb43678002229a1aec0011b7d0d5e00087c686970004ba242cf80020b3a18dc0011bfd0c3e00094fe86170004b054307800234da177c00110cd0486000812085db0004bab41198002046204bc001012d0ba6000895885cf0004a89428380020a0a0a0c0010281030e00080c285ab00044a842d1800211e20bcc00102f10b26000894e858f00048da429f8002475214dc0012ab90a5600096d8852700049f7427b8002598a13cc0012b3509de00095ac84b70004aac42318002231a115c001279d07fe000836683d300042ae41e180020dda0d8c0012231067600093f0830f00049ec418380020e420b9c001093d05860008386828b000488e41158002463206bc00122ad0356000863c813b00043734007800e027406a858f14f5035604e8a8301aa0274003858f022a035cac28196822b035404e8d1b01af29dcbd78a7514fe190c0b0870711e222b443788610979035604e8a83013a001c2c7811514ee14640a2876702e6146406b915114f210d49268a3701aa223c26d8155129a24acb59923303fe17ca0a2c09d022a051453b417394ea167c97b4145a2a229e40a285a3029628da0a2d2eb0e1629fa08fd15114f1045604e8a8481af168c97b40d38b3e490c91f40b59492444c533409d800e163c04e80b501a632140c186eb0e72229489680d7022a2bda06bcc0b12d658cc5bb40d3816a001c2c78c85016a0274003858f0e260fb419587630dd607844558859190603d464040b5813a001c2c780d7016a034c08a8afe81a700042488aff00160fcc19292f10ec61c4c0a583912c66049493683110a5e00cc20484050d5617fc28e81d520ee41c4836906720d20afca6340b581ae0274003858f01a602d408ac0bf07f2136a05ac7130e4e12446ba876326d22bac57e88ad1156229432186eb10de218442c8849225a1b1c1cf867507ba173433080f5016a1c1c18d85211115034e000871307da0cac3b194e32b8e0ecc9b488ab114a2164424811500160e4428a858308ee034a08acafd15f61bac07a40f990b2190c37a86612c32237451796810bde08cc027856f01f21a3a06bc0070b1e06b40cb809d000e035c389858f035a0fb419594e32b2e58cc8e291a325361aac9eb811d006a02549f2916718c22dfc2d080c71f0a3bbc0cf8e5a81af027400380d702e61d8cb1981150a32236c08f886b114a212489688930afe061c33a8dc72a0e109c1ee8145053e30420b9c0d70ec605ca0c3cb7112d630120b9d633022a047c4528849225a281c5ba896b1811047e0b08173268504566038c6d16e60f7c375976281af035c4498773115e571c1d9936881af1c4c1f6876329c60cac069cc5518be317437588db112e03d204ec0070b1e034c642800101a6047c04e80070b1e035c6378aff0e0a1464005876702961c5444784db07ea0c8c60986df07ba2dfca0b8ea918c20ecc5549559246604648ad96b481af034c08f85a301ae22dc8d5933118dd035e2d1972281a7047c04e80070b1e034c06b86eb022a060c39c88a521f21c140d8972518b10456003858f023e035c04e80d3022a061a0ccc1530529061e2c7819c822b1c1462c9725116e1dbc30d40d7800e027408f80d30b1e023406b81150e0a061c44c88a9077e301a0c3cc0518aa22cc26d83f516e104566ba889915e1035e046814b01ae22dc3b792f315f1035e38297f715e1034e08f809d000e163c3b38187022a060c9b488a521f206c43828221086610d433b924d0caa11f4a06819901a6035c38a8941029a054c183808b006a375412895b0833306645d84115833a06b408a4187813a1d9c08f80070b1e061c45b876f25e61bac9b483bf181a00043b78c270cee46d446d8b40830f1d9c21a924d045607a40468221086610d433b924d0caa11f438a81871282034c06b814d02a60c1c01a8dd50a3656c20c3c187245646da115c001086a19dc32a847d0e6218f413b8279006a061408a41e9801657fc06a83290e2a136c4478155125e48cc13d96b281f303e44c541e799f25b420f0d76925e634320d8cc0b15ee319c4598b7703530fd426d419d82962bda0c1c3bf1815047e64d809d000e163c64385f1114a212408f8b010306318c23b888f0a2a160a0c1c767249a03542a9411f8be222944248767035a224c6318197022b000423e865511da1b0207ad69b11b9))))) (q (q (q (ReplayFast.packedGroup 6 0x14c02c80bd09be057c479402180ae066c0498027017a0164011802100a60834482842b05be09ec86a84eb11de163c0ca427b817a0164029843f0a8a1162106c15f11a5015e02e88d3004e2424005819b00ae04b20dbc05d0fa9066e02c80550ac2009c0cd81b711e602f402c80530b6e0b7a0dbc0bd0611057e02b800a817b057c05e85c72b9902f60af81b700ba234c038806f00e601d40058017041a272c22e83a7017a144ca6a83f1025902f62dd802111a601bc02c805315a202f4231420d80ba234c0378075031a02fc1a895990a4a16d488a8512836f01c4037965a833f1994214415f804e23aa09bc05d1349009e0138295061201640d6806f0042078c05e87110b8e067a013c29500b2014c0d680230042009c48a8194804f0084469806f00b206b414a81e3017a275c18480532ac6015409b856100ba009c03a81b7140228242d189f504f627f44a18711083a278c1f285c702be2f8c19485330b22083450241b780b20a54184813700aa06dc2de8ead21b215247ec41b7826e0164029805502be39542a18545036e3b3a14ac07100de008c010845b017a0a541d08478852b016402a81370ac20c5414a8021004606b40c9445b835a00840118195035a01c4037858f03e201540298da2826f06b40378059004204dc0f1846b026e116cacc8471062b06b418a4471826e116c2c7807500421204037802708e21084a9d44718ad6014c02a930e88d7116c0388075133e15e222dc1ad248d04de09b83a180e201bca8f413780e2008c09b88d300420154029806f017a16dc5f1431580be277c2d38a0880bb01743b1845b0e66234c038806f00b201540f885c50ac204b202ec8d300ba008401181950ec6116c399847080bb016402a831500ba1d8c22d873311a604b4475405d88d6014c02a8da30b120e8402e4479826e067a02ec06f00b2008402a858f017a1c440cf84af00b9067e4698023004206b40c9805300aa289c11a89d3033e0e9ca264471825a066e469800b004600840a58283033511ae3b189b488d306cc77244638e2234ca1f9c3f3001d1176038806f00460084029805500e601d40ca8d2f1395116e3b289ac8897114491643f18b820d421aac70506a9015e02b80550e260fe4736405b87e2016a14ac71307da112a02dc05b0c520a5222cc77f21a1112e195921a888717bc500443f80b2014c02a8fcf098a3b3a1f7c4df12fd0b7e16f8b2a86533b9c0db81b31d99027600b83290139039e20f80e707ae16ec2df85b705d6015402c899f07de2812073c763192e2f5c6098c6f0e520c740739115222e145463d87090ada369464640e798c2039c628959918f610ceaa08c9281cf3184b198c130e5211bc073441f89362a0c24d841f086510d625d80e3102910ce24d8a5483f7124c0fd431b890600a412c80b7063510c611f82430d2110be5428a7b0b0a29a21c8c391069510b60f491c0884b114490a442393aa53a456185a1154908ae115965e883f0ee4534441b867e2952000c657000110662608ed6881b218407c4409801629521e9c3a72be10dae1b5856280c7018c7c2853521b50f2e1f08a8486a3015492a4339a58a21a2175c0370b910576383815c85cb1a6c06a40078e9216dc00342d78e0a1c2455e42d387d652c2146c28d0bd617d45df428d8c2e2ee212cc26f1c210926375943a846f05e44f742038ca2182a0f1cad12a4e4a2208fca7b023e29da0bcc17903c6321a0d4c5a918c905e62d1859d18f9027e04f83ca827f0bac17282eb0942166c2d18b0881af195c06b411984f2134c8fd40e78c8a2dfc6498c61182609842f7955510fa599a060c3e516ed02ee1f28b6e80930ce44554037800e1d84006c0070eca0124003859114f6012405d80070b2a1644006803709b60f746438c491906319cb7f8c7e801b002c191814b07d60f3cb649595253e319c1888c49168a132c639856d001901260038761000e1d94060804901ce2a040038595009229cc33180070b2202ec02484730c8a49cc53c84db03520f745258a6904c243f453f40e98bde303a073c0491509030602480bb000e16542c88749150a052caf78a4b0ce20922024c0070ec202ec00580070b2a164439580c1027e196c1e985bb0eca314c7518037111e055426d8715064606a429485270ac20f741c3811902f2108c2138a1b006a113c137835100920ad40739365279607f429189d917122ce4169836d0b3e2e5caf58237164e03a209fc0bb0016001c2c8872b027e0a3401b413f818202ec00385950eca314c6278e150296311a060c13f0176030401b800b000e164439582d70cb60f4c38a832302f2080c12c4351a9f6530c15a4259806e05540c088d70cbe096464742d78176030401b800b000e1644395828d8e921c54191811902f2085ebe88216827f001c3b280bb0182001c2c8813e84b31c1444784db0a2a0f74b21960c827f00dc6388c6d111e136c28a83dd2c1a44aca3240c1800e02ec0608765027d07968c596ef16f904fe00583cf1032584c101877311ae22f409f92f119165d4c647413f80160f3caf69613109a20dc42c813f109e1f6440c8203029645d45a18c7904b2194c055816f051904feaf190010716049c46540c18176001c00583cf2bda1d942398c71174649cc0a58c648177001c3b080bb0eca001a05dc007017616440cb40bb800e) (ReplayFast.packedGroup 6 0xa04105407980f2135a058d3192ba901e603c83d12ab601e401280b70cb60f4405880b984da5254acb8405043102de0a8807998d201e43b08c708163002c53b40798c82319c38286ed0bea02c403c888110ae176405b8bcb04122d0205bc3cf064a26c2058c7050c8226044c28b4105ee0bc417c827f01622f2c1e783252b6a3894ba940b18bea1bb4382866304124d3c3ff87fd078221740b6845121f25d643be40a989aa428a02fc19100bd022611480518eba070485840258b2a054424880b10112014401296f7016e02a4005813f296e186205bc025016e170428694d50da21b2cb7b81510ac6223c0a9807d2b2e4f14a2740b7804a535436886cb2dee01440a884910162022412c80b70aea02e40a5815503e6089a05cc4910162014401296f729aa09640a880b70da21b2c2ba865b0b2a0b6405c91a300fa51d408e847e816f0224341865b1b26361c054800b048a565caf78219062e568a054c1e314ed00960288151092202c4392865b0e560f4405b80a9059207cc0cb82ed0536049401282590e8615ac09b840914d229ec12f815d14fd0096054865b0e560c2406a83d1016e0bb40928197029e0a6cbe88491011207e438a8024861312440588089016e0b241e883b304d20c4a164c3d102a20912054c0b707a2054412282c9016e0f441d9849101120c6c31787150612170428480a88627292c53a8a691a0e29ea184c5950cb612d43a180b91cc50b2631780b707a201442ca81f904b25dcc0f99474848b002c0cb41f989d202dc1e88151092202c43318089032e002c4e282d70ea222ec430949f2f42190453e40b7890216542c6852d0916196c3418225092202243fd80b72c5d05ce6d18a3680a316540a8865b02e61204184858d2e2a0f442e395d305721b9436c852d00a2064c05c81cd03da0cda0b9c59502a21244058808902e653542e385c5048a29dc0fc81e3938a078a0fcc6d1111e07e20f1c1e314b2032452e424582e617142e38151295a1654a6a849101621c94044800b0e0a07e409f91d9117622e445b886323560914164976718d2097c18942c98cc62f2c00596f92ed62b92122cc672ece2fcc5f6856d272107e636886cb048a157c0a6945903e202e425c417387a205440b983b3092202c40fc83b300160b243828663062a2bacbb58c06862b1c141a3858515e50b260058bc30b0a2b8a0fcc00b179e1c143318c0b15ee0c74ba1417387a20ecc0a88491016205cc1ee946507ba0c7c52583f50635078ebf48a7c82e7054424880890b8a05cc4e284230e2a223c0aa81ed03de17920b9c5950d0617fca4f90f0816f02dc15380352b621a02058ca850162054400540b1811205cc0f18593095256649ce8c151602318c64a8bd918e231f404f8729063a15b405841e38112065c0b9ca850d06196c39583d104da57bc8e7868104ee0a6cacb8195023a045c16486cb002e17fca2780b902e60ed41e895ef0656453c0f8838526ca0d948d040b18a2e173438789e4811302c4395829302a213cc05c80b701120ecc1e883150652078c0fc43298016292c0509465063f22dc3fc8a69111a295218dc42f146d0c5627980b9016e0544542800b062a078e46a93dd228e078a18ac08903f30f440cb408989f613cc0a886830cb62834a6a8089062a0c6c54240898da61b2c05b80b908fa1cac149826d22ea468c0ca9383023a02249fb957303f10c560a8872b05260c5418dc00b00290c565348a4b14aa29dc1f0831d0a6229f2184d74b197102c60588bc702a3027425440b198a6198c32d815107a209b45069175188a31240588aee82a3054453983b71805054662983350cc61c145398c0300160c74ba18aee81df03bc0a8868d2b790bae64185a315f90ba602d82d483a307449158b0085ab1c541ab42c987a2535214ac45108aa435a04ec5bb0b7e16dc12c400f801e027213dc00f0635096600782ea800f003c0034225801e0962006c00f001900de00780368447003c6f5420d801e366a0fbc00f05d106de007863a8337003c357415f801e546200cc00f003104de00782d4817b003c49a408b801e0c7a03ac00f0acd01ce00782c880e3003c2464013801e004a037c00f0a21017e007881080bb003ca72405b801e24aa02cc00f0815015e0078928806b003c01a4055801e022a029c3af0fe1009e37586430e6a22ac42c88ad10c221bc2e686610bde237451787072c325a0401384310d1e05b4236957b10ea1f2415e81f70445009e33085ef044a50d4347402380422bfc01080232c662b7468d871329c60f7457582610dd649ea011caf1004358cc3b0800b2b0a276c19a8c6118ba25ec5b88021180a0efc375873d115a22ac2068c548043002cae3968907662cfc1788e7c801f00843b0800f0336263a007c00f00a6016405e83ee801f009c4da8137232e22ec414805300b2015405e85a50832234c00580170042137c0cd800f00460f3c86d94d50a8e0cec4bc402780a6016405e84df0336009c038806f00e601d4489805f017a009c02c80530046436c2b688f68047066c29f402180a6016405e84df0336009c469807100de01cc03a8057004204b447d88f31222244c8cb88b70ede5da437a88f68043234c0cd802700a6016405e84df00ba01bc03980750046008447d89fd0016003c1f9805b0c0e110c9788317036e340a011c8d3004e)) (q (ReplayFast.packedGroup 6 0x4240be824d04aa39c4152829d06ee0b3c34d80c281db00f40c681df0e8205ca01ec0ad075e06447df8d912b0e3e8409c82551ce2559c08282a5053a0b3c01e80c3820a03b418b403d8f763ea401e95671b22041476a82270d060d7406183ad1faa34fc7ef94c922ce08f47ec92a71fa104e6ac3818d02e502b67d981390276091405641399f663b5409c813b0452093209cc1db031e04e20edcfb31daa06440c780190486561c7d083711a46076a121c191031e006436c8d91028904ee7df8fb3031a0954738815f1f42090c3a08ed50322063c6c8825f278e01fc8a5813b0462005c0ed81ff1a45076e1b881db1f6d097e3a08fb3075e06440c7865d05621f847db8d2304be076e13e833503b6006212fd4b70e81057eac3815f1e7d094e0c68fbf1b220674738825304ab06940d18f3f2b0e3e82129cfbf1f6606346c8819d1ce20a1c1d78a4311865c8469a8a7314fa2a0405b840325fe29da126cfb71f7e3cfc465841a848b3efc1438e712a8a063451b94e71b45090e7d98fbf015a0a1c738954300fe55147d093cb0e8102b67df8ed51f660e640c880ad1f42090c52193cd0e8102b607595872a123cfc73881a5011e1e740568faf0f12201c1e48335068651547d4424383223efc7db82432b0e542479f88cb1ce20cfc0d28a5484873e845218fbf0e82068c738958b2a85076e1bd91531f5e1fcc3f381da84530fa41b68a4b05863eba0afcfb31daa03ac113803b1f7e040c3d4950b1f6e059419f823f24ea536c220815f1fb211442268fd5094a3f22113c04d16d5083e014802f0e2a0662105c1552842002a104c2090416168c2d48b5484172d6c2ce8b5884132b6c56c859b15ad081e03a8a7483fb0e5c8f2824f0561051600b81ff03f903860708677028903c607880eb2a5d03c678080f11c9d07e6394887082df05bc63c40e78ec2039a0fac2291a6507ce48f834a80330f3400c40c3821a030a0e8c74d03a102be00580ae83cf1cc42be41e3888e0a520eac1d5251505762da815c820f0cbc017811d0d55025e04b8106836f01d40db41cf8daa1b7c2b141ab81fa073c8e34081810249d20d3c34f2c4903b61268fa904fa091c7d782531f6e0a847df833d04aa3f7c042809527963cfc5ae816501da3f541298fb7049a3ea41508fbf067a0954a908caf17a103b6229832101da03dc76a8fa10396083a061c69d018612741c4407d820601f20b4ce450e3238ea0aec5bd006d053e586831882570aac540412980162f2c6518af2822b16ac2d38abc81e719140b492c0816f29d453e965114ed02d63b08a84814b14b401a409187be11dc2d0874f0d861adc35e86c52271022e13b808a80c329d42158a7e808715ec02182451509010e54280430eca018402180a52b72002c0488c70814b010c398806104da096c0058c710eca02461718c9b160237a4631400d801a1722021cc9900c212446388bd90086024405240a7813a3dba052c6410a322e0464d89b3150a26bc1718667001604bc2fa8dbd082a33b45808d8905ea0bcc47e963081232a140218bd900c2031464c80250bea1f5c5a7404397b231c403080430bfe52dc54280d106a5010e5ec809118e2146403080a5187e310432080a70cba29c4922812f25864b5402188af081e11dc3d78c2909f6079a053cc4116760e742f48c0e814b2f6463886f900c2029c64d8649016a146405b8aa5025e4b0c1e292d5115622bc021840f106e1ebc23685390356069c08a856b014a077c01b82da816f11dc05b40b5993619240538bd918e203cc05a8b5281e719241e19113008622b423b886319ce26ec67240b5ac761dcc45780b4816f57bc1d98042816b4b0c05a40a7814e0182048cc7100c202dc542800b15d22cb418e83b705ba024456d88a52482009459740b7873215ec0d681968123212489696652b9d01866388c53082e14640488061016e29c40ae8a0a816f314c20b84730a32078c03086fb04da04a4427884d0ee6218c41b88af265a03cc29e83430dfe02dc5694129ac26314a05bc3d10cb6583a048c0b700c204a42ea812b106a02446568a9501e714645054091825620d440f80b70252175403082070ba600f418e81e304fa1bec2398c710a324d8c50588e3029e14dc24a80f30686115446f8777242202b4048957c825731c4030966f225a21246568a95134e1874ae7412983e6187409488490256573c656412b91ae31c2094c1f304ca099c3088061063a02dc37d885d0f5a1fac0fa85db12c24cb42098411156227c400583b7162e0d241a2812b0252090c3b48b070ed907ce05b81f30a3233da0f9c1f300c221740fa932d1562583440089a683eb1fac18e8cad152a0edc27e41f380c244b44d38a9500c244b44d388492c262ac20f1ca8500c2314c6388771169d02de6388c5300c247d44328839082e14645058a8480c32f745f5806123ea59bc42e406197ba2fac030884f2c2501865f586f90c96105c239895f12c6218c411932d092a4d8c11e80f308a6018405b87c10eee053c0aed66f106901865f584170c96208c9b18473092a03cc03086f912be258c2e589750d0a130c916814f183a20d20a7c519082e238c0b3853680c3192c5f5841708e6257c4b190fb0d6a48a4bf3884f109a1dcc11e8455104620dc457849526c6238c07981670eee1f0405b868500c24bcc60040b783ea) (q (ReplayFast.packedGroup 6 0x50406486a306e60a5c16f8b9881931c4c1a682a3175103163b1876107da561404e83ff0b924bc4a738311031a1cb438996cf0306052c0a093db0a2a0a6404980c50b1649b42658a9d127d0316188812b122e2a4205cc16117cd02be6fd85c8814f155416a408f820e1a1a03ecf0d1d860d0477a406d8eca031202fc73109a6040414f80e080bb19a438294190e3a109c44e886f0bc2087c8e181eb00c229e2025c11d039201f415c403f8cb60f4405c403b95f200ec2f58afa807700fc57f8af915e600ec4a28aee807f00ec5778af30096215c57c91f5160600fa025caf9007e00ec5778af3082e2134410804b0fa62bc49ee961315ed012e01d8aef15e62bd428b81330eca2bf49418af88077012c57f803b16022bcc3b18afd0c861bd4389805d2b8e0cac1f683b315f61cdc455885901e9017601d8b01009601743b18afd15e22bec5758aff11d22394036819e80bb00ec580804f89f6371cb20847d01f60274258403b80962bfc01d8af715e61bd457c864925e646bc4568af110de11f427d8afb2376013c0e8867f0bd60ce2027caf300962bfc01d8af715f2192437a91af15e22bec8dd83dd0cd213ec23e92f3115a21bc027805d25e20eccadc8afd16062a7c19c867f19a90176027832515e6012c57f8af90c921bd457d91bb07ba4bec02e8ad500962bfc1e38a3680bb012c57f8af90c9200ec57b8af308ce2bc4adc874d0ecd013e579804b00762bdc0278ae3146e52dc057812f014d013e3988aff15f219241d9924108ce22b44528af110de43e41ed82c70526197c33b8add15fa2bec58191b7110e0b0454f404b95e616543b0876516022bf401d8af7004a032456a8af10c8e13cc27d87171ada109c57d8b1b19aa0adc56e403f8eca2bf201dd599007600fc00a8af08077566457a874d00762bca01fcaf50b4a04cc3b28afd27222be201dcb0115fe2f6c57b870d0ada2be4324848925e6092457788ab160620dc57e89c111cd00e635889f28047131425f8f12803716842d18c628013002c2df801b03e2579c040805d02fa57540049087295a03940ef800b2d0a16fc2e290ed08a205b475b9073047e03f479786030f16023c08580812bce02a44e18023216a0b1412180cc8013002c2df85c503e2042c07e80e502fa575400494ad007e150401c8f79216641ec78b90af20be00ec0b2804b047e059a01cc00b2baa05f4af3808100ba07c407280fd021617142df8009295a00fc2a0891f00be047496380cb03ce044c0e08f051e5639647608f29047e00e40b3804f1b32252c77f855b068207843df8ef282cf11442fd812f29b5044e06581e70016044c7828f2b1cb23b04794823f08a200e457188e9025e1df2089c0cb022641ac75790e306021c64341860721d5044e02581e7001613140898e8d1cd23acc11f803b08a20bec2fd95eb09a22b8a089c4c50096247c01c95010f1a1e443c9878b1426202440585af0af6065cacb93c5032a0e6488883a90702044c8379075084a545450b829b055205ea089c2c507cd032e7b390831e163a4c8429057034a13142288167058a41e45d98a17048208cc0bd82a92112413c1ac948880bf1c549bf8382807f002c9ab803f00be01de0e081bf1da9017e0058ae302662c14579403f844e3de47e190b320f63c5c8578e4120be00ec08981bd0a8a114411f928e8013002c00d81f12bce020402e817d2baa002c2df85c5021603f404095e7295a270c01182430011008e48383a707461d1c1fe8dcb04d20864159400980123d9c74981a520f1002600589c301ca079c00486830eca08144d4905b21363c3c84f823f0096112a004c1e701ca1d9c03b85b9043a00240b4842103b6023c025844f007e08ec5d9878d0576032c8a283fd037a0cac2d183af099600f402f83790401006e00581f1021603f407295e7010201740be95d50b8a16fc3b08763295a270c11e81e70036241c10280a920b63a6c84d8f0f213e26a411f804b098a11440fd95eb2996424200dd4ad001617142df95e701021d843b1823d1386181c0b48e210486006c1028f0f0046422a121c4bb08720b7a00dc00b0b8a16fc3b195e701021d84a56823d0c0e05a40f3801a82d33acc38c8eb880370ecc00d8f29004642ba00dc0390ec20f6c13e83b30ec6006c34980231e0a3cc411f868d13460c0a011c76300161d843a681690382098c5798aff1626090c0118ae70a2e1c2439180488487098c2b68af2847b002c8438f6721063c2c749908520ae08f4262816708a2241cb19907b0c0e0704162908915c217f45d9423d840a41e211ad1c5120613b2114c12524a5081632681050935079e0b681651f15076e7958ec11e3e3bcc30f8f3083631b941b5417d801602041cb4043991e010c643415f9f8642d40de8f1681d7065c1cd809b18710016ace810502061cc404a950b05ce1ea40e694b503e2579c0bf85bf0b8e270caad817d032a083c21d8ad1027e421c839823f1e5e057c87682df21be03ac002417d8cba108452841739f1e0cfc843413b9c4a31fa09ccc99040a0baa082d55b04da5c840f3876681db026c6d140c3ac3a28a475d81b3046902b60cb935d036100f601e80ad2446094a01ec03d015b06440c79451091600d201ec18d1f7e02b401e8f3f0186559c73881a5146e09343d18da2818702b401e818d1f7e36440768fa12baa) (ReplayFast.packedGroup 6 0x27464c83990272023c6418b7d0f56004c64891f924fe47b463c8c5f117210ac41f849918d9023e61a8773117a092a042c3990eca004409c8c9907ba4d7c45d87d910c60fa45be806d17aa02741d383af010a313ca6a8c6d0da2494c01f408599162a0424882911696196ca4a83a518d901b619580110eca3264382809d079e52c44f387b507ba18fc64581e501a22302021c237001634b201fc7650022010c01f8409001629ec5408a7d2fd25cfca328d2d0b3e29d40a58075014201b2021c011008500fe3b2803b010a00440478c83179e31fcbf4973f28ca16ac0bc83dd07c6030462c8715002a302c33f8147007e09ccae089e11689023e01d85190b461f343b988bd23da47646484085802229ec5428a55150229f42d197e880fb27ec08b80950db2452ca5b807f0032550a030c0110ecd015e0978bd0809f1b94196812300e1011602b96c68083004462940279b4606743d390b10366046a010c71505a100760058a808023004404e87610e5a1c4c00e803b0042009cbd68c1318f6024c0208c8501ce58cc00b8323008a169c630867b00fa13fc65e926b122901163b080272f5a008463d8c6f0ada024c04e90ec808331bc377871300822dfc1fb94e308663182013d63300c2190c010801d007600440138c0916ea31942fc8a78804f009c0308021003a00ec008809d010a013c0228c06809f024c027408581262dcc027c56d21d9009e030801d007600440138c0716e60116375804514ed009e00e803b0b3a169c0308723009e31644ca89910cf6009c640404f803a00ec2d3808516e2013c5b7848916f1021600e803b0b4e01843218011010a30142fc8a74810b018404e848b0042024c00e867b00fa13fc65e843b122901f62e488c528ad01863b180111822007401d963300c101161df896f12d500863b0809d0ec6004400e80452c6600ec01097ad00c32df4636826107be24045404021808a58cc01d802116fe31bc3778041190a0a0c073404187be0984637964718a2013c63080910fba1a2c02040218dd6011401d80612c6601f42e18643010a2f2c63381830122145462a898700410216b19807d0c8617e453d85c311b62574bb4887f1156229407c8675158901f65bb8b730dd626f41448b6f009e2dc2030c6432c665c048fc8283083e0f7423686f305fe4b3c45286c5063a07e45b040459826304460380450dd658cc5b4866701d2464a022cc130dd658cc5b486670c8625a44b282f505e6303c2f7804518165da451788dd115a15c42b782bd10c236dc14595eb0d1d011688b9599180a03cc6014021809e311200ec01100fa02fc3b08a83002201f405f87632b0a29e40308a7f11a22334534801d0e26533c52580450c865e3415b80210dd621ac17a82f309de4ae4157876f2a7e262a03ec713299e0fe4008809d2e02055403e85c502c606c4be886aa80fb055404740458ec6561400e96cf0c5e1c4ca67862507f2004404e97af19222df460886eb001602fc2e681832e02055495485290a4e313c34385d70b8a1582010c6eb0c865b3c32f83f90bde1a3c440887f22fa21643b7968d15925a04a9f821f0716287c204401180220e2c2768a230ec61d8468d871307da02743968021008a0634bf5963327ae048418780cb1306021c04280a70c0e00ec03e8bd3055a2f5203ec38b139e03444e481b9036a01f2022c3ed0e2600441c58a2309da1d8404e80212c6603140a489832b8e01149e586a2808b1d8404e83ed00220e2c010876309da1c4c5119633018a571c10f83cd0016011454140c5a6ae02149aa402189da288c0a593ff2e02054c9eb9597238a571c9e28235130618846e2824705661a8a00eca750042317a008c0c907da4bc4062801d0b8a171c3b1809d0ec21c4c68d9633238a571c06583112a8a0ecc9ed89c32bce020430380cd1446069c21c8763013a034400840cd938610e40b8815726aa0a5c121828d172a2e3c5c18b2517350326062801d0ec61d84b1991c52b8e188404096252c220f6c11a8a2309da012c1ac40c587da00740f681ef03920314389832b066d031600e81cb019207bc0c687630ec20fb42e3809d25e20c940a79543019a47140a593db0bfe03140689074819b19f48c240119fbe3e4479890eb21c2004487840c9ab0e0072062d26d02de132c735893e803b00743b1809d01c9011653f88dd1501007600e8d1b28ce0fb404e9633018a011400581892dbe292c06f83732d5a0a5a022c3ed21e618c4310876327ee4a94b198d1b06561c4ca33809d251a0114b8089ed007603443f24045820e519c9fb81952b2e025435596ad03160112062c01d2b8e1d841ed401d818a0074064963307da4bc43b1809d0d760c4451b80cd059a0d3c2c540cdabbe5654aa185c9060e0a6465240c98192029c511401d818a0074065d6331a364a6a053c32512d9007606480c5064a0fb404e8d9f12da0fb49788763013a1cb44f683732c66571c053828306220d3c12c8dc52286022400e40c987da58cc4c1961522c60d3427640c5ac66052c19280c52d9e0324ae3401d949604ac565801c818b0fb49788763018a077406582592bbe0c44ae38149019a4f2c69040e58bfe034484440cd8ec602741b983932746450c14b8a4b051a2ffa065c76307da4bc41888761030a56140d68325013a1cb42e08175012634a469d87132b8e)))) (q (q (ReplayFast.packedGroup 6 0x2d61d5972c806b0ccc01a40ab88a6115422440a781b6045455240a180060ef2049c31d0e4622e445b888b0ede1832048c00307b5023e0018b9b078a2d8a03cceed032e01e46cf83d30342068c76089fb1cb101e69eb8078810b1a6c353829a80f70cac1f4838280f337143ae406d801a122c1fd40658e2a0de42b1402f890e00ba02ec2e50569016602c89b90289015eacb81990329013e137826b05d1011e1938386807f037453f402f8b1a14b40f94023a15a008c78a84c92155008601095d8804f146428f8be4804b589c8404021809e008200ec5a90b4631ca00ac0a52229004e00987ab0b19000e00a800300ba027401f4015800601e4603800300ba00446338c71025229da001c05d003a0274008802f0076019400a8491004a009c0018047179a04bc02b809f0916121c88a94b700da3dfc20b8c7480db100420e845f0106211a02bc01d00ba00bc01d8065002a00940018047004e2f34bf48c74808f1c142d4856d23b25db445c8837096e2f42001c027003a0094331801500ca00bc01d805d013a06a48ec88bb0fb221bc6328bcb0006301c37e8c55222a1b440098e6716e65ddc5a04027804a00542488065005e00ec02e801d013a1c540a393dd132e1c140138c5518d226dcb924027804e2f240238c5a804f16acb2880571f1d009600a801d002200949ee8c7118c659446474025802201745ec801509220194017803b013a1cac63e8025222a14aca5b8c71025e15b47c585c50b8253acb1e8026804b004463e8015005e00ec00e8c63013e13ac237856519290056017801d002200946299599002a131a012c02f0076004401285ab0b5201b4acc8015013d01b662393dd1885009602e801d0eca02740129715178e3114142973f1895009602e801d002201b45e68c4723b2009445d8b4310c63a7c63a406d803a198c017805d0e1a1d4403d8015178e01b4622407b803a198c3868751117621bc02e808500f62f22042c01d0cc61c343a8806d003a198c3868751117621bc37e8c5480db1bc445c883700ca0074008812f2e7e145c2b6853b081e312c32c80250d99019600e806d016e0194539406d816a00bc01d801d013a445c53c8a770b52476445c8859293e44ea032c0b5005e00ec02e801d0eca004401295992dee494c53c83d50746004c2d48a4b062204ac3ba9060805f017400e809d0022002c204818d016a29a418e802f016e29cc01283d52ded00be05e802f091606dc5258e232e9d017602e806514ed0176032808500da00440a8801d0eca0274048809305a629ec534808f0dde0c8c53f85ef11f20174b368a78812701940428765013a01b4169801102a2007414180bd091600bc5348a79011e06dc6b0408f949604ac1e5808e812301b41fa83dd00ca02143b28151003a04ac047d3fb14f90196036809d05a602fc39582d50a52007414180850cc605443828091180e2d0463383bb00ca3aa46228b7307ea023a048c06d0eca027416980bf0e560b54294801d0506021433181510122302c5a2825d0776024c1ee83f50ea62ddc43e97f112ed024e05f828302aa0c8c04e8092812301b43b2809d05a602fc39582d50a52007414181550646054404880938d0e082c2e285c703da07bc9f183930ac2053c22b892101dd0246395806d013a0b4c05f82d50a2a02140a88017003a0f741fa9465117622dc43091ab0ff2024459b966b2c1a0ecca6a8b3c812332dc5b480e912ed02163b2809d00da0b4c0088151003a1cac5a78647182a021416a828318e214a46438a8507760a3c629808f07ba0fd4b4b914510fa586464a408f82aa1a1c10585c50b8e07b40f783930ac2550c22b84b8810b027403682d3017e02d2036c01102a2005c00e876500da02141e787b529aa5e9c6478d19228a314c333960318e10216008815100da00740428c7d0e12023c6438c710ada024432c86cd081e20146474091802201b40428c7d18e215b4384801d00825db4647408f8af6065a042c283032d01b601d801102a2007404e866300da02143828091116e1fe404783b301260a0c21780a1180e5dac60540a18b0a446c5a2409398122d0c88d8a78811f027400e8085012205443958d01011d0246382918b23b25c941f185a3180a302488b8c0a811f1c141918e25181a31d416a82830a2a4d2c09d4085803a05443b2809d079e52c44f387b507ba18fc68c83230e0a519445d8e2510c20212036c01d0cc600ec19181510eca027438685a90ea222ec430806d079e279c3da863f1a323894042cb4701a225da036c70d003a198c01d85a90ea222e43b2806d09e2301a036c03b02a201b4386801d0cc616a43a888b90eca13c2036cb41100629da00ec76515021d9400e8c1100223264382809d00da00ec1f1808517aa0c741db86f128fa16143098c5f1906145488a408580da00ec3b2801d1822004464c815116960eec401858518f20a0c641406d8eca0074608801119321c14395800b017e054416a8283169631b4294852719060eec75480d316fa06dc62f401d8eca01b400e80850eca01b404e803f18d902163b2808f189e196404296cd16960e640088139007601b45ea8c990e0a1cac0c784810d9a103c0488751269a197c1c88406812322ec43191071915023e3b280852d9a2d2c5408399002204e401d8c99092202acaca808f07ca3a9a047c0110eca) (ReplayFast.packedGroup 6 0x1ce2d58c5880070064001804304da565c33f8731003204640c2814f034a04ac04984d9033a52242f14069800601ca02fc01100be2e0403480c080e7010cacb87310266053c09c8161053601f40ca406980860044643826d22220ecc01d87310dd61ce445288491126281c6318c7d0cfe0464049405f80222e0400c8002809709b402180190096064402f80690006292a034c2bb030e038a02fc011150a053c5258043009609b40c381910076040c53a404b808609b48d180112222006402f96252bce012c04d88c507364fb40d5809902fe01a400f8007083a0162025c04300be020400c962504da565c52a91110766004401d8731000e2a14099814f149603f41168815032a01cc025808480bf09b402195970022006452a9111076600ec398805f000e2a14099814f14961dd440a8071023a37140ca8073010b062c2118a9b01960b845434071835e033c7e1405f808609b48d195970022444401d80190e62067404d8195023a001c542813300be172425687152fc60074038862f00fa05ec2308d710192311c5ed8a8c80fb18bc09987310086067400c826d24ce03fc159948902d901c61368731030a058494d4043802209b48ba83b30032002c0a5818d0086292c54280cd0dd629e40c68a7b019a0fac9388a7302ce05a2021c01900160b5c021807114f1010e00c804280e32a1433880710c1e54f406640718ce21d4445b91ab289229ea02cd4b703ae29da01fc26d0332055c3988133012e05441288005103a003200cc26d079a01640cc847500e2232c04a826d079a458c00b873103fe00fc1b88125003202b2038c059079a09b40cc847502664bb404e811700fa01c44fd405982660f343988143010a035c04591cf04da0f348b187312b2e0162075c36f27ae232a074c24f22dd03962668cc31a2a03dc2229220816f451c21e80831a7d02ae05588cd057e4882050c1b5037203ac07481a9295a0284aa58197123e02dc07295e7001205c40af950b045225c20afc0a90376072488a815e83931b4437286d90a4a49aa0e0c045086d06ee84f8e9b212e3dbc78789f71f7d06e62df81b482bf5b1c21b407782be01dc79781bb1fb906de15c811d0a4a01c20dac0b70142247c074803b01ca06d438d819d1b7501861bc806107f906d607494b7016e027469941b39d4a42c402881bf03aa046a028c0511d49048e0918be6836302e425397b4835b05c400441a982fe0022074c01114d2295405080cd07721bdc18e803b150a0f8c1aa40a1801600bc074852502aa027488a80a123f103a6074800b081229ec0088a85019a29a401797491496226410341a7850600ba088c0bd02210186bc7806081b30364030406d80da0182042c08500c10696117806080bb017403040b5816a018202fc05f00c10386070806083475af403041a1ae5a0182001c00300c1035e06b806080a7014c030402d805a01820cfd5a700c1046608c8060800300040304199ae4201820c5c35b00c106261b48060830f0d9c030418586ba01820c1c46500c10606111806082fb141c030417b84420182033c06700c105e641d806082df45a4030416daf8a0182039c07300c105a6bc9806082cf252403041658a9a01820b1d10500c1058613c806080df01bc0304157ab4a01820a9c25b00c10546ab48060829f47ec03041498d4a01820a1c69b00c1050634c806082771a5403041398cf2018209ac67700c104ce32b806082631954030412d861a0182095c30500c104a635880608247142c03041218a06018208ac6b300c1044e94d8814806b0cc401a4027804e15fa075c1cb01d5040e0d68102805b197401640078b7e001a086c01118f9033e0df80ce807f0f3401f4013831a004a01cc10d007103561d784810e620352085c1550301040e15d8434805b00b413d4101ac96172207ec11d2a2e0dfa07dcdbb1d920cfc06140f991b622da07ad2230209036608182ca801f09c413a800e81431c542b485630aea498a036c03700d9026639895ef05260242049c715145a14a408e820f046212b202dc00b0506037a023c14b01bd00fe39882d51032084402d402f94f2004453480cd150a00bc525803f13fe290a01fca69002200bc52583cb04c22a1438680cd0a82011c69685a514ea29dc37a85172dde22dc04987f90ede29549608a730b1e122cbaa803e808f03340088a850e1a00bc5258a69133622dc3b792f314f900fe32e872f24a613ec36c95d3008e003a017c0cd00222a140178a7b22a229da017c72f00222a1438680cd005e2a0401f867f090e29dc04c8187026a29ca04cc0cd14ee1bd454280a12dda027404c8130807f2a040088a8514ea465c45d886f14fe306c53e402f8e5e004454280cd007e1534243802f01b209e451b8131040616a470d403f80222a1453a85a5232e22e441f8a770ada00fa079c01115090266243911709165f5a017c58f2d7a195433b802f03ee0262055c6010156078c87340ef81de3f647568fdc81df03bc876854921b103be7569314819f06f423440a5819e4f5c0d7400f8e5e029400740038006050a074c003083d039e00182e281cb000c24d40df800604b206ec0030c990186001806081b7000c1ec40d380062dfa068c00319a503360018a828197000c55140c980062a4a062c00318c103060018c9a817f000c65040bd80061c0205bc00307ad)) (q (ReplayFast.packedGroup 6 0x10b200ac00b002e001c00880df008e1c540aa94c9041e073c9f18259029205041774013800e065a007d0b1037e046a004c0cd000e002408f80f2801300240038a7a801300240a580f30e0a003c079400981e61c14004800f80765b7453b400981e61c145348a77115229d403a8a4b01f25c72003c09d0022007c00385c7000e002409892530346574c29695450002064a004c015000e579c2458011083a00240508dcb050606dc21b802f2a16561c1cd803b0b8a006400d83dd013e35c46018c451756018c05f4009800e561ca8595e7091610745c48015073600440c88035033600842e280012c4a024406e8009076232cc2518c45002635c484f80b1047203c448b823f001e150429280650cda1df2007c03b086e003c0534021802a122c00395e7050610dc15c839b0b8a008a00dc0770075003eac3950b05720e6c1af82df01de02a40688bdf078a06ea003c0070506044405040078022003c0038015251a00ac041807f0af20032003c011003e00ec0168007001f004400d400780420dd41b795b3002a53ac12c803706fa00ac2458011000e0fa4050835f06c2003c01c8060800f53ac9ab801504b2008403f811d0e5e001c14e897105fa0622003d4eb006e004412c83fd00560de49ab83dd2b6600ec1d381f51c5e03ac053800714950086ad9803b002a1cbc008811d29d6003401b802b09160084009819b004e01440124027828202e2012c03b01e6292c0898a74804300ec01789710365005600a803302ca026c39780bd0042149409b40218042005404380330876019a00ac165013602742458014804305940338121013a4fb488b945d0b91007e02d818d034e028200dc05b031a00ba00cc0ef02190026ae880251889001e08280dd1c6d0016008803b02de006c0398c86800702ec0204001800e000400183e907ba0044021803b00320e9c004801f000a168c039400580420064021801100060fa40008007074e30ec1ee8009003e00ec00291cb117a1ec401380c7038e071409e81df005b02746d1402781a60f140468b66800b008400c80430022000c1f48001000e0e9c1ee8009003e023c9a288b72356008400380110002010c00c800307ba0fa41d38009234630ec398809d007a00b40ca94b7023a1864b1295e7010200140b98045004e2f8201ec133234600ec1368731091e01746e2950b1b45008600183a7013a428a00fc0e7190e00ec04e801b2145002601d8a4b08462a1452a93491172216445d8829001229d43829349117a1ec406381c7009a330c0b59349116e46ac45d882914f6233406684772dba0394a24806a80131bc4382871f14ea29ec46688d1071e0e340724007800e010caf381df00060e9c1f48009149604cc000801100761cc404e80f30b8a171c2458005028604b406a830b296a1074b6380a705ae35c46618a86800f0064a5b818f000600041f48c3b074e00640048a550022010c01d809d003e04a400680af000e03ea00fc00307d20024525801101e619c404e8191031e000461d83a70032295409983dd008600ec13682b5007e055c31781410276260c8fc80b7014e02cc45e87b1003e008407485c880432fe401d8a1501f604f4aec80ab0385007e0ac81fd26ae056a004c09d0042000400183e9008600ec00c8c3b031e002401e94b7003e030a01ec3dd03ea44d46d14009813a000c00083e918760e9c0108133008600ec00c8731001252b4002807f02e2050c029830b007a02a40de8ec080430274000800307d2010c00c802103a6579c04085c50012171c2458171074e00140e08257004703bc16f8c5680430274000800307d2049c1ee81f52976010c01d818f1b46007e00381230b91001e05e8020800309b40c3800307d2010c3988133024202740008007003e020c0708100803f00440908001001a04d40218003000e05d40c09311007d001e0018043000e02740218da300750006021800304da1cc40a9812101b20004988819880030064021800304da1cc40c281530b8a048406c95e70022121400095d502ee007c38a8056803f027421083a7003e08dc054401f803e0162003c3a70e62067407a40038046000c15d80430e62001c38a8107009200040ca4049804609b40c340078092008c025826d222200440218731000e061c0008121138606542e481172fc605bc0ce82372161012601180030576012c195804300325894af380810012017c03f8171070608b436c80332b2e445421d848702ba211a011c003057609b48888011008600ec00c804907ca01a404f806d03be52b4b1282b900460dfc5e489831c0901b600c80430022012c00182bb253600ec1369111009201a404f83e5000e044c03880a5179244d44f682a71c0901a601d82bb25360ecc40a80c50dd6023433883e5102a3164acc87051bb2310a024c0430656000c15d929b009609b4888801100760064024871500be318c0638147000e04cc4e18089054201e439885250b1a01b40d8862f0306090a02fc7152c4a00240a683828093004402480c080470aec94d803b018e3b94af385c7087a008a024c0190022012c021800305764a6c63e803b18c6031c3848bd90e4652dc638812f263615b428b8d430091000e00180d300d2017c001826d008600ec046818716ed01a6021803b00be000c069826d22220ecc5b885ab0cd5000e00c800300d1) (q (ReplayFast.packedGroup 4 0x35c462340038002002c006809d0076000c058810907d2140403b4003ab0e17142e380012a8a002c040800d00220274003817900060e9c00281950146067c054801501d606b200ac5c50016579c0088007027e1c54b6d40058016565c48f8001024a083c0a280dd042a416c05496a90411000e005800d013a001c195803b00060ec49e2811d00ed000e2e380012a8a002caf3800d013a001c195891f0076024400b8015057204740f482d5032a001461092e7216a35c400140158016006a009cdc51b450006000800d8026002e00f800d0022011c06d80df002a15d42bb81810b821714005802103420d34109820b00aa076408740218c72013a00fc01101be055438a8047000e002c00b801f0ad21b7c115401f801a004402380db01be00542ba857703021704099800700160c8c00b821b0c5a18dc08a965f006200a408b820d02fa554200ac00d0022011c06d80df001600542ab820f0e2a05542b18527044a073c0998007002e02d4317839e802b003400880df00160c8c1a6967713065ad2006c00b002a005c003801101be011c38a800d0b8a16dc6998703045500360088047000e002c191801506c60d7c127800d0266085a006c01101be002c191801506c60d7c127839500de005c0068139021500360aa8561002200340e78983039a) (ReplayFast.packedGroup 2 0x4800b00760034003809d0006000408b93d701da0652000c00b0076000400980891a650006000800b0076026ca73819503ea04740074003801a027400580072346000401d95e72a8a171c2e280030356026cb8786ad2ff201ec0b187150876107400c80ef003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33797 : (runProg 6 (evenMask 217) (s33797,get4 s33797 0) p33797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h60 h64 h77 h78 h91 h96 h106 h111 h112 h114 h115 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s33797 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z7445,(R u1 Z4 1)⟩,⟨Z859,Z4608,Z859,Z859⟩,⟨(R u65 Z1689 65),Z5417,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2714 u114 114) u115 115) u124 124),Z6526,(R (R (R Z2714 u114 114) u115 115) u124 124),(R (R (R Z2714 u114 114) u115 115) u124 124)⟩⟩,⟨⟨(R u68 Z169 68),Z3828,(R Z7708 u46 46),(R u68 Z169 68)⟩,⟨Z1082,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1082,Z1082⟩,⟨(R u117 Z1905 117),(R (R (R Z5627 u32 32) u96 96) u115 115),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2857 u115 115),(R Z6790 u111 111),(R Z2857 u115 115),(R Z2857 u115 115)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4100 u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1207 u32 32),(R (R Z4990 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2062,Z5795,Z2062,Z2062⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),Z6972,(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1389 91),(R (R Z5246 u32 32) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2319 u13 13) u46 46),Z6178,(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨Z3359,(R Z7149 u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3674,(R Z7475 u46 46),(R u65 Z24 65)⟩,⟨Z924,(R Z4692 u114 114),Z924,Z924⟩,⟨(R (R Z1762 u106 106) u114 114),Z5533,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u117 Z2737 117),Z6610,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3866,(R Z7760 u111 111),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1116,(R Z4855 u78 78),Z1116,Z1116⟩,⟨Z1961,Z5661,Z1961,Z1961⟩,⟨Z2897,Z6848,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z428 65),Z4143,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),Z5034,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2100 57),Z5958,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7013 u111 111),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z664,(R (R Z4454 u32 32) u96 96),Z664,Z664⟩,⟨(R Z1471 u13 13),(R Z5269 u106 106),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2416,Z6310,Z2416,Z2416⟩,⟨Z3422,(R Z7198 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3721,(R Z7536 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R Z4750 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨(R u53 Z2754 53),Z6682,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3971,(R Z7804 u46 46),(R Z279 u78 78)⟩,⟨Z1134,(R Z4879 u78 78),Z1134,Z1134⟩,⟨Z1984,(R Z5698 u115 115),Z1984,Z1984⟩,⟨(R u57 Z2922 57),(R Z6897 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z515,(R Z4214 u106 106),Z515,Z515⟩,⟨Z1302,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1302,Z1302⟩,⟨Z2189,Z6022,Z2189,Z2189⟩,⟨(R u128 Z3196 128),(R Z7050 u111 111),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z725,(R Z4492 u114 114),Z725,Z725⟩,⟨Z1517,(R Z5305 u115 115),Z1517,Z1517⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6377,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3489,(R Z7254 u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3778,(R Z7657 u111 111),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R (R Z4794 u78 78) u115 115),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R (R Z5606 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2807 53),Z6738,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z332,Z4050,(R Z7828 u46 46),Z332⟩,⟨Z1174,Z4933,Z1174,Z1174⟩,⟨Z2026,(R Z5743 u115 115),Z2026,Z2026⟩,⟨(R u121 Z2942 121),Z6935,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4310,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1338,(R (R Z5195 u32 32) u96 96),Z1338,Z1338⟩,⟨(R Z2237 u111 111),Z6114,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u128 (R u112 Z3293 112) 128),(R Z7114 u46 46),(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨Z759,(R Z4554 u106 106),Z759,Z759⟩,⟨Z1568,Z5365,Z1568,Z1568⟩,⟨Z2635,Z6442,Z2635,Z2635⟩,⟨Z3545,(R Z7290 u111 111),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3611,(R Z7450 u111 111),(R u1 Z9 1)⟩,⟨Z882,Z4620,Z882,Z882⟩,⟨(R u65 Z1700 65),(R (R Z5512 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6550,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3835,(R Z7728 u46 46),(R u68 Z173 68)⟩,⟨Z1093,(R (R Z4839 u78 78) u106 106),Z1093,Z1093⟩,⟨(R u117 Z1913 117),(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2871,Z6823,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z377 68),Z4108,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1218,Z5003,Z1218,Z1218⟩,⟨(R u112 Z2067 112),(R Z5809 u115 115),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z6980,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u77 Z639 77),(R (R Z4433 u32 32) u96 96),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u91 Z1393 91),(R Z5253 u115 115),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u77 Z2330 77),Z6206,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3378,(R Z7160 u111 111),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,Z7481,(R u65 Z28 65)⟩,⟨(R u91 Z948 91),(R Z4706 u115 115),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1771,Z5541,Z1771,Z1771⟩,⟨(R u117 Z2741 117),Z6630,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z243,Z3875,(R Z7773 u111 111),Z243⟩,⟨Z1120,(R (R (R Z4862 u78 78) u106 106) u114 114),Z1120,Z1120⟩,⟨Z1966,(R (R Z5667 u106 106) u115 115),Z1966,Z1966⟩,⟨Z2901,Z6856,Z2901,Z2901⟩⟩,⟨⟨Z446,Z4158,Z446,Z446⟩,⟨(R u121 Z1271 121),(R Z5049 u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z5978,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7023 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R Z4462 u32 32) u96 96),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R u77 Z1479 77),Z5277,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2420,Z6330,Z2420,Z2420⟩,⟨Z3428,(R Z7211 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7567,Z88⟩,⟨(R u68 Z1004 68),(R Z4767 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),(R (R Z5590 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),(R Z6702 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z302,(R Z3987 u78 78),Z7810,Z302⟩,⟨Z1146,(R (R Z4893 u78 78) u114 114),Z1146,Z1146⟩,⟨Z1995,(R Z5709 u106 106),Z1995,Z1995⟩,⟨(R u57 Z2929 57),Z6906,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4262 u32 32) u96 96),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1313,(R (R (R Z5122 u32 32) u96 96) u115 115),Z1313,Z1313⟩,⟨Z2207,Z6046,Z2207,Z2207⟩,⟨(R u128 Z3200 128),Z7071,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u77 Z732 77),(R Z4514 u106 106),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R Z1521 u32 32),(R (R Z5341 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6390 u111 111),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3498,(R Z7268 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3784,Z7671,(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1864 68),(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),(R Z6744 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4071 u32 32) u96 96),(R (R Z7837 u46 46) u111 111),(R u4 Z339 4)⟩,⟨Z1179,Z4951,Z1179,Z1179⟩,⟨Z2030,Z5752,Z2030,Z2030⟩,⟨Z2946,Z6940,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4371 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1369 91),(R (R Z5222 u32 32) u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2241 u111 111),Z6130,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3317,Z7128,Z3317,Z3317⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z4573 u106 106),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u91 Z1590 91),(R Z5378 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2667,Z6470,Z2667,Z2667⟩,⟨Z3550,(R Z7408 u111 111),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3637,(R Z7458 u111 111),(R u1 Z14 1)⟩,⟨Z895,Z4634,Z895,Z895⟩,⟨Z1718,(R (R Z5517 u32 32) u96 96),Z1718,Z1718⟩,⟨(R u53 Z2725 53),Z6570,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3841,(R Z7744 u46 46),(R u1 Z181 1)⟩,⟨Z1101,(R Z4845 u78 78),Z1101,Z1101⟩,⟨Z1924,(R (R (R Z5643 u32 32) u96 96) u115 115),Z1924,Z1924⟩,⟨(R Z2881 u64 64),Z6829,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z387,Z4116,Z387,Z387⟩,⟨(R Z1230 u96 96),(R (R Z5016 u106 106) u115 115),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 Z2076 112),(R Z5831 u115 115),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z3037 121),(R Z6998 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z4437 u32 32) u96 96),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5259,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u112 Z2377 112),(R Z6220 u46 46),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3388,(R Z7168 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,Z7499,(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z4730,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,Z5557,Z1789,Z1789⟩,⟨(R u117 Z2745 117),Z6646,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z251,Z3879,(R Z7784 u111 111),Z251⟩,⟨Z1124,(R (R Z4867 u78 78) u106 106),Z1124,Z1124⟩,⟨Z1972,(R Z5675 u115 115),Z1972,Z1972⟩,⟨(R u128 Z2905 128),(R Z6871 u111 111),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z461,Z4175,Z461,Z461⟩,⟨(R u121 Z1279 121),(R (R Z5060 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2138,Z5990,Z2138,Z2138⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7032 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z711,(R (R Z4466 u32 32) u96 96),Z711,Z711⟩,⟨Z1495,(R Z5287 u115 115),Z1495,Z1495⟩,⟨(R Z2425 u48 48),Z6342,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3465,(R Z7224 u111 111),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3739,Z7586,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4779 u78 78) u115 115),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),(R (R Z5596 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),Z6723,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z316,(R (R (R Z3999 u32 32) u78 78) u96 96),Z7818,Z316⟩,⟨Z1158,(R Z4900 u78 78),Z1158,Z1158⟩,⟨Z2004,(R Z5720 u115 115),Z2004,Z2004⟩,⟨(R u121 Z2933 121),Z6911,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z532,(R Z4274 u106 106),Z532,Z532⟩,⟨Z1327,Z5134,Z1327,Z1327⟩,⟨Z2215,Z6077,Z2215,Z2215⟩,⟨(R Z3232 u64 64),Z7077,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z737,Z4524,Z737,Z737⟩,⟨Z1535,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6410,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,(R Z7274 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3801,Z7680,(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),(R Z4825 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1877 53),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2821 53),(R Z6760 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4078,(R (R Z7849 u46 46) u111 111),(R u4 Z346 4)⟩,⟨Z1186,(R (R Z4980 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2040,(R Z5767 u106 106),Z2040,Z2040⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6944,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4398 u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1374 91),(R (R Z5236 u32 32) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u60 Z2258 60),Z6145,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3333,(R Z7134 u111 111),Z3333,Z3333⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4587 u106 106),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1594,Z5388,Z1594,Z1594⟩,⟨Z2673,Z6494,Z2673,Z2673⟩,⟨Z3583,Z7428,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R Z7465 u111 111),(R u65 Z20 65)⟩,⟨(R Z914 u114 114),(R (R Z4674 u114 114) u115 115),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1734,Z5523,Z1734,Z1734⟩,⟨(R u53 Z2731 53),(R Z6586 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3860,(R Z7751 u111 111),(R u65 Z208 65)⟩,⟨Z1108,(R Z4850 u78 78),Z1108,Z1108⟩,⟨(R Z1949 u46 46),(R (R Z5649 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u128 Z2893 128),Z6843,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4127,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u96 96),Z5021,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2089 57),(R Z5859 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u60 Z3072 60),(R Z7006 u111 111),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R (R Z4449 u32 32) u96 96) u115 115),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1447,Z5264,Z1447,Z1447⟩,⟨Z2412,Z6294,Z2412,Z2412⟩,⟨Z3415,Z7192,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3713,Z7512,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R Z4740 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1814 u115 115),(R (R Z5572 u114 114) u115 115),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u117 Z2750 117),Z6666,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z270,Z3883,Z7797,Z270⟩,⟨Z1128,(R Z4872 u78 78),Z1128,Z1128⟩,⟨Z1976,Z5683,Z1976,Z1976⟩,⟨(R u57 Z2917 57),(R Z6879 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4201 u32 32) u96 96),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1291,(R Z5109 u114 114),Z1291,Z1291⟩,⟨(R Z2159 u46 46),Z6006,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7042,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z715,Z4478,Z715,Z715⟩,⟨Z1507,(R Z5299 u114 114),Z1507,Z1507⟩,⟨(R u112 Z2493 112),Z6362,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3472,(R Z7245 u111 111),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3757,Z7641,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R Z4788 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1851 68),(R (R Z5600 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2787 117),(R Z6727 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z327,(R (R Z4031 u78 78) u115 115),(R Z7823 u46 46),Z327⟩,⟨Z1164,Z4913,Z1164,Z1164⟩,⟨Z2016,Z5730,Z2016,Z2016⟩,⟨(R u121 Z2937 121),Z6915,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z546,(R Z4291 u114 114),Z546,Z546⟩,⟨Z1332,Z5164,Z1332,Z1332⟩,⟨Z2224,(R Z6090 u111 111),Z2224,Z2224⟩,⟨Z3237,Z7085,Z3237,Z3237⟩⟩,⟨⟨(R u77 Z745 77),Z4539,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5351 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2582,Z6425,Z2582,Z2582⟩,⟨Z3531,(R Z7283 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3809,(R Z7693 u46 46),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1888 53),(R (R Z5621 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2836 117),Z6783,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4086,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1198,(R (R (R Z4985 u32 32) u96 96) u114 114),Z1198,Z1198⟩,⟨(R Z2056 u48 48),(R Z5785 u106 106),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2954 57),Z6964,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4424 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1384 91),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6156 u46 46),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3352,(R Z7141 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),(R Z4600 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1598 91),(R Z5407 u114 114),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u60 Z2681 60),Z6510,(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3591,Z7435,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3601,Z7447,(R u1 Z5 1)⟩,⟨Z864,Z4614,Z864,Z864⟩,⟨(R u65 Z1692 65),(R (R Z5509 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2715 u114 114) u115 115),Z6538,(R (R Z2715 u114 114) u115 115),(R (R Z2715 u114 114) u115 115)⟩⟩,⟨⟨(R u68 Z170 68),Z3829,(R Z7719 u46 46),(R u68 Z170 68)⟩,⟨Z1087,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1087,Z1087⟩,⟨(R u117 Z1907 117),(R (R Z5628 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2859,Z6791,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z371 68),(R Z4102 u115 115),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1208 u32 32),Z4993,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u112 Z2064 112),(R (R Z5802 u114 114) u115 115),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2999,Z6976,Z2999,Z2999⟩⟩,⟨⟨Z595,(R (R (R Z4430 u32 32) u96 96) u106 106),Z595,Z595⟩,⟨(R u91 Z1390 91),Z5247,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2320 u13 13) u46 46),Z6182,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3373,Z7150,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3675,(R Z7476 u111 111),(R u65 Z25 65)⟩,⟨(R Z938 u27 27),(R Z4695 u115 115),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5536 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u117 Z2738 117),(R Z6614 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3868,(R (R Z7763 u46 46) u111 111),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1117,(R Z4857 u78 78),Z1117,Z1117⟩,⟨Z1962,Z5662,Z1962,Z1962⟩,⟨Z2898,Z6851,Z2898,Z2898⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4146,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5035,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2102 57),Z5962,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7017,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z666,(R (R Z4455 u32 32) u96 96),Z666,Z666⟩,⟨(R Z1472 u13 13),(R Z5273 u106 106),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2417,Z6318,Z2417,Z2417⟩,⟨Z3424,(R Z7199 u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3725,Z7537,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),(R (R Z5587 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),(R (R Z6690 u46 46) u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3974 u78 78),(R Z7805 u111 111),(R Z280 u78 78)⟩,⟨Z1135,(R Z4882 u78 78),Z1135,Z1135⟩,⟨Z1985,(R Z5701 u115 115),Z1985,Z1985⟩,⟨(R u57 Z2926 57),(R Z6898 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4220,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1305,(R (R Z5118 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2194,Z6029,Z2194,Z2194⟩,⟨(R u128 Z3197 128),Z7051,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R Z728 u13 13),Z4499,(R Z728 u13 13),(R Z728 u13 13)⟩,⟨Z1518,(R (R Z5327 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u112 Z2498 112),Z6378,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3491,(R Z7261 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3780,Z7658,(R u4 Z153 4)⟩,⟨(R u53 Z1039 53),(R Z4795 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1860 68),(R (R Z5607 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2808 53),Z6739,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z333,Z4058,(R Z7833 u46 46),Z333⟩,⟨Z1176,(R (R Z4939 u32 32) u96 96),Z1176,Z1176⟩,⟨(R Z2027 u111 111),(R Z5745 u115 115),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2943 121),Z6936,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4311,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1339,Z5197,Z1339,Z1339⟩,⟨(R Z2238 u111 111),Z6118,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u128 (R u112 Z3298 112) 128),(R Z7115 u111 111),(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨Z760,(R Z4556 u106 106),Z760,Z760⟩,⟨Z1569,Z5369,Z1569,Z1569⟩,⟨Z2637,Z6450,Z2637,Z2637⟩,⟨Z3546,Z7400,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,Z7451,(R u1 Z10 1)⟩,⟨Z885,(R Z4626 u114 114),Z885,Z885⟩,⟨(R u65 Z1703 65),(R (R Z5513 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2721 53),(R Z6554 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3837,(R Z7737 u46 46),(R u68 Z174 68)⟩,⟨Z1098,(R Z4840 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1914 117),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2875,Z6824,Z2875,Z2875⟩⟩,⟨⟨(R u68 Z378 68),Z4113,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1221,Z5004,Z1221,Z1221⟩,⟨(R u112 Z2070 112),Z5816,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z3010 57),(R Z6988 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u77 Z640 77),(R (R Z4434 u32 32) u96 96),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1394,Z5256,Z1394,Z1394⟩,⟨(R u77 Z2339 77),Z6210,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3382,(R Z7163 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,(R (R Z7483 u46 46) u111 111),(R u65 Z29 65)⟩,⟨(R u91 Z954 91),Z4718,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1782,(R Z5542 u106 106),Z1782,Z1782⟩,⟨(R u117 Z2742 117),Z6634,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z248,Z3876,Z7776,Z248⟩,⟨Z1121,(R (R (R Z4863 u78 78) u106 106) u115 115),Z1121,Z1121⟩,⟨Z1968,(R Z5670 u106 106),Z1968,Z1968⟩,⟨(R u128 Z2902 128),(R Z6859 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z452,(R Z4166 u114 114),Z452,Z452⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5050 u115 115),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2126 121),Z5981,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7027 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R Z4463 u32 32) u96 96),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R u77 Z1481 77),Z5283,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2421,(R Z6334 u46 46),Z2421,Z2421⟩,⟨Z3430,(R Z7212 u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3735,(R Z7574 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),(R (R (R Z5592 u32 32) u96 96) u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),Z6713,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z303,(R Z3988 u78 78),(R (R Z7812 u46 46) u111 111),Z303⟩,⟨Z1153,(R (R Z4894 u78 78) u115 115),Z1153,Z1153⟩,⟨Z1998,(R Z5713 u106 106),Z1998,Z1998⟩,⟨(R u121 Z2930 121),Z6907,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z526,(R (R Z4263 u32 32) u96 96),Z526,Z526⟩,⟨Z1319,(R (R Z5123 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2210,Z6050,Z2210,Z2210⟩,⟨Z3209,Z7072,Z3209,Z3209⟩⟩,⟨⟨(R u77 Z733 77),Z4518,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R Z1526 u32 32),(R (R (R Z5342 u32 32) u96 96) u106 106),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6394,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3500,(R Z7269 u111 111),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3786,(R Z7674 u46 46),(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),(R Z4815 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1865,(R (R (R (R Z5612 u32 32) u96 96) u106 106) u115 115),Z1865,Z1865⟩,⟨(R u53 Z2818 53),(R Z6745 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4072 u32 32) u96 96),(R Z7838 u46 46),(R u4 Z340 4)⟩,⟨Z1180,(R (R Z4966 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2033,(R (R Z5755 u106 106) u114 114),Z2033,Z2033⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6941,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u4 Z564 4),Z4374,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1370 91),(R Z5230 u115 115),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2242,Z6134,Z2242,Z2242⟩,⟨Z3319,Z7131,Z3319,Z3319⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4575 u106 106),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u91 Z1591 91),(R Z5381 u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u60 Z2668 60),Z6474,(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3563,Z7413,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,Z7459,(R u1 Z15 1)⟩,⟨Z901,Z4636,Z901,Z901⟩,⟨Z1724,(R (R Z5519 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u53 Z2726 53),Z6577,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3854,(R Z7745 u111 111),(R u65 Z202 65)⟩,⟨Z1104,(R Z4847 u78 78),Z1104,Z1104⟩,⟨Z1937,(R (R (R Z5645 u32 32) u96 96) u115 115),Z1937,Z1937⟩,⟨(R Z2883 u64 64),(R Z6835 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4118,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1231,(R Z5017 u106 106),Z1231,Z1231⟩,⟨Z2079,Z5837,Z2079,Z2079⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7002,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R Z4438 u32 32) u96 96),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R u91 Z1422 91),Z5260,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,(R Z6222 u111 111),Z2382,Z2382⟩,⟨Z3390,(R Z7170 u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,Z7501,(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z4734 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1796,Z5558,Z1796,Z1796⟩,⟨(R u117 Z2747 117),Z6654,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z254,Z3880,(R Z7787 u46 46),Z254⟩,⟨Z1125,(R Z4868 u78 78),Z1125,Z1125⟩,⟨Z1973,Z5678,Z1973,Z1973⟩,⟨Z2908,(R Z6874 u46 46),Z2908,Z2908⟩⟩,⟨⟨Z464,Z4182,Z464,Z464⟩,⟨(R u121 Z1280 121),(R (R Z5075 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2150,Z5994,Z2150,Z2150⟩,⟨Z3158,(R Z7034 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z712,(R (R Z4467 u32 32) u96 96),Z712,Z712⟩,⟨Z1500,Z5288,Z1500,Z1500⟩,⟨(R Z2426 u48 48),Z6350,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3469,(R Z7234 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3741,(R Z7594 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4780 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),(R (R Z5597 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),Z6724,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z317,(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7819 u46 46),Z317⟩,⟨Z1160,(R Z4903 u78 78),Z1160,Z1160⟩,⟨Z2007,Z5723,Z2007,Z2007⟩,⟨(R u121 Z2934 121),Z6912,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4278,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1328,Z5147,Z1328,Z1328⟩,⟨Z2217,Z6078,Z2217,Z2217⟩,⟨(R Z3233 u64 64),(R Z7078 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z739,(R Z4530 u114 114),Z739,Z739⟩,⟨Z1544,(R (R (R Z5347 u32 32) u96 96) u115 115),Z1544,Z1544⟩,⟨Z2573,Z6414,Z2573,Z2573⟩,⟨Z3527,(R Z7275 u111 111),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3803,(R (R Z7682 u46 46) u111 111),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),(R (R Z5617 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2822 53),(R Z6761 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4080,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1189,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1189,Z1189⟩,⟨(R Z2052 u48 48),(R (R Z5779 u106 106) u115 115),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2951 57),(R Z6955 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4400 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1375 91),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2264 u48 48),Z6146,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3337,Z7135,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),Z4590,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1595,(R Z5391 u114 114),Z1595,Z1595⟩,⟨(R u60 Z2674 60),Z6502,(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3585,(R Z7430 u46 46),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,Z7466,(R u65 Z21 65)⟩,⟨(R Z915 u114 114),(R (R Z4676 u114 114) u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1738,(R Z5526 u114 114),Z1738,Z1738⟩,⟨(R u53 Z2732 53),Z6594,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3861,(R Z7755 u46 46),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1110,(R Z4851 u78 78),Z1110,Z1110⟩,⟨(R Z1950 u46 46),(R (R Z5652 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u128 Z2894 128),(R Z6844 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4138 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5024 u115 115),Z1235,Z1235⟩,⟨(R u57 Z2091 57),(R Z5864 u115 115),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7009,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R (R Z4450 u32 32) u96 96) u115 115),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1448,Z5266,Z1448,Z1448⟩,⟨Z2413,Z6298,Z2413,Z2413⟩,⟨Z3417,Z7194,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3716,(R Z7518 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R Z4742 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1815 u115 115),(R Z5573 u114 114),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u117 Z2751 117),(R Z6673 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3884,(R Z7800 u111 111),(R Z275 u78 78)⟩,⟨Z1129,(R Z4874 u78 78),Z1129,Z1129⟩,⟨Z1977,Z5686,Z1977,Z1977⟩,⟨(R u57 Z2918 57),Z6884,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4202 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1296,Z5114,Z1296,Z1296⟩,⟨Z2160,Z6010,Z2160,Z2160⟩,⟨(R (R Z3182 u46 46) u64 64),Z7044,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z722,Z4482,Z722,Z722⟩,⟨Z1508,(R Z5301 u114 114),Z1508,Z1508⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6366,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3473,Z7250,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3763,(R Z7648 u46 46),(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),(R (R Z4789 u78 78) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),(R (R (R Z5602 u32 32) u96 96) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2788 117),(R Z6728 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z328,(R Z4042 u78 78),(R Z7824 u111 111),Z328⟩,⟨Z1165,Z4920,Z1165,Z1165⟩,⟨Z2022,Z5731,Z2022,Z2022⟩,⟨(R u121 Z2938 121),Z6932,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4294 u115 115),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1335,Z5171,Z1335,Z1335⟩,⟨Z2230,Z6094,Z2230,Z2230⟩,⟨(R u128 Z3244 128),Z7087,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z748,Z4546,Z748,Z748⟩,⟨(R (R Z1552 u78 78) u96 96),Z5359,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2585,Z6426,Z2585,Z2585⟩,⟨Z3534,(R Z7284 u111 111),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3823,(R Z7701 u46 46),(R u68 Z166 68)⟩,⟨Z1070,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1070,Z1070⟩,⟨(R u53 Z1891 53),(R (R Z5623 u32 32) u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2846 117),Z6784,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4088,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z4986 u32 32) u96 96) u115 115),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u112 Z2058 112),(R Z5790 u114 114),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2955 57),Z6965,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4425 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1385 91),(R (R (R Z5242 u32 32) u96 96) u115 115),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2295,(R Z6158 u111 111),Z2295,Z2295⟩,⟨Z3353,(R Z7142 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),(R Z4602 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1599,(R Z5408 u115 115),Z1599,Z1599⟩,⟨(R u60 Z2683 60),Z6514,(R u60 Z2683 60),(R u60 Z2683 60)⟩,⟨Z3593,(R Z7440 u46 46),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3602,Z7448,(R u1 Z7 1)⟩,⟨Z873,Z4616,Z873,Z873⟩,⟨(R u65 Z1694 65),(R (R Z5510 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2716 u114 114) u115 115) u124 124),Z6542,(R (R (R Z2716 u114 114) u115 115) u124 124),(R (R (R Z2716 u114 114) u115 115) u124 124)⟩⟩,⟨⟨(R u68 Z171 68),Z3830,(R Z7723 u46 46),(R u68 Z171 68)⟩,⟨Z1088,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1909 117),(R (R Z5630 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2865,Z6819,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z372 68),(R Z4104 u115 115),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1212,(R Z4996 u114 114),Z1212,Z1212⟩,⟨(R u112 Z2065 112),(R Z5803 u114 114),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z6978 u46 46),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u77 Z637 77),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u91 Z1391 91),Z5249,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2321 u13 13),Z6194,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3375,(R Z7155 u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,Z7477,(R u65 Z26 65)⟩,⟨(R Z941 u27 27),(R Z4702 u115 115),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5538,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u117 Z2739 117),(R Z6618 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z228,Z3873,(R Z7764 u46 46),Z228⟩,⟨Z1118,(R Z4858 u78 78),Z1118,Z1118⟩,⟨Z1963,(R Z5663 u106 106),Z1963,Z1963⟩,⟨(R u128 Z2899 128),(R Z6852 u46 46),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4150 u106 106),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u121 Z1268 121),(R (R Z5042 u114 114) u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z5970,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7018 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z669,(R (R Z4456 u32 32) u96 96),Z669,Z669⟩,⟨(R Z1473 u13 13),(R Z5275 u106 106),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2418,Z6322,Z2418,Z2418⟩,⟨Z3425,Z7200,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3727,(R Z7542 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R Z4756 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2756 53),(R Z6693 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z281,(R Z3978 u78 78),Z7806,Z281⟩,⟨Z1137,(R (R (R Z4889 u78 78) u114 114) u115 115),Z1137,Z1137⟩,⟨Z1986,Z5704,Z1986,Z1986⟩,⟨(R u57 Z2927 57),Z6904,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4235 u115 115),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1310,(R (R Z5119 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2196,Z6030,Z2196,Z2196⟩,⟨(R u128 Z3198 128),Z7068,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z729 u13 13),Z4510,(R Z729 u13 13),(R Z729 u13 13)⟩,⟨Z1519,Z5336,Z1519,Z1519⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6382,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3493,(R Z7262 u111 111),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3782,(R Z7663 u46 46),(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),(R Z4797 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1862 68),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2809 53),Z6740,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z334,(R (R Z4069 u32 32) u96 96),(R Z7834 u111 111),Z334⟩,⟨Z1177,Z4941,Z1177,Z1177⟩,⟨(R Z2028 u111 111),(R Z5746 u115 115),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2944 121),Z6937,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4369 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1340,Z5199,Z1340,Z1340⟩,⟨Z2239,Z6122,Z2239,Z2239⟩,⟨(R u128 (R u112 Z3304 112) 128),Z7118,(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4558 u106 106),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1573,(R Z5373 u106 106),Z1573,Z1573⟩,⟨Z2639,Z6454,Z2639,Z2639⟩,⟨Z3547,Z7401,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7453,(R u1 Z12 1)⟩,⟨Z888,(R Z4628 u114 114),Z888,Z888⟩,⟨Z1706,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1706,Z1706⟩,⟨(R u53 Z2722 53),(R Z6556 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z175,Z3839,Z7742,Z175⟩,⟨Z1099,(R Z4841 u78 78),Z1099,Z1099⟩,⟨(R u117 Z1917 117),(R (R (R Z5641 u32 32) u96 96) u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2878,(R Z6825 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),Z4114,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1224,Z5011,Z1224,Z1224⟩,⟨(R u112 Z2071 112),(R Z5824 u114 114),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3011 57),(R Z6989 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u77 Z641 77),(R (R Z4435 u32 32) u96 96),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u60 Z1409 60),Z5257,(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R Z2342 u111 111),Z6214,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3385,(R Z7164 u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,(R Z7484 u46 46),(R u65 Z30 65)⟩,⟨(R Z966 u115 115),Z4719,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1787,(R Z5553 u114 114),Z1787,Z1787⟩,⟨(R u117 Z2743 117),(R Z6638 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z249,Z3877,(R Z7779 u111 111),Z249⟩,⟨Z1122,(R (R Z4864 u78 78) u106 106),Z1122,Z1122⟩,⟨Z1970,(R Z5671 u106 106),Z1970,Z1970⟩,⟨(R u128 Z2903 128),(R Z6860 u111 111),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z453,(R Z4167 u114 114),Z453,Z453⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5053,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2128 121),Z5982,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7028 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z705,(R (R Z4464 u32 32) u96 96),Z705,Z705⟩,⟨(R u77 Z1485 77),Z5284,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R Z2422 u48 48),(R Z6336 u46 46),(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3451,Z7216,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3737,Z7576,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4774 u78 78) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),(R (R (R Z5593 u32 32) u96 96) u115 115),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),Z6716,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z304,(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7813 u46 46),Z304⟩,⟨Z1155,(R (R Z4896 u78 78) u115 115),Z1155,Z1155⟩,⟨Z2001,Z5717,Z2001,Z2001⟩,⟨(R u121 Z2931 121),Z6909,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4266,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1325,(R (R Z5125 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2212,Z6054,Z2212,Z2212⟩,⟨Z3211,Z7073,Z3211,Z3211⟩⟩,⟨⟨(R u77 Z734 77),Z4520,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1531,(R (R Z5343 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6402,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3501,Z7270,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3787,Z7676,(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),(R Z4817 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1871,Z1871⟩,⟨(R u53 Z2819 53),Z6746,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4074,(R (R Z7843 u46 46) u111 111),(R u4 Z341 4)⟩,⟨Z1181,(R Z4973 u114 114),Z1181,Z1181⟩,⟨Z2034,(R (R Z5756 u106 106) u115 115),Z2034,Z2034⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z6942 u46 46),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4382 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1372 91),Z5233,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u60 Z2245 60),Z6138,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3325,Z7132,Z3325,Z3325⟩⟩,⟨⟨(R u112 Z791 112),(R Z4582 u106 106),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u91 Z1592 91),Z5382,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2670,(R Z6478 u46 46),Z2670,Z2670⟩,⟨Z3566,Z7424,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,Z7461,(R u1 Z16 1)⟩,⟨Z911,Z4642,Z911,Z911⟩,⟨Z1726,(R (R Z5520 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u53 Z2728 53),Z6578,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3858,Z7749,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1105,(R Z4848 u78 78),Z1105,Z1105⟩,⟨(R Z1945 u46 46),(R (R (R Z5646 u32 32) u96 96) u115 115),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u128 Z2890 128),Z6839,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4120,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),(R Z5019 u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2083,(R (R Z5855 u114 114) u115 115),Z2083,Z2083⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7003,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R Z4439 u32 32) u96 96),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R u91 Z1423 91),(R Z5262 u114 114),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2388 112),(R Z6224 u111 111),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3412,Z7190,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R Z7508 u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R Z4737 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1802,(R Z5560 u114 114),Z1802,Z1802⟩,⟨(R u117 Z2748 117),(R Z6658 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z257,Z3881,(R (R Z7791 u46 46) u111 111),Z257⟩,⟨Z1126,(R (R Z4870 u78 78) u114 114),Z1126,Z1126⟩,⟨Z1974,Z5679,Z1974,Z1974⟩,⟨(R u57 Z2914 57),(R Z6875 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4186,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1288,Z5079,Z1288,Z1288⟩,⟨Z2151,Z5998,Z2151,Z2151⟩,⟨(R (R Z3179 u46 46) u64 64),Z7038,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z713,(R (R Z4468 u32 32) u96 96),Z713,Z713⟩,⟨Z1505,Z5291,Z1505,Z1505⟩,⟨(R u112 Z2491 112),Z6354,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3470,(R Z7235 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3754,(R Z7601 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2782 117),Z6725,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z322,(R Z4018 u78 78),(R Z7820 u111 111),Z322⟩,⟨Z1161,(R (R Z4908 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2009,Z5724,Z2009,Z2009⟩,⟨(R u121 Z2935 121),(R Z6913 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4282,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1330,Z5157,Z1330,Z1330⟩,⟨Z2219,Z6082,Z2219,Z2219⟩,⟨(R Z3234 u64 64),(R Z7079 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u77 Z742 77),(R Z4534 u115 115),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5348 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2576,Z6418,Z2576,Z2576⟩,⟨Z3528,(R Z7279 u46 46),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,(R Z7683 u46 46),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1881 53),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2834 117),Z6762,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4082 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1192,(R (R Z4982 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2053,(R (R Z5781 u106 106) u115 115),Z2053,Z2053⟩,⟨(R u57 Z2952 57),(R Z6956 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4406,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1379 91),(R (R Z5238 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 Z2273 112),Z6150,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3341,Z7137,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z817 1),Z4592,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u91 Z1596 91),(R (R Z5403 u114 114) u115 115),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u60 Z2677 60),Z6506,(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3586,(R Z7431 u111 111),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7472,(R u65 Z22 65)⟩,⟨(R Z916 u114 114),(R Z4679 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1760 u106 106),Z5530,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2735 53),Z6602,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3862,(R Z7756 u111 111),(R u65 Z213 65)⟩,⟨Z1113,(R (R Z4853 u78 78) u114 114),Z1113,Z1113⟩,⟨Z1954,(R Z5653 u106 106),Z1954,Z1954⟩,⟨Z2895,(R Z6845 u111 111),Z2895,Z2895⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4140 u32 32) u96 96),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u57 Z1242 57),Z5027,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),Z5871,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7010,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u77 Z651 77),(R (R (R Z4451 u32 32) u96 96) u115 115),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1469,Z5267,Z1469,Z1469⟩,⟨Z2414,Z6302,Z2414,Z2414⟩,⟨Z3418,Z7195,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3718,Z7520,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z4743 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1816 u115 115),Z5582,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u117 Z2752 117),(R Z6674 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3885,Z7801,(R Z276 u78 78)⟩,⟨Z1130,(R Z4875 u78 78),Z1130,Z1130⟩,⟨Z1978,(R (R Z5693 u114 114) u115 115),Z1978,Z1978⟩,⟨(R u57 Z2920 57),Z6886,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,(R (R Z4203 u32 32) u96 96),Z493,Z493⟩,⟨Z1299,(R (R Z5115 u32 32) u96 96),Z1299,Z1299⟩,⟨(R Z2161 u46 46),(R Z6014 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3183 u46 46),Z7048,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z723,(R Z4490 u114 114),Z723,Z723⟩,⟨Z1509,(R Z5302 u114 114),Z1509,Z1509⟩,⟨(R u112 Z2495 112),Z6370,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3475,Z7252,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3775,(R Z7649 u111 111),(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),(R Z4791 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),(R (R (R Z5603 u32 32) u96 96) u115 115),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2789 117),Z6734,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z329,(R Z4046 u78 78),Z7825,Z329⟩,⟨Z1167,(R (R Z4924 u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z2024 u111 111),(R (R Z5738 u114 114) u115 115),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2939 121),Z6933,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4298,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1336,(R Z5179 u114 114),Z1336,Z1336⟩,⟨Z2235,Z6102,Z2235,Z2235⟩,⟨(R u128 Z3246 128),(R Z7091 u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z756 u111 111),Z4550,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1553,Z5362,Z1553,Z1553⟩,⟨Z2623,Z6430,Z2623,Z2623⟩,⟨Z3538,(R (R Z7287 u46 46) u111 111),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3826,(R Z7702 u111 111),(R u68 Z167 68)⟩,⟨Z1076,(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114),Z1076,Z1076⟩,⟨(R u117 Z1900 117),(R (R Z5624 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2847 117),Z6787,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4092,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1205,(R (R Z4987 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2059,(R Z5791 u115 115),Z2059,Z2059⟩,⟨(R u57 Z2956 57),Z6966,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4426 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1386 91),(R (R Z5243 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2316 u46 46),Z6162,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3355,Z7143,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),(R Z4604 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1603 u96 96),Z5413,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u60 Z2684 60),(R Z6518 u46 46),(R u60 Z2684 60),(R u60 Z2684 60)⟩,⟨Z3594,(R Z7441 u111 111),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3603,(R Z7449 u46 46),(R u1 Z8 1)⟩,⟨Z879,Z4618,Z879,Z879⟩,⟨(R u65 Z1698 65),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2717 u115 115) u124 124),Z6546,(R (R Z2717 u115 115) u124 124),(R (R Z2717 u115 115) u124 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3833,(R (R Z7727 u46 46) u111 111),(R u68 Z172 68)⟩,⟨Z1090,(R Z4838 u78 78),Z1090,Z1090⟩,⟨(R u117 Z1911 117),(R (R Z5631 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2869,Z6821,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z373 68),Z4106,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1215,(R Z4997 u115 115),Z1215,Z1215⟩,⟨Z2066,(R Z5807 u115 115),Z2066,Z2066⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z6979 u111 111),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u77 Z638 77),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R u91 Z1392 91),Z5250,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u77 Z2328 77),Z6202,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3376,(R Z7159 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3683,(R Z7480 u111 111),(R u65 Z27 65)⟩,⟨(R Z942 u27 27),(R Z4704 u115 115),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1765,Z5540,Z1765,Z1765⟩,⟨(R u117 Z2740 117),Z6622,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z237,Z3874,(R Z7772 u46 46),Z237⟩,⟨Z1119,(R (R Z4859 u78 78) u106 106),Z1119,Z1119⟩,⟨Z1965,(R (R Z5666 u106 106) u114 114),Z1965,Z1965⟩,⟨(R u128 Z2900 128),(R Z6853 u111 111),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z440,Z4154,Z440,Z440⟩,⟨(R u121 Z1270 121),(R Z5043 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z5974,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7019 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R Z4461 u32 32) u96 96),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R u77 Z1476 77),(R Z5276 u106 106),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2419,Z6326,Z2419,Z2419⟩,⟨Z3427,Z7202,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3729,(R Z7562 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4762 u78 78) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),(R (R Z5589 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2757 53),(R Z6694 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z301,(R Z3986 u78 78),(R Z7809 u111 111),Z301⟩,⟨Z1140,(R (R Z4890 u78 78) u114 114),Z1140,Z1140⟩,⟨Z1988,(R Z5708 u106 106),Z1988,Z1988⟩,⟨(R u57 Z2928 57),Z6905,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z523,Z4258,Z523,Z523⟩,⟨Z1311,(R (R (R Z5121 u32 32) u96 96) u114 114),Z1311,Z1311⟩,⟨Z2198,Z6042,Z2198,Z2198⟩,⟨(R u128 Z3199 128),Z7070,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z731 u13 13),Z4512,(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1520,(R (R Z5340 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z6386 u46 46),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3495,Z7263,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3783,Z7665,(R u4 Z155 4)⟩,⟨(R u53 Z1043 53),(R Z4798 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1863 68),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2810 53),Z6742,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4070 u32 32) u96 96),Z7835,(R u4 Z335 4)⟩,⟨Z1178,Z4948,Z1178,Z1178⟩,⟨(R Z2029 u111 111),Z5749,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2945 121),Z6938,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4370 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1368 91),Z5200,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2240 u111 111),Z6126,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),(R Z7124 u46 46),(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4566 u106 106) u114 114),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5376 u106 106) u114 114),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2666,Z6462,Z2666,Z2666⟩,⟨Z3548,Z7402,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,(R Z7457 u46 46),(R u1 Z13 1)⟩,⟨Z890,(R Z4630 u115 115),Z890,Z890⟩,⟨Z1712,(R (R (R Z5516 u32 32) u96 96) u115 115),Z1712,Z1712⟩,⟨(R u53 Z2724 53),Z6562,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3840,Z7743,(R u1 Z176 1)⟩,⟨Z1100,(R (R Z4843 u78 78) u114 114),Z1100,Z1100⟩,⟨Z1919,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1919,Z1919⟩,⟨(R Z2880 u64 64),(R Z6826 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z384,Z4115,Z384,Z384⟩,⟨(R Z1229 u96 96),(R Z5012 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2073 112),(R Z5828 u115 115),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3013 57),(R Z6997 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4436 u32 32) u96 96),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u60 Z1410 60),(R Z5258 u106 106),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R u112 Z2376 112),(R Z6218 u46 46),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3386,(R (R Z7167 u46 46) u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R Z7486 u111 111),(R u65 Z31 65)⟩,⟨Z970,Z4720,Z970,Z970⟩,⟨Z1788,Z5555,Z1788,Z1788⟩,⟨(R u117 Z2744 117),(R Z6642 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z250,Z3878,(R Z7783 u46 46),Z250⟩,⟨Z1123,(R (R Z4866 u78 78) u106 106),Z1123,Z1123⟩,⟨Z1971,(R Z5674 u114 114),Z1971,Z1971⟩,⟨Z2904,(R Z6870 u46 46),Z2904,Z2904⟩⟩,⟨⟨Z459,(R Z4171 u115 115),Z459,Z459⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5056,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2131 u106 106),Z5986,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7031 u46 46) u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z710,(R (R Z4465 u32 32) u96 96),Z710,Z710⟩,⟨(R u77 Z1487 77),(R Z5286 u114 114),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R Z2423 u48 48),(R Z6338 u111 111),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3456,(R Z7223 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3738,(R Z7584 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4775 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),(R (R Z5594 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),Z6721,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z306,(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7815 u111 111),Z306⟩,⟨Z1157,(R Z4899 u78 78),Z1157,Z1157⟩,⟨Z2003,(R Z5719 u114 114),Z2003,Z2003⟩,⟨(R u121 Z2932 121),Z6910,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4270,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1326,(R (R Z5126 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2213,Z6070,Z2213,Z2213⟩,⟨Z3231,Z7076,Z3231,Z3231⟩⟩,⟨⟨Z736,Z4522,Z736,Z736⟩,⟨Z1533,(R (R Z5344 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6406,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3503,Z7272,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,(R Z7678 u46 46),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R Z4822 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1874 53),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),Z6755,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4076,(R Z7844 u46 46),(R u4 Z345 4)⟩,⟨Z1182,(R (R Z4979 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2036,(R Z5760 u106 106),Z2036,Z2036⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z6943 u111 111),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u68 Z574 68),Z4386,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1373 91),(R (R Z5235 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u60 Z2256 60),Z6142,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3331,(R Z7133 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u112 Z793 112),(R Z4586 u106 106),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1593,Z5386,Z1593,Z1593⟩,⟨(R u60 Z2671 60),Z6486,(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3581,Z7425,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7464 u46 46),(R u1 Z18 1)⟩,⟨(R Z913 u114 114),Z4646,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1729,Z5521,Z1729,Z1729⟩,⟨(R u53 Z2729 53),Z6582,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3859,(R Z7750 u46 46),(R u65 Z207 65)⟩,⟨Z1107,(R (R Z4849 u78 78) u106 106),Z1107,Z1107⟩,⟨(R Z1948 u46 46),(R (R Z5648 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2892,Z6842,Z2892,Z2892⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4126,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1233 u96 96),(R Z5020 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2086 57),(R Z5858 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u60 Z3062 60),(R Z7005 u46 46),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R (R Z4446 u32 32) u96 96) u114 114),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5263 u115 115),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6226,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3413,Z7191,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z7510,Z35⟩,⟨(R u4 Z980 4),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,Z5565,Z1813,Z1813⟩,⟨(R u117 Z2749 117),(R Z6662 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z264,Z3882,(R Z7792 u46 46),Z264⟩,⟨Z1127,(R (R Z4871 u78 78) u115 115),Z1127,Z1127⟩,⟨Z1975,(R Z5682 u115 115),Z1975,Z1975⟩,⟨(R u57 Z2916 57),(R (R Z6878 u46 46) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4187,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1290,(R (R Z5102 u32 32) u96 96),Z1290,Z1290⟩,⟨(R Z2157 u46 46),Z6002,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3180 u64 64),Z7040,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z714,Z4470,Z714,Z714⟩,⟨Z1506,(R (R Z5298 u114 114) u115 115),Z1506,Z1506⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6358,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3471,(R Z7244 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3756,(R Z7639 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4787 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R (R Z5599 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2783 117),Z6726,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z323,(R (R Z4026 u78 78) u114 114),Z7821,Z323⟩,⟨Z1163,Z4912,Z1163,Z1163⟩,⟨Z2010,(R Z5726 u114 114),Z2010,Z2010⟩,⟨(R u121 Z2936 121),(R Z6914 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z541,(R Z4290 u114 114),Z541,Z541⟩,⟨Z1331,Z5163,Z1331,Z1331⟩,⟨Z2223,(R Z6086 u46 46),Z2223,Z2223⟩,⟨(R Z3235 u64 64),Z7080,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u77 Z743 77),Z4538,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5350 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2581,Z6422,Z2581,Z2581⟩,⟨Z3530,(R Z7280 u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3808,(R Z7685 u111 111),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),(R (R (R Z5620 u32 32) u96 96) u115 115),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2835 117),Z6781,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4084 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1195,(R (R Z4983 u32 32) u96 96),Z1195,Z1195⟩,⟨(R Z2055 u48 48),(R (R Z5782 u106 106) u115 115),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2953 57),Z6961,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4422 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1381 91),(R (R Z5239 u32 32) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 Z2275 112),(R Z6154 u46 46),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3351,Z7139,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z823 1),(R Z4598 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u91 Z1597 91),(R Z5404 u114 114),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u60 Z2680 60),Z6509,(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3589,Z7434,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,Z7474,(R u65 Z23 65)⟩,⟨Z917,(R Z4690 u114 114),Z917,Z917⟩,⟨(R Z1761 u114 114),(R Z5532 u106 106),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2736 53),Z6606,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3863,(R Z7759 u46 46),(R u65 Z214 65)⟩,⟨Z1114,(R (R Z4854 u78 78) u115 115),Z1114,Z1114⟩,⟨Z1959,Z5654,Z1959,Z1959⟩,⟨(R u128 Z2896 128),Z6846,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4142,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),Z5028,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2095 57),Z5954,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7012 u46 46),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4453 u32 32) u96 96),Z663,Z663⟩,⟨(R Z1470 u13 13),(R Z5268 u106 106),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2415,Z6306,Z2415,Z2415⟩,⟨Z3420,Z7197,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3719,(R Z7527 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R Z4749 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1817 u115 115),Z5583,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2753,(R Z6678 u111 111),Z2753,Z2753⟩⟩,⟨⟨Z277,Z3886,Z7803,Z277⟩,⟨Z1132,(R (R Z4877 u78 78) u114 114),Z1132,Z1132⟩,⟨Z1982,(R Z5694 u114 114),Z1982,Z1982⟩,⟨(R u57 Z2921 57),Z6892,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4204 u32 32) u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1300,(R (R Z5116 u32 32) u96 96),Z1300,Z1300⟩,⟨(R Z2162 u46 46),(R Z6018 u111 111),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7049 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z724,(R Z4491 u114 114),Z724,Z724⟩,⟨Z1510,(R Z5303 u115 115),Z1510,Z1510⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6374,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3488,(R Z7253 u46 46),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3776,(R Z7656 u46 46),(R u4 Z146 4)⟩,⟨(R u53 Z1036 53),(R (R Z4793 u78 78) u114 114),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1857 68),(R (R Z5604 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2806,Z6736,Z2806,Z2806⟩⟩,⟨⟨Z330,(R Z4047 u78 78),(R (R Z7827 u46 46) u111 111),Z330⟩,⟨Z1172,(R Z4932 u115 115),Z1172,Z1172⟩,⟨(R Z2025 u111 111),(R Z5739 u114 114),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2940 121),Z6934,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4309,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1337,(R Z5183 u115 115),Z1337,Z1337⟩,⟨(R Z2236 u111 111),Z6110,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3263 u111 111),Z7108,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z758,Z4552,Z758,Z758⟩,⟨Z1567,Z5364,Z1567,Z1567⟩,⟨Z2634,(R Z6434 u46 46),Z2634,Z2634⟩,⟨Z3540,(R Z7288 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3827,Z7703,(R u68 Z168 68)⟩,⟨Z1077,(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),Z1077,Z1077⟩,⟨(R u117 Z1903 117),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2848 117),(R Z6789 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4098 u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1206 u32 32),(R (R Z4989 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u112 Z2061 112),Z5794,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2979 121),(R Z6967 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4428 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1388 91),(R (R Z5245 u32 32) u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2318 u13 13) u46 46),Z6174,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3357,(R Z7148 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),Z4606,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5414,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2713 u114 114) u115 115) u124 124),(R Z6522 u111 111),(R (R (R Z2713 u114 114) u115 115) u124 124),(R (R (R Z2713 u114 114) u115 115) u124 124)⟩,⟨Z3595,Z7444,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33797 ok33797)
