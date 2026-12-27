import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s21518 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 113261777895476) (lf 155659) (lf 155659)) (node (lf 34637770711055) (lf 103363488415756) (lf 34637770711055) (lf 34637770711055)) (lf 122610110882003) (lf 8523800663)) (node (node (lf 14027071633) (lf 119860592590926) (lf 14027071633) (lf 14027071633)) (node (lf 11585104751532957843482) (lf 828750296124751892) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 122610245099727) (lf 140204310257855)) (node (node (lf 52229017165847) (lf 124807857881108) (lf 52229017165847) (lf 52229017165847)) (node (lf 56630687948871) (lf 999887084514967578) (lf 56630687948871) (lf 56630687948871)) (lf 909421) (lf 3457327)) (node (node (lf 127005338427555) (lf 1022421580829409328) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898132676) (lf 1153030368069730352) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17248919785) (lf 3539315))) (node (node (node (lf 1188989886728962064) (lf 125356405981236) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1071961176664260774) (lf 855787292689154060) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1549287205854838808) (lf 136905775456473)) (node (node (lf 1252017190694215698) (lf 9372081016405773746266) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12685058221) (lf 17181409300) (lf 12685058221) (lf 12685058221)) (lf 843875) (lf 3260681)) (node (node (lf 105014166282391) (lf 124806381305882) (lf 105014166282391) (lf 105014166282391)) (node (lf 4899528773) (lf 846777895753285664) (lf 4899528773) (lf 4899528773)) (lf 1941675) (lf 3522881)) (node (node (lf 7046897705) (lf 1022439173552586808) (lf 7046897705) (lf 7046897705)) (node (lf 1071971074416656582) (lf 8191345261806441168952) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 974965) (lf 3383707))) (node (node (node (lf 1207006482650996746) (lf 126458199326806) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12550824099) (lf 140747554865166) (lf 12550824099) (lf 12550824099)) (lf 104576584816600607743361050) (lf 9187586568371679461560)) (node (node (lf 5972893717) (lf 1022418279878557708) (lf 5972893717) (lf 5972893717)) (node (lf 140200551866527) (lf 7010483406417541988374) (lf 140200551866527) (lf 140200551866527)) (lf 57731273252903) (lf 3277077)) (node (node (lf 2617548835) (lf 1022421579755667488) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 855787294299766820) (lf 15638012101) (lf 15638012101)) (lf 7315497005) (lf 3244369)) (node (node (lf 11745468587) (lf 1022431477373730878) (lf 11745468587) (lf 11745468587)) (node (lf 941365585509941392) (lf 1153042464039993412) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056439) (lf 102265185058846))) (node (node (node (lf 9961593105864873598986) (lf 112162668904506) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1098981675319574692) (lf 936845484885409806) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 14832853197) (lf 1711436586065690716)) (node (node (lf 12684894349) (lf 124806918242318) (lf 12684894349) (lf 12684894349)) (node (lf 13624713411) (lf 1153022669743390742) (lf 13624713411) (lf 13624713411)) (lf 13282196222757233557544) (lf 3244321)) (node (node (lf 125906229436579) (lf 1022431475628900388) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698504331) (lf 999902482510102566) (lf 14698504331) (lf 14698504331)) (lf 1958119) (lf 3457381)) (node (node (lf 103915728511141) (lf 1022435876628267088) (lf 103915728511141) (lf 103915728511141)) (lf 16443449541) (lf 8389566517) (lf 138550008840236)))) (node (node (node (node (lf 548883) (lf 126455917625396) (lf 548883) (lf 548883)) (node (lf 91277957943849737030778894) (lf 140746883760140) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 122610110881943) (lf 16712130775)) (node (node (lf 1812111379) (lf 8486529207877977800782) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559979) (lf 140748494503956) (lf 105016045559979) (lf 105016045559979)) (lf 122610245034143) (lf 9408965512754617893054)) (node (node (lf 17044242358287) (lf 127558583386132) (lf 17044242358287) (lf 17044242358287)) (node (lf 12027736550504854519879) (lf 855785088431357978) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 892971) (lf 3473717)) (node (node (lf 126455515512999) (lf 1022435874480783408) (lf 126455515512999) (lf 126455515512999)) (node (lf 1695823) (lf 1153042462697816112) (lf 1695823) (lf 1695823)) (lf 17248919729) (lf 3424633))) (node (node (node (lf 1384601) (lf 1523770) (lf 1384601) (lf 1384601)) (node (lf 11879702701) (lf 8191237151226128269324) (lf 11879702701) (lf 11879702701)) (lf 16711885015) (lf 141303956283609)) (node (node (lf 118208171532435) (lf 138553901154406) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 999913472794427412) (lf 1564735) (lf 1564735)) (lf 1859747) (lf 3244301)) (node (node (lf 104464343359638) (lf 124807857881114) (lf 104464343359638) (lf 104464343359638)) (node (lf 5436416069) (lf 140750106132512) (lf 5436416069) (lf 5436416069)) (lf 1958059) (lf 3260741)) (node (node (lf 15637749927) (lf 140754334187576) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 1044939579771912254) (lf 1712209) (lf 1712209)) (lf 974947) (lf 3506559))) (node (node (node (lf 13758472331) (lf 136354072559706) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 120952453283854) (lf 31339638464533) (lf 31339638464533)) (lf 122610245066955) (lf 1024123)) (node (node (lf 10805780631) (lf 1022425976460066828) (lf 10805780631) (lf 10805780631)) (node (lf 139650796044446) (lf 7010501420816051503126) (lf 139650796044446) (lf 139650796044446)) (lf 135805324288167) (lf 3211543)) (node (node (lf 11476983971) (lf 1022435873407041568) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 8191291207615796346916) (lf 1663051) (lf 1663051)) (lf 1941677) (lf 3211609)) (node (node (lf 11745452195) (lf 1022431477776384068) (lf 11745452195) (lf 11745452195)) (node (lf 1761491) (lf 1153049062720471132) (lf 1761491) (lf 1761491)) (lf 2056419) (lf 139648580960286))) (node (node (node (lf 3288473615) (lf 125356808634426) (lf 3288473615) (lf 3288473615)) (node (lf 8120639513) (lf 103366441500686) (lf 8120639513) (lf 8120639513)) (lf 52232909938767) (lf 9445872513900345131196)) (node (node (lf 12617777292) (lf 124808529051662) (lf 12617777292) (lf 12617777292)) (node (lf 1613893) (lf 1044938477710147606) (lf 1613893) (lf 1613893)) (lf 15638257865) (lf 3309861)) (node (node (lf 1026915284316102818) (lf 140754334023716) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 44535388872717) (lf 846777896827027504) (lf 44535388872717) (lf 44535388872717)) (lf 17114718439) (lf 3211625)) (node (node (lf 130304007577741) (lf 140754334384208) (lf 130304007577741) (lf 130304007577741)) (lf 134155184308434) (lf 2040053) (lf 1425454)))) (node (node (node (node (lf 1597579) (lf 102266661453876) (lf 1597579) (lf 1597579)) (node (lf 131403519221927) (lf 792710503452590092) (lf 131403519221927) (lf 131403519221927)) (lf 122609976631447) (lf 2039929)) (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (node (lf 1126004373065261234) (lf 999895880608120852) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 140202699579551) (lf 141304291885304)) (node (node (lf 52228882915343) (lf 1022405086409916438) (lf 52228882915343) (lf 52228882915343)) (node (lf 127007486173379) (lf 891817184522125338) (lf 127007486173379) (lf 127007486173379)) (lf 811083) (lf 3391803)) (node (node (lf 3288670247) (lf 140754334122032) (lf 3288670247) (lf 3288670247)) (node (lf 52232104501263) (lf 999902483718062136) (lf 52232104501263) (lf 52232104501263)) (lf 15638077617) (lf 3375485))) (node (node (node (lf 1006739467) (lf 136353133035596) (lf 1006739467) (lf 1006739467)) (node (lf 11879686289) (lf 104457765552142) (lf 11879686289) (lf 11879686289)) (lf 16711885001) (lf 136905641107641)) (node (node (lf 117658348617879) (lf 124803965108236) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228243487) (lf 792716001010728982) (lf 4228243487) (lf 4228243487)) (lf 107598678076773038304280612) (lf 3211535)) (node (node (lf 122058542669974) (lf 127558583386138) (lf 122058542669974) (lf 122058542669974)) (node (lf 7047094345) (lf 8560181050895361425440) (lf 7047094345) (lf 7047094345)) (lf 2056363) (lf 3227975)) (node (node (lf 12416589993) (lf 124808529936464) (lf 12416589993) (lf 12416589993)) (node (lf 1513254010252492816) (lf 140751448539216) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 811059) (lf 6641611579735509680158))) (node (node (node (lf 13758734477) (lf 2031736) (lf 13758734477) (lf 13758734477)) (node (lf 103916265447603) (lf 828750296124751886) (lf 103916265447603) (lf 103916265447603)) (lf 1126020867820241098) (lf 2072827)) (node (node (lf 14563942553) (lf 140752723214348) (lf 14563942553) (lf 14563942553)) (node (lf 4228325409) (lf 7010510428015306260502) (lf 4228325409) (lf 4228325409)) (lf 9076843046387410583718) (lf 3162395)) (node (node (lf 55528894341157) (lf 140752723378208) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893214411) (lf 1153043561404153892) (lf 13893214411) (lf 13893214411)) (lf 16980484269) (lf 3391835)) (node (node (lf 12550758539) (lf 140752723673156) (lf 12550758539) (lf 12550758539)) (lf 14698602707) (lf 1859763) (lf 1409068))) (node (node (node (lf 5435957261) (lf 113263388508236) (lf 5435957261) (lf 5435957261)) (node (lf 101716906541208) (lf 17181409294) (lf 101716906541208) (lf 101716906541208)) (lf 52232909873183) (lf 14093884496544902529086)) (node (node (lf 120958896832652) (lf 124804636262420) (lf 120958896832652) (lf 120958896832652)) (node (lf 1459221259950293061) (lf 8560145016600784257046) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 16712016101) (lf 3260711)) (node (node (lf 1368103) (lf 1022424878693253158) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 1153022671488221232) (lf 121509793849485) (lf 121509793849485)) (lf 17114718383) (lf 3391851)) (node (node (lf 8707709976289488486564) (lf 140754334498910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1761367) (lf 2007269) (lf 7896134300734210031662)))) (node (node (node (node (lf 106663500726410) (lf 8486430114392524308532) (lf 106663500726410) (lf 106663500726410)) (node (lf 8781505959783715651750) (lf 8117360102938608271372) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076798002144061571222) (lf 13872496543863466033208)) (node (node (lf 1243022086067363858) (lf 125358956118106) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 103916399665325) (lf 104466221613076) (lf 103916399665325) (lf 103916399665325)) (lf 1144036915530088606) (lf 3383707)) (node (node (lf 52231030431767) (lf 1022431474689376278) (lf 52231030431767) (lf 52231030431767)) (node (lf 1035945575462789314) (lf 140752387293210) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1958125) (lf 3522875)) (node (node (lf 3825541157) (lf 1022424879901212728) (lf 3825541157) (lf 3825541157)) (node (lf 122609573945547) (lf 1153025970560024632) (lf 122609573945547) (lf 122609573945547)) (lf 1071986469257216176) (lf 3473789))) (node (node (node (lf 13624254603) (lf 1687630) (lf 13624254603) (lf 13624254603)) (node (lf 3557187603) (lf 103364159520782) (lf 3557187603) (lf 3557187603)) (lf 52233044189211) (lf 136904835801273)) (node (node (lf 3825410071) (lf 1022405085738827788) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705583) (lf 990874387567820822) (lf 69823216705583) (lf 69823216705583)) (lf 9003074085041039229124) (lf 3326223)) (node (node (lf 1297054836638023696) (lf 1022408385615937568) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14564270279) (lf 8560081973902582349860) (lf 14564270279) (lf 14564270279)) (lf 7315693645) (lf 3440975)) (node (node (lf 1400875) (lf 127558584074344) (lf 1400875) (lf 1400875)) (node (lf 14027448521) (lf 140752388063326) (lf 14027448521) (lf 14027448521)) (lf 2056437) (lf 9371756724247253647390))) (node (node (node (lf 9961448981879765196810) (lf 139653278580836) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 846777897163571364) (lf 140748226035726) (lf 846777897163571364) (lf 846777897163571364)) (lf 191321265094732) (lf 2072701)) (node (node (lf 10404224882845061103626) (lf 15233925134) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926021652512) (lf 8191147084731138834454) (lf 175926021652512) (lf 175926021652512)) (lf 66527500755017) (lf 3408159)) (node (node (lf 99517145063587) (lf 1022418281489170468) (lf 99517145063587) (lf 99517145063587)) (node (lf 13893198019) (lf 8117360117232259432486) (lf 13893198019) (lf 13893198019)) (lf 7449927727) (lf 3277151)) (node (node (lf 11068532859376786292748) (lf 1022439174492110918) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 14698569875) (lf 8389599349) (lf 117659287601196))) (node (node (node (lf 10805715085) (lf 138552156323916) (lf 10805715085) (lf 10805715085)) (node (lf 1116994424494424216) (lf 140752253059086) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 69825364418591) (lf 141304358953199)) (node (node (lf 34636831121435) (lf 124806381305876) (lf 34636831121435) (lf 34636831121435)) (node (lf 15369609413) (lf 8560280124589605617686) (lf 15369609413) (lf 15369609413)) (lf 136904835899561) (lf 3391789)) (node (node (lf 1324114368627277863) (lf 140752723427366) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 130306155323533) (lf 7305766433879904206896) (lf 130306155323533) (lf 130306155323533)) (lf 16040927409) (lf 3359091)) (node (node (lf 1433647) (lf 855760899175202828) (lf 1433647) (lf 1433647)) (lf 52232775720983) (lf 8523817079) (lf 125356003328046))))) (node (node (node (node (node (lf 286731) (lf 117659824472116) (lf 286731) (lf 286731)) (node (lf 61026049777679) (lf 855760899175251980) (lf 61026049777679) (lf 61026049777679)) (lf 119311441748167) (lf 7986798679)) (node (node (lf 14027202705) (lf 125358150811726) (lf 14027202705) (lf 14027202705)) (node (lf 11585104749883086422042) (lf 103365099159572) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 140202699612375) (lf 9445881521099734106334)) (node (node (lf 34636831121423) (lf 124808529051668) (lf 34636831121423) (lf 34636831121423)) (node (lf 12027664488512367419458) (lf 140748226035738) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 893027) (lf 3211569)) (node (node (lf 95668787273890) (lf 1022424879364341808) (lf 95668787273890) (lf 95668787273890)) (node (lf 8707800064226900869260) (lf 1153035865627951152) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906709713) (lf 3252619))) (node (node (node (lf 1253521) (lf 136351522422836) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 140750105968652) (lf 1450033) (lf 1450033)) (lf 12691900403601495359512) (lf 136905775456441)) (node (node (lf 10256777031044749778962) (lf 126459138850916) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16980091061) (lf 891817184522125332) (lf 16980091061) (lf 16980091061)) (lf 1876195) (lf 3326217)) (node (node (lf 122606352326807) (lf 124806918242330) (lf 122606352326807) (lf 122606352326807)) (node (lf 5436416071) (lf 7010591498306157215776) (lf 5436416071) (lf 5436416071)) (lf 1958115) (lf 3547567)) (node (node (lf 11342766245) (lf 1044959920468590648) (lf 11342766245) (lf 11342766245)) (node (lf 1071978771065200842) (lf 1153043562746331192) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 958563) (lf 3408255))) (node (node (node (lf 9887797121270329483274) (lf 136353804124246) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12550824083) (lf 87963077918734) (lf 12550824083) (lf 12550824083)) (lf 104576584825607806998102042) (lf 9445854497302006923448)) (node (node (lf 3825475609) (lf 124807187365900) (lf 3825475609) (lf 3825475609)) (node (lf 140200551768223) (lf 8191075027137100775446) (lf 140200551768223) (lf 140200551768223)) (lf 108203214782563847118798918) (lf 3293461)) (node (node (lf 11208532131) (lf 1022424878290599968) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 140750106165284) (lf 14564335817) (lf 14564335817)) (lf 1941733) (lf 3342673)) (node (node (lf 11611234467) (lf 1022439173955239998) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 8191345269503022563398) (lf 1728595) (lf 1728595)) (lf 2023651) (lf 113260301500446))) (node (node (node (lf 1187857) (lf 113262180548666) (lf 1187857) (lf 1187857)) (node (lf 1098981675520925860) (lf 990888681219162126) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1810637) (lf 14020088513050675347548)) (node (node (lf 14832377997) (lf 15235252238) (lf 14832377997) (lf 14832377997)) (node (lf 13624729795) (lf 855787293360242710) (lf 13624729795) (lf 13624729795)) (lf 15638257893) (lf 3277089)) (node (node (lf 99517413531813) (lf 1022435873675477028) (lf 99517413531813) (lf 99517413531813)) (node (lf 8043708269824413548682) (lf 140750106181670) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2089199) (lf 3359079)) (node (node (lf 97318390243469) (lf 1022439175163199568) (lf 97318390243469) (lf 97318390243469)) (lf 16443482309) (lf 7852564533) (lf 139649520484396)))) (node (node (node (node (lf 548899) (lf 136351522422836) (lf 548899) (lf 548899)) (node (lf 97318524510375) (lf 846759202713157644) (lf 97318524510375) (lf 97318524510375)) (lf 135804250415303) (lf 17114783975)) (node (node (lf 3422724115) (lf 9150611994532729618510) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648939) (lf 103365904564244) (lf 103916399648939) (lf 103916399648939)) (lf 140202699612319) (lf 17249067261)) (node (node (lf 34636696870935) (lf 17181728788) (lf 34636696870935) (lf 34636696870935)) (node (lf 127007486189767) (lf 140749836845082) (lf 127007486189767) (lf 127007486189767)) (lf 909411) (lf 3178809)) (node (node (lf 126455515504802) (lf 1022439173015715888) (lf 126455515504802) (lf 126455515504802)) (node (lf 52232238784583) (lf 1153043562209460272) (lf 52232238784583) (lf 52232238784583)) (lf 15906513073) (lf 3449251))) (node (node (node (lf 1646745) (lf 138550948364346) (lf 1646745) (lf 1646745)) (node (lf 11879702697) (lf 8191291194421656813580) (lf 11879702697) (lf 11879702697)) (lf 14564384921) (lf 141303956283577)) (node (node (lf 86871620378770) (lf 139653412798566) (lf 86871620378770) (lf 86871620378770)) (node (lf 4228341807) (lf 999920069864292372) (lf 4228341807) (lf 4228341807)) (lf 1876069) (lf 3260685)) (node (node (lf 122056529404054) (lf 124808529051674) (lf 122056529404054) (lf 122056529404054)) (node (lf 5973286981) (lf 8191210140623480274976) (lf 5973286981) (lf 5973286981)) (lf 1859787) (lf 3342661)) (node (node (lf 11879653541) (lf 124807321976894) (lf 11879653541) (lf 11879653541)) (node (lf 44535523156041) (lf 140750240579646) (lf 44535523156041) (lf 44535523156041)) (lf 974931) (lf 3539327))) (node (node (node (lf 112711552835723) (lf 139652607492186) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716797751741530148) (lf 122052099129358) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 9224371956933029675210) (lf 1040507)) (node (node (lf 12416393367) (lf 1022431474018287628) (lf 12416393367) (lf 12416393367)) (node (lf 1144019321196232862) (lf 8117306065240637866006) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 128108608413863) (lf 3227927)) (node (node (lf 12013854883) (lf 1022438072430329888) (lf 12013854883) (lf 12013854883)) (node (lf 5302231115) (lf 8191345250811324891172) (lf 5302231115) (lf 5302231115)) (lf 16980484325) (lf 3227993)) (node (node (lf 12550791339) (lf 1022435875822960708) (lf 12550791339) (lf 12550791339)) (lf 1794259) (lf 2056403) (lf 7527082324569524437036))) (node (node (node (lf 5435957263) (lf 126456320278586) (lf 5435957263) (lf 5435957263)) (node (lf 11511308765289616048152) (lf 855785088431357966) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 69825364451415) (lf 9335178535360133824700)) (node (node (lf 14765260940) (lf 124809468690446) (lf 14765260940) (lf 14765260940)) (node (lf 1459208065542299714) (lf 140750106050582) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 15638257833) (lf 3162407)) (node (node (lf 1026919682362613922) (lf 1022413883576811558) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 51132727140365) (lf 7010591507102250238000) (lf 51132727140365) (lf 51132727140365)) (lf 16040911055) (lf 3228009)) (node (node (lf 103915460010125) (lf 1044959922616074328) (lf 103915460010125) (lf 103915460010125)) (lf 134154915823812) (lf 16712114357) (lf 102266258800686)))) (node (node (node (node (lf 1335443) (lf 112162266251316) (lf 1335443) (lf 1335443)) (node (lf 131404458762415) (lf 7674566187574735667212) (lf 131404458762415) (lf 131404458762415)) (lf 122609976533143) (lf 66527500640313)) (node (node (lf 14161207443) (lf 125358687682646) (lf 14161207443) (lf 14161207443)) (node (lf 1126004373065261226) (lf 140749299908628) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 140202699514015) (lf 3416479)) (node (node (lf 52231030431771) (lf 124807187447830) (lf 52231030431771) (lf 52231030431771)) (node (lf 127008023109831) (lf 999903577189629978) (lf 127008023109831) (lf 127008023109831)) (lf 811051) (lf 3440955)) (node (node (lf 3825541159) (lf 103366441852984) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 1044938479991849016) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17248690353) (lf 3391869))) (node (node (node (lf 1812045835) (lf 139651667968076) (lf 1812045835) (lf 1812045835)) (node (lf 797232803100295312) (lf 82465117093902) (lf 797232803100295312) (lf 797232803100295312)) (lf 16711884953) (lf 141303956185305)) (node (node (lf 117658348609682) (lf 124803965157388) (lf 117658348609682) (lf 117658348609682)) (node (lf 8523341871) (lf 828744798566563862) (lf 8523341871) (lf 8523341871)) (lf 107598678076771388835266596) (lf 3244303)) (node (node (lf 1318945) (lf 17181728794) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 1153043561135718432) (lf 7047159881) (lf 7047159881)) (lf 1663147) (lf 3260743)) (node (node (lf 15637815465) (lf 124809066807384) (lf 15637815465) (lf 15637815465)) (node (lf 1513254010118275088) (lf 140751985410136) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 679987) (lf 98966650126366))) (node (node (node (lf 918828891648401546) (lf 2064508) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101716973740197) (lf 855771894291628046) (lf 101716973740197) (lf 101716973740197)) (lf 1126021967331868874) (lf 2089211)) (node (node (lf 14564139161) (lf 140754333827084) (lf 14564139161) (lf 14564139161)) (node (lf 4228259873) (lf 846773497035620374) (lf 4228259873) (lf 4228259873)) (lf 9076870067985174806694) (lf 3195163)) (node (node (lf 10773132750418941878306) (lf 140754333990944) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 13758980291) (lf 6789194543922755797030) (lf 13758980291) (lf 13758980291)) (lf 15906480301) (lf 3490139)) (node (node (lf 1417261) (lf 140754334285892) (lf 1417261) (lf 1417261)) (lf 14430134467) (lf 1728691) (lf 102266124582956))) (node (node (node (lf 3288604689) (lf 119860458373196) (lf 3288604689) (lf 3288604689)) (node (lf 136351858458792) (lf 999903577189629966) (lf 136351858458792) (lf 136351858458792)) (lf 69825364451359) (lf 14093884496544902398014)) (node (node (lf 1302559) (lf 15233925140) (lf 1302559) (lf 1302559)) (node (lf 13758931139) (lf 1153025968278323222) (lf 13758931139) (lf 13758931139)) (lf 15638241481) (lf 3309863)) (node (node (lf 1324083581899038754) (lf 1022431475763118118) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 121510062301381) (lf 855787295105073200) (lf 121510062301381) (lf 121510062301381)) (lf 16040714415) (lf 3457387)) (node (node (lf 8707655931444491223180) (lf 140753059471464) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 52232775721043) (lf 16443547829) (lf 8486430111093989425198)))) (node (node (node (node (lf 335889) (lf 117659824472116) (lf 335889) (lf 335889)) (node (lf 1071953480082866342) (lf 1153018271025725452) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 9076770979996205891734) (lf 141303956300009)) (node (node (lf 151736094466066) (lf 126458467762266) (lf 151736094466066) (lf 151736094466066)) (node (lf 12685107381) (lf 107764756545556) (lf 12685107381) (lf 12685107381)) (lf 1144036915530023070) (lf 3178761)) (node (node (lf 52231030431759) (lf 124805307432986) (lf 52231030431759) (lf 52231030431759)) (node (lf 1035945575865450695) (lf 846773497706709024) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1941731) (lf 3350935)) (node (node (lf 7046766629) (lf 1022425979412856888) (lf 7046766629) (lf 7046766629)) (node (lf 122609573945543) (lf 1153030368606601272) (lf 122609573945543) (lf 122609573945543)) (lf 1153052362329948336) (lf 3506557))) (node (node (node (lf 111062084059275) (lf 136353267253326) (lf 111062084059275) (lf 111062084059275)) (node (lf 12550840499) (lf 855766396733407246) (lf 12550840499) (lf 12550840499)) (lf 104576584825608357357961290) (lf 9445854497302812360920)) (node (node (lf 5972893719) (lf 1022407284762116108) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705567) (lf 999881586956779542) (lf 69823216705567) (lf 69823216705567)) (lf 9003074085041039229092) (lf 3178773)) (node (node (lf 10805829785) (lf 1022413883174158368) (lf 10805829785) (lf 10805829785)) (node (lf 15638012103) (lf 1153018272636338212) (lf 15638012103) (lf 15638012103)) (lf 7315693613) (lf 3457359)) (node (node (lf 3154485291) (lf 17181728956) (lf 3154485291) (lf 3154485291)) (node (lf 14027448465) (lf 140753059151976) (lf 14027448465) (lf 14027448465)) (lf 2007267) (lf 1294366))) (node (node (node (lf 9961593097067841052682) (lf 136354877866086) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 9002857885867424759972) (lf 990882084149297166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832853197) (lf 14020088513050675347548)) (node (node (lf 10404368998033136959498) (lf 124805307432974) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1597507) (lf 1153018271696814102) (lf 1597507) (lf 1597507)) (lf 66527500738633) (lf 3490079)) (node (node (lf 125905424130211) (lf 124807187562532) (lf 125905424130211) (lf 125905424130211)) (node (lf 14698537163) (lf 8560081975002093977638) (lf 14698537163) (lf 14698537163)) (lf 8523735119) (lf 3318163)) (node (node (lf 97318390292645) (lf 1044959921408114758) (lf 97318390292645) (lf 97318390292645)) (lf 14564352197) (lf 8121131109) (lf 119858310889516))) (node (node (node (lf 11879456909) (lf 139651667968076) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 140752387293198) (lf 1531963) (lf 1531963)) (lf 69825364353055) (lf 141304358953183)) (node (node (lf 52229017165851) (lf 124806918242324) (lf 52229017165851) (lf 52229017165851)) (node (lf 1026932878649893058) (lf 1153043560464629782) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16712016073) (lf 3457325)) (node (node (lf 96218610196643) (lf 140754334040102) (lf 96218610196643) (lf 96218610196643)) (node (lf 121509793800333) (lf 8560145030894435418160) (lf 121509793800333) (lf 121509793800333)) (lf 17248936145) (lf 3391859)) (node (node (lf 34637904994343) (lf 936825693675831308) (lf 34637904994343) (lf 34637904994343)) (lf 48934106488855) (lf 8121147495) (lf 138550143057966))))) (node (node (node (node (node (lf 548875) (lf 119858847760436) (lf 548875) (lf 548875)) (node (lf 91277957943850287122169894) (lf 990868890009632780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 122610110881991) (lf 17114800375)) (node (node (lf 1204243) (lf 138552290541646) (lf 1204243) (lf 1204243)) (node (lf 94905178124557991190806554) (lf 855774093314916372) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 122610245099679) (lf 9445881521099734106302)) (node (node (lf 52229017165839) (lf 124809065988116) (lf 52229017165839) (lf 52229017165839)) (node (lf 12027736546106405347394) (lf 999895880608120858) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1007725) (lf 3375413)) (node (node (lf 1035923583082487970) (lf 1022425978875985968) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 8707854109071898132620) (lf 1153040263674527792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906709681) (lf 3375481))) (node (node (node (lf 1384593) (lf 139650057355316) (lf 1384593) (lf 1384593)) (node (lf 3288719405) (lf 7305766414088694906892) (lf 3288719405) (lf 3288719405)) (lf 1549304248486395928) (lf 136905775325369)) (node (node (lf 1252047977019793426) (lf 138553766936676) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 16980091053) (lf 936853181466918932) (lf 16980091053) (lf 16980091053)) (lf 1892579) (lf 3178765)) (node (node (lf 122608365609119) (lf 15235252250) (lf 122608365609119) (lf 122608365609119)) (node (lf 5973286983) (lf 1153022670414479392) (lf 5973286983) (lf 5973286983)) (lf 2056431) (lf 3195205)) (node (node (lf 11879653543) (lf 140749837197368) (lf 11879653543) (lf 11879653543)) (node (lf 1071978771065200838) (lf 882809993186279486) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 958547) (lf 3441023))) (node (node (node (lf 1207006484530069517) (lf 139652339056726) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 837768498751226002) (lf 101158828064782) (lf 837768498751226002) (lf 837768498751226002)) (lf 122610379350227) (lf 9445854496202495295672)) (node (node (lf 5972959257) (lf 1022421578413490188) (lf 5972959257) (lf 5972959257)) (node (lf 105015844126878) (lf 1153009475603660822) (lf 105015844126878) (lf 105015844126878)) (lf 108203214782563297027211302) (lf 3326229)) (node (node (lf 11476967587) (lf 1022425977802244128) (lf 11476967587) (lf 11476967587)) (node (lf 15638077641) (lf 7305766427282834440228) (lf 15638077641) (lf 15638077641)) (lf 2072813) (lf 3359063)) (node (node (lf 12550774955) (lf 140754334236734) (lf 12550774955) (lf 12550774955)) (node (lf 6107619411) (lf 8191345275000580702288) (lf 6107619411) (lf 6107619411)) (lf 2023635) (lf 117658348077086))) (node (node (node (lf 1140973581) (lf 117660227125306) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 999895880608120846) (lf 1515577) (lf 1515577)) (lf 2072797) (lf 141304224522429)) (node (node (lf 14832607393) (lf 124807723646990) (lf 14832607393) (lf 14832607393)) (node (lf 14161600707) (lf 882808891124514838) (lf 14161600707) (lf 14161600707)) (lf 128108608659625) (lf 3195173)) (node (node (lf 125906229502117) (lf 1044959919126413348) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 8191345251910836518950) (lf 1679437) (lf 1679437)) (lf 1958095) (lf 3408231)) (node (node (lf 130304007577765) (lf 1044959922079203408) (lf 130304007577765) (lf 130304007577765)) (lf 1098999269854691524) (lf 16980582645) (lf 98967723868206)))) (node (node (node (node (lf 1204363) (lf 138550545711156) (lf 1204363) (lf 1204363)) (node (lf 105015240155307) (lf 7010438364923710062604) (lf 105015240155307) (lf 105015240155307)) (lf 119311441649815) (lf 17114783959)) (node (node (lf 5570207763) (lf 9150621001731984375886) (lf 5570207763) (lf 5570207763)) (node (lf 105015911276715) (lf 855780690384781332) (lf 105015911276715) (lf 105015911276715)) (lf 140202699579599) (lf 17249067257)) (node (node (lf 52228882915351) (lf 17181925396) (lf 52228882915351) (lf 52228882915351)) (node (lf 127008023060679) (lf 122058407919642) (lf 127008023060679) (lf 127008023060679)) (lf 909387) (lf 3277113)) (node (node (lf 1384489) (lf 1044959919931719728) (lf 1384489) (lf 1384489)) (node (lf 44535523106831) (lf 1153049059767681072) (lf 44535523106831) (lf 44535523106831)) (lf 17248886993) (lf 3187075))) (node (node (node (lf 1646761) (lf 113263388508236) (lf 1646761) (lf 1646761)) (node (lf 11879702673) (lf 8191345237617185357836) (lf 11879702673) (lf 11879702673)) (lf 136903762043081) (lf 136905641238745)) (node (node (lf 963857191877664914) (lf 139654889193596) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228341791) (lf 140752387293204) (lf 4228341791) (lf 4228341791)) (lf 57731139018789) (lf 3326221)) (node (node (lf 999903581619609750) (lf 124809065988122) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 7047028805) (lf 7305793446681575456800) (lf 7047028805) (lf 7047028805)) (lf 1859755) (lf 3162439)) (node (node (lf 12416524453) (lf 124807724630084) (lf 12416524453) (lf 12416524453)) (node (lf 44535523155985) (lf 140750643232836) (lf 44535523155985) (lf 44535523155985)) (lf 974899) (lf 6641602572536254922782))) (node (node (node (lf 11611021453) (lf 1867876) (lf 11611021453) (lf 11611021453)) (node (lf 11363716797751741530132) (lf 17180082190) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1126021967399051474) (lf 1007707)) (node (node (lf 14563877015) (lf 1022439170599796748) (lf 14563877015) (lf 14563877015)) (node (lf 139650795946142) (lf 1153011674626949142) (lf 139650795946142) (lf 139650795946142)) (lf 9076870068535266394310) (lf 3277079)) (node (node (lf 8338730055520019054755) (lf 1022439171941974048) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107537483) (lf 8560280132286187012132) (lf 6107537483) (lf 6107537483)) (lf 15906676941) (lf 3277145)) (node (node (lf 11745452171) (lf 1022439174357893188) (lf 11745452171) (lf 11745452171)) (lf 1728707) (lf 2056371) (lf 98967589650476))) (node (node (node (lf 2214731789) (lf 138550948364346) (lf 2214731789) (lf 2214731789)) (node (lf 136901614280873) (lf 140749836845070) (lf 136901614280873) (lf 136901614280873)) (lf 52232909938719) (lf 2089087)) (node (node (lf 14765490336) (lf 17181728782) (lf 14765490336) (lf 14765490336)) (node (lf 11953940561512800755778) (lf 7305766419586253045782) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 136904835915977) (lf 3211559)) (node (node (lf 1026919682631049378) (lf 1022418281623388198) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 51132458639373) (lf 8191183127821809025072) (lf 51132458639373) (lf 51132458639373)) (lf 16040911023) (lf 3260777)) (node (node (lf 130303739076749) (lf 140754334449752) (lf 130303739076749) (lf 130303739076749)) (lf 134155184259268) (lf 16980549861) (lf 9371783754641110941742)))) (node (node (node (node (lf 1597587) (lf 8412634130898297126964) (lf 1597587) (lf 1597587)) (node (lf 105015105904807) (lf 8191093036038052151308) (lf 105015105904807) (lf 105015105904807)) (lf 135804653068439) (lf 13872496543863466164312)) (node (node (lf 115460667523219) (lf 138552827412566) (lf 115460667523219) (lf 115460667523219)) (node (lf 1126003273486450858) (lf 855785088431357972) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1144036915530088654) (lf 3514795)) (node (node (lf 34636696838159) (lf 1022424877619511318) (lf 34636696838159) (lf 34636696838159)) (node (lf 963883583378350274) (lf 1044939574134423578) (lf 963883583378350274) (lf 963883583378350274)) (lf 614443) (lf 3473723)) (node (node (lf 7046766631) (lf 124807187726392) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644899552838074382) (lf 140750106329144) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1153052362330144976) (lf 3416479))) (node (node (node (lf 1812062219) (lf 117661569302606) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 720658405899026446) (lf 1466419) (lf 1466419)) (lf 1117012018962432152) (lf 141303956185273)) (node (node (lf 1677910037) (lf 1022399588180606988) (lf 1677910037) (lf 1677910037)) (node (lf 8523341855) (lf 855766396733440022) (lf 8523341855) (lf 8523341855)) (lf 134705812644005) (lf 3260687)) (node (node (lf 2214846489) (lf 17181925402) (lf 2214846489) (lf 2214846489)) (node (lf 13490512069) (lf 6789194542823244169252) (lf 13490512069) (lf 13490512069)) (lf 9224444023323630321834) (lf 3342663)) (node (node (lf 15637881001) (lf 124809335242844) (lf 15637881001) (lf 15637881001)) (node (lf 14027448525) (lf 999920076172542044) (lf 14027448525) (lf 14027448525)) (lf 111830139851395718072385586) (lf 6862999530218191224862))) (node (node (node (lf 25840603766799) (lf 2080894) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915996995749) (lf 936836688792256526) (lf 103915996995749) (lf 103915996995749)) (lf 1810525) (lf 2056411)) (node (node (lf 50029859659795) (lf 15233875982) (lf 50029859659795) (lf 50029859659795)) (node (lf 3825606689) (lf 7010555464011580047382) (lf 3825606689) (lf 3825606689)) (lf 1908841) (lf 3244315)) (node (node (lf 10773348923201055662114) (lf 1022408385884373028) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 14698520779) (lf 846773498109362214) (lf 14698520779) (lf 14698520779)) (lf 8523735143) (lf 3539291)) (node (node (lf 26941055082509) (lf 1022431477910601798) (lf 26941055082509) (lf 26941055082509)) (lf 14430134419) (lf 9224480056518695862450) (lf 112161729380396))) (node (node (node (lf 5436088337) (lf 125358016593996) (lf 5436088337) (lf 5436088337)) (node (lf 136351858458776) (lf 140750239547406) (lf 136351858458776) (lf 136351858458776)) (lf 69825364418639) (lf 14093884496544365527102)) (node (node (lf 18144022454295) (lf 124805307432980) (lf 18144022454295) (lf 18144022454295)) (node (lf 15369543875) (lf 8117450180428713984022) (lf 15369543875) (lf 15369543875)) (lf 15638241449) (lf 3326247)) (node (node (lf 10847144907794660253730) (lf 1022435873809694758) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 114912724033677) (lf 999902483181191216) (lf 114912724033677) (lf 114912724033677)) (lf 17248936169) (lf 3285391)) (node (node (lf 8707709976289488486540) (lf 720652908340822028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 52232775721031) (lf 2007221) (lf 117659421818926)))) (node (node (node (node (lf 598033) (lf 9150548929844295155764) (lf 598033) (lf 598033)) (node (lf 1071961176731410602) (lf 7010591487311040937996) (lf 1071961176731410602) (lf 1071961176731410602)) (lf 9076798001593970114710) (lf 141303956299993)) (node (node (lf 151736094490645) (lf 138553095848026) (lf 151736094490645) (lf 151736094490645)) (node (lf 12685107373) (lf 114361826410516) (lf 12685107373) (lf 12685107373)) (lf 1144036915261587614) (lf 3211529)) (node (node (lf 86441664369572614550798350) (lf 124805575901210) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1035945575865442498) (lf 7674638256163890004000) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 2056429) (lf 3375425)) (node (node (lf 3825606697) (lf 1022431476971077688) (lf 3825606697) (lf 3825606697)) (node (lf 8781650092566125297862) (lf 8191291218610912624696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1153052362061512880) (lf 3539325))) (node (node (node (lf 1155085) (lf 119861129461846) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 990874387567788046) (lf 12148170915) (lf 12148170915)) (lf 104576584825608357357961242) (lf 9445854497302812360888)) (node (node (lf 2214797333) (lf 1022408384273760268) (lf 2214797333) (lf 2214797333)) (node (lf 105015911243935) (lf 140747554897942) (lf 105015911243935) (lf 105015911243935)) (lf 9003074083391570215076) (lf 3195157)) (node (node (lf 10805829777) (lf 1022418281220735008) (lf 10805829777) (lf 10805829777)) (node (lf 14027399365) (lf 7010591500505180471332) (lf 14027399365) (lf 14027399365)) (lf 8389501005) (lf 3178833)) (node (node (lf 3959791659) (lf 17181925564) (lf 3959791659) (lf 3959791659)) (node (lf 14027432137) (lf 8191291225207982391364) (lf 14027432137) (lf 14027432137)) (lf 2007251) (lf 136350046027806))) (node (node (node (lf 9961593105863934074890) (lf 139654620758136) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1098981675520925874) (lf 103365233393678) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 16980353243) (lf 1711436586065756268)) (node (node (lf 10404369013426501148690) (lf 124805575901198) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4765294659) (lf 846777895082197014) (lf 4765294659) (lf 4765294659)) (lf 13282128667113555558440) (lf 3178785)) (node (node (lf 99517413499043) (lf 1022424878559035428) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893197963) (lf 1153018272770555942) (lf 13893197963) (lf 13893197963)) (lf 8523735087) (lf 3514795)) (node (node (lf 97318390292621) (lf 140752723689542) (lf 97318390292621) (lf 97318390292621)) (lf 14832787653) (lf 8121131061) (lf 125355869110316))) (node (node (node (lf 14026940557) (lf 9150611993433217990732) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957909034) (lf 720658405899026452) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 12913148743045081579550) (lf 141304358953151)) (node (node (lf 18144022421519) (lf 15235252244) (lf 18144022421519) (lf 18144022421519)) (node (lf 1630279) (lf 828750296124751898) (lf 1630279) (lf 1630279)) (lf 16712016041) (lf 3522861)) (node (node (lf 127004935774371) (lf 1022418282294476848) (lf 127004935774371) (lf 127004935774371)) (node (lf 130305886822541) (lf 1153025970023153712) (lf 130305886822541) (lf 130305886822541)) (lf 17248936113) (lf 3424627)) (node (node (lf 26941189316623) (lf 990868890009583628) (lf 26941189316623) (lf 26941189316623)) (lf 52232641372183) (lf 8121147479) (lf 139649654702126))))) (node (node (node (node (node (lf 286739) (lf 1474612) (lf 286739) (lf 286739)) (node (lf 91277957943850287122169870) (lf 999876089398591500) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 135804653084887) (lf 16712130791)) (node (node (lf 1543675923) (lf 139651802185806) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559987) (lf 990882084149297172) (lf 105016045559987) (lf 105016045559987)) (lf 140202699612367) (lf 9445881521099733975230)) (node (node (lf 52231030448159) (lf 124809468690452) (lf 52231030448159) (lf 52231030448159)) (node (lf 12027736550504451858498) (lf 140749299908634) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 893003) (lf 3424565)) (node (node (lf 126455112851618) (lf 1022431476434206768) (lf 126455112851618) (lf 126455112851618)) (node (lf 8707854107422429315212) (lf 8191345257408394657840) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17248919761) (lf 3408249))) (node (node (node (lf 1646737) (lf 119859250413626) (lf 1646737) (lf 1646737)) (node (lf 11215841098488869093392) (lf 8560145011103226118156) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14564384969) (lf 141303956283625)) (node (node (lf 1252047977422454807) (lf 139653278580836) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1135011022429913260) (lf 140750239547412) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1859779) (lf 3195149)) (node (node (lf 122608365592727) (lf 124807723647002) (lf 122608365592727) (lf 122608365592727)) (node (lf 7047028807) (lf 855787294031331360) (lf 7047028807) (lf 7047028807)) (lf 1958091) (lf 3227973)) (node (node (lf 12416524455) (lf 140752723574840) (lf 12416524455) (lf 12416524455)) (node (lf 1071978770998051014) (lf 891817192441036862) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 958515) (lf 3473791))) (node (node (node (lf 11610988683) (lf 1785946) (lf 11610988683) (lf 11610988683)) (node (lf 1482805) (lf 104457765601294) (lf 1482805) (lf 1482805)) (lf 122610379350219) (lf 2056315)) (node (node (lf 5973155865) (lf 1022424876948422668) (lf 5973155865) (lf 5973155865)) (node (lf 139650796044462) (lf 846766899965755414) (lf 139650796044462) (lf 139650796044462)) (lf 131407277777063) (lf 3162391)) (node (node (lf 12013838499) (lf 1022431475360464928) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 8117459195324550135844) (lf 15638143177) (lf 15638143177)) (lf 1941709) (lf 3424599)) (node (node (lf 11611234443) (lf 1022425980218163268) (lf 11611234443) (lf 11611234443)) (node (lf 6107586579) (lf 8560289170271767347292) (lf 6107586579) (lf 6107586579)) (lf 2023603) (lf 119857371365406))) (node (node (node (lf 2214731791) (lf 119859250413626) (lf 2214731791) (lf 2214731791)) (node (lf 8120639541) (lf 140749299908622) (lf 8120639541) (lf 8120639541)) (lf 1826911) (lf 9445872513900345131228)) (node (node (lf 14832607373) (lf 124807857881102) (lf 14832607373) (lf 14832607373)) (node (lf 8338874188302428700867) (lf 999902481436360726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16712016103) (lf 3260709)) (node (node (lf 810742502202319010) (lf 140752723410980) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 51132727140421) (lf 1153042462026727462) (lf 51132727140421) (lf 51132727140421)) (lf 1958063) (lf 3457383)) (node (node (lf 103915728511117) (lf 140752723771472) (lf 103915728511117) (lf 103915728511117)) (lf 120960776290500) (lf 16712114405) (lf 119858445107246)))) (node (node (node (node (lf 1335435) (lf 139650057355316) (lf 1335435) (lf 1335435)) (node (lf 105015240155303) (lf 1153003977374351372) (lf 105015240155303) (lf 105015240155303)) (lf 135804250415255) (lf 16577781975)) (node (node (lf 1812127763) (lf 9298194954321929224270) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029098) (lf 990888681219162132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 122609976598687) (lf 17249050873)) (node (node (lf 34636696870927) (lf 124804636295190) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393151171) (lf 17181409306) (lf 118211393151171) (lf 118211393151171)) (lf 909355) (lf 3359035)) (node (node (lf 2751782949) (lf 140752723509296) (lf 2751782949) (lf 2751782949)) (node (lf 52232238784527) (lf 855787295641944120) (lf 52232238784527) (lf 52232238784527)) (lf 17248886961) (lf 3219847))) (node (node (node (lf 109962438312080) (lf 1671244) (lf 109962438312080) (lf 109962438312080)) (node (lf 11879686313) (lf 1153043559793541132) (lf 11879686313) (lf 11879686313)) (lf 136903762043033) (lf 136905641238713)) (node (node (lf 117657945956498) (lf 124805308178464) (lf 117657945956498) (lf 117657945956498)) (node (lf 8523341883) (lf 720658405899059222) (lf 8523341883) (lf 8523341883)) (lf 107598678076773038304280644) (lf 3162383)) (node (node (lf 122058542678175) (lf 124809468690458) (lf 122058542678175) (lf 122058542678175)) (node (lf 5973352521) (lf 8560172043696106668064) (lf 5973352521) (lf 5973352521)) (lf 2056395) (lf 3211591)) (node (node (lf 15637749925) (lf 124807858847814) (lf 15637749925) (lf 15637749925)) (node (lf 12396576851988690042896) (lf 140750777450566) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 811091) (lf 94568603549726))) (node (node (node (lf 13758505101) (lf 1884262) (lf 13758505101) (lf 13758505101)) (node (lf 11363716797751741415444) (lf 792721498568917006) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 1126021967399051466) (lf 1007675)) (node (node (lf 12416458905) (lf 1044959917515800588) (lf 12416458905) (lf 12416458905)) (node (lf 4228325425) (lf 846767999477399574) (lf 4228325425) (lf 4228325425)) (lf 9076870068535266394278) (lf 3293463)) (node (node (lf 1351717) (lf 1044959918857977888) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 1153042461892509732) (lf 6107553867) (lf 6107553867)) (lf 15906676909) (lf 3359067)) (node (node (lf 12550758563) (lf 1044959921273897028) (lf 12550758563) (lf 12550758563)) (lf 1728659) (lf 1859795) (lf 112161729380396))) (node (node (node (lf 3288473613) (lf 139650460008506) (lf 3288473613) (lf 3288473613)) (node (lf 136901614280857) (lf 122058407919630) (lf 136901614280857) (lf 136901614280857)) (lf 69825364451407) (lf 14093884496544902529118)) (node (node (lf 14765490316) (lf 17181925390) (lf 14765490316) (lf 14765490316)) (node (lf 1459221259681833026) (lf 8191210135125922136086) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 136904835915945) (lf 3227943)) (node (node (lf 1026919682631073957) (lf 124807187578918) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 112713566560397) (lf 8560118009296671146032) (lf 112713566560397) (lf 112713566560397)) (lf 17114718415) (lf 3359083)) (node (node (lf 130304812884109) (lf 140754334482524) (lf 130304812884109) (lf 130304812884109)) (lf 134155184308420) (lf 2072821) (lf 112161863598126)))) (node (node (node (node (lf 1597603) (lf 113261777895476) (lf 1597603) (lf 1597603)) (node (lf 855780697969082534) (lf 846773496364531724) (lf 855780697969082534) (lf 855780697969082534)) (lf 9076798002144061571270) (lf 13872496543863466164280)) (node (node (lf 151734215417874) (lf 139652339056726) (lf 151734215417874) (lf 151734215417874)) (node (lf 1126004372998078634) (lf 140749836845076) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1004422578034032798) (lf 3547567)) (node (node (lf 52228882882575) (lf 1022425977131155478) (lf 52228882882575) (lf 52228882882575)) (node (lf 1035941177416278210) (lf 999920069864292378) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 109412288176133264657432618) (lf 3506491)) (node (node (lf 3288670245) (lf 1022421581366280248) (lf 3288670245) (lf 3288670245)) (node (lf 114912858300615) (lf 8191210153817619808312) (lf 114912858300615) (lf 114912858300615)) (lf 1153052362330144944) (lf 3441021))) (node (node (node (lf 11476770955) (lf 119860592590926) (lf 11476770955) (lf 11476770955)) (node (lf 3959857203) (lf 828744798566531086) (lf 3959857203) (lf 3959857203)) (lf 1794139) (lf 141303956054201)) (node (node (lf 2214797335) (lf 124803965206540) (lf 2214797335) (lf 2214797335)) (node (lf 34638576082975) (lf 936831191234068502) (lf 34638576082975) (lf 34638576082975)) (lf 128108474179749) (lf 3293455)) (node (node (lf 2214846481) (lf 1022407286104293408) (lf 2214846481) (lf 2214846481)) (node (lf 14027399367) (lf 8117360116132747804708) (lf 14027399367) (lf 14027399367)) (lf 8389501029) (lf 3408207)) (node (node (lf 8560118009301034123428) (lf 124809469460574) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912858316945) (lf 140752253845596) (lf 114912858316945) (lf 114912858316945)) (lf 2023669) (lf 9297969747952281223198))) (node (node (node (lf 43433863667727) (lf 136354743648356) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447589) (lf 999887084514967566) (lf 103916265447589) (lf 103916265447589)) (lf 68725718605901) (lf 2056379)) (node (node (lf 50031738740763) (lf 124804636262414) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926021652528) (lf 8117360108436166410262) (lf 175926021652528) (lf 175926021652528)) (lf 66527500755045) (lf 3277083)) (node (node (lf 10773348927599102173218) (lf 1022413883442593828) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13758980235) (lf 7010555472807673069606) (lf 13758980235) (lf 13758980235)) (lf 7449927759) (lf 3195229)) (node (node (lf 11068532859376786292772) (lf 1022435875957178438) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 14698569923) (lf 2007157) (lf 113261241024556))) (node (node (node (lf 5436219409) (lf 126457528238156) (lf 5436219409) (lf 5436219409)) (node (lf 136351858360472) (lf 999920069864292366) (lf 136351858360472) (lf 136351858360472)) (lf 52232641437727) (lf 115457101795695841518534718)) (node (node (lf 18144022454287) (lf 124805710135316) (lf 18144022454287) (lf 18144022454287)) (node (lf 15369576645) (lf 8191345243114743496726) (lf 15369576645) (lf 15369576645)) (lf 136904835899593) (lf 3375405)) (node (node (lf 1324114368224616482) (lf 1044959919260631078) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 121510062301325) (lf 140750106263600) (lf 121510062301325) (lf 121510062301325)) (lf 16040927441) (lf 3482023)) (node (node (lf 8707709974640019669132) (lf 103363488366604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 65427317923927) (lf 2023543) (lf 119858445107246)))) (node (node (node (node (lf 598041) (lf 119858847760436) (lf 598041) (lf 598041)) (node (lf 1071961176731410598) (lf 8191183108030599725068) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1777753) (lf 141303956299961)) (node (node (lf 1237015) (lf 139652607492186) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 127555966140436) (lf 16980091067) (lf 16980091067)) (lf 827491) (lf 3227913)) (node (node (lf 86441664369572064459407374) (lf 124805710135322) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1646665) (lf 1153018272367902752) (lf 1646665) (lf 1646665)) (lf 1941707) (lf 3408193)) (node (node (lf 7046832169) (lf 1022435875017654328) (lf 7046832169) (lf 7046832169)) (node (lf 999913480378728646) (lf 1153040264211398712) (lf 999913480378728646) (lf 999913480378728646)) (lf 1153051262549885104) (lf 3359103))) (node (node (node (lf 1206988890464952330) (lf 1753174) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 12148170899) (lf 999881586956746766) (lf 12148170899) (lf 12148170899)) (lf 104576584825608357357895706) (lf 9445854497302812229816)) (node (node (lf 3825410069) (lf 1022413881831981068) (lf 3825410069) (lf 3825410069)) (node (lf 140200551866543) (lf 6789122477532624715798) (lf 140200551866543) (lf 140200551866543)) (lf 1892455) (lf 3227925)) (node (node (lf 88521290481808) (lf 124807187529760) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564270277) (lf 8560118002699601379364) (lf 14564270277) (lf 14564270277)) (lf 8389500973) (lf 3211601)) (node (node (lf 3959808043) (lf 1022424880303865918) (lf 3959808043) (lf 3959808043)) (node (lf 14027432081) (lf 8191345268403510935620) (lf 14027432081) (lf 14027432081)) (lf 2007219) (lf 8043618172535514284062))) (node (node (node (lf 9961593105864873607183) (lf 139654889193596) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 1098979476296319140) (lf 103365904564238) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1810651) (lf 1711436586065756252)) (node (node (lf 10404369013426501148682) (lf 124806381305870) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 13356277955) (lf 7010591492808599076886) (lf 13356277955) (lf 13356277955)) (lf 13282196222757367775272) (lf 3211553)) (node (node (lf 125905692565667) (lf 1022425978070679588) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698504387) (lf 8560118003799113007142) (lf 14698504387) (lf 14698504387)) (lf 7449731119) (lf 3424613)) (node (node (lf 103915460059277) (lf 140754334302278) (lf 103915460059277) (lf 103915460059277)) (lf 14832836805) (lf 8389566565) (lf 126455380754476))) (node (node (node (lf 11879587985) (lf 117661569302606) (lf 11879587985) (lf 11879587985)) (node (lf 11585104751532957909018) (lf 828744798566531092) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 12913288357382577569822) (lf 141304358756543)) (node (node (lf 34636831121431) (lf 124807723646996) (lf 34636831121431) (lf 34636831121431)) (node (lf 47834058006599) (lf 855771894291628058) (lf 47834058006599) (lf 47834058006599)) (lf 9150634525732254580904) (lf 3408175)) (node (node (lf 127005338443943) (lf 124807187660848) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306960629901) (lf 1153029268558086192) (lf 130306960629901) (lf 130306960629901)) (lf 16040730801) (lf 3473779)) (node (node (lf 34637904994319) (lf 140746883710988) (lf 34637904994319) (lf 34637904994319)) (lf 103367511432038939215151174) (lf 8523800679) (lf 112162266251316))))))
set_option maxRecDepth 524288 in
private def p21518 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b74662c78d0d5d330e3c186e090570abc4154cc1845a00ba65fc78f0d4d328e0688cb88e5b32ec2e085250b72165c2ca863d0e5a328a65dc5c10a4a16e427d8595068618ea4bdc081005d24d602681f48bd717ac4de472d8b8216e431d80d30c7917ae2e085b90e5a18fc4bd85eb01a2254a2f5c97b0b721704396863d09f613f42f588a512a624d4292859b197301fc0174cb5802e05a249ac935005d32be219863e92f717042dc872d0c7e10cc2dc85c10e5a18f43298657135213ec27e802f05aa0b444c88caf138925a624a89f0921b1b9434e472d996a139c27d85eb0cae243465c899119760a9c11481e112d2063c396897a997709bc12b8969031e25ec610822d0e5932e60c8819712f625a412b8262926b195432983bb077e220c453887518be2262486ccb50c7213ec2f58cb9121a254c0728cba921b264403989ed018a14942cd8cbb121a27b42e585b907d60dcc17d82df13be0c9449a8cbd80420224350c6a1012e1dd43604c37804230dc3a64cbb8b9616e41f44cb9996a18e42e585b91972039c1f44cb9996a164431c89ed13d218444698071065e24340608cb780421a843ba874d084932d62e085250b72165c2ca863b1967020c1a18cb181a606c401745eb8b92149432b85b909e217ac2cb84bb03c20a9a60cc653183132be11682c6995b2f5c16b45eb8b9217042f584f10c7a095c25d47198452159c10e43ef85021c6422143e787a20b9418a43d987ce16f41f743d79932114429a83d907ae071c0e1801897cb0a745f24cab8486090462b4c678ca615c463347198e321c8c3aa4ca98ca6182c2b486849883195422e8c4097db19442f78bec994f01fc09f47478f161d1a652c0d3194706c4041802e99431c8c38c47678eee1d9a64fc31309991e7e3cf870f0ce3192c33885ad04f9327660387908883193c15680d7193609fc28a844099370ab45ed4c438942310a64cc52b0b9e114264bc2f3003132560d8827899270ed41d04c91868200ba647c3550796116c2284bcf8cae2f3414a8bcf048232361218c5a853f0a7c32b84650a8a2f42368c78d0da1322e61b8020979b195c29981cf03a22f323b9c5470b29145e3b985169913158c3414c878ace0862642c60d0d05316632486010ce51e4e32b85d30482090c62c8452852f195c22685d3052d1a4e34987928d331a643c8865c9907072c29a4c8186a20e8a63fc5bf0ba60fa263ec55300a207d23a7c7a10e9d19d6325867498f7195c0e8829498f3156c33a4c778bde0fa263ac3cd079e0062639c65705821a22638c1b30465314e32b8c5298df0d741ac801898db3114635c64b0bfe155433844c589421312634c4a50ad60c4c30784d2989f0d446274c67857e1a12632c1a9034612ea631c4a509520612630c7710cdd1dbe34c876f0a2d2f7e25185bf17be303c0d484ba8ea7152459781f10452061234ac6950ea5317e29e845708de192c602865b0f221a643a7879f0e413016237834f0ab6192c2d085a50cde301421d4c5d8f2a1d4262dc36118b30d7c00c4c5786ae0d4c00c4c05980a1d4262ac4a709520062629c3d1090a114a628c60108ea19ba627c5531845313632586708a97128c2f6854b0975312e32b82969893072c15e821c988f01440f94c45987a1e7a13ac2750a2d310e18084c48cdf192c3374c418bde199a61fc74f187b1e843c847018eee1c0261dc7010eee1e9a61cc1830ada061a61bc7750d41131e16f83168423131c1088184986b00e41b7805284c7068c0a1816a84b309642df826298670694107818298631af4617c78f0dbd037e1e8844c81bb037c00080dc985b08ec14744018802101c2ea4c2b828605a2614c5f504b9309e171835106292cc61cc83c0965f06940d181f0965b2cb45988321165d2cb6193832d1659309619a83370701308e32b81c50a6930860d3802e983f07042a983550a69307600b831898370cec0174c198cae0b2260bc4a50ca6182c2ea4c1584ee09c42f582609827038413047038e061b963c786e4981f068c6074c11819e04fa607c143030d1cb60d28188887f1e34396443d8c9210f421f827f0e9e169c34c87910cc510f6324870f0e2e1a6434a87910ea610f421f85a50a0e198a08ec2b700ae0472220c5b3088130361a2802e9817140c33187910d321c3c3bc827d0a2616d2281c5030a1216d413e877d0f161c4a604c573074d301e3d0870e980b1a4c3d14bcb9796114a5f5c49f0bc614ec5f54c03894612e2600c6cb0f061aca5ffc14f0446075a0ecc22303b12ff632a835508a11c86325855b069e19bc2d5843a8d2f1a5c3904bfb867e18ea5fcc6610a1209f2240c65507a212041ad845297ef128c17c84bc97e3178429f865c97d3192c5fb47118c962fc434c879117d21c4434987a317ef19cc33a85a10a0219725f4c27f0b4e2fa25fac7a317e71e543884bf18c961c3c3cf827f0b5a19ca5f7c23704f92fb6232866697d705442594be98502142432e4be78c961d3c3a886990d261e443d1865b0a0219ba5f2c1c505252f8e325855d037619c43b8c5170f4609d63ca877084e709d4014827297c3176429e865c97bf09040c34bdd8bba099c30c4bdb8c9a035c1404bd9844a157415982d70ce22f5e38e8bd58f421e7a5e9c53f0cc12f462f7866a979f11442e98294979b11445e5c3d707b2006218ec2e30639) (ReplayFast.packedGroup 6 0x107c30a4d1d988a197268dc14702cd345611b8d149a330b7c18a445b88b60f2c17c83ec9a2f08f464b83ec9a2b1974689cc9d04fd34461e483e49a1f06a40c147278e4e0bc2686cc5d0875342e175871b00411d763ae878489ef118c1c044b989ee12e2684c1cb0441341e06580aa9a0b176c26b86169a07071414a4d0185360a5267fc1b104e1339e10e821f0392061a672c1cb051d32e66728b8a98170d6c1e5845297f302945ecc6c70ced2f4e22d844e979714f4331478b8a9a1e2a551c5d913db14f422b8795187e198a3d0c56f19091e561e284570f1f0d3421d478d869e10ea3c5c5f105f2300a142c1bf05090e7e293839e8f130b7c18c478389ae18523a5c6490e950f5e32a83d687df193c1f747818c92302a3bfc64917f11de62518ce68a0b19545e545038a0a140a3bbc64b17b112e625184b88e4311bc39047758caa2a8a3b6c64f13d91dae0d88cb88ec719245e9475f819609c2261c4a1098519ce32586728df31e5437c469d8f421a723aec7a10ec51d163d087448e531dd439446f18eea1bc2373c7750dcd1aae3ba86aa8eb71dd43b646b58eea1ad2399c7750e651cc63c1876a8e4f1e0c39346ef8f061bba365c7830d951afe3c186be8e471e0c39846fd8e461bf236dc75d0db5145e3bb85168eaf1e2c3c447078f161c1a395c78b0ebd1c6e38d872a8e871c6c3a147358e361cd2379c75b0de51ba63ad86e88ea31e3c3ab47258f1e1c92369c78f0da51bae3c686ea8b6b1e042da46a38efe16d234ec7790b69008635180208d371a7401046778d360082140c4730576035c13f85b30c960a0428a85ad0a1e19dc3d187950ea2110a63cc64b18f109f6327827c850b193c142427f8c9e09fa141c64f0505198e32486628cc319243304be18c922f8233bc64b0ced110e32684428877193421d44b1893e12c2259c49f096532ee3298cba8c8f194c32345eb894a17aa552c3b5154933662a38cd8876319441d84be58cae2f9238cc1c10e3132263298c88990b194c6424211834a08425e8c65117a131962518c64989315cc6244c518ab6314206fc65501bd30b632b8c2c9857068c61546878ca61a1a342c6530d091a0e32986828d13194c344444f8caa113a226c6550899114e32a84528897195422544518caa11420a6c4a902990b9e25382e689a7129426944bb894612ea268c4a509a1133e25284ce899b1294266428f8cae0a3a148c65705210a4e32b8292852b195c14a4bf18c922fc225ec4a3097919ae328866a8cd3194433446678ca2199a450c6491141323e32a8c8e8b83150c2e04c998caa326267ecb8d170a184c5b84cfb8632129c17285d499f3175404a8cf299ef14b40e881cf0baa33d61e983d5003133ce296852b00763152678cb29172a0b545bb4cef802a00341b14ced85c60c5a66dc5e7094612ec31e81ad19b533ae2f384f10c7533a629d815103ad2286326864b1141327e3048565094a139c64f4ce7895214b40b581f2995f17a46574ce597460b545994bfb910a11d444a44b98bce2fec25c4ce38c1217a4664c4290c7d1916008835d1991190e32185b70c8933861ae803a99bf0334065863e99bb171c2df8cdb8c7618f40698270954b15946404aa38bd20f2c2ea4a3194622a941c68aa299b315941da859a99ab159427d83b90b291a6632486988f3f19243cf4cd38bbe14dc32ec6490cb927a625289e8997718143234c6d856a23ba37dc7770df530f65a18aa104922e525f7c5650b2d2f5e29b85df11dd27c65eb82d893df1b4406c465f8c92197a4f6c1bf17dd27a627386070bd5277e27389d38ac2165a4d4c5e90c791e7e32e8c3d0f3d254e4a98ba88e771ddc39d4953895a2e92387c46b0cdd1a6634c870e921b1e7434b82d691df1924636865c8807100c2ea4761846e092a384c7610eee1c22102c22504091cb6294859a8d5f1c0438a469f831e25da32dccd50041191e2b186848bd715842674205837608122e0c4a30bce13c425c45b98852105a257c7770ec110963c686af00b5108e3c1869f00410ec621185b90b8232ec39684fd0a4a12bc2cd85eb10a6334c26a86470b9a254c1d886390e9614942cd865b04521092469c021121a054a3a5c5df0a6e127c12f814f096219743af878b0f2d196e32b82a7137910964d486530cae0b1c16889c4876327a42dc85c119a6254c03a861113da0cbc06283b10e821e0c3a58424884716e42e08cbb0e5a13f429284af0b36334c2738611071227a44a9807511de27b406284230636196a211c9e913da0cbc1c483f108461d2c3c187410766234c32d4969819600ba469c4c713a60da41b388d313de039c4de48ef93d225a4477865b071e10144f8496993d20e2432a86530636277c1c5896899af083c0c24cd3994632e431f46c78f1a1b1a65cc0cf19711dee3ca877b0b69196e4f489df071a23ba257c5eb10a61cb426a8cbb19a616e42ef8537093e191c2e583eb07d20ba422a84af0ebe1e2c3cb865a8d431a840104cc38272330c36547498e921af63c786bc90f7115c43d4cd5997e1a72669c5910c72335404089a919a6264266ac6390b2213f44d48991005e0344669c2d512a5334604380a2999f333c4438469112d333e235846f10fd333644084751121332e219802e985f033405546a7985e1a9a664c319074d217e415885e8efb1e2c3be85b4998f)) (q (ReplayFast.packedGroup 6 0xfec0514ea18112092404c44b5896a098a74fc0bb0666364a3a4c0c1012e1d2421044118822024c0564d4d81a235346f34157831e05040ab4e9d879210a474dc5e907d530c609c8c31012d30360418c0c9d3300d402c49ab85a226aa74bc97f05aa2652749c52d1d253a0674089949d2b019c4744e9383ee3a140fa4e9191ea03044a44e8f86d201c40224e8d8982206273ec0b512cb021c05049559cfa273c19489e48d3f255434f89649d17031405e8904965f2cbc0c34e8980da3a1e019803e9d0b128c2548db89d0701dc03488e89d0323f4124895a9cff09841394955833606544aa4e7d86620cb44e448d38282234a73cce790d3539ee0368075119539e635e809c931b39e44c6819112ed39e60cf819512d5397e19c8e5e9cef1b3405148f192020fec4784e75804a008c13c4e73805600b413c4e7180ca322a353c6a7027139be25184a5036a13fc0158278999f128c2548cce9cdb301c3824e6b933a26641b488c09cd3248c48e824911e5399e25689429ccb170c2e784a5094e106c20c839b062d398e13388149cc3128c25481af02d51de6012807d01061de272fc4a5094e101418c437386e6397619e82fa9cb708bc0da85969cb3259448482491345395e4d182d51319395603e83c088eb11d43e1487f88f621fa667c1ad02d533363368ccf1999394e4a889a705aa263a728c2290b2d1d563aa8ca104fd35762f98d5c9c9f11ac4324c37986e1082726c5190a420872725c2631c8a375e2a78c028e9b03346eb47298e521d32724c6df0d7a0262723c1a7030d39160a1816696ab08045aa44d1834a06cc268428f8482073c1474d0f89a6343c2664e43897a06bc6014e418aa607da71fc07b01060e0a71ec61f0c56175271dc5471c730efc03c83848aff162c2bf85349c6f1e4c71b42f385e60e0271bce3518951e4e2e987929c6b14cc0e781d10a0938ce1e284429bf306d40678df89c6306b40b74e2f8ac2139c2ca437b87d60dec1f44d81879236022cfcd1d0cdd16762cf85190b3930fe2e98445179a312a3c6c663187e1e32716c56f092631ca715c0cb01611e4e22983610f25372e189860f082d1c3e300870e838f070c0e38dca97ef17c45fb475d835608ca261c6150eba130a714cc4d0a1e09f23b0c2670ec11a8e28b86a29c4f06bc0b74e258b8a0f3431d8e2386820bea710c0d71b15387e0de827c9c3b0be42e04e1b8286060a70cc1b504ed34ae2e98dfd1a560a5270bc35506be0bea70ac2f305cd384e1e484349c230344707c081027d38365ea8c4c9c170f2c22f8d4a9c1317143204e078bc2197269cc3d11a7135762a78d5c8c5b0244049862d0c421752702c24902a5380e0578e01812602442ea4dff86060dfe39a86b886e30dfc1b885349bfb09040e782949bf713040ba46f5898205d418487350de9160e04386a08aef160c2bb85349bf318d413c4df78c720d1c27f84bd1beb18e41d2c54309fd0e7e1cf83a49be70bac38dc71b0d5937c601484349bdf008c21a40078142001c0b94ded8796117c2264deb86760c6a6f4c5b70b8a0fa2362c71b0d89379e06884349bcb03046ea4de3980e378638e82d8884b00d42124ddf864e108a6eec51f0a6607c21f0c3db07c217526edc087012d37660a3816a9baf10340574dd58112025a6e9c6b50eb137461cd841306291ba666886c90d7a025a361c6e90d8537160188dc49b9f32fc3584dcd8132366c0514dcb847e00626e4c03100b9371602d8dc50d61371e04780db01461b2c36a4dc5997e0102338cbd5180e19c26e1c64f1b82145c38a87a70ce137062d485b11b7f31346decbf504f936ee1ad848908a536e60d5816a9b6f06b40b44db5824a36ce03f8c109a6311ac6984db188d622626d7c5ad04f936b604780a0963b01a40338b1c9b5700d402d4a4f80ea01ac5274da9865e27926d3c0cb04ed1e2619a87889b4b078c0b44da388c60fa2699c2951a660a426d0c1c50525367e06480b09b3b02646cdc6bd0d9136660848a529b2f312c12180b29b2b072c6b84d938336322a6c8c5d90cbd363e14882930b8e14a43424d8d8d561b026c5c23704fd36262fc86729b0f0ac40dd82069b0b072c6254d83838a0a74147479b8f521e6c33a86730a0216843314c9b837e326a6c0c5f50ba935fe2b5860f062613326bec1510bc612c26bdc1c103e935e603680449aef05441254d758ae20afc3444d7382ca098269ac29b047634d46b74d71853630b26b7c29b1ab535b62e882949ad70d3c2af83949ad331bc29a4d678cc631143394d6599ee0a526b1c5f31805357e2f08d5e9ac318143434d5f8a7e198a6aec1650975356e11d82909ab317d41f54d5783a20a4a103c0570abe081a6aac69d0f210e4e1a780570abe0e4a6a9c0cd016135461a884969a9f069c0c44d4d804e04fa6a5c5f507d135261f483d90be20bea28ac5150885351e06782769a8b08ec12e4c7988f60ad463c4d03853a340a6a1c0c9015535060b2854f097934fe3ab87129a7b0fb4068833f086934ee0e2828e9a730d5423084509a6f08ec2ea4d35852a34ce0e582cc9a6317e42ec843a9a5f14dc2ef86629a5b073c695c1d118e905760ae81f09a53033c0174bd386aa2f4a693c55300a20e125f3c53f0cb910ee5f3843b0a0e14343318c450cdd349615a86729a4714043374d2197aa10ec286866e9a3f) (q (ReplayFast.packedGroup 6 0x11ee3e18f5108f611cc4404f51913e11c4443476d9ea21db23e1c7c90f8e11bc3e14c838ace320a7bfc53f1a393d6e2b38f5a8b970abc15587fc883312841a78f7e87a710642e585cf07aa0f4c7c04fb189221a1a710c2ad1c413ebe306849118e53eb611287e898fb0a8463e4f819f0214d27d5c547076a35ca640c56309260ed46404fa984760a6c6724fa7876a0d441c14c7d8452070463e4fa5876a0d446934fa38a7a21d26cec087016a3672755c2c309263aaa672c2bf19c93e5e30685711f2d3e8624886889f2f12447cb4f9f858235ba7cec2c117c93e6e13388069f3315c47cbc2c30d112c8e5918a6b01fa2b7a5ffcbff09753e566038f8e9f2714ac2ea4cf7847633dc6804f919e4e17527c7c5130b6209f21fbc3f70ef938262de8e089a0308ec6804f8d857a0a4a7c5c60709993e262df85c70c813e1e0848a769f0b157c28b4f838a6607ca378c1730de21b32353c03300da1a9a6cecd9d0141392604480bd1c913dee2508f7a9f0307340e480189eff155c3b74f7d854217ca288c5110ef93dee301877c8ad315a430584ce9ae70d441c245f38be635ca7bcc2bd1b293dde014802304653dd603d80529ee7150428b4f71836208ca71ac025004609da1bece350f260a521b7c36f06fa14d27b7c1b104ed390e30384ce985b0af4616485d90ba099c4074297852e14cc2274c6598ca061a25ec4bd1c86059a7b6c2b508f231627b5c57307453da60e582bd18953d9e15a84730ce53d9615a84730ce91c3e38783c508d6343668687a2838715242cd415d83860572616c1cb18593d8e0a784b18a6e177c2584f619cfe096a635c01705ca31aa7afc23b1a053d762a481c503e1387e0a88e1f0ec339b43b04f4d8f22143c7a64f5b8382152429a4f5988e6035c33a86730a1e14342d583ee9c830cec18a4db98aa639046dc81f48dfb1bf43ce4d1d9a3a31327abce07193a1db270fc2371c3d131625084c49acb195c6b247718c961dc2175c32b05d530c605e8c309c4b0f6c71246f5864e1bd267bc65719ed0bc619482f09e6b0ccc79a4def821237ba661c08f19853c0e0358f0288ff00d423f4eb7806a3ada727ce4f10cd37de0da8df69b8311145e7450b8a16370222dc5f108b531ae2b48c6a9e8702ec7a14f31817e3cc2750c0bf1d413c160358f049d7301ac75c4eb1865a3ac2751c0bb1d45010e03580429cb7152472d4f55817a025a6e2c0651b8937ee0ca8dfa9c0b06647024df5868e37d2682c5fb1a093d1e0668f468e3706bc38d4f37835e3cda129c1ad04a53af61a08ebc9d4b183475247798a361de2749c51b1d25374619b8dd09b9301946e44da58356369258ec06b1639293e03b8a4e99a302d46684cd7834a335a70dc1a31c3535062f98d409a330cd468c43b18a3a0ec2263c335098d31ae3058d0e8ee312843b88c6a9e4f08fc7934f5399560a523b0c5dd0ec135ee1148d7a872711c41c94f5199421e7432f4f238c0a3c8a7a7c13d027600ba7a6cc0704f93d2e28085091b7d004617d801100a53d260d581669e8f103c0574f458e4a1da2394c33707360c6a38dc3410e510bc6038836905e21c6c0224f4387f6023c0524f418176108a6b1c1671ac605a20aac14102a93cfe2f384ba9e7b15942cc8f3b8a3e0e8a79cc57307413cde25b816a9e6b0684799c0c708453cc6124809c9e5f03dc74c4f2d8a3214a40f84f2b8d7e3752606c1b318193ca62f88f109e4f08f400c4f2581060f024bdc56506a2151c29a4421819225ea175c42105d53c8e3468c889a6f195c69b4f218ae20b0c3424f1f847a08fc6374f1d8b7a171431f4efb866e0c5a6f7ceb5011e3bea10fc0271bdd085e10f8529042d3c6e62a85e905be175412080189e331e6425784b29e2f15842664965810e25926edc0b51bb53c5620980ac9e2732fc7754f118a8612ea787c029004a04fa786c3151d7e0c62785c36b1e1300c47844a1780ca285a5fbc54d17ed3c26032804088fb10e423e4f078652322a353c6a700813c1601a8eb89e07043c75c4f01824604fa77fcc8b0dc604e2776c6290c3a38026f9c3691be63bb277ec3471d593bee60080a09d5b03447564ef9847e30a2394c4b709fd108639484209def061c61c84cc9c93392409c4ef581a609da6ebc1671bae05aa25ac5f509693bce04380b507e21ba2778c37507813bbe04380b51ba71afc04b447f80d60e3c21c805b1ba611fa776c07106d20102775c03300813b3605e81011d993ba6306848d1d553b9e1918302998702dc07a8cc301453b960da802e9dc7117c770c3cb08a13b7e068813e92cb02d44b24edd834e09c276dc51f074d3b66018806500b53b5e2788ed58a86165a769ce0101593b46016827692cb025c35d86c712c93b3e0698c2099771a3465d4ecd810e30c2765c3cb089909e60da82789d930d0c21a4e138046009c7094ec78046009412882708ecb0d0c04083c085c30b8417d44c58ef61d942624ec58c12181c18c425384a605aa761c1b509fd3b0643a889908ae229275fc56b099d00e605e8dd4806f00dc01c85349d7b12dc17d4ebb84020162722c1a31c893ae61c6805a9d6f04240fe80589d6b04246d54eb381820cbc3504eb185ba1304182404380620da40214eaf87921072756c079005d3aae2b786889d530aac3b64ea78bb21972752c48d1ae91e8624687a09d47) (ReplayFast.packedGroup 6 0x248c16a891aa0d7243c46c80fd123541a60d48184923b247449081d5116d07de02381f6a0cf0694631506598960a9a831c97d12b207544604957833206744ab50618b8616ec320858d0c7d417e1ba82faa0bb173c2dd83eca0b71294253840d063141664868cd29ccf399c49b50578a5a146c0f98229045e318a43dc87b113d41562e185cf0ba217242dd8cf8931f259c4c781d511a1414e090813ea0a3259c4d382491215413e0d48c62a09b170c2e785d10b9216ec0908cf89d2f3a5c49f504b894612a40f09049835605a27aac5cf0b76265e19f83e8930300047aa4941932e260416a8940a08f0d1481650458a4214a42cb504380fe3dc2820cb5117160754517503f8a7e3a9a79dc5191e7540f61e48c76a07710a431d4d31878a34c227ec4fb09fa00ba76dc5191db51e0e2fd87828cdf156c33750399ed640bc604476389ce3e2a13ac53f04e91d3619c874d081a005418a4517837614fc159855d0c96115c1a687630f321e4428b8bd50b5221fa81bc36b071e371281ac171044103c623180f0a06706f415c879f8aba1e7a3b8c555037a15043b8443b88d610ea5e5c457179540c607b8a72890f0f2c24345ed89c617b2817c33706313e562d3865c9887180c621448786b6121c2294f918bea195429583611f213e4e32a8f9308a53d667ac80ea8f030d741d346af837e081c3578bda8d330aac5be44858bde12122d8c64f0cba1e643c88f9516810a0e34c82828b5f16bc2d185a90b621e02259c4b30e561e5c669502d894a128c27f4dbd837a0abc3cfc79f205a169c6de502d989a16843cf502b835e05a2814c241039e312a706c5a11c192b260ea8ac8a04f17d4130825d035a351a812c2f507d9310e2ab8c429fb716cc2d585a51e9b0abc7a5cf4b1fb63d3432e50238f2219727fdcc9d1ff1311e1a88ffa8db30f1406b8442850b154c623411d81ae0d3c08e86d918ba2fcc22185b30509130e2fe83010aae130a6bdc5491af53f0e3278fc29e4b16547928596a0432dfc2568b3aa03f0abc68e44c389ae130a80ec565073934863a78d209a4b17e46924daf855e19d213ac1bb04e919d633a86730a1e36ba5a0c1bf1f09254e4a98b408dcf1b9c386501b988a334a687c3111a1d40662c28534861f0c3c20e49ef93de1aea80bc54719052fb67bb8ca68bcf0d3c5f644b98bce12e280ac4f10b3912e62b186050971404e1ce8d8986720c62675c6090c8112e62a184f11dae33ac25c8595194a18f249ac549126927c615a89f11b1140466c68ddaa01f0d14772500d84ce177430b4bed8ab61c3a345c5450d162fb2805c3cb1b7519be2fc866e897717c425d44f78a860d4417c83b509ed40262a28beca00f0344017833906860e7a802c5990b3a1514348420b834a0524105818291a7181434446ef831e234a003c6cb0dde001a801c03100b1199e05880ab0c1238022f2c5e50ccd400614e8f8c9f9f0d441da83809f1b072c7c64cab8a8e3da42e88cab19053d4e2a981c5053a014417c8f53070d3f162fa82609abf357c0a88fcf0f2d351623689ec9a830a6c3b9c5f51a8910661da85650ee5076620c8790807b00f40ec4bff88d227b20e3c5431f8a138c5ff4165854235040b285f305ea071a7ffc34d0a2d3f36151866a85030aec1404fc9845e3f327dec53b1f79106632684189907195c6414fb185823f22781c0351e0511fe088847e9d6f01a475b4fa78c1a3ec26bec5471f4d094e29d8d7c828f051c1294d178b7e345a0b2c54f054235040b281f70be60bd40238f268aa31f8c152c465054a15445e84ffd86860f027fdc3b50739371e01a8dc69b9b021c6e64ff9837e09f2689cd130cbd3f8e3078fe28cd717bc3354ff78a3e2f427fac333186d19ae232866a9fe70b7c17d41e583ca0b1a728c5490ace39426e3c1091b8d347e2b283a087cb17c43c582f909aa347c1f24d698aca35a279bc1431e6d3fc6327855d037e145a289c7570a253fbe19f83ec9beb06d46fa4fed8ae6086a7acc21f18692fd6263841a81bf117c06f428185022fd47ac4feb8382159c11482189fd3159c10d4fe788ba3b2a7f2c3cb06b611427f1c31308393f8628f85270b2d0796307856d099d076e0ed81e50a690c36274860f0ac20c342664fdf80920d5c1c24fdd80ae35aa7edcf4b1a39112e1ad844a9fb3158430784e309993f5e04880b29fab15242cb4fd384fa32743314fc58ac23f127e8c52704353f3e383824a9f9b06b47968e5a9f9700946734217842e06a46734fc58a863f127e1c1bf1f853dce1a58f729f93122c71b4dbf846e17e415c855d037e36fa7e3c53304393f1627185969f87157c1a5876e9f0b0d3c7c24c038a86300a7e0c54903e538a65ea8c071c513efe2a481f49f7b135c6be47c588d61f127ddc2371aaa381a388c2af0e2117b62f684ba891318342ea444f86b6113a242c5450d16199a227c489089d037e24280de9f73099c2fc87769b8715046e14d338ac61a22629c23b1a0234cc2998c529b87156c1a58dc290eb127c43a4fb785661fa27dac55d1a393ece2e386889b0f08946c3466b8a8a19aa7c0c47911213d462b283b50b3116d632585b490ff1574626447590fe11e423a487f90fe1f1260fc6550ace307a3e0c2b50f81144e38985128b6b142c2da877d1942144e3d28e288a17144c28545cb8b9621bc3e1c2b30fd5)))) (q (q (ReplayFast.packedGroup 6 0x172425184a90b7609244ae89ad216239840b681eb1306273c0e988c700de3a1c3548423211233e213bc2d513a2164c4c14175834206744e785911305026e0cf8dde80ab05d402a892701121af404d417580aa32fc4938307118e05d413b898282eb01bc0ba8e8684ef09dc4a18247062f033c67f4307a166250c13bc92700aa09ae35e803882ef038c1f64175894612a40e981d51b6e25720a9c06b11c9015672386c912e2054c48a80b50dd605dc34d8055139201c418388c680ab05d44b88153122a02d437586c902ee1a6c031808704d61b241a183371396271c751805511c905d64b88153122a02d437586c902ee1a6c0318175118e0c1c13b89c8860f174425184a900ee01d44c189430362369407080cf182909de364815302ee24544b886ed0e5e09ac1a18337068a272c4e389cf07f637ec260800b060d09ae4b88153122a02d437586c902ee1a6c04385c30ba2172425285bb04ee272c7328cfb138e3a8c13590b5130509de4b88153122a02d437586c902ee1a6c3b485c30ba2172425285bb01a609844e7827707e233ec4e384c1086a184426f427781a63344079826b04ee260a0bbc915094a129c18f8177043209844e78327138e0c5c18c839b07e22734472811719a109860da8639208d086618f85c30ba2172425285bb04c2272a0bac97102a6245405a86eb0b8617442e484a50b7608640ba802b01a6033c4e5894300da1a6c0bb8261864a399485642198d62009c031869b02ee0204472894301fa400a0bbc4a3094a09844e4417582a624540ba898311ca01bc35886e7200505d60a989150d62239403281772005054e0a988c70e1a23920a9c6b102a608644c187f1063e1c2c0d880cb04e23dbc4b886ed094612a46d2895d0282063c0ba84fd139e13044e38339066e272c4e480c1082e1a6a386c6b102a608644c187f1063e032c7b7897100ca400c07980b1085a272c060870c8fe31c2c0d889688e1712942538027010601ec47289c9118e37241c4838d21050866291852d0446086c10c427780e604fc4a14219a16a25c40c88219137e032c13b870b0d3602f482989428e17032c18f90891dca273a13bc0cb004a09dc4b88219137e032c291870b139e42240b980bd0182250c4e581210c6e02c4166840919091c2e31a89d082a725c40a9898303fa2392130c32f12aa272c31c8ec282a708644df81b10ebe091c0a982610cfe2742130c1b11e46369a0a9c1f9059a03cc0a98943124e430c7244219819625c410c81fb13060aa41598f6f1976215210cc2a90a46146c385898304c21fc410c85988fe30b4c4a180cb0b9e16ec09180b108120faa130c9d112e21c2c4c181910a460aa406585c30b1a273c84487f10d12098485a869a84c303044e58637210a09cc34881ad04c11fc684486ed0d621cbc2538dd1138e23942608dfb00d2000c00590ab060e03cc1f880b08e171c2c4e8470d8dd61a6a385c1b1019625c42c790c1139e09c484281951396030434d90b7082f174425184a90b7601d40388943118e369460943f580ea04e210cc9cd137e170c29189d112e214ac2e7852d0946129431a858d1d86163c4e4833b068e260c10c89c7073a105c4e581fb07ea0e2c3f846eb832206544c190bd139d1b9e079813f128603d4493426b91ca05de07980fd1b66250a0b9c1950d35029e0b980a7217a273c30989cb01a242e465380f302a624546ce88fe82a704844df90a911c9029e38690bd1016273c4ae8141032609942e184a5094e16ec0a9802d0dce190485c8ca704d603cc38586c70dd605dc26089c70632416c1f880a712291b9e25184a510b6429442b41538e1a25740a0807f02e607e40c9823303a642e413586e702a5202e4ae82650b8617442dd80d10c8223fc12f824910151c360c984a30952369474288c7048e09ac38689d10b1e164c4e4895500e2322a861c06711c905ce13290b102e54306844858f139d422618f9089064e42fe82d89c6a15f01fc843c0c920a505ce47f80bf032605c44ae8141049205cc37686eb0dca1c2c843826b215e42f433b84db139d42e61238e852172257285ec58f13a142ee18f907912a942be85a90af130542e612488fea16f164c4e450af91ca01ac85789c8a16b01cc0378943118e42ce07089aca16317442dd904b04ba3a12857c59313a142b667d89c6a153129425481f9040242a2855c4a50952016475d81f92153062c4b850a780ce01cc46f41f78a5a146c0fb49ab93562652852c4d710a1428e07e88d8a1334264850c0f501ee235a84fc52d0ba2312a84ec8fb05aa23e284dc4a5095206940c350999222042446d50978a46146c2cb4fd3837a3f4a84ac1a9030d3b460158ed0a12700ac016827084c317442dd82a304c1423e84789d4a11b42344a250918712131a6d4c5cf0b760fa24f5c9eb06660cc44f049eb9b5227aa1b9c4a3094e0dca847c9e5098225ca846c9390982253a78cc5370bbe3c64697508b8b9e16ec22a83e8a1130cb419989caa10f25740ab8970a10b034c31b82769c8f12942548e46a1070c5c4e350818c6e09ca83fc9f313a212b44b34e679cce253a6b6c52d1ad941f61a39078a0f706d48235079836640b283bc4a309524122838c4a3094a06d483850758b9e16ec1f55073918626b41b489b0a0e30d0427f506f90f622b2836c8b91276075449b49219242) (q (ReplayFast.packedGroup 6 0x376c480408b867a09dc1b9805f8b86173c2e885c90b760fa482d8cf880bb0154291852b0b9e128c25284a70b7601741a082fb0116131c02f83a28117015402e870b0116116202ec06100ba022e07089ae80bb0184480805d00d6128c25388c900621b9c17d8417005a0cfc4eb80c101ca33cc49480851baa1bb436081d30d5600fa030c5230a56173c25184a5094e16ec263833507460bec02fce5f1b450176291852b0b9e128c25284a70b76275426383350f120e8c17d8e5f08260d9448c890306f6376c46586c10d563c22004c0550012022c02f805d13ca0c9c29582fd0a460e8429684a500c22704183909b211e25cc11082010fe50c1e291851b0b310186481852b0a460e842e884a5095216ec0308cd7211e0c1c4ce90b112c2097c1248818860f01fc3b5833f0b9e16ec1f480e3209a3042030c9e5130e3a0c0cf8061060e278406080d50d42246404281211a0d0c1e067852b0946146c253833f07be0c1a030c9e5033e14ac251851b094e018419f83df01a20c1e17d838501aa01e4829891880c326744f285c3094612942dd89e10c82184c44690a5111501762e784a3094e16ec19e837301020bec1b2805d1b8a03cc39f405d84ee233c030805d117d035605a858280bb01a419e8277116e017445a8eb50d661afc386405d916e00d40cf8069064e020421080c919e6021445986a1017e230461081ad117a22ec0fe814100ba37ec37986b680c309dc19e80610ed6230405f88b280c309dc040806103f2419c45e8201118a421c82a406184ee22dc06a803500c21acc35f8cf3010a025c45940d58102043c08488c5210e22d202fc05f00ca01a418382770b2222fa02fc4a3094e0d0417d836501aa1aa43598f09060e0dcc04082770b2222fc397805f01e6173c2dd873f827e1cf606883e88e5f07e40fe904f1179035625184a706820bec1b280d501e6371418382770b1a2342386cddb1165035606a8031006a0c1c13b88b681ab035425184a706820bec1b285c3094a01743588cbf00820c1c040858d182204fc0148caf09fd0c1e46580e11361035625184a706820bec0fc904f01aa25cc0fe898703661c2c295851b070a01e4693823281ab1644183808103f2413c4b5830912da067406a8edf12e90c260408c10860f02040fe8591060e30444be43078326035476f898881ab0c94799408b8946129c4a3833d04ee0bec45c8365006201940208dc50d521a940798cc500ba07e4045904f127207f42c8893a81171afc391894f064e23d46ed8911011624f405f81a10845022e723894f064e0bf4846830907e238aa004c30700aa03544a583a90a560bf429183a10e16128c25284a9094e118c17d802d0012022c44440098946129c02a83a90a560bf429183a101aa0c1c4a5846305f600b447a846507be1c2c4a78949115e01ac25284a90012223c045c1872119002606083230bbe34bc78c879703363acc0108009011a022c39a83051ef63b9a385c4a3094e0d04363c46305f50c1e06a80550a560bf429183a9074201ac2e1852d0946146c25484a70d8e11641ef80e508be00ec37382fb004e00ac016834120aa006404286ed03a607d4653905301e602a4091868910aa0c1c018803f1b9e3ae2376c4a3094a12a40b488fd0dda258c75981870d3d1bb64d989b903363aca373c46308b11b1e07180e1136903561d4805508aa035448d845901c2249220bc5cf0946129c2dd841688b314ac251851b094e0e147aa82fa884b102424b40d588aa173c25184a70b7603541b28417932e0bea06ac2fd064601ac1d7873d198a3c1403583af02221cfc3a887410d7e14ac29183a90742422c07984550a56128c28d84a7067e0bec1c2845901aa035c21280e12132253447a8409012e38ac20b44258a5a174414a8862882f02fc49e438f80d6148c29584a5098e1e241c483a3075e104c39e909908490c1e66688cc84ef128c253833d20bd09764f1838d13b107ae1c7839113a905d66e7803e82a70ce482d405580aa23fa053c48d0d21029644d887708ae22a204cc4a5094e40ba02ac09900aa26640ce8199130642c44ae4099814e272402a8999017e05d448a808704ba231c0f5809902a602920f5c0551332128c2548247049225744d681eb02d909760ba8915010e029c4e48055133202fc291851b00e2029404c8247049225748588e610b31029604389c900aa266405f84a5094e1aec36086c719160c7c19189c706320fc40524175814e27240a9825d0d8205d402a8999017e128c2548307130609dc4ae89270112026412382631cc205b44d68971139e074c0f58173118e32fc20b427784ba1b0402a827713310c1e02a89992162257413bcea1124d097605389c902a6029c4e4817500aa266405f8c8a8433184c4284175863e0cbc19190bf1395029e02a8999017e17442dd8175124e0224053824704be097404c90b10d761b044c18cc511ca01a464584a305aa0b3c4a189bf01020864829891505423adc6158970843303440648218814f01544cc80a704ee250a053c055133202fc18380a7213625c2183c6e712ba249c0448055133202fc18380990d821aac4c190b3118e1bae0ea84168dcf249c0448055133202fc18380990d821aac25184a9216205b44c181d3082e231c0f589ac882f00cc037803e860f249c02a899902ea02fc2e185cf0ba2) (ReplayFast.packedGroup 6 0x97405e805504320e1413b801f0d4a1ae413084d50946129435b8e47131a1a6c19389dd0c6e214426d84d911451ae61c2805504320f7c35c84168d6f002412e805504320f7c1c28277003e105c1b281330b060e3c4904583803e002435b88be84c300241c2801f026609842c1858d1ca5160e1308009003e395a130c00900aa08641ef838504ee097420b836504c2160a1d9c41d08690ebe65f86bd0e790e1628d8523003e166410c8055070a18e483843858e7e002412e80bd003e015410c833f0a46128c28d84a50b3618cc38d84ff031a0e1426383af0d7e108c1d98323133a3cc44b043b384ba257c798899a875f1cfc004801f00aa08641ef841706ca1d041d783b30646261416a899a875f002400f81b6870b14ac29183a1043214ac2918e5f0745097602a8009070a007c47c851b0a460b5447d890b04ba16621c2c055043209dc00483df026603aa00fc05504320f7c20b833f0a56146c00f8385010616441d789090dce240438581a1032a23ec76788f68e1700241d7805504321c2c47d80c3003e22cc036851b07be105c29583850b2224241b28ddf0d523bac479470b803e015410c833f0a360f7c20b852b194a0e121d7c01f00120ebc036806711610ebe00480bd00aa086419f851b07be105c295801f070a164404183af0d521afc04e82471d0a1c2c6588e588e17015410c83af0d521afc3738009017a02741238e8507be105c28d852b003e0e142c989dd12ce066c6ef46e780aa086428d83df082e14ac00f83850d73129438543af8a36015410c83df082e14ac00f8385094a1ae41d786e711921c2e1da84c68dcf1ae41d7800900aa086419f83df082e0d941c78f090dce3b3446b905b12511b9e10c88e71cbe23aa35cc0550432146c1ef84170a56007c1c2859106ca00242c1c8cf071e24c21d7c009017a146c02a821907be105c295801f070a020c1b2833f064e0ebc34d86a10d7a000404e8041048e3a1445d8cb11e6223021d7c51b00aa08641ef84170a56007c1c28083067e06840cd8195075e230476788bc875f015410c83df082e0d940048f091af2074c83b88dc871f01b401c809f9b1a3baa00fc05504ee00240f5805504ee08641ef841706ca0024099809f120623cc46a80f70b061ae466287430dba04e400f83af071e0e344804583801203dc02a84a50dce36ac8488900813f01ec25484a31b4a015413b8219067e0024658809f0b06184c48784a90946369402a821900f60cfc6588e6904ee24ac2e885bb04be148c29584a5019a416c01783a10366069448f892912620e347464613811203dc6184583801202f402a8219067e238446c88e911ba235c0cc905b11ce0c8c65e409f8012027c0438c312142428a1b9c327191508666d480550e160dcc2c181950c260862386cc011cf9184e723898d1c8e1a7c825896e8b0708641b98613199e095c4dc43738b0624140048e8b00aa36a41b989e100ea27ac39746c79e261a6a2c1c21900aa36a41b989eb0b06002406284a3094e1c341b282fb0d8e108c61b86e107e21d44478813901e638aa3a8c0c5196e184434d86bd013a091c739473f83d60022386c0551b520dcc00481eb1b5201541b989eb00120314010874307661c3239ec98100811c3600480c500aa0dcc4958cbd12051b1e02a8373001201d473d80e71361160e02a86c71b51086602a8da906e627ac00485830e1a08644f2807512121a6c35e80391261086602a8da90e1a00242c1837313d608644ce88fb00ea1a6c35e8039124508666d480550e1a170c2dd86410012160c1b989eb0432278448280750e5f1a84044892c8e1b14b4251851b094a12a40c6870d033e06840cd819512fa25644b6816920962cba386c18d094a12a44d18193030e25da363c4a3094e0cd436346ed836a3242373c0f71e091ade16a88c08d4b01cc03688be8c27391c34f4583818a030c4cf4307831a318c34f41eb80ea3a520dbc98705aa2672030c32700de035202fc18b036d0026183800900aa017c07288e280bf160c64c81eb066a018413b805e8b07173c2dd873c83d707ac09f85c30a4614ac2e785d10b9216ec47180e1209a33e467980a9024623ac34483a708b3333442a41eb8946129c01381ea860f002446d425d8c6a41c20f5c2fb0a56146c71c408b8f120e8202ec51b0a461652004c0550012017402a8307094a0e2426381eb04ba173c25184a70b76022c1f4846301c60bec82a802700563c02045c4a50712131c0f5825d0b9e146c25184a7067e0bec29583df0ba21144045809509523f7c00c430780aa173c1b985bb07d20c1c13b9054884b0a840b4437b816a3732183c33d010209dc1b980d10946129c17d8365094a0e24263852b0b9e1144679808b060e3c243528cc50da20dec054813e86f701940188389011633cc04280d1086a3c8c42a813f01e64134801837b125e270c15c80d886f70e24666430791920e44466408b8246109202ec4a50712131c4a2838d128e09dc1b980ea801301542e784a3094a129c2dd800900ba2514263833505f60d940458277073622e44a68dc5022e244482d8da28117128c253833505f612943c484c70a4614ac2e785bb0746397c209891106f60d9445c8f090d523bbc47a405d80aa128c253805d067a09dc17d8365011623246e280f301020c1c48b80c9027d0c1e78486a90d7e))) (q (ReplayFast.packedGroup 6 0x26fe0348a54936b075402249b3864e03524d8cd19062a0b9617283ec935f12b40ea87dc815b3bb405647f18d7a1fc24d6c5471f9d1f1e3e38824933f3bcc21a499d99a2366c6ed499b867210344ccc0cd08690ca619482dd1be5265e33f86909313146c295838286ff0e34782837f0135261e0908c190ea11b163628987033e06445af49878d8a2d4c0ca8b6e8d8b064c0d0819d16b50bbe36282ee930b355c00c4983956a2bfc07e8a469303260408780f9021628d24c0c6a501ee03d451d400183fa0002370c6c30dc203d407d8a3e91170e4444546c393021b84361498194862abc08b8b00807f404401f4975817e1a82342c683024a1a124b9ca67071a2e024b8c199033a2cea002c329000925ae0de853f1f2a09f228ac0d70e9e301c28a8bda89731a3425c4963819e02048074961837a08dc5f88791180e09f43cb87070f321bec2f182cf19d1257e29f90328d5b14ac29183a0860b0e34781837f060912de25b8cb51d790d0603e833d1de1010e19082dd071a010c18287350d5908460a18211068212dc61581db18ae0b824aec6491f75222611b85e111111b8607b86e0929f052c0c3424599f6091418c481b90361f6a4a5c7f508d61fda4a4c45d1882147c77048418bfe18044204943846e20a2498c7c50f92225c236889e925b24b4498894304922aa41b58aaa92872e841b58b9c92632d241b58b4a925b281c50f82491429206e23587d88f8f207c235881a8f8b1f147c087c68f8b11cc3e242bb8f760aec42a47098bc61c245f54245802a005c12247d788de1f5a381cabb01fa292a113c703044d249e26a89218bf2403248fc23d02d124666f18d8a922f2bec7158ba2922b122c6f649118ae60872487c35f1f2120ae4158d4a92132f7469f8d8a920b05a412d48ff84860a4247cc183034e06a431e48f18f221982476c1af036a097a42dc85b0b351ea6132825e887704bc098813b015d0f7642a88f1079223b442888790f520f741e1845f08aa170442685df0876211a478c3c9107d21e6300883e8f531194231845f07920f0c2e987a890570a6c69547a988aa225444e88790c0223cc1a688f10d2a1ea438786730aba0aa43fd8d85105523de2718c0291db1194476885291e711ac44e48f1913a1e3c43c48ed91da117c42348ed87921154698883e91d73fbc1f448e988522142175cf43064a2f6202ac0c505d5001e14a8dfd0ba2090c6b44003811e042406d40018322001c35980590002000c02a45b38b6609fa473c41f07fd239679188508b630aac2d841759db200c40ba48e3806e014a470c1b3034a17aa2f9c5c51a950a6614c823b0be513262648c0e81170d440458e3e8c9b19347ff48df89e2165246ec34d0e1d2366302863e91af13c46ae48d5835a09c23bfc2af189a1e8c5f986930cbe169c3bf48b1853622c23a8c0cb02421d42458cd6d116112263298488919717341218241038a35a2050c0b90141202e067880a84eb192413a46af856e1aba08ec2b70239130e2ed84c2918f19345a048c58bc2357a20ec48f0839026e190809a917f019c79748b580ca400a458c5f51a6d096e2fa825a915f0a6c629474b8bea1d2a451c5f518251db62f0876c911f19347c2488d8b7a389237ac1950de91cf61a381b3194500161b484230d520104002873c9117045c05a808707fa0c0c73b454f8d262fcc11b8e070a1209f21c3c54f0be20be45fb815f07da012e17c83cf18ea315c0258386911318047a64877879210a43b7485b8a32147c1d0441b8c12106a1c0c0c50186186213bc41919b206cc1da85470aca0d447d5838100f60ba40048c4f190608ca0a0c14104ed097e2fa825e90af019c35e86df0fd920662048d52901739d409f47f3818a04e22bfc0cb015602c420a8e0089d3151c38d89e9094a0ec44ef8e2f09d2082c613857e89d713ac4e94733864e364a051c0f50145184e033861286071ad4399805b000a0c0a177c2dd06420bba3f8c32900ea030c34d47ed820a04e22dcc3c90c1216e23cfc5c50c763c740da8d288f0315cc15e8d08883b15cc307831309a630243c0818118de33d4054841c8edf17a41f447698c1217a481d476380d201bc4fe47518ebe369c2fa86668e8702ec05144418e9e301c220474181063034658863c8e7f150c2788f3e89d3151c2b083bd09d2165239ec3690652342a397c2371d5239b412545e38bc635da26cc53b09b11c2e15c870a8e3715843b1470b837e1e7a20bc545082d1bc630384e70c751b9e23589ec8dc304440848ac28d87295c0868a348d73174c1f646b78b6e17141f646a595fe3664560468f940a075454345e58a6608822c1c53f1fa5136624f876f0dee33a220bc68f0bc90ebe19a8ff2870b090c7b442779c0a1b0c750425d821e3a6210cc2b5055a1fb20bbc21903d605dc00f80e7127d05de2e7821900120ba42dd817684330974032807111d2086412e806f00ca237a10cc25d00ca0862130c00905d241d212ec00905d2173c2dd83ed03d622e407288c283d707ac85380670433164c476409b85ba0c0a02ac6f10141007e00482e920b90026004825d017a007c02a821907be105c1b2838504ee1a9413086b909b21b7c37083af117e026c46444d98012015410c83df070a09dc00f86a504ba02f420b8365027203cc26c86bd075e025c6ed8583010a341c45a44d98012) (q (ReplayFast.packedGroup 6 0x37f414681d1012a0062577c10f14e51f266108f0c86af0d5c3e48f3c9427147c293859886af15941d18f3d09ce284a0e6c1cd06ad2b0e5938ac294e729cc589810915dd2dd61da85651daa39724fcc06f00d227e25b0cb7514de07f45b04103820603e481841039626040c5254b27992e284455d81071569188e31786230ba92b06086811315810b3e59382cf1641325e07c80f515dd325603d81dd11c503f65398aef01fa2caa648c2e119211f2619d839e88eb11d444b87c908ee221a649ccc71b551f0629b8fa285770aec3e0886e896714dc2ef84b282df078c0b74c91875e241a642cff71dc1189e313861b0ba9318e29084bc917b14fc45e4c5b8a42086a62ac5db0c2d2f467118e5d0b3115162a28bd098a70f2c1f44c478aaa2fce29f8dbc92d72fcc349896a918309bc4604c419f12096a615c5bd0b8a18ea613c4fd0c750ef61df83bd005d30562bd8c1498330f2c515844c8edf0f2c3b74c158b0e01f4471459f8bbe167a003c657000d2b0e52b81151585276e2bd89da8ec31d846c54b178a3e149c2cd415780120ba44b3897920a241fc0ab452f8c1a17d42b7852e93b31594649498593b226123e5c2631fb2303a124c24903aa1f2a237c83908de211a43ece6310f9144e2fc82af046e144c5ee47b18f622182522c0d31929278e57b8f87162d276e2c38534842f159c10b8596929b2acc52280fd15f90a0e29f8282925f0d1c1a18598850706f414149078aca0e9a0bdc567030205ec67348cd80120cb419089da871f0024466894d120e24bc4f18369071d268613388009317262c16a89a09827090c1458d68980b158c7d74771869a1dc2600c22b19812ff61178231005d2fae2788cda97b733643198bd98a8e3d4252acc0714a70aac7fc48c184da00ba390cc050cbe1e443a78bd50e4122f629b87dc8f6b230445b88b31176050445e470388be1ed2343c60d0d0d083610682130a691b860888a528d8702a4679430586460c12080c6e10d861c0c0808a54966b30ac15082628d8b066c0d086c504c62cd2051c08f0145232e123837a87a30f445fe47ed8ba2232a038c0670fd900160388004978b118c7a9423d9a9e08f2503c0c9140d2efe2388fdc93fb01fc3ae40a3816e028a08ec471023907a60f489fc93d706744f545ed8a8a17b225bc1af096d05560c78154977b1594623474186861d025a8c5d31a2d1b1e03686c69593195c78d4abd945e07545a84a0d95922832516c3d109061132297ca2d1e3e0e8a10cc2b104311496292852f074d293e3068fa0945b0e7c20189fd8a56148c1d149f593ea27f23ebc7d70fb5000e01a800291170c9c445409f80e2027a515c4991fca12722b9c5731f8e3ce235bcec505be1ada40dc81b0fc528a600c8c7505be0fb21b3c367178a28b41b48bbe91270b841d78c088f73224c6d888a686db129c252852b0a46404a1b3c36d14520d9c515436d86d60db45de47b79e8e04aa11ece1b031608f412d416f835605ba3dacc5b1dc11ec6433845710d91eb675f8311149d09663dc87ad0f6e1ed44af87b082df09640b74a5994b22af407a80fb15f5014e3228052966701e476f4ac580d601dc533405f82da017a52ccac51666045c52c4b9d80de01c45c140d581aa25d45704abd957a040458c4b5f8026061a5adc7fb0fee115c3f74b5384a20a9a5a5c83900ae1fa24c0cca913012d261aa8d50968302d405f8ae0949b29345c64b398b7617442e78cf8965f42648354b2d87be0e0a4e4c9c901d92c7605b80c315c129365ae84c1170127260758051054d26d64e489b494831b4c06d49cd939a290452680fd15792c6e8108b8c948303dc07a8a40962b13bc017425584aa346a000c0b900010d5e1ab803a859f0b3c58d425984b230a24c2cc57192e29f248fc28f11fe261212cc91f04b12a062e885cf15012c0e7938c2895f319fc3524a078246329a4fec9fd140e2cd40cd8b6e95eb00b46f846ad965a24f44ba88f483d3397c35641a5834a253a0eec1dd03d214d2565c51b0a5a07d24eacc751595272e4e589d490471784411494586720c6a46dc33f05f5010e004908d11b6251c4a2804311712b2e2f89025003115c62b8821a956f147c7c14a7d803231d417341e781d6079c0764a05817a32f24fdcdd71bb227ea4eac9d5140a29f24feca0713f9287e1cf8339143d2aa6733906d0fb92a1e7cd885093072bd457c84ad15951a964c186a48d7316fc35c4a81812a315253fc0391bb62ada530c073186129560828a32949f052c00c4a3587920fb250fc56f142b0e8c509c39f06b20c624e4c073139126062b88ce68d4b1a944c08a43022a2aba4dac9b51391284607a80ff02022c4a4dfc089186126d603b89be8e4f0cb425687271369281e0cf8197033a27d459f49cb817a272a502c0b9150127f64fa89ea93f712a42ea49f5831a392c36249eb8332068459c4809898220224f2c1a5005d27865338b0702122b6a393c7270d51277676c8dab142127667938094839314840e481c11ac5275605f80bd016a2afa4c1c9811306040c07f8a3293a72c541b98b1093a306ac0d88258939f273c4e8807100d627d24e8ca1300ca29524e7c06d00ea019c4fd49cd960629640848ac49397030c05b8a7e93932c745278a608e67027439986c0938f299c309cb1f1526184c58349c3836a351a4e0c0d31c31) (ReplayFast.packedGroup 6 0x24bc47c88c30a5a07c43998b871d2e07a406980a7086923e684b88d1918609840f484a3094a0d1c7618e969193253467c48c383d209842e185cf0ba217242dd894d01ce33e23f8c1e90a5a17444cb90648f8724ac3da4741836207a42e185cf0ba217242dd8da719f11a7e45d88c88d1325f4614418f8012279c468818f000907a600f81e90d12170c2dd87f101a21a7c2c987408d3f1f0c0f4869f0952174461484a301c63a4c0b687f1118618cc39948c38d3e26ea3f8c7c320c21a223e1c69f0fe20982344c01f0d3e07a413080d10b86148c2e885bb01c6230c4998c2921623a04653904d0f8623e434489b708521f1a499c1e9121710c43b548c383d2038c3f884a90a5a146c0fa84a30ba230a40b682488fe318dc4dd42498ba230a4749898900120ba44bf88fd12b6230c839824913291f0e2e185c90f851a7e34f801e8f87048c59c469f81ca07a2229c00912b612b44dc436d86da06840ca896c86db268c0c9897683d3114c1b6859304c20db4319800905d2255434f845303d210c421990b11d02300449f88fd060e07ac4678e788d8b26ac49f469f88a6128c25481e90ba21a7c7e28da501d11a7e229826101a633fa229c26106da07a431b8e9686db26ec0f4c01f0b8616ec34f81e906da16442c9863c86db0db4346852b0d8a09840f4842906da18cc2298425004a118c04c8ffc884b002417485c30b9e172425184a90b7610944fd445386da09840f4852b0b9e1b1422980e70c6610a434f800905d214b4251851b03e62aa44c5809908b11b161b682610c6610a434f868d01ce12942538d8908be126442a88cd0a4614b425186c5166a086c3f88d010f851fc6291852d09462cd410d8855095205b414e87c38f860b1c4a046c581e624ec00482e90a5a1744251851b04be1b140f98aa9119e3bfa1b6c69f1ca507a634f85c30b761fc431e868d04c210a429585cf01ce07a4229836d08b20e3a0f4c45f03d21252356c00905d2022450286ac919f02f406188fa8fe31a7c13086330fe2148c28d90b10b351fc634f82610c6600244a889e712ce242c49989a703321fc475048c98a5a146c0f9800905d2128c55f469f84c218e445d8637094a129c72384290d3e3624466817712a2242c50289328e671ccc4bf48bb80120ba42e185cf0b92128c2dd81ad04ae27ea399c0090946230c4ad89af137101164b7869b197e1ccc02286c712391cce45d88b311921ccc467493b83d624ec03788b893af125c16084948827104c058492b80123a1c747892a92fb0024174851b095206b46b1496f93ae00220c7c967031e25e2377c9670dde25e24acc95b0dde25ba4abc97d12ae065c4ac4bf5894612a473082a120552e867458e9092fb255c4be4afd83c61d7255fd07f131e1f724a6c5230a362532559c5230a36165c83d859a94a30f2c69e8c52874303344cd8ec9074128de58b8d1e831715e480c41498a4205240c5494d881225321e8c49b07a212723decfad0fa11ece3de87b2897b150c25e40ff946e042c07f8afc946f2afc07c8ab2929b24bc4cc40f5929a03d45288109157d03d607b80f5146d2e1e1bb8e54874b16741d2859a93af0c8419589d696cb166c2ce856109fd20ee2f7883b20792d566be83510f12276258ac5b719a10dbe00f836e83f707ec5aa4a778ed2139c30483c91d3a10a45fa48c7918e1c5252ec2f90be20faa509ca13170500060008ba094272e045338b7f06fe2c1a0c5c18b03051cb6290872c9343159479d859a87ab0e446d5418b89d6062a1c1c4cb20d1000653b8b8715ee00045b241fb83f629720f7c54714260e0a0efc1df03de14d204ac3d504860252187c01919ea0c3a41dc01f0801100e2058402885f268441d442d885e10b401744ed89da2c5252ec1ff14b91f0e15787c299e7069c61c45b99d3a131c2dc4ce9858232ea5aacb5514bd0fde0648e0286df0dbc1ec43f387e60fda421c26710852dbe24a8b6e83c31cfc0f08ed698c317e41338237055e38a46f0464b8c9615740dd8c6091bf150c46f4ce798e2165243fc2b310fe30ec102464d894215643264849909220123f3c2b30fcd20762ec85e11039310e11281bb03ad1d9e3b3903518852126133884899b70e7c19d8bb487cb17d41f244ef8ad60c2c2768f8a82fb181c277817d1d7d33462e283ea82ff05fc2778e428c2b176430a43e5918218fa065c0cb1c05057e1008d6a80972fdc1f2815f0095333e2fc887e984b1c54529431b984a0c6a666cc0705563e3c7e1404b8aa6012a65ac49f12b915362a68cb487870f0c1f44cc1829e2fdc44c4cbd8ad6390a65bc5c70c7d32d617c85f10979085e7268216995f053c7884ca599a6197429f87dc98c70bd4631495d8bc2257264cc5e10bbe208264bccd3114d32166698868965b1d7c09548f98b9e170c596414b829623e261fc1cf04820532593c5d3164d2cb62e88f92874f38ec2a38b2c800301a400040998a4602641d34bb58a3e149c2ca4b6f88b22ed259fc5c70c792b0e6378a7c93d7117464246c593d61b1459f819716dd0b966c4878905c903f656180fc955f2b0457f8119155d2e4e0328dee8d8b067c362498980120ba44c447bd84ce1ef2593cd2d189500ee0e8803a95df30fc2284a3f833a067c5c947c9805a00a43e444f595de29cc0858a3e89e713d4279802e93ff00cc01a89fe9627))))) (q (q (q (ReplayFast.packedGroup 6 0x77600281dc8a6b00144ed452d800a38f2295c0051829148e0028c12841b0014106451b800a3b4a27fc0051c0502b600280ac895300144c34211800a0842253c0050ea1129600288e2894700142bf4489800a405a0edc00503b5114e002848888830014333443f800a35a2212c005189d10060028c8287c3001460f43b7800a3d6a1c7c00512f500de002803686e300146c0436d800a380218ec0050c590c6e0028370860f00141f042eb800a1dd2162c00508010a5e0028c2284c3001429a4259800a1752124c2b31efd08fe29085290b29082e17a816883ef150c2cc41f59ee61e620f9c5e10bbe20520f5c44111e107a615787be836f001411d8e3d0ee5050607e8141155e284455a4107820e2aba081c1b70206044c083811b1485040e0db81031602043c52b41b7836e07a43708afe83d303ec0828a46836f040c595418f8b7e32da0bfc0050c5e15fa0bbc843100505d62ae887e82e70c7418d416d95de0a5a0abcb750b39054e5528c90803f118c00f4149841605220a0c0fb1581029e0328174813b15243f640998ada05fa045c5671a110176037872680a70edc045404581760baa021c5bd0f3d007e11f8b508013171c3d64005803e010c002804500a6039402e90b1001226ea02ec1e91da21daa029c8d10087010c296851b008a07d404c80430a5a146c02281f5000a174425184a920563f14029858d1bf20922029c0430ba214b428d804503ea12a4251902b1f8a07a455980a6808b038c002404381ca00160218005008a23444dd805d216200262c9898908a5001602288d100120ba42e884a32096017412f80050cca41fc8288820800b011482585d100ba097c029804311a207a400482e9094a12a4153909f19ae0db40a08593217609840028177117100161b685d104be07a40f588cf000a054c04e8a8711f500160f580091166322c00286c114fe240a0a0c00912a227cc4bc815703d6233c19686e502e5017602280430e81014e022904b008600240e9805311a201742c9905712a227cc82881eb119e0cb4377405d808a010c825805311a2074c0f4800905d242ec1149057060e1ed40bb81eb119e196a029c04503d20a840c74043808a010c2e185230a561744251851b094a12a42dd8da500f6039c7e28d6d00ba0504740816d0b260ddc341866904c20d0c7fe890700a6054c2158b2f0256300412c416d808a128c2548da501ce07a400482e92176050449f895b11fa24944ca81eb033228120a0c04501ce128c2548da50d8d01762e88045094612a46d280e711a23f140f4852d094a074c0fb8a8104c2054c4668753148a017448d88f5126e24f40a0893880bb3a040f588cf12b10116296851b036e011402e81f501331a24399405d808a3a5c02281b70a46146c02e8689035a011c0268a8104c224bc4b4405d8a5a146c02281f10a4606dc2cc837700fa17447e2804303d214ac2528e73170e241c02982610856054c59788fd133e244a022c1f300ba0114073893b0a36148c0db859903d2128c2548b35084a05b44c6802d004a091c130846315ea0f041f88389058a23341c788cf01310b162e185c905890e3e00488cd0cee39e421f809b120107ce02e804501ce24ec0db800905d2170c2e484a31552255c4678261213a0b1404ec8cd0d361af46ea8e690139017602280e71276173c28d8523036e16640f4800905d2170c29685c9094616ec0e982a103e627ec3bc89f5005a09842318af507820fc41c4805d058b054c59c405d919a22cc02e809992361ab447a405d8012233c21186770d5210fc744809b12510116073893b0a36148c0db804300ba19942cc81e900120ba42e1852b0a5a128c25388bb03e62aa43488d331192091c14d838f1c8e369c4c6802d004a0b1436187c901322bd41e08ba106ca0112162ce470a5a15c4162438f81ce41520dbc1e9094612940db81af09fe0d1c13041b7836e3a5c2e88fc503d239ba0dbc1e900ba1634252804300120ba429685d10a3616ec33280e717ea07cc130838f068e37dc816825f03522bd40db906d20c6247407d81e90d220a9c60287b2836f255c00487b502ee233c00281b682ef00244a388f5127a02fc002405d93760174073869f1ca5017602e81e90ba241ec82388ed035e039c053c52d0a3607cc828898f0f990176291851b0b35010e05380430b2626ec07380a70ba2010c04181e90b86148c29585cf0b9216ec13084631185010e02180e3014e170c2e48a071671010e2328177008607a405387c300ba265c362445383d2002417485d10946096c229907310fa26523e1c58f137505de053817700ba06c445b46c783d217447e2818f948a09820bbc1e920fa41e40f4800905d2173c6ac8e7280871194053818f2096039c46885d104be07a400482e9217601743f889970d22074c82b836d0f6a098472f86c702ee03342048819015e124c04289cf008610bc4ba82d1146105de0bb89cb0cb7196c3e146c780120ba449e89231cd6233c36348d183d241f4130418f81ce029c0d8818f00ba22de8428260916722e445b88b303d628120c7ce47209607a483e858f1742063a464c1e904e5230e7fe8cf908120e82053c46504c207a42e185cf0ba217242dd80a701c62322053c26103d2230c468894d014e1a24565804715011a262e884a309521a240b640a784c2146c29188d10b32) (q (ReplayFast.packedGroup 6 0x2902038c06d171604945be8a67160e01140508b8501aa061425f807106860cfc19c80c281ab01b45c58125205201b45c5812516fa011406a818881872e045c18b7f05ba0c12050c06d17162c1c0318adb011e04945be804501e6030c36680a116e2060c6a7902901a9030e02a83f100c62b6c1fd8b8101862e340368b8b024a2df40228157066e2e0c5628e9f1c362cea0abc12502ae060a0b9ca6707120e6c6d58ac51705055e00b90290632035665485ca81870cec1c184cb18390156079806315b62c1c04780c300aa2e12036c06d170a018c56d804501aa0ff45c083391e9d03560368b85018703cc0388343067e0ce45094071808a3d3a036cb0700c62b6c1fc80f3011e01563a180710d91011658380c300da011402a80f301aa2b6c1328029004a00b4549899f08c617a421486b705ca13b44d440d580da030c0228029005a2644206899b08c617a435b84fe81872e140618adb01aa01c436f40d580c62c7c07982db0fe5030e5c2807100aa023c07986c9014101c635e8de5152501b602a80f301aa2c7c0618071143601b409c86df0d7a01d601c8a9280e301c402a80d5163e030c0228265031a00b407981571caa2e0c03a83f50dc63c1c5bf83af1a32131c671840509ca33f44284157963e0e241cd8b8314ce26d464983f480e3015406a8b1f0186011401680f31716055c5c4843902e606cc1c4807114cd06ce439818d005a39544408b83075a0eac77f4173889e0f9a06aca6700aa018c56d80b9014e0634012802d01e6189c50d80a117261b243668389197e39c41e08f0907562e0a022c1b3163e05cc02a8b8103662c7c583806315b6023c0ef86cd0d6a03540c680f314ce019475a8f05008a0e245c187651709077e0318adb01e602820d9c1df143601b402a80c3160e03545c0818d004a00b40798a6705fe2e0c1e083891b561acc6ef81b31719077e533805501862c1c5c080f300ce0bfc5c181df05da2dfa17fc3f5198e3c12176c0550186063407982ec82af04cc13280e719e103565c080d5160e018c58f805501860d940c682db00c62c7c07986a70272286c36e8cc505da2dfc0ef815717050bb61908efe85b7018c32d8b1e81ab2e0416d80f300aa099458f8b0714ce2b6c0338cc315b6023c0c686230d762a4c66280d505fe36aa16dcb0714ce2b6c1b2805501e6023c05086c9197e3c240b9c6271435055e7828a6680ab2dc420a8b1f00aa2e0c03a81b5094e055c0c680f30ba2322c37183f480ab2dc40da84a702ae105458f81ad004a00b40148c21031a077c5bf8b1b065a39545c3836506f213ac533806706623bec0b982db07e20bb402a8725170a1a6c20680b715b50cc65c68b81149a0b7426e8f4505d90cb65b884a703be105458f80f3071206b40da8b1b16fe055c012802d005230845ae8b8d031a196c5838a671b561acc391873108463ac427080b7018a2e043088adb13362e120efc3410aca077a0abcb8d06620cb41938b8316fe2e041a082df02ad129e5b88415163e286c03681b5171a063407984a7170a140c1968b7f07be03aa281c0f3031a2dc420a8b1f143601b477f85d1163d129e06283331dfd1056012802d005230845ae8b0716ee03845498a1b006610545c5866914cd10560318adb024a299c5be816780ca140a053c06315b6021c5494063960e03240318121210e383c5c18a6700f2286c0b386a9014d059e549899100c6048478784a716e202fc79540a79e1619da031ca671526018c0918b8b0cd22dda031ca6716fa2a4c064899101563c3c09f8e0f1b3e2c1c009806300f22e0c01a810f14361a0c5c58819082610545c28b8112e60db4060832f1d72029c2fa86b303a609c40b3842312e22dc2341c10f206e19de3168b888cd32c1c01a808901e604f407080e514362e24032903708722e0c06d86d50dae1afc35a86ab1bca27747848b8507120d947fe46678fce212a038c067192601c232dc06714cd18be2fa84028c5b03945bb462781c22dda311cddb1525184e56d83f90745175658380f714cd174605e8a9283bf264403e8375067a00447ea81df06b23af46ee80e1138d077e4c8807d06ea0cf400881df16ed004625285430021173e0da8c1a836704cc0d986128b930ee466d4579853a37f42bc45b38056329a2d8c2431a0515e60e2829d00a22f146dc41dd8af2077203dc07b15f914562148cea87cf0f9c2264513981e050c61c8f8a8a0704543868eba87030db46174269870209a416c41d78a7e2f9c37e81d687a30db405943c7859a2f920afc60302bd0f0e5e9846107a10ade60380d7055a16cc28a4209837e16c42d185a7111e30920c8c2f908c6344208fc4e30bd63914788411d8a26107c11b85dd078616d2039c471069e157c02b8c9b037e0adc06b86af023a1c5438b83ef00e61c0439d86db078e08245df8393023e064419180b717f1131630485e9079209620afc3010942193c1e2834f0ef61314351873702be140a2e1c3c508da14521c6c0d70e210c0e035838d06050e8e05d80870dd105062b283a2820f159450a40fd81fa041c0a045bd8bea3d82106c20d0b350a5e2a4829684b73ddc8248f6f04b516ee15788268aef0274681443d81ae10f2002c0050aed062e002818a8807001420141df800a077a1fbc00507ed032e00280ca8aff001464a4571800a188a2b6c0050c4d) (ReplayFast.packedGroup 6 0x2bac1fd810b119609c2006c265001a00540d58b031c8a078c0b58591176105ae511814302d612ac72281d305e1027e04f8dd48747034c46084348707103c1b843758356328a105c0170415006e1ba833d00fa006c008438180ce0f521bcc07d01d101561c8805486df29cc1b5c36b0222043451d436b948e045c55a43478bd2128c6714345856a2152177c2ef207d0d0663c8c3b1b0d0cfe0d8875e86770abc0de8dc2866315bc212420f841e390a131c0511fd6098c190432d876a15942a38ce719b10c8611481c11f810c7e23686d886370a747ae431987a2354c6f44315879e090c12c431388e61eea0fbc4f103ed0c161f4888d07b10bfe1dd88c085eb0f940158c2685df311469242ed8ad6343a16ecdb30612401216dc0c91c1d0b1614d8bce84b717d467b425781ae08dc3aa8e32847b06f40eb41c98e5a258c82241a98bc214f468e4149862606a2056c0cd015903c60a480f10cfe19ec4588d2d1ae103c611d865303920dc42b181c918e635d432981490d1a35045528ed1116208ec2fa80f118d60c542698e1b053639fa078c547116238d46088d4f047a08ec69683cf04c2315c0a6825701e108f60c28d2d06360dba0e4c4630292183434685f315ea42146a04149853608ec3298149039218341b84149847617d40a4860d1ac905266c7856319b2151c2cb859b068a0efc11e823b0bea0b040a48c1704b61dcc52e8ec284b7061461441498ac633642a385970b360d141df823d0b8a32246e08148847b08ec2fa86530c0a3c8c65d88b107ca0b146e089d6839308ec67285f50a8e35bc16081c90c0a3c8c27488b1169208f46e082da839308ec6728f5f1eee3dbc6144149892e2d244ec84890536194c1c781cf0292106419d8563084a33640e486811b1d072611d85f50ca633ec0e4825a85b7194c3028f230d1a27a424b8cd519f6276208ac11515750a8e2b1826084d7118c6a540bd817a28aa12ac5f91e95059e0188166843329643dd41f988ae10f20efc55b17e507362b8827883530e7c1e48fe3019a35fc1a38c6903520eec01741c989c615a20cdc68b10a6066c3f484931e462144161871909263aac30585c703be17d40e6856f0bb2213c3e88be70f2e1d5c0e4884d0876150c00a8013207231942f241df839a124c32c8f23031209cc0ef8eab058632042fb8719054e214441486490bb207e43cb87571f3620fc4038bdd13262e4411b83f283f317645f38be10f9d077e0cd87e8839b066c0d9cf970fd1066e0c481b3033617644268829055606fc2f881f9090e13dc423882f0a7a2f2c7ab80a10f32201c11a864d1efa213c3de87d109c632bc0eb41b3833607e40c485df0a6e20a41558f571d4e02844038797046a16b43ab81c9109e182c0d984d50bd6386c12f8fc504ca0a843de9058836706cc62a41c989ae34140d9c2650e95066e24988e4831338b42e285c70b6e124c2b782c111a63ebc0c4829101ca23ac6f38de883130b04249812e830b2bd477a41839bb215b20bdc4631f4905e64a28deb0c75057e0df815e82e7150c5f541578e2a1e9c33a411d80fe0eec2b28025004e0e94189885a81872c9458580fb174502f623287bb090a0a7c1648545082e40f41518409017a202c35240bd8a8a105c81e82a30856101420480bd090a126c14f80c31c22329c2b982190239030e2a28417207a0a8c20483f1150e03fc06140d580f204fa061ca9515be03544ce40bd879217bc328845d191e3f9c2288361107628d447582e1017a090c12089d4817b25241e4845d08a20d7c32883611fce120c63b89eb10763c9c840842b0812149c43b8533054a0b2405e80e1194e3c3c10e82550b96030c08eca8701ab2c2456f810914d5030e16487b30f5e287459e81d516d502f616486a50f7502ee6a18d9f0c1a0db205bc381081e354a053c5f9023902867fd865c80eb117c629407188c60e1a024c049039901b62f8801905ea12f2031c5e9086223ac1ec8c2b0dda3c72022c4ab00830bbc04b401b8aca3952001c045163e018c4f08b07008a2c7c0318adb00822e1405d80a71526025c35d86d1198a01c41fd8b8107e201b45c5801b02e6125c21b800314cd01c65498045163e01045c2806307462b6a036ca9300822e140228b1f00c6184a020c041171201143168b1e8083011458f80d1003601047078b8280832ddc1d48045163e018c56d80e1160e286c0198b9d06d6010435486bf0c450116583865b008901566ff8daa808b17544df8a928037299c5838055006a006c58f80f3152602f4044804515b601b435d88570da22e2c06c81270d310116549801b163e011413586c8808b006c58f80f3008901b600d8075163d015600d8b1f117e1acc35f8074808b02dc6d6401b81e6018c56d801b0d661b2c73e8a92803703cc0318adb00da2e2c583812516fa01540388b5d00362e145338201008a3a6445a8ac514362e0c1a18eac8037299c10083f101760fec6d68b810d9e1b3437986b51d32006c5628179170612fc394407180da2e2c092807102f601147a7807103f201540318adb00da2e2c5838a67024a0114079831f01422e141fd8b81066e0cec19a8b83171a2b1474c86b31e6a3d045b8819b19e62cec0e4821c814301b45c58125008a01c44c0805507e22c1c533803500c62b6c04780f306860ce45c18b810ae63c1424a86b1086e))) (q (ReplayFast.packedGroup 6 0xf14288831e840303941f441ff9ab207ee1ee83d883f3059442641f788ae07aa0f6cb910cfe2e3a0f1c0d708da170c3c88ea70a12141c1f7411589ea0dbc08a8a4a82230b3c5c782d316d103fe07f8b22821b04340888a3c83b71f5c3f141cd9a4e014455b40559e46124402a419d8aea1604130416987ba0faa03dc23b001e01ec3968294824708ec63d85f50cae0a4414a8dfd06fa14cc091868104b101ee11d8fc5052a072c03d80e8801f003c11d90271a0207142948521001e03b432b87731c6a03a41bb84a4818f08ec81340838cae10fc0e8801880fb1a3446c400f801e09bc3b9400f801e09b43b9400f8476195c262807d0bea003c0418593005e309c19e8b14801f08ec7e280c7077a05a401784fd067a0ee42e0800f208a34020b4c08106f1003e32b837d001e3d7c0b4400f802e003c0a283630a69031e11d85f50cae0674017833d077217040698dc104b2181424e8c2d052a3d7c11981cf018e24120cec3bb0106034c6e080c70ee5034e24a89d71975031e11d86570ae214b4063407d847630a4659807d0c7218dc063d045052901f61a1823b1852034c7e281ad005e01f465985f50cae384c21a8383080606740e6853303b6031c6ad41db84160b9a0e6c23b0529070e041875c836f0dec579411b97fa070a08cc3c908a502f622e80bd1d95044e1b581190236044c51941af9492045c55c41a38a32316a003c19d038a36846fe8f5f052a0df412181b70582048415e81cd00a20a9402380e3063607b40d78e1b0346076c3488007085211645b78b6116b5076e06885d30b8e16fc0858a2911d60eca0e6c19d038a0a540718c7e836f071414a819d01c606dc0688c7e836f03540ce41af819e23520d1c1af1df906863038c0e830706bc32b88b1030506760e28fbe83333ecc69d41958ca60a8a0c9c5950a92410a0bfc53b0b3d05be30083c51a421e4433085010a0e1c3a0aac73f03ee05140ed8f48829716ac6b34149854e002a0a1c4d31c82133a091c4450a0901be0378069142d01be52f806f13ed043e29e834d03f1042e2df8b3e81f717d417a40f78b7e052a031cc7d04c5009e013806281b7195c0db40c984f6217a03cc3bf00f1031e1448b1280ef194c03b40c18b9a148a02dc5f100b502fe07d83808177176c3c140b7802e0bb2055c1a30a2502a632980ba813f0d4c70a409b8cae0c52049cf5f0af102460a48dca810b31d44c2407980f20e9a03bc48d0a5d01ae32b844080cb10c4665405b85ee13cc6014059831e16fc2e3873d0c79015624686530d1a0d1c53b40458c123322010c15503fa089a005cb0f0042002c5758965154100860058aeb021229c2006c0fb137d002e550800b165200340798b0f0112078c550400b80160036587804517721eec0888a7080172c3c0058045177204845388bab154202245d980c1006a03cc04b86bb0da2021451180651542022401a800d0d661b5412e82ab01b100365d98aa10182374a005c06b001a002c0548e10801700341a18421161e01ac207840d07e203240228bb9015604845388bab013e2a84538803501e602041a18baf0042000c0ff806900b2002c35983270d7e2eec4b181af172a3a845a14021975e06c439e89d113ca0dd42688bbb16c630f4404400b94e200d40c6805b00aa1acc0058423017e2e540da81b1034e2eec0fd86f516c50036587806b081a2ebc1f8804517722ec4191838b001a03cc538837f06062eb43ac847d012500360228bb900d610345d78bb107160c8c20783f1137a30bc05b80910bea2a8406390af000601dc1838bad01361cd406d880b172a003401040db937a0c743188a3f172a008605f8020818f2eac34382910575024e1ef8bb680d703240578d53161e024c5118aa1137a03cc5388065013e36ac359806b172a0614318862507ed027e0228bb907120e443a68bae8127024c58780c9008a2ee4599812111fe29c45d580e3176e113421c85bb08fe2ec47648d61113d021606d843901c62eda035c6bf010a02fc04b404581ee048c40c8044801b2e540c9819d034206640a18b6316ee2eec5a1800d1759011607b8045013e2ec40358a70813f048c16d40459766027c5118b0f154202240878b95018e042c5d783250d4206740cc814316ee2d0c5d6804502dd042e587808901ee01e40878b95018e032408586a1031a068460d8bba813f043c5ca8bb3018e2c3c07b80c9024605fc5d7810b1e2a00540428aa11ba22ec404f8369175a050c350417f821e2e545d980c7064a05fc64586c1161e3754550417f961e00cc0878b9501ee03240ce81a102862ddc5dd8211181a2ec2087c0f70192048c4de817f16c606540878baa832b048c78784a882ff128c2fa85bf0b6e10440d38d07082607340098ef6821f29c45878035021e03dc0918195137a128c2fa85bf01921044100817f00b21acc40c81cd17662a845dd80c10666108a0cac0691b662dda0bfc0f7024626f425185f5019206545dd817f04f108461948bac81ef2ca4587821101ee29c2108cb0f1542022459481e383c630c20a1cb950332050c5a141e380ce29c2085c32f021637445d84143972a26f40c9819d03422d8c5bb8143177505ae7948e5c82873cdc77c821082170c941958baf05be2eb2006c143096a06ac4de807f0e7a2ecc550800d172a033c61985cf17562ebc264836d161e) (q (ReplayFast.packedGroup 6 0x61402e80251216167202ec02101a218dc15281af0ac60d3409f403f844a0b9a018c32b0465009631c89c08043099401280210c6e189400580311d8e0bac214813d092e0c5419c87ba8063008431b800b085202a4070802501a2084402e8271036206b40018ded062a29ec57d8aad157a28bc0188069007d017613680648043061403b89c3004a034471a82731a8e3b447b78211210e04fc61082470bea06340d680f301be008475785c70c1a409c45182a50542000c037899f15f62b3402e8a0e80df2ab45448a0900bb07540ed402187e203442638353146a0394071806f00422b4c1bd8a8a804301744cf8a39159e2b1c5748ae5141612b40ea802080bb2a6c54e8a83153e28041b4805c80ef270c068860f1c6a09cc7688c2104b615a40f24025804a01dc0c989c31afd01de01280d10c6e18e42778cbd0ed63084040859c804b01dc31b86310c72002c21480d1004a02540928db51c1e167204ad00700ff020403f40258aca00940d882110b2e03941728eda80ef01dc33682a5060603840548193023a15941089007036a06c40d681a71cb607242cb8ce10a3a3b6c0d18095187e102c18741a382920b6c3174193843e2bd4108900680ef15940d1807703260a9439e8df50b35068e0688ec90902068a0c9c19300ef0b7484082d300ee287a16ec7a1033635320c9c565054a0b748028bb5024a3dac0c941a381a202041a18e0f076a08441b582a506060b7c07281a286d703440cd8e0e86a7131c7fe846314690d36527818480ff01fc4d0423d8a7e08f462185a714aa1bda1a3c5331fa10cf629e8ccd204508361da820c867329ec58c8109122d0cd640d819b06290cae19587d48667334c3ee433188be3062197c79d0f562fa2106c6531e461a3465d854716920832091c2c50536048a195c4570fb50ca64098457103d08c61188934860300d404442b980a2118c07742998fd20a543e8882912be21520fec3a1025106be31b8e34834706bc09e80cf18423d3c0d68aa50ed6258c7f08bef120e068c2a183af14f22f240018b4f16ce2f040fe84ad0ff106be09e80cf073e173c0d7876b1e7906be1cf8335073e0ce41ec410d93c604340d7416f88d605ba0dfc55d037e1dfc3c885a10cbd08fe2a782018f4619d464e8be8837f06fc15c855d0ce106e605d8d7482bf17c408f40f98ab2178411b815e81871cb4638823e8177182c30288510b8e06e430283290b8e030c07c867b1c6e02ec6a08a871b0a211c2368b9705621fa205dc60501f219e42e380c31b0602ec20f85c504e638d47d48d71053609ac6ac800f0b7a3dc429084b70b3103e606180bb083e18142e285b7040203e46b7827281f335045438b25173203e458542018402002a061c5b70b8a181405d841f0d0219f4005829b040209cc54380c281770a6414a8329065e11b430288510c1617dc551884f105e0c0430a80bb09aa0caa180c3290c0a2144197846d154620bc305884f078a17dc3c387850d261d1481f83ff0fa20c0419888388533182c4278299090e211a14cc4a1065e181442883290bee0a5442388390bb211dc18084c30aae213422d8563105e14f41a5833316961fa41ca87390e6e1d5c13a86190fa20a64543433386520afc0e587670f323a9a197c60510a2182c2e381b98f763ec416081891f3a312c0dc81d9852a213c42388390fa214fc0ec903e865b117c0b6432b8f16213203dc29b00f50ca6306883e864f117c5e7432597ce089448641359c1637b4771861d02690c8e2fc87970f4a348c753431f8e3617a4214843113610c7632080750c75056e27c815b1e7d0c56791845886070a9400542a7854e09fa17fc49517b60b7c15982e685ef195c066812a85eb15f42c4857e85e30ee417f41358892243a01cc0390269029601c80a4819300e406442ed80721ec2173c03916b50b7e01c906e85b700e45a942d580722722169c039132d0b4601c88f2859f00e476042bb80722282153c03917f50a9601c8690854700e4452429f8072227214ac03910a50a2601c88a884ff00e44564279807221b2137c0391129098e01c888484bb00e43fd424d80720a9a121c039101908ce01c87e0829b235476e814c82db2f34814816d191a312a00cc243003101d6315863700e908460928c1082830ee40a040a9824238ac07280a910ee09ca054c1210bea0a6c05482c883d31c040b8820483c3156c80d8f64833f17d463a83ec829300e40a440538a8e159466c80530659025e4638a52811302244f780968073119420b885100723f344034111859e044416882d516e505162968c28819b033427f41358d22183469940bd979e340c223879280130024266408d8e7e3b5c0f081451e9100e6345803901e6177442a85f904ce02f411b8c61055e38a42da87050e3a093416b808d14c102f614f8828814f178c453403980721a2c05e4039853e19ac80486650d1617bc01c889f10ce07a405340398d161eec119803910de08dc15680d704fe1d84389814f0eae152c2f684d5115617ec80640398466099c3dd85dd0bf20c4c14082b51ece27c410887a50f4604dc09a87070eae31748068bdd09aa067c1998c370f16152c6458861029e1b041a6824f007238ca119c7bb04660a0441442338d161eec453886f055a387c2a84227855a2462106c567041907a615a81e8842332b4339420b8bfa) (ReplayFast.packedGroup 6 0x2ac1dc85771ee215941398ed70246006c02181531d35048e060812c819f02ac06087bb03360b1c1dc8123025a1dac06781c91dba3fb2096c12b0f75048e05580c10f76066c16383b905e204ac6a3876b0392048a060c0f301560c2452c400f8536003a055c0ab054a066c3dd8309020102ae05586570a62194c16482c701821492091c1a71fd9030619b859305e23fb40d38f4f165902ae30f86370c56163434683b50af6164c2c380c102460b1c130834706b20e5c0d380ab099a253c0b581fb04b1048e06083b905e2161c2bd868d0c3e18dc31586350a66048c163821518120f4c65e82448247048c062c0fd025a1eea060c3bb076a187c3158131038a14ac060828d0516048c09680c4826318ac30f857b0b0e0bc4130835d06b2006412c8131019e04ac09cc1010f7504c61ac835d0032053463a412382620c2208fc9e910a104760668128821f0f2c7058ded1dc60cc4203890e81f30a7418140f784ce1c1c3ab824b0b5a2f72073c549078e021c20040e38caa11841e18bcd071d038611b85e1055e095202dc1bd044a08f40a7879d0d2e1e44603827d05ae08d43d4402f80b6150c279802f097606ac2cc40dd859a084c10740d98bb2208a065c45f058900f61da8bd9007a35ca061cf5f1a0201ec09e80c28033090400c40c9905e211c22b8294818f16e405940c5982203a2060cd2d04b102fe14e80068013171c004408d8a52023205ec2ad021d02d630d8182815317c40c840a78652090a051cea51051027e2e380f6804f00ac01340958b920502047c2410181022609188ae810f0a7405e405b8056016a040c3cd013d01de2f4830480df11b412b406988ae1e6c34a878e80cf17fc0d440618a7e0acc7bf85a30c95017622f8ee1079617d470582a107da29447ac4045853a0c9a01ac0bb18cd00ce0648278804b02ec1608d32801b009422a800d054a062460280bb058234cc2338033107e0a541e2853f10a217643c68838806700341528fb1108d009600682a51f3a1f42006c27b01e6011400680e501c604840638273150e2c2c54b89ff16820222006c07b150e00cc022807b04e62c9402e885504e62c94585845504f6009401a800d174500961398b25161609ec07980dd0dae1ad40308ba3024e29b45708b1d1b56371c1c483f108be0092030c6d30dbe1b5c35a80f300c229b405f8dab17360e243a68139018a2e7a030c6d30dbe2c7409c405d80ce29b2006cb251616003454b403581e6049c5368ae100ce00d404780d90daa1b5c36586b50146179c75a4045806600846b78273150e2e64020cfb710a900ce05d82c10c8d00860108294804b116424a8ba280433e347bc8cab1ed20af481485d30b8e159c0e583850cae008421f8c490f0231bc02e858b0b0a16241158f39034a002466e830b062233847a780e703fa3522010c033004a40047bc8cab1ed20af48148021046a16fc020884d100a177c66987d1106e1e643cb879102a212bc3838bd50962092c62884d504ca212428a883c808321343e880411002317c3ff404199a61e5c3838799095e177c12985e309aa010462f882e80830994416842f0dce145441a40339ef23da42e385670082119c639880f200201042b38f690b8e119c63982bd20523de411a8021070a018442287e300661e5c38381cb0b7e0114053406188ce0fc421d4041a0023de46558f69057a40a401088bd004a01043c88661194a17841944033a0023de46558f69057a40a401088bd004a00cc43d866080bb072c1c28657087e3124247858b1e7501063a790011ef232ac7b482bd2052008445e80250b8e08d4020805d1e421a344238649078a1e540f9865d0f2e018443a877c80c317f4418405d913e1e544194041804a40047bc8cab1ed20af481480210b7e072c0198845008a1f44407804110b10116132885d0a2a01142c784e7212a321a020c23505be2312019d0011ef23da415e9029004222f42e382351e423e643468491103a05dc32e87970e0e1f4440185e31099009615e9029070a1c0a010c5c70b7e0af42b381cb023e150c6328220803b213c4238295100e20fc41c87e901f220a200dc26501a2008401280810686258c659802f184206340d6805d01e601a430886370c621894460806f076232ec39f81c913d2032c643807700360104072824d05ca05b4593827b18960fb411a82e9003a1f44019809500c2410417f89650d1d0186079808700c102563e387090f71021e17f8a19151e298c0b38b5880c3259454840338cce00cc56b8ab105fe10e456c40338fa2283c0ea8acc803b007456a8af115a2283457684c10fbd007600e8a8d150a280c0ea87d0803b021c05a8ddb0d761b0436886ab003a2de45a28a250dd62c4200ec75b01e600cc00e89f916f62d5c26084de8067274c1b980d90066289a020c2930196172c1228ba915322b8c5108b7300c22e9a00dc0e101c6006c17282930b962a645718ba512a62e9c04380b5008101de0348637004a32cc0e4808101a20d0c01781ad1f9203847e0406f804a01a431b89630ed101a602e8025068600846f38069054a15ec527406980ba00941a18de7010203446108cb300420724643806904e63e9c1f880f3048e35bc12885cb138a2a9c1c181b680d33e9c181405d9c220096012805d01a201a4653859c80d30174012859d00d204f42138cb080d3)))) (q (q (ReplayFast.packedGroup 6 0xee017807f1dbd00be003802f0f76024c2f484331aa6034c18a80b5194e035409f801b1c22167480a8b171a82139c3108e271bd601e401d809b014e043407283df1bfa29f205ac02f0126034c6a982188127034c32b802f015a1eec07c868d08b2034c32b802f015a18cc314861d0d1a10cc00384310f76195c04980b504b20a1c5738b0d021229ba05ac3db07ba04e406a8e1103de0d9c41740938f7630045f68100805f001c32b802119d21fa406980931eee17a4057861d0c6e164c2be80cd1a8204ac09e802f0119029e4178455125a029a057cce90025024e67485e90cae024c009861d019a116406980210fd203cc003827b013a08943e8409f89fa042a049c0210c6e18940078173012502765828b6d14ca2a4456c80b90601004e0038021001e024c2a181730e7e13c470e80130aca2fbc0e188de8027189401080d308b202747a489fd00261eda04ec59d0eca32e2049c0070042003c3f4808d852a011e64c88bd10aa21e40234059800e008400787e90cae312c148808d0bd22c9c12c85f7052a22f464c8855008f3edc7da4019917a326468e40079a0600e40038f23013a0154069400780720a7404980bf0aee2f9468185d300b2001c04f80d3024e033c20d80e90ba6171c2df81c5007216c414e8657008e006456482e30b820a5c07882f5028e3cb204fc0bf1a0601640038f5f013e04ac596833f035a0c6a04fc5d30b8e16fc01c809f063602bc7c484f1016902be06782f6813f171c2df81c5053a08c401c858f045e3e2421682f6800f0a745f28f5f038a08c401c813b024a001c27e831717fa10c47c44059817e340c5f28f5f00720a7404f8125000e0c5c02c409f817e15dc0108d030b8e00e47af8173013e27a42e985bf038a195c057812b01a6033c0c7863b0836424c0a38ced03160c6a057c1c5053a08c401c85b119be02bc2148c26817f340c04e849b1a0608ec04e85c70b7e1eec04981c5053a152432b83c7045210046bd831b017e011c08080c107a104de1408278825b368c41740c38fd2082441440a38542028a007c00f018504662f890291ade2f9448f8c63052503fe2f4845f0c0e139c18f831c814707042a4822903e2058c0ae8231085a028c0c38fe8814717d418689e909ce230405140f798ea2b0c1f1825881e318fc0ce864081b3049410e40d78ac61a343028684814719040d08c4081170d542a983d680e7150c17d406f8e36139c30382fd11ce0c72029c5871e750146045805300e603fc14a87bb10a2211c2ec805100de20fa028c29500a621442ec807301fe211c04580510ca61eec3068ee9091a0dc41548235047620a455280d70192344a045c05300e603fc14a80510f762a1c06c8807108e022c41780c90a7a35140f5883f10523ba4051803905521fa419287d08117118c0bd84f7135a1f4442682e902a212ca039c29500a601cc06c8a8704e601443d087bb10a2201c41f84870bfa2694423846d078a048c23184f7109a14dc4ae8277105101ce02887a1052a014c3dd8851107e176402e884700df11b41e2812301e220a415681e280a30174423883900a6214414a80510f76022c23882b70f22334c81f81f90fa1014602e87bb01160ab4327805310a2014414f824304c6035c710823704ce1774238834f0ec21c4c38b8c070eae1a5438e820b088616ac11382d7121240341348137032e3fd2028c08b00a6214402e87bb055a036440382370a9e099c38f873705ae088c02880f701ae345468987610506141c29b853d08aa053c3e8806f02321fbc0398870823307345fb83a90ff20e4c44140f791021fdc7ab833d0e5e14dc660887280a31eec045805d025a014c42887bb01160ab406c8807046e34543b082830a7a053c3e8832100a220ba045c05d052a1eec0298851105220e405d80390fa240fc3cc87011b0e1fa40dc82bf0116365424b880707e203dc426854302be17c45ef811881ef40fc3cb87070f3212bc2ec826702a2178c12980f7049e08e426d8748825b035c423405380a601747918055092d014e14a84b9109a3c8c246846700a60174096414189ce1c6c1cd859c825b177c091c82f107e27b442340539e46124c246868d0ca613a420c8cd906a2083402981dd16a903fe02e82a481eb182c0a1405d81ea01743408dec80bb03fc07a860d0c0a171c2db83cb08be382c475821f0746017461440ff81ea24543dd860d0b6e194c22f83190c0a09cc5438a5101fd03d60918653122a0f2c09685f104b2050422f8fd709721eec1398a8714a203d20a0c45f145904b66f6812d08be122c3dd84830796158c6478ee30a3e0d841af813117a20fb41ec85e9125e087c57a899916622be45b2413181d6079c7ba412d9bda122c2b183cb08be04c42f4812d07d904c622f8ded0916120c2b18d4d07b204b66478ee30a3e0d7c70b85b317a1048e1e5890f1dc5045e07c87ba822b1e241ce8bbd05c1044e1d7901c818b365c062410588ce24c4225847481f3044c08a40cf885200e67af80f9038a0a741398a870a92065404385631f3a16c401c80cf022e04140cc41178cae0b4c24b828f087d033e14e800a80730a7400580f9053a09cc5438f9d0b62033c01c810585521eec0f68a69020a045c5908d4315b9033e1698be481830d8c7f482e30f9502ae6df80e104b9010e067800f01821eec06782bd0776) (q (ReplayFast.packedGroup 6 0x22443ed82b51eda0cbc3d186970d260b645f8802584ca350440f4023801620fc428800b052a003400387bb00461f440b78f6d08ae1e8c41786931c3a32645f34023852a003400fc00102de1154415401b801234d2006c2950012003449887bb003622444338f6d11120ad43d1881f0d2625ac66987d102ca226200dc38d10ca3db4009c16f0f460bb43498e1d1909003600489310f7609fc44f889710de0ab405e85c3105e1e4470e8c96801700243dd88510bd20f24474800d0016004c437827f113e209471085e119421e745e5812c8017003414a88290016211a009c7bb001a00540098137053d005640f82811021004e00980151c3a032200ac7bb001a211c15a828110d2078400a40138bc21eec0068013105e02a442382b505021c84434801590c62f5c64f886a8027211c004853d0cc61e445ea874f0f7611cc3c785ab068a19ca006c00907921824458800d10aa0a541a2801d108e201c41780c908e601a42f0814a801b118c43b400b879209ac417853d03ed0026005800910a1002e0288295003e17f402e800b002600344238807003a21341e28cb4801b002c0098611001a00e414a85d90c92007c2fe805d1022219c4348943078a127c6aa8cd28017003414a85d9003e00540cd83f100ba211c41c84690015004e00682950bb2007c02e8071105e211c0cd8bff1071003614a85d9003e0fc402e801b001a008c16080252052119c009854d0015004e006801b052a17646528799095e201c3e8884f1f7a2132006c61100362a1c0cd82950bb2007c2fe83f10c16004c65287970e0e1d5c30c8617083e135478b8d19004e00a400683d8805320443e988691286178a013c01b052a201c3e889611099006e0cd82950bb2192400f85fd07e2158c02e86530bea3e7c011860b002622f46528791108e20e4061884d078a2ffc24f869d105e08d4024801b04b1008e414819b00ba07640de87d0803f0a5441f801f100e0144306865306e208d41e488b10bb2158c7cb8a4f055220a400e80a10fd1007e41f8023052a007c11b85dd0556007405040238366014200fc829180a0142004c0550011007629e85370a7e20bc42680710fa1004e30585f10025006e1e68c75030203d200bc46317ee0be40b0819e802b0a8415c401389c623dc68c8f16802321945518866801332ec791846709721a342b1805d05520144674819b0586035c0938011002620bc00e80150a920024414401589ce1c6c71783371e49004e23182d4802333a441485f501ae1a340cd8f230c0a12e42b1805d0ca60044417854709d205e42318081004e03ac01b804f003e021407d88c104be0564032401188ce0d9400482a101d2013407d843308623ff408d400986ca211c00880090546220c3fc82cf0f8216bc04b40118b4e002e0918294801314e424f800904c6025c12e400988ae177c2c189ed0fb1001600280d3000e00047918009001617a416680111a321c6c6d181390bd2031c035801519de00ac0398400802317a400280d3000e00041f5800b9e46195c2e28d2d07ba04e42f48e2b0a3603c41ec80eb004630d2004c00501a60022002c00100a200140fd8e9a800b002c000800500a2126400885e90cae368c062801300f60a6c06d40138aca14cc0aa811280232c9c005c001000a014424c85e900160044704801307d61e241cf401189ce13ec083400b800a014424c800b0c6a004c0088106802703741ab40119a6a424a005c5650bd2000403d88df0de2424c08a816907b100162f48001000e195c1dc83bb076a002c79180bb0d1a32ec25c803500fa0e6c1cc809b07ca18ec3788e311a9e001461f807703a20a3407b400b8f76000424c800b0b2616443218e2b008603f2005c4990f76002c08085650bd2195c16683d1016202cc0e5821b0c0e00a45af400b8932002608187ba8003000465d80091aa6126408b4009800232ec32b800900b216fc2e380cd086604a409e801b013d00260178001205218a430e809b00220024005401198de151c1da846305e6020a004c4310cae18a430e8001164e096404d86370c6640a46b78cbb005e001c00480e5023200843f48007011900267a7813d0042159432b86b9002203bc047828b0b123384004805e801718a430e86570239000601780010026187400585430b82195c1ef8307011e03b2005c0070016008400986371a821fa4674808c802702bc0054001801633a4009800b027a049401790070bd206340168aa50036350409d84fd024200843f48ce901e60aa42b280070cae09ec30e80530136129401f859300f2191402f8017039e37f40ad8d8911b60984072834900023914036809d00761d8c57b8bc3178e26cc555406d905e0cd43e387b90a82054424f806d05be2cdc52d868f13062d345a3876311150006017800b024a014c2b28657000e008400d813d027613f46a090070bd2187404d803f0b2601e4016864500be073c13083491bfa03940ad8aa5105e048467482bb0fd203cc1548001066a1f1c3dc8541093e01b416f82250376298c5ac820309b101b64208be28003001c13d809d0076000202fc06d00bd01e60be80b7010500fe016810711c20d5a005c02f0cae002c34680ad093200fc0688e11194e0d5a01fc4990271002e3dd800b1aa6273201dc03f0061002e01780d11c2200ec65385e9028228dc17280e50015) (ReplayFast.packedGroup 6 0x4d400d84290792028c6d1882f10aa008e0048003004609e4019829f04660cec3b88263193e0a22011c7d11052000c62381df1072007e64f884e8037000c007813500020084006800b00221c6400cc2950fa2005600480010042000c0068829188e00542338459154a029404c84ef1e9e04ba00ac53f00060abc0ab8c4703be06f437d88390192213c2a384e70079004641f80110529002e004845508c620fc417860100321434008800b00660a7c33983c51a1900460b78846801f000401080030022003c2e285f70c0e00547058de904d6003422a882f107e00642aa828902de226a00cc8dd053e1dfc43340158c0e10cc2188c01042d003e00885e90ace003c2198431180200547e58e4d13bd00561d184fd0c79003e2b3800e802317a42b386090852003e37880fb045a3f2a003c07100c5000e004885510a217e400183c9000e119c14a85d9001e1eec18982b50022302c048889b0aaa31b45eb8f7f0a7a22643e88071105d004600484671bda11ea007c295000e000c42880df08de000401085d908ce17e4552841d105e213c29e8555203e20a2003c29510a200040038021001e20bc00c8be0800f002442883230eae0c0c00882a500021eec17787d1000e394415084d512420052008c00310a2000406f87bb1a4a1e8c349829505de2f843e883e1105d000e001829480170024137846705a2302c153400390a2002c4178be10f222f5400180110f761f1469240118012000c428800b105e2f843cc86fb0a7a0c0c2ec85f9054a0004010801108ce393c22c82af01c2407c47787c70a1e02542fa82a11036006c0ff8893038e213a00dc9991bce04aa008cbe10f22301c5ea8daf0021000e428800b105e2f843c88c0717aa000422f83cb0006006c010844d08ce19bc6d78862803700243dd81051a49000e004865506b636ec1db87bb020a000a005cc8f0012002c007801788ce2a9422c400f8012000402488510bb217e41528323001e052400b8ca500331e445ea8c071b5e20a2007c0090eae1cac23188510bb20a94000822903823944025828509aa3d8c426400b80122144000802101c600e43dd87c500070bbc3e8400180020a5400587e9109e158400d8003001e1f44159855d003e1684016400f801200043f480190036009c011800e804f0aa4196400f8012000414a800b0fd2006442785610036000c3f18027054a214400785d910ba0c92013c009052a000400587e9109e158400d80030fc614fc4f48171040a1bfc34986f91886053c39f8c968047157c80588868037002400082950fd2002c42785cb001a19242ae801b0fa2257c0dd8c8f105e007c2d085a90c022f9c0fa802a803f15747bf81750bb205c408f401b8ac220a438581bf0a7a1154045882e8033002c427800900020a543f488550f760ac42ae8023004e1f441a080290056006c00f815f00323264016c5f917ce21443cc81e913d1007e307801e8057218c240886480533db423c86010f4a0bbc7bf874710a2175c2d2806e804f1584001882880471c2c29e8c8f105d002e3f480010016037c004800b0ab2128414a80010f760ac4240802301ce022469c87d1105e06ec1128027040e0d2c13a86fe80470024000829500161eec15884810ab20b2c69c882f021e009c02b8022804f00244438067102d008e011802588be21da011c009054a29d200fc0090661002e00482950002002c2e5801f10aa002c2ac84a10bfe31343d38c8f1dc620bc1a4853d03523fc4408401f80161564250800d0bfe31343d387a30d2617d422f83cb191e3b2c771882f08ce0d241af83ed11d614f45f080611fe20bec42888d70fa5002e0658045100e00242ac85e10016225c3ec85ff0491002e00485590c06117c647816d105e0aa40d488548007021c14b4001852a002400185cb0002214415285d90606002c3fe886f003e0a844128f570eda14dc22a82df070e229a00fc00902921f8c02d8be680170024000800310a2172c18182990bf21764150800b1a3a15743f580ab0fc9002e29e8537105e01c443480ab1041000e001800b00120102001c009000e000442882a504fe09741198fb9044a090c001800f17da01ea005c009000e000442885d906060a6c005801f0ffa1f8c41282670649007e66787e8801700242ec87a50f461d5c3498d9117ce329401887e30f9a249c3c5400180020a5400687e9003a1c2a000c829000e1f4414a80090002182412d87e910aa14fc11281bb0aba3edc005873f029e310c0eb8e0d0ded002e64c81d7109a054440340018c2200140068fb7003e1fa42ae80010026001c11987d90fb618040b7800b0062387400c40139c9e219443382790026316200fc009001a09ec2e58009052a009438581bf004614f429b8455003e20bc7d28459047e387441040258fea1fdc4a5816f18b20b9c3d18e1d0d26334c3fc40238e1614dc00f88d71099007e29e882f1c3a22f2005c01f0019000600687e90aba3edc000829f1122219c29f86011a3a1ddc2f0802480030a54004800d0fd200040e98517001620ba000c00d0fd21574011800104f2195c11d829b001e34ac0a240018a2e05bc417886508c60002011c00d08aa0004727886504f20bb43008e1d02fe21a2000c00110550036004885480173874023400580122154004800b10a200340028133000e24c43dd82950046))) (q (ReplayFast.packedGroup 3 0x20fa008c0010006001c00788770021003e2b3845f191e113c77180ff1d9614cc1b0812502623fa40078c0f0e7d003e1af851f0796117c2f48018800f000c2f480010ace009c0078549045207047f58007122200541e58ee301fe0d7c607873f00332f441f640158002003c003801b002300340648010801f009c00d800f191e003400c8010801f0004010800f0292093401380030ace005477180751d9614cc01484330862300406c81108053009c00a876f0005009e00d80010042117c005800c802b006c0068011052a0054018401b800621dc06f80010042118c417800d0e32008a007c009000617a40008021001e) (q (ReplayFast.packedGroup 2 0x201c300895c8023000c0058e1d08c60004003800f0552008463e8877001a004c00a82950022080200ac009002d0046349896b0665002e0068015002220bc0008003000e003c01080030002002c0518022802b00040108829001a00040018007001e201c41782a9052a000c29e823f0bc2222423788ef003e) (ReplayFast.packedGroup 1 0x90002000c30880050662000c3088001004a0012000c0030016118c43b8001004200440018007001e0aa40068013052a3f6c285801d107e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21518 : (runProg 6 (evenMask 217) (s21518,get4 s21518 0) p21518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h48 h64 h71 h74 h77 h78 h91 h96 h106 h112 h120
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4341 u27 27) u48 48) u91 91) u112 112)
  have u66 := (R (R (R (R Z4342 u27 27) u48 48) u91 91) u112 112)
  have u3 := (R (R (R (R Z4343 u27 27) u48 48) u91 91) u112 112)
  have u67 := (R (R (R (R Z4344 u27 27) u48 48) u91 91) u112 112)
  have good : Claims4 f s21518 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5316 u27 27) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1146,(R (R Z6738 u30 30) u74 74),Z1146,Z1146⟩,Z2216,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z378 68),(R (R Z5725 u48 48) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1471 u30 30),(R Z7071 u74 74),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2438,Z3256⟩,⟨⟨Z712,(R Z6142 u74 74),Z712,Z712⟩,⟨Z1782,(R Z7304 u77 77),Z1782,Z1782⟩,(R u53 Z2721 53),Z3540⟩,⟨⟨Z956,Z6458,Z956,Z956⟩,⟨Z1971,(R Z7672 u64 64),Z1971,Z1971⟩,(R u120 Z2896 120),Z3841⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5397 u48 48) u112 112),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R Z1181 u71 71),(R Z6839 u30 30),(R Z1181 u71 71),(R Z1181 u71 71)⟩,(R (R Z2264 u42 42) u48 48),Z3086⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z5837,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R u78 Z1543 78),(R (R (R Z7136 u30 30) u64 64) u74 74),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u57 (R u53 Z2518 53) 57),Z3355⟩,⟨⟨Z737,(R Z6246 u77 77),Z737,Z737⟩,⟨(R u4 Z1822 4),(R Z7434 u30 30),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2741 117),Z3619⟩,⟨⟨(R u4 Z990 4),Z6522,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2026 u71 71),Z7727,(R Z2026 u71 71),(R Z2026 u71 71)⟩,(R u57 Z2914 57),Z3881⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z5476 u27 27) u91 91),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u121 Z1279 121),(R (R Z6916 u64 64) u71 71),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2320,Z3102⟩,⟨⟨(R u4 Z561 4),Z5986,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1595,Z7193,Z1595,Z1595⟩,Z2623,Z3417⟩,⟨⟨(R u1 Z814 1),Z6314,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),(R Z7522 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2763 53),Z3691⟩,⟨⟨(R u117 Z1053 117),Z6578,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2078 u112 112),(R Z7814 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z2935 121),(R (R Z4972 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z307 u3 3),(R (R Z5525 u48 48) u112 112),(R Z307 u3 3),(R Z307 u3 3)⟩,⟨(R Z1339 u74 74),(R Z6976 u71 71),(R Z1339 u74 74),(R Z1339 u74 74)⟩,(R u78 Z2383 78),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u78 Z692 78),(R Z6058 u71 71),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1692 65),(R Z7247 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2692 u56 56),Z3471⟩,⟨⟨Z899,Z6378,Z899,Z899⟩,⟨(R u117 Z1917 117),(R Z7594 u30 30),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u120 (R u117 Z2833 117) 120),Z3780⟩,⟨⟨Z1113,Z6654,Z1113,Z1113⟩,(R u106 Z2176 106),(R u57 Z2953 57),(R (R Z5176 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5322 u27 27) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1155,(R (R Z6747 u64 64) u74 74),Z1155,Z1155⟩,Z2222,(R u121 Z3028 121)⟩,⟨⟨(R u1 Z392 1),Z5738,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1475,(R (R Z7094 u64 64) u74 74),Z1475,Z1475⟩,Z2442,Z3263⟩,⟨⟨Z716,(R Z6162 u74 74),Z716,Z716⟩,⟨(R Z1790 u3 3),(R Z7344 u77 77),(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R u53 Z2725 53),Z3568⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z6474,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨Z1977,(R Z7684 u64 64),Z1977,Z1977⟩,(R u120 Z2900 120),Z3860⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R (R Z5424 u27 27) u48 48) u91 91) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u120 Z1212 120),Z6860,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u106 Z2271 106),Z3090⟩,⟨⟨Z532,(R (R Z5845 u48 48) u112 112),Z532,Z532⟩,⟨Z1553,(R Z7160 u74 74),Z1553,Z1553⟩,(R u121 (R u117 Z2551 117) 121),Z3375⟩,⟨⟨(R (R Z752 u71 71) u77 77),(R Z6266 u77 77),(R (R Z752 u71 71) u77 77),(R (R Z752 u71 71) u77 77)⟩,⟨(R u4 Z1831 4),(R (R Z7452 u30 30) u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2745 117),Z3637⟩,⟨⟨(R u68 Z1006 68),(R Z6532 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,(R Z7739 u30 30),Z2030,Z2030⟩,(R u57 Z2920 57),Z3885⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z5485 u27 27) u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1302,(R (R Z6928 u71 71) u77 77),Z1302,Z1302⟩,Z2332,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z577 68),Z6002,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1602 u91 91) u96 96),Z7206,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,Z2648,Z3424⟩,⟨⟨(R u65 Z849 65),Z6330,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z7554,Z1871,Z1871⟩,(R u120 (R u117 Z2783 117) 120),Z3726⟩,⟨⟨(R u117 Z1062 117),Z6606,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7851 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2939 121),(R (R Z5041 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z5566 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1413 32),(R (R Z6982 u30 30) u71 71),(R u32 Z1413 32),(R u32 Z1413 32)⟩,Z2412,Z3206⟩,⟨⟨(R u78 (R (R Z699 u74 74) u77 77) 78),(R Z6078 u71 71),(R u78 (R (R Z699 u74 74) u77 77) 78),(R u78 (R (R Z699 u74 74) u77 77) 78)⟩,⟨Z1712,(R Z7255 u30 30),Z1712,Z1712⟩,(R u120 Z2698 120),Z3495⟩,⟨⟨(R Z913 u66 66),(R Z6400 u64 64),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1937,(R Z7633 u30 30),Z1937,Z1937⟩,(R u117 Z2843 117),Z3794⟩,⟨⟨Z1118,(R Z6672 u64 64),Z1118,Z1118⟩,(R u106 (R Z2185 u74 74) 106),(R u121 (R u106 Z2975 106) 121),(R (R (R (R Z5215 u27 27) u48 48) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5333 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1162,(R Z6767 u77 77),Z1162,Z1162⟩,Z2228,Z3052⟩,⟨⟨(R u65 Z427 65),(R (R Z5789 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1496 u77 77),(R Z7115 u74 74),(R Z1496 u77 77),(R Z1496 u77 77)⟩,Z2446,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z720,Z6174,Z720,Z720⟩,⟨Z1803,(R Z7363 u77 77),Z1803,Z1803⟩,(R u53 Z2731 53),Z3591⟩,⟨⟨(R u4 Z976 4),(R Z6492 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1995,(R Z7694 u30 30),Z1995,Z1995⟩,(R u120 Z2904 120),Z3873⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5451 u27 27) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u120 Z1224 120),(R (R Z6892 u71 71) u74 74),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u106 Z2282 106),Z3094⟩,⟨⟨(R (R Z544 u67 67) u91 91),(R Z5954 u71 71),(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨(R u32 Z1561 32),(R Z7176 u77 77),(R u32 Z1561 32),(R u32 Z1561 32)⟩,Z2582,Z3384⟩,⟨⟨(R (R Z757 u71 71) u77 77),(R Z6286 u77 77),(R (R Z757 u71 71) u77 77),(R (R Z757 u71 71) u77 77)⟩,⟨(R u4 Z1837 4),Z7472,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2750 117),Z3645⟩,⟨⟨(R u68 Z1013 68),(R Z6546 u30 30),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z7758 u30 30) u64 64),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u57 Z2927 57),Z4921⟩⟩,⟨⟨⟨(R u78 Z274 78),(R (R (R (R Z5491 u27 27) u48 48) u91 91) u112 112),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1315,(R Z6935 u71 71),Z1315,Z1315⟩,(R Z2346 u77 77),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z590 68),(R Z6026 u64 64),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1612 32),Z7218,(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2663,Z3441⟩,⟨⟨Z882,(R Z6346 u64 64),Z882,Z882⟩,⟨(R u117 Z1900 117),(R Z7565 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2788 117),Z3735⟩,⟨⟨(R u117 Z1069 117),(R Z6626 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u121 Z2121 121),(R u121 Z2943 121),(R (R (R (R Z5095 u27 27) u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z5656 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z7000 u30 30) u64 64) u71 71),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2416,(R Z3233 u64 64)⟩,⟨⟨(R u78 (R Z704 u74 74) 78),(R Z6102 u74 74),(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R (R Z1738 u2 2) u42 42),Z7263,(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,(R u120 Z2703 120),Z3503⟩,⟨⟨Z917,Z6418,Z917,Z917⟩,⟨Z1959,(R Z7642 u64 64),Z1959,Z1959⟩,(R u117 Z2847 117),Z3803⟩,⟨⟨Z1124,(R Z6708 u64 64),Z1124,Z1124⟩,Z2189,(R u121 (R u106 Z2980 106) 121),Z5259⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5368,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1177,Z6825,Z1177,Z1177⟩,Z2238,(R Z3075 u64 64)⟩,⟨⟨(R (R Z464 u2 2) u42 42),(R (R Z5817 u48 48) u112 112),(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨Z1531,(R (R Z7128 u30 30) u74 74),Z1531,Z1531⟩,(R Z2450 u112 112),Z3341⟩,⟨⟨Z724,Z6210,Z724,Z724⟩,⟨(R Z1815 u67 67),(R (R Z7396 u64 64) u77 77),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u117 Z2737 117),Z3596⟩,⟨⟨(R u4 Z984 4),Z6502,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2005,(R Z7704 u64 64),Z2005,Z2005⟩,(R u120 Z2908 120),Z3877⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R (R Z5457 u27 27) u48 48) u91 91) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1245 57),(R (R Z6907 u30 30) u71 71),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2299,Z3098⟩,⟨⟨(R u4 Z554 4),Z5970,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1568,(R Z7184 u77 77),Z1568,Z1568⟩,Z2607,Z3390⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z6298,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u68 Z1853 68),Z7510,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2759 53),Z3683⟩,⟨⟨Z1023,(R Z6562 u30 30),Z1023,Z1023⟩,⟨(R u120 Z2062 120),(R (R Z7767 u30 30) u64 64),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z2931 121),Z4951⟩⟩,⟨⟨⟨(R Z302 u3 3),(R (R Z5498 u27 27) u91 91),(R Z302 u3 3),(R Z302 u3 3)⟩,⟨(R Z1335 u74 74),(R (R Z6945 u64 64) u71 71),(R Z1335 u74 74),(R Z1335 u74 74)⟩,(R (R (R Z2370 u14 14) u42 42) u48 48),Z3158⟩,⟨⟨(R Z620 u14 14),(R (R Z6038 u71 71) u77 77),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z7235,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,Z2674,Z3462⟩,⟨⟨Z892,Z6358,Z892,Z892⟩,⟨(R u117 Z1909 117),Z7574,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2819 53),Z3754⟩,⟨⟨(R Z1100 u30 30),Z6642,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u121 Z2128 121),(R u57 Z2947 57),(R (R Z5158 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z371 68),(R (R Z5691 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1446 u96 96),(R (R Z7033 u64 64) u71 71),(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2420,Z3242⟩,⟨⟨Z708,(R Z6122 u74 74),Z708,Z708⟩,⟨(R u106 Z1755 106),Z7288,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2707,Z3528⟩,⟨⟨(R (R Z942 u3 3) u27 27),(R Z6446 u64 64),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨Z1966,Z7653,Z1966,Z1966⟩,(R u120 Z2892 120),Z3833⟩,⟨⟨Z1129,(R Z6722 u71 71),Z1129,Z1129⟩,Z2196,(R u57 Z3000 57),(R (R Z5292 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5318 u27 27) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1148,(R Z6739 u74 74),Z1148,Z1148⟩,Z2217,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z379 68),(R (R Z5732 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1472 u30 30),(R (R Z7085 u30 30) u74 74),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2439,Z3258⟩,⟨⟨Z713,(R Z6146 u74 74),Z713,Z713⟩,⟨(R Z1787 u3 3),(R (R Z7306 u64 64) u77 77),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u53 Z2722 53),Z3546⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z6462,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨Z1973,(R Z7677 u64 64),Z1973,Z1973⟩,(R u120 Z2897 120),Z3854⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5400 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,(R (R Z6847 u30 30) u64 64),Z1182,Z1182⟩,(R Z2267 u48 48),Z3087⟩,⟨⟨(R Z515 u3 3),(R (R Z5838 u48 48) u112 112),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u78 Z1545 78),(R Z7138 u74 74),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u121 (R u117 Z2538 117) 121),Z3359⟩,⟨⟨Z738,(R Z6250 u77 77),Z738,Z738⟩,⟨(R u4 Z1825 4),Z7435,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2742 117),Z3620⟩,⟨⟨(R u68 Z999 68),Z6526,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2027 u71 71),(R Z7731 u64 64),(R Z2027 u71 71),(R Z2027 u71 71)⟩,(R u57 Z2916 57),Z3882⟩⟩,⟨⟨⟨(R Z251 u2 2),(R (R Z5478 u27 27) u91 91),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨(R u121 Z1280 121),(R (R Z6917 u71 71) u77 77),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2321,Z3103⟩,⟨⟨(R u4 Z563 4),(R Z5990 u30 30),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1599,Z7199,Z1599,Z1599⟩,Z2634,Z3418⟩,⟨⟨(R u65 Z840 65),Z6318,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1862 68),(R (R Z7530 u30 30) u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 (R u117 Z2780 117) 120),Z3696⟩,⟨⟨(R u117 Z1056 117),Z6590,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2083,Z7827,Z2083,Z2083⟩,(R u121 Z2936 121),(R (R Z5005 u48 48) u112 112)⟩⟩,⟨⟨⟨Z334,(R (R Z5535 u48 48) u112 112),Z334,Z334⟩,⟨(R Z1340 u74 74),(R Z6978 u71 71),(R Z1340 u74 74),(R Z1340 u74 74)⟩,(R u106 (R u78 Z2392 78) 106),(R Z3183 u30 30)⟩,⟨⟨(R u78 Z693 78),(R (R Z6062 u30 30) u71 71),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1698 65),(R Z7248 u30 30),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 Z2693 120),Z3472⟩,⟨⟨Z901,Z6382,Z901,Z901⟩,⟨Z1919,(R (R Z7596 u30 30) u64 64),Z1919,Z1919⟩,(R u120 (R u117 Z2834 117) 120),Z3784⟩,⟨⟨Z1114,Z6662,Z1114,Z1114⟩,(R u106 Z2179 106),(R u57 Z2955 57),(R (R Z5177 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5324 u27 27) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1156,(R Z6754 u30 30),Z1156,Z1156⟩,Z2223,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z395 1),Z5740,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1478,(R (R Z7108 u30 30) u74 74),Z1478,Z1478⟩,Z2443,(R u120 Z3292 120)⟩,⟨⟨Z717,(R (R Z6166 u64 64) u74 74),Z717,Z717⟩,⟨Z1797,(R (R Z7352 u64 64) u77 77),Z1797,Z1797⟩,(R u53 Z2726 53),Z3581⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6482,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1982,(R Z7686 u64 64),Z1982,Z1982⟩,(R u120 Z2901 120),Z3861⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5429 u27 27) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u120 Z1215 120),Z6871,(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R u106 Z2272 106),Z3091⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z5846 u48 48) u112 112),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u32 Z1555 32),(R Z7167 u74 74),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2560,Z3376⟩,⟨⟨(R (R Z753 u71 71) u77 77),(R Z6270 u77 77),(R (R Z753 u71 71) u77 77),(R (R Z753 u71 71) u77 77)⟩,⟨(R u4 Z1833 4),Z7458,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2747 117),Z3641⟩,⟨⟨(R u68 Z1008 68),(R Z6534 u30 30),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2031,(R (R Z7740 u30 30) u64 64),Z2031,Z2031⟩,(R u57 Z2921 57),Z3886⟩⟩,⟨⟨⟨Z264,(R (R Z5487 u27 27) u91 91),Z264,Z264⟩,⟨(R Z1310 u30 30),(R (R Z6929 u71 71) u77 77),(R Z1310 u30 30),(R Z1310 u30 30)⟩,Z2342,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z580 68),Z6006,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1603 u96 96),Z7211,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2649,Z3425⟩,⟨⟨(R u65 Z851 65),Z6334,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1874 53),Z7561,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2784 117),Z3727⟩,⟨⟨(R u117 Z1064 117),Z6610,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u121 (R u106 Z2115 106) 121),(R u121 Z2940 121),Z5076⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z5567 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1418 u27 27),(R Z6983 u71 71),(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2413,Z3209⟩,⟨⟨(R u78 (R (R Z700 u74 74) u77 77) 78),(R Z6090 u71 71),(R u78 (R (R Z700 u74 74) u77 77) 78),(R u78 (R (R Z700 u74 74) u77 77) 78)⟩,⟨(R (R Z1734 u2 2) u42 42),(R (R Z7256 u30 30) u64 64),(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,(R u120 Z2699 120),Z3498⟩,⟨⟨(R Z914 u66 66),Z6402,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1939,Z7634,Z1939,Z1939⟩,(R u117 Z2844 117),Z3795⟩,⟨⟨Z1119,Z6682,Z1119,Z1119⟩,(R u106 (R Z2186 u74 74) 106),(R u121 Z2976 121),(R (R Z5228 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5356 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1164,Z6787,Z1164,Z1164⟩,Z2233,Z3072⟩,⟨⟨(R u65 Z428 65),(R (R Z5796 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1497 u77 77),(R (R Z7117 u64 64) u74 74),(R Z1497 u77 77),(R Z1497 u77 77)⟩,Z2447,Z3331⟩,⟨⟨Z721,(R Z6194 u30 30),Z721,Z721⟩,⟨Z1808,(R Z7367 u77 77),Z1808,Z1808⟩,(R u53 Z2732 53),Z3593⟩,⟨⟨(R u4 Z978 4),(R Z6493 u30 30),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2001,(R Z7695 u30 30),Z2001,Z2001⟩,(R u120 Z2905 120),Z3874⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5453 u27 27) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1229 u96 96),(R (R Z6901 u71 71) u77 77),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u106 Z2284 106),Z3095⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R Z5958 u74 74),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨(R u32 Z1562 32),(R Z7177 u77 77),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2585,Z3385⟩,⟨⟨Z758,(R (R Z6290 u64 64) u77 77),Z758,Z758⟩,⟨(R u4 Z1838 4),(R Z7487 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2751 117),Z3647⟩,⟨⟨(R u68 Z1015 68),(R Z6550 u30 30),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z7762 u30 30) u64 64),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u57 Z2928 57),(R (R Z4937 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z277 u66 66),(R (R (R (R Z5492 u27 27) u48 48) u91 91) u112 112),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1316,(R Z6937 u71 71),Z1316,Z1316⟩,(R Z2347 u77 77),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z592 68),(R Z6028 u64 64),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1614 32),(R Z7228 u30 30),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2665,Z3443⟩,⟨⟨(R Z885 u2 2),(R Z6348 u64 64),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u117 Z1903 117),Z7567,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2789 117),Z3739⟩,⟨⟨Z1076,(R Z6628 u64 64),Z1076,Z1076⟩,(R u121 Z2123 121),(R u121 Z2944 121),(R (R Z5108 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R Z5680 u48 48) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z7006 u71 71),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,Z2417,(R Z3234 u64 64)⟩,⟨⟨Z705,(R (R Z6106 u74 74) u77 77),Z705,Z705⟩,⟨(R u106 Z1743 106),(R Z7264 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u120 Z2704 120),Z3505⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z6426,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1961,(R Z7643 u30 30),Z1961,Z1961⟩,(R u117 Z2848 117),Z3806⟩,⟨⟨Z1125,(R Z6710 u64 64),Z1125,Z1125⟩,Z2190,(R u121 Z2981 121),Z5263⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5383 u48 48) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1178 u71 71),(R Z6828 u64 64),(R Z1178 u71 71),(R Z1178 u71 71)⟩,Z2239,Z3083⟩,⟨⟨(R (R (R Z465 u2 2) u14 14) u42 42),(R (R Z5818 u48 48) u112 112),(R (R (R Z465 u2 2) u14 14) u42 42),(R (R (R Z465 u2 2) u14 14) u42 42)⟩,⟨(R u78 Z1532 78),(R (R Z7129 u30 30) u74 74),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R Z2451 u112 112),Z3351⟩,⟨⟨Z725,(R Z6234 u77 77),Z725,Z725⟩,⟨(R Z1816 u67 67),(R Z7424 u30 30),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u117 Z2738 117),Z3613⟩,⟨⟨(R u4 Z986 4),Z6506,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2008,(R Z7717 u64 64),Z2008,Z2008⟩,(R u120 Z2909 120),Z3878⟩⟩,⟨⟨⟨(R (R Z225 u71 71) u77 77),(R (R Z5461 u27 27) u91 91),(R (R Z225 u71 71) u77 77),(R (R Z225 u71 71) u77 77)⟩,⟨(R u121 Z1268 121),(R Z6908 u71 71),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2316,Z3099⟩,⟨⟨(R u4 Z555 4),Z5974,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1569,(R Z7185 u77 77),Z1569,Z1569⟩,Z2608,Z3412⟩,⟨⟨(R u78 Z785 78),Z6302,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u68 Z1854 68),(R Z7511 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2760 53),Z3684⟩,⟨⟨(R u53 Z1027 53),(R (R Z6566 u30 30) u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u120 Z2066 120),(R (R Z7768 u30 30) u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 Z2932 121),(R (R (R (R Z4959 u27 27) u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R Z303 u3 3),(R (R Z5500 u27 27) u91 91),(R Z303 u3 3),(R Z303 u3 3)⟩,⟨Z1336,(R Z6955 u71 71),Z1336,Z1336⟩,(R u106 Z2379 106),(R Z3179 u64 64)⟩,⟨⟨(R Z621 u14 14),(R Z6042 u71 71),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1659,(R Z7237 u64 64),Z1659,Z1659⟩,Z2680,Z3465⟩,⟨⟨Z894,(R Z6362 u30 30),Z894,Z894⟩,⟨(R u117 Z1911 117),Z7576,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2820 53),Z3756⟩,⟨⟨Z1103,Z6646,Z1103,Z1103⟩,(R u106 Z2164 106),(R u57 Z2948 57),(R (R Z5165 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z372 68),(R (R Z5692 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1447,(R (R Z7035 u64 64) u71 71),Z1447,Z1447⟩,Z2421,Z3243⟩,⟨⟨Z709,(R Z6126 u74 74),Z709,Z709⟩,⟨(R Z1761 u66 66),(R Z7291 u64 64),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u120 Z2709 120),Z3531⟩,⟨⟨Z944,(R Z6448 u64 64),Z944,Z944⟩,⟨Z1968,Z7658,Z1968,Z1968⟩,(R u120 Z2893 120),Z3835⟩,⟨⟨Z1134,(R Z6725 u71 71),Z1134,Z1134⟩,Z2198,(R u57 Z3001 57),(R (R Z5296 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5319 u27 27) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1151,(R Z6744 u74 74),Z1151,Z1151⟩,Z2220,(R u121 Z3026 121)⟩,⟨⟨Z387,(R (R Z5736 u48 48) u112 112),Z387,Z387⟩,⟨Z1473,(R Z7086 u74 74),Z1473,Z1473⟩,Z2440,Z3259⟩,⟨⟨Z714,(R Z6150 u74 74),Z714,Z714⟩,⟨(R Z1788 u3 3),(R Z7340 u77 77),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u53 Z2723 53),Z3563⟩,⟨⟨(R Z966 u67 67),Z6466,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1974,(R Z7681 u64 64),Z1974,Z1974⟩,(R u120 Z2898 120),Z3858⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5402 u48 48) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1184 32),Z6849,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R (R Z2268 u42 42) u48 48),Z3088⟩,⟨⟨(R (R Z517 u3 3) u27 27),(R (R Z5841 u48 48) u112 112),(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨(R u78 Z1546 78),(R Z7139 u74 74),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u121 (R u117 Z2544 117) 121),Z3372⟩,⟨⟨Z741,(R (R Z6254 u30 30) u77 77),Z741,Z741⟩,⟨(R u4 Z1827 4),(R Z7443 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2743 117),Z3633⟩,⟨⟨(R u68 Z1002 68),(R Z6529 u64 64),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2028 u71 71),(R Z7733 u30 30),(R Z2028 u71 71),(R Z2028 u71 71)⟩,(R u57 Z2917 57),Z3883⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R (R Z5480 u27 27) u91 91),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R Z1282 u91 91),(R (R Z6921 u71 71) u77 77),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2322,Z3104⟩,⟨⟨(R u4 Z564 4),Z5994,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z7201 u64 64),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,Z2639,Z3420⟩,⟨⟨(R u65 Z843 65),Z6322,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1863 68),Z7532,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u120 (R u117 Z2781 117) 120),Z3716⟩,⟨⟨(R u117 Z1058 117),(R Z6600 u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2095 57),Z7837,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2937 121),(R (R Z5022 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5552 u48 48) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1394,(R Z6979 u71 71),Z1394,Z1394⟩,(R u106 (R u78 Z2393 78) 106),Z3200⟩,⟨⟨(R u78 Z694 78),(R Z6070 u71 71),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u65 Z1700 65),(R Z7249 u30 30),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2696,Z3489⟩,⟨⟨Z908,Z6394,Z908,Z908⟩,⟨Z1924,Z7627,Z1924,Z1924⟩,(R u120 (R u117 Z2835 117) 120),Z3786⟩,⟨⟨Z1115,Z6666,Z1115,Z1115⟩,(R u106 Z2183 106),(R u121 Z2973 121),(R (R Z5201 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5325 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1157,Z6755,Z1157,Z1157⟩,Z2224,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z396 1),Z5744,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1484,(R Z7109 u74 74),Z1484,Z1484⟩,Z2444,(R u120 Z3295 120)⟩,⟨⟨Z718,(R (R Z6168 u64 64) u74 74),Z718,Z718⟩,⟨Z1799,(R (R Z7359 u30 30) u77 77),Z1799,Z1799⟩,(R u53 Z2728 53),Z3585⟩,⟨⟨Z970,Z6486,Z970,Z970⟩,⟨Z1984,(R Z7687 u64 64),Z1984,Z1984⟩,(R u120 Z2902 120),Z3866⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5443 u27 27) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u120 Z1218 120),Z6878,(R u120 Z1218 120),(R u120 Z1218 120)⟩,Z2276,Z3092⟩,⟨⟨(R Z541 u67 67),(R (R Z5852 u48 48) u112 112),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u32 Z1556 32),(R (R Z7171 u64 64) u74 74),(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2576,Z3380⟩,⟨⟨(R Z754 u77 77),(R Z6274 u77 77),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u4 Z1834 4),Z7461,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2748 117),Z3642⟩,⟨⟨(R u68 Z1010 68),(R Z6538 u30 30),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2034,(R (R Z7747 u30 30) u64 64),Z2034,Z2034⟩,(R u57 Z2922 57),Z4905⟩⟩,⟨⟨⟨(R u78 Z268 78),(R (R (R (R Z5488 u27 27) u48 48) u91 91) u112 112),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1311 u30 30),(R (R (R Z6931 u64 64) u71 71) u77 77),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R Z2344 u77 77),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z581 68),Z6018,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7214 u64 64),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z2660,Z3427⟩,⟨⟨Z859,Z6338,Z859,Z859⟩,⟨(R u53 Z1879 53),Z7562,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2785 117),Z3729⟩,⟨⟨(R u117 Z1065 117),Z6618,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u121 (R u106 Z2117 106) 121),(R u121 Z2941 121),(R (R Z5081 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5570 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1435,(R (R Z6991 u64 64) u71 71),Z1435,Z1435⟩,Z2414,Z3211⟩,⟨⟨(R u78 (R (R Z701 u74 74) u77 77) 78),(R (R Z6098 u64 64) u71 71),(R u78 (R (R Z701 u74 74) u77 77) 78),(R u78 (R (R Z701 u74 74) u77 77) 78)⟩,⟨(R Z1735 u2 2),Z7258,(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2700,Z3500⟩,⟨⟨(R Z915 u66 66),Z6406,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1942,Z7640,Z1942,Z1942⟩,(R u117 Z2845 117),Z3797⟩,⟨⟨Z1121,(R Z6688 u64 64),Z1121,Z1121⟩,(R u106 (R Z2187 u74 74) 106),(R u121 Z2977 121),Z5234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5357,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1166,Z6803,Z1166,Z1166⟩,Z2234,(R Z3073 u64 64)⟩,⟨⟨(R (R Z436 u74 74) u77 77),(R (R Z5800 u48 48) u112 112),(R (R Z436 u74 74) u77 77),(R (R Z436 u74 74) u77 77)⟩,⟨(R Z1498 u77 77),(R Z7119 u74 74),(R Z1498 u77 77),(R Z1498 u77 77)⟩,(R Z2448 u112 112),Z3337⟩,⟨⟨Z722,Z6202,Z722,Z722⟩,⟨(R Z1813 u67 67),(R Z7368 u77 77),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u53 Z2735 53),Z3594⟩,⟨⟨(R u4 Z980 4),(R Z6494 u30 30),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2003,(R (R Z7696 u30 30) u64 64),Z2003,Z2003⟩,(R u120 Z2906 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5455 u27 27) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1235,(R Z6902 u71 71),Z1235,Z1235⟩,(R Z2293 u112 112),Z3096⟩,⟨⟨(R u4 Z548 4),Z5962,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1563 32),(R Z7179 u77 77),(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2601,Z3386⟩,⟨⟨(R u32 Z764 32),(R (R Z6292 u64 64) u77 77),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u68 Z1848 68),Z7501,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2752 117),Z3651⟩,⟨⟨(R u68 Z1016 68),(R Z6554 u30 30),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u120 Z2059 120),(R Z7763 u30 30),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z2929 57),Z4938⟩⟩,⟨⟨⟨Z289,(R (R (R (R Z5493 u27 27) u48 48) u91 91) u112 112),Z289,Z289⟩,⟨Z1319,(R Z6940 u71 71),Z1319,Z1319⟩,Z2348,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z612,(R (R Z6030 u71 71) u74 74),Z612,Z612⟩,⟨(R u32 Z1623 32),Z7229,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2666,Z3445⟩,⟨⟨(R Z887 u2 2),Z6350,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u117 Z1905 117),(R Z7568 u30 30),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2817 53),Z3741⟩,⟨⟨Z1088,Z6630,Z1088,Z1088⟩,(R u121 Z2125 121),(R u121 Z2945 121),(R (R Z5131 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z352 4),(R (R Z5687 u48 48) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z7008 u64 64) u71 71),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,Z2418,(R Z3235 u64 64)⟩,⟨⟨Z706,(R Z6110 u74 74),Z706,Z706⟩,⟨(R u106 Z1746 106),Z7268,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u120 Z2705 120),Z3506⟩,⟨⟨(R Z940 u3 3),Z6430,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1963,(R Z7649 u30 30),Z1963,Z1963⟩,(R u120 Z2890 120),Z3823⟩,⟨⟨Z1126,(R Z6716 u71 71),Z1126,Z1126⟩,Z2194,(R u121 (R u106 Z2982 106) 121),(R (R Z5278 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z5387,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1179 u71 71),Z6830,(R Z1179 u71 71),(R Z1179 u71 71)⟩,Z2241,Z3084⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),(R (R Z5821 u48 48) u112 112),(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨(R u78 Z1534 78),(R (R Z7131 u30 30) u74 74),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R Z2452 u112 112),Z3352⟩,⟨⟨Z729,(R Z6238 u77 77),Z729,Z729⟩,⟨(R Z1817 u67 67),Z7428,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u117 Z2739 117),Z3614⟩,⟨⟨(R u4 Z987 4),Z6510,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2024,Z7720,Z2024,Z2024⟩,(R u120 Z2910 120),Z3879⟩⟩,⟨⟨⟨Z228,(R (R Z5473 u27 27) u91 91),Z228,Z228⟩,⟨(R u121 Z1270 121),(R Z6913 u71 71),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2318,Z3100⟩,⟨⟨(R u4 Z557 4),Z5978,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1593,(R (R Z7187 u64 64) u77 77),Z1593,Z1593⟩,Z2611,Z3413⟩,⟨⟨(R u78 Z786 78),Z6306,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u68 Z1857 68),Z7513,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2761 53),Z3689⟩,⟨⟨(R u53 Z1032 53),(R (R Z6568 u30 30) u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u120 Z2068 120),Z7805,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2933 121),(R (R Z4963 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z304 u3 3),(R (R Z5507 u27 27) u91 91),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨(R Z1337 u74 74),(R (R Z6961 u30 30) u71 71),(R Z1337 u74 74),(R Z1337 u74 74)⟩,(R u106 Z2380 106),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z622 u14 14),(R Z6046 u71 71),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u1 Z1663 1),(R Z7238 u30 30),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2689 u56 56),Z3469⟩,⟨⟨Z895,Z6370,Z895,Z895⟩,⟨(R u117 Z1913 117),(R Z7577 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2821 53),Z3763⟩,⟨⟨Z1105,(R Z6650 u64 64),Z1105,Z1105⟩,(R u106 Z2167 106),(R u57 Z2950 57),(R (R Z5172 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z373 68),Z5695,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1469 u30 30),(R Z7038 u74 74),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2423 u48 48),Z3244⟩,⟨⟨Z710,(R (R Z6130 u30 30) u74 74),Z710,Z710⟩,⟨Z1765,(R Z7296 u77 77),Z1765,Z1765⟩,(R u120 Z2710 120),Z3534⟩,⟨⟨Z947,Z6450,Z947,Z947⟩,⟨Z1969,(R Z7659 u64 64),Z1969,Z1969⟩,(R u120 Z2894 120),Z3837⟩,⟨⟨Z1135,(R Z6727 u71 71),Z1135,Z1135⟩,Z2207,(R u57 Z3002 57),(R (R Z5297 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5320 u27 27) u48 48) u91 91) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1153,(R Z6745 u74 74),Z1153,Z1153⟩,Z2221,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5737 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1474,(R Z7091 u74 74),Z1474,Z1474⟩,Z2441,Z3260⟩,⟨⟨Z715,(R Z6158 u74 74),Z715,Z715⟩,⟨(R Z1789 u3 3),(R (R Z7342 u64 64) u77 77),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u53 Z2724 53),Z3566⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z6470,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z1975,Z7682,Z1975,Z1975⟩,(R u120 Z2899 120),Z3859⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5423 u27 27) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1205 u56 56),Z6854,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u106 Z2270 106),Z3089⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R (R Z5842 u48 48) u112 112),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨(R Z1548 u96 96),(R (R Z7144 u64 64) u74 74),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3373⟩,⟨⟨Z750,(R Z6262 u77 77),Z750,Z750⟩,⟨(R u4 Z1828 4),(R Z7444 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2744 117),Z3635⟩,⟨⟨(R u68 Z1004 68),(R Z6530 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2029 u71 71),(R Z7734 u30 30),(R Z2029 u71 71),(R Z2029 u71 71)⟩,(R u57 Z2918 57),Z3884⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R (R (R Z5481 u27 27) u48 48) u91 91) u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1288,(R (R Z6923 u71 71) u77 77),Z1288,Z1288⟩,Z2323,Z3105⟩,⟨⟨(R u4 Z566 4),Z5998,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7205 u30 30),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z2646,Z3422⟩,⟨⟨(R u65 Z845 65),Z6326,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),Z7548,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u120 (R u117 Z2782 117) 120),Z3719⟩,⟨⟨(R u117 Z1059 117),Z6602,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2102 57),Z7849,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2938 121),(R (R Z5029 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z5559 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1407 32),(R (R Z6981 u64 64) u71 71),(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2401,Z3205⟩,⟨⟨(R u78 Z698 78),(R Z6074 u71 71),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1706,(R Z7254 u30 30),Z1706,Z1706⟩,(R u120 Z2697 120),Z3493⟩,⟨⟨(R Z911 u66 66),(R Z6398 u64 64),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1935,(R Z7629 u64 64),Z1935,Z1935⟩,(R u120 (R u117 Z2836 117) 120),Z3789⟩,⟨⟨Z1116,(R Z6670 u64 64),Z1116,Z1116⟩,(R u106 (R Z2184 u74 74) 106),(R u121 Z2974 121),(R (R Z5214 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5326 u27 27) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1160,(R Z6763 u64 64),Z1160,Z1160⟩,Z2225,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z398 1),Z5745,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1495,(R Z7114 u74 74),Z1495,Z1495⟩,Z2445,(R u120 Z3301 120)⟩,⟨⟨Z719,(R Z6170 u77 77),Z719,Z719⟩,⟨Z1802,(R (R (R Z7361 u30 30) u64 64) u77 77),Z1802,Z1802⟩,(R u53 Z2729 53),Z3589⟩,⟨⟨(R u4 Z973 4),(R Z6490 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1986,(R Z7688 u30 30),Z1986,Z1986⟩,(R u120 Z2903 120),Z3868⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R (R (R Z5447 u27 27) u48 48) u91 91) u112 112),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u120 Z1221 120),(R Z6882 u64 64),(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z2278,Z3093⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z5895,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R u32 Z1557 32),(R Z7173 u77 77),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2581,Z3382⟩,⟨⟨(R (R Z755 u71 71) u77 77),(R Z6282 u77 77),(R (R Z755 u71 71) u77 77),(R (R Z755 u71 71) u77 77)⟩,⟨(R u4 Z1836 4),Z7466,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2749 117),Z3644⟩,⟨⟨(R u68 Z1012 68),(R Z6542 u30 30),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2052 u48 48),(R (R Z7753 u30 30) u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z2926 57),(R (R Z4906 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u78 Z269 78),(R (R (R (R Z5489 u27 27) u48 48) u91 91) u112 112),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1314 u30 30),(R Z6934 u71 71),(R Z1314 u30 30),(R Z1314 u30 30)⟩,(R Z2345 u77 77),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z589 68),Z6022,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1611 32),(R Z7217 u30 30),(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2661,Z3428⟩,⟨⟨Z864,Z6342,Z864,Z864⟩,⟨(R u53 Z1885 53),(R Z7563 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2786 117),Z3733⟩,⟨⟨(R u117 Z1067 117),Z6622,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u121 (R u106 Z2119 106) 121),(R u121 Z2942 121),(R (R Z5090 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z5571 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1436,(R (R Z6998 u30 30) u71 71),Z1436,Z1436⟩,Z2415,(R Z3232 u64 64)⟩,⟨⟨(R u78 (R (R Z703 u74 74) u77 77) 78),(R (R Z6100 u64 64) u71 71),(R u78 (R (R Z703 u74 74) u77 77) 78),(R u78 (R (R Z703 u74 74) u77 77) 78)⟩,⟨(R (R Z1736 u2 2) u42 42),Z7262,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,Z2701,Z3501⟩,⟨⟨(R Z916 u66 66),(R Z6410 u30 30),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1957,Z7641,Z1957,Z1957⟩,(R u117 Z2846 117),Z3801⟩,⟨⟨Z1122,(R Z6700 u64 64),Z1122,Z1122⟩,(R u106 (R Z2188 u74 74) 106),(R u121 (R u106 Z2978 106) 121),(R (R Z5251 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5366 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1176 u71 71),(R Z6819 u30 30),(R Z1176 u71 71),(R Z1176 u71 71)⟩,Z2236,(R Z3074 u64 64)⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R (R Z5801 u48 48) u112 112),(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨(R Z1499 u77 77),(R (R Z7127 u64 64) u74 74),(R Z1499 u77 77),(R Z1499 u77 77)⟩,(R Z2449 u112 112),Z3339⟩,⟨⟨Z723,Z6206,Z723,Z723⟩,⟨(R Z1814 u67 67),(R Z7392 u77 77),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u53 Z2736 53),Z3595⟩,⟨⟨(R u4 Z982 4),Z6498,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2004,Z7702,Z2004,Z2004⟩,(R u120 Z2907 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5456 u27 27) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R Z6906 u71 71),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2295,Z3097⟩,⟨⟨(R u4 Z551 4),(R Z5966 u77 77),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1567,(R Z7182 u77 77),Z1567,Z1567⟩,Z2602,Z3388⟩,⟨⟨(R u32 Z766 32),Z6294,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u68 Z1851 68),Z7508,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2758 53),Z3682⟩,⟨⟨Z1018,(R Z6558 u30 30),Z1018,Z1018⟩,⟨Z2060,(R (R Z7765 u30 30) u64 64),Z2060,Z2060⟩,(R u121 Z2930 121),Z4950⟩⟩,⟨⟨⟨Z301,(R (R Z5496 u27 27) u91 91),Z301,Z301⟩,⟨Z1325,(R Z6943 u71 71),Z1325,Z1325⟩,Z2356,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z615,(R Z6034 u71 71),Z615,Z615⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z7234,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,Z2668,Z3446⟩,⟨⟨(R Z888 u2 2),Z6354,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u117 Z1907 117),Z7569,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2818 53),Z3743⟩,⟨⟨(R Z1098 u30 30),Z6634,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u121 Z2126 121),Z2946,(R (R Z5141 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R (R Z5688 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z7031 u71 71),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,Z2419,Z3237⟩,⟨⟨Z707,(R Z6118 u74 74),Z707,Z707⟩,⟨(R u106 Z1752 106),Z7287,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2706,Z3527⟩,⟨⟨(R (R Z941 u3 3) u27 27),Z6442,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z1965,(R (R Z7651 u30 30) u64 64),Z1965,Z1965⟩,(R u120 Z2891 120),Z3830⟩,⟨⟨Z1127,(R (R Z6721 u30 30) u71 71),Z1127,Z1127⟩,Z2195,Z2999,(R (R Z5285 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R (R Z5390 u48 48) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1180 u71 71),Z6836,(R Z1180 u71 71),(R Z1180 u71 71)⟩,Z2242,Z3085⟩,⟨⟨Z493,(R (R Z5822 u48 48) u112 112),Z493,Z493⟩,⟨(R u78 Z1536 78),(R (R Z7135 u30 30) u74 74),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u57 (R u53 Z2512 53) 57),Z3353⟩,⟨⟨Z731,(R Z6242 u77 77),Z731,Z731⟩,⟨Z1818,(R Z7433 u64 64),Z1818,Z1818⟩,(R u117 Z2740 117),Z3615⟩,⟨⟨(R u4 Z989 4),Z6514,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2025 u71 71),(R Z7726 u64 64),(R Z2025 u71 71),(R Z2025 u71 71)⟩,(R u120 Z2911 120),Z3880⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R (R (R Z5474 u27 27) u48 48) u91 91) u112 112),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨(R u121 Z1271 121),(R Z6914 u71 71),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2319,Z3101⟩,⟨⟨(R u4 Z560 4),Z5982,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1594,Z7191,Z1594,Z1594⟩,Z2613,Z3415⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z6310 u30 30),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u68 Z1859 68),Z7520,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2762 53),Z3690⟩,⟨⟨(R u53 Z1038 53),Z6570,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u120 Z2072 120),Z7812,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z2934 121),Z4971⟩⟩,⟨⟨⟨(R Z306 u3 3),(R (R Z5508 u27 27) u91 91),(R Z306 u3 3),(R Z306 u3 3)⟩,⟨(R Z1338 u74 74),(R (R Z6972 u30 30) u71 71),(R Z1338 u74 74),(R Z1338 u74 74)⟩,(R u106 (R u78 Z2381 78) 106),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z623 u14 14),(R Z6054 u71 71),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1689 65),Z7239,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2691 u56 56),Z3470⟩,⟨⟨Z897,Z6374,Z897,Z897⟩,⟨(R u117 Z1914 117),Z7586,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2822 53),Z3778⟩,⟨⟨Z1110,(R Z6652 u64 64),Z1110,Z1110⟩,(R u106 Z2173 106),(R u57 Z2951 57),(R (R Z5173 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z377 68),(R (R Z5718 u48 48) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1470 u30 30),(R Z7042 u74 74),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2425 u48 48),Z3247⟩,⟨⟨Z711,(R Z6138 u74 74),Z711,Z711⟩,⟨Z1770,(R Z7298 u77 77),Z1770,Z1770⟩,Z2716,Z3538⟩,⟨⟨Z950,(R Z6454 u30 30),Z950,Z950⟩,⟨Z1970,(R Z7666 u64 64),Z1970,Z1970⟩,(R u120 Z2895 120),Z3839⟩,⟨⟨Z1137,(R (R Z6730 u64 64) u71 71),Z1137,Z1137⟩,Z2210,(R u57 Z3010 57),(R (R Z5315 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21518 ok21518)
