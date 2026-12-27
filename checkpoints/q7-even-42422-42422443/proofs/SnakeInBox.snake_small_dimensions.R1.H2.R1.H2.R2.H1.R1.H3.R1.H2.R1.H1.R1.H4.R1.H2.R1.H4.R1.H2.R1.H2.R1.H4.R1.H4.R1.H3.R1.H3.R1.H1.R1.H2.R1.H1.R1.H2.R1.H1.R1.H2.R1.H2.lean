import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s31795 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 13825064988) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 9298240002412830916708) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 990888686185218086) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793767374980) (lf 131948911755269) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071952929991475342) (lf 963869282075574316) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132505178579089) (lf 639588117061419020) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007267) (lf 120959432949822) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 1080962874132037637) (lf 1543675923) (lf 1543675923)) (node (lf 12416622761) (lf 131953073193006) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 828740400922951694) (lf 14564384921) (lf 14564384921)) (lf 1711436586065756268)) (node (node (lf 15944730714125) (lf 15033491552) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543875) (lf 125356808634426) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563297027211302) (lf 846759197478977558) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309867))) (node (node (node (lf 1204363) (lf 3539303) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 1135039055815114780) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132676) (lf 16845471756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484301) (lf 114360350015526) (lf 16980484301) (lf 16980484301))) (node (node (lf 24740957888523) (lf 3624239109) (lf 24740957888523) (lf 24740957888523)) (node (lf 3691421747) (lf 1026922976333217836) (lf 3691421747) (lf 3691421747)) (node (lf 14832836819) (lf 6789140486433576091660) (lf 14832836819) (lf 14832836819)) (node (lf 8121131109) (lf 118760544075846) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182836929063844724740) (lf 1105974) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399648923) (lf 113261777895476) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305037) (lf 84672327663636) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 2080563215) (lf 16107217008) (lf 2080563215) (lf 2080563215)) (node (lf 118211393151171) (lf 126457528238156) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642341) (lf 990882088310046746) (lf 66528037642341) (lf 66528037642341)) (lf 3424565))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (node (lf 837765199679471754) (lf 918821190502891550) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813078204559) (lf 16845668388) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 990906279042613296) (lf 1974385) (lf 1974385))) (node (node (lf 81605370723245044590043142) (lf 136348368306220) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 93091568025198314593337380) (lf 1135032458745249836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269854691476) (lf 103363488743436) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 8121147495)) (node (node (lf 963857191810515078) (lf 12483338298) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 68723570810909) (lf 13690830902) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 101165002326036) (lf 1843297) (lf 1843297)) (lf 3293455)) (node (node (lf 2886000675) (lf 1080950779503951900) (lf 2886000675) (lf 2886000675)) (node (lf 5973352521) (lf 131955220676686) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388457) (lf 10335272986) (lf 132506789388457) (lf 132506789388457)) (lf 3522875))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 123155906297886) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192777) (lf 16845865020) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919587504) (lf 114361557975096) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288473615) (lf 1080959575597105159) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424645268) (lf 102266258800686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 7305586271203111387150) (lf 118211661586583) (lf 118211661586583)) (lf 136905775456441)) (node (node (lf 1777817) (lf 117653784674309) (lf 1777817) (lf 1777817)) (node (lf 12617973936) (lf 8265060181606887161914) (lf 12617973936) (lf 12617973936)) (node (lf 107598678076773038304280644) (lf 84672461881366) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244315)) (node (node (lf 8412526037914533249156) (lf 1008905279020367900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 1080989262411497562) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 990893084097576996) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490125)))) (node (node (node (node (lf 155659) (lf 3490145) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 126450683035676) (lf 7046766631) (lf 7046766631)) (node (lf 112713566560397) (lf 138553766936676) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 7674674288259443916838) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812062219) (lf 229383) (lf 1812062219) (lf 1812062219)) (node (lf 11215841098488869093392) (lf 1080962874132037676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8265082710607389065360) (lf 6789068428839538032652) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023651) (lf 13288128574) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 12080685108) (lf 10403094675) (lf 10403094675)) (node (lf 136901614280857) (lf 98962086740020) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762043033) (lf 9529966606) (lf 136903762043033) (lf 136903762043033)) (lf 14020088513050675347516)) (node (node (lf 1279055281468424212) (lf 1117018059967332357) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 15369609413) (lf 9298276008120105762874) (lf 15369609413) (lf 15369609413)) (node (lf 135805324288167) (lf 936831191234363414) (lf 135805324288167) (lf 135805324288167)) (lf 3457325))) (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 810734797835304990) (lf 15637881001) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 1022418280415428628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 828759092620623920) (lf 7584211023) (lf 7584211023))) (node (node (lf 42334217805837) (lf 102263507337260) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170915) (lf 1117004865827602476) (lf 12148170915) (lf 12148170915)) (node (lf 14832787605) (lf 6494001588452941152268) (lf 14832787605) (lf 14832787605)) (node (lf 7852564533) (lf 14765654096) (lf 7852564533) (lf 7852564533))) (node (node (lf 30238650343447) (lf 102260621656069) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126003273486385306) (lf 8855446060660679245876) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 138553499295948) (lf 738671706910261268) (lf 138553499295948) (lf 138553499295948)) (lf 3227913)) (node (node (lf 10671579279) (lf 16644104312) (lf 10671579279) (lf 10671579279)) (node (lf 7896134315035445444742) (lf 8265105228598277226574) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751488355205487591464) (lf 990888685379911706) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424567))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 8855274911780210950174) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781587041621250719886) (lf 15235072038) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992464) (lf 14765391920) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113810124972175) (lf 1089580) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973740181) (lf 1135039055815114796) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 8560172032700990390284) (lf 1761367) (lf 1761367)) (lf 7986798647)) (node (node (lf 5972893719) (lf 1080976068271767557) (lf 5972893719) (lf 5972893719)) (node (lf 139100906021045) (lf 131948912263222) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101305049) (lf 882786895388983316) (lf 15101305049) (lf 15101305049)) (lf 3227925)) (node (node (lf 11476983971) (lf 95660598984732) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 1080981565830021206) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803241) (lf 14765211674) (lf 136905372803241) (lf 136905372803241)) (lf 3195205))) (node (node (node (lf 1384583) (lf 2953019397) (lf 1384583) (lf 1384583)) (node (lf 97318524510375) (lf 136350046027806) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085573325) (lf 16845946950) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085497268139327664) (lf 127555697705016) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5436219409) (lf 11678031918) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 8265069182209072152622) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068054) (lf 990876589946519566) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 136905641107641)) (node (node (lf 50029859676187) (lf 14362402902) (lf 50029859676187) (lf 50029859676187)) (node (lf 13624713411) (lf 8265069188806141919290) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 90170020102166) (lf 130307766132933) (lf 130307766132933)) (lf 3440925)) (node (node (lf 56628540203047) (lf 102258474139676) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198019) (lf 16643981402) (lf 13893198019) (lf 13893198019)) (node (lf 1941707) (lf 7969840206738331500580) (lf 1941707) (lf 1941707)) (lf 3244369)))) (node (node (node (node (lf 548899) (lf 3424613) (lf 548899) (lf 548899)) (node (lf 3825606697) (lf 1135030259721961500) (lf 3825606697) (lf 3825606697)) (node (lf 114912724033677) (lf 136354877866086) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 846767993571999782) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 10603446277) (lf 13624254603) (lf 13624254603)) (node (lf 11879702697) (lf 6040240172) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 82472767504396) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 15570108478) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 125353251864630) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 8855274923874838855732) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 990906276760911886) (lf 16711885001) (lf 16711885001)) (lf 1139548161054703804)) (node (node (lf 1302559) (lf 15301640197) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 9150512914241415659596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 108861718052886) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408175))) (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (node (lf 3959791659) (lf 1134993975837818910) (lf 3959791659) (lf 3959791659)) (node (lf 44535523106831) (lf 1022408384944848918) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 103365904662576) (lf 7449731119) (lf 7449731119))) (node (node (lf 79174300680324) (lf 117656804573228) (lf 79174300680324) (lf 79174300680324)) (node (lf 837768498751226002) (lf 13825065004) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16443449541) (lf 96766418878476) (lf 16443449541) (lf 16443449541)) (node (lf 16712114357) (lf 15571058792) (lf 16712114357) (lf 16712114357))) (node (node (lf 84023517546404981246148614) (lf 1026922978682372154) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064504365) (lf 125356405981236) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510272591) (lf 6789194534027151147028) (lf 6510272591) (lf 6510272591)) (lf 3195149)) (node (node (lf 1302673) (lf 86864371630108) (lf 1302673) (lf 1302673)) (node (lf 1646665) (lf 13825163342) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 101165404979226) (lf 128108608659657) (lf 128108608659657)) (lf 3227961))) (node (node (node (lf 335879) (lf 3219847) (lf 335879) (lf 335879)) (node (lf 90673421238059478307651596) (lf 8265060166213724373022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 1022420481854636088) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 103366441533496) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 113811198697611) (lf 95666571755566) (lf 113811198697611) (lf 113811198697611)) (node (lf 103916265447573) (lf 16912449580) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 118756651761676) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975)) (node (node (lf 10268893333) (lf 13691297868) (lf 10268893333) (lf 10268893333)) (node (lf 34638576148511) (lf 15301640246) (lf 34638576148511) (lf 34638576148511)) (node (lf 827491) (lf 9932619796) (lf 827491) (lf 827491)) (lf 3162391)) (node (node (lf 55528894308389) (lf 123151745122332) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270277) (lf 125358687682646) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 747687702258040868) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211591))) (node (node (node (lf 1384581) (lf 98959536390149) (lf 1384581) (lf 1384581)) (node (lf 131403519221903) (lf 95663551791148) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595529) (lf 2056412) (lf 132505178595529) (lf 132505178595529)) (node (lf 974947) (lf 108864268189756) (lf 974947) (lf 974947))) (node (node (lf 14026940559) (lf 837768495663366196) (lf 14026940559) (lf 14026940559)) (node (lf 31339772813353) (lf 11677679662) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 90169483231246) (lf 1777753) (lf 1777753)) (lf 1121531563521802424)) (node (node (lf 85232590831888008332066826) (lf 136347495645189) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 1080966172667232314) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 990883187553255446) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195173)) (node (node (lf 96218610196643) (lf 1008908577555300380) (lf 96218610196643) (lf 96218610196643)) (node (lf 42336231399437) (lf 125359358771296) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958091) (lf 936838887815757860) (lf 1958091) (lf 1958091)) (lf 3227993)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 15301640220) (lf 11879653543) (lf 11879653543)) (node (lf 130306960629957) (lf 138554572243056) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980517101) (lf 120957419634726) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476885643) (lf 95666437472300) (lf 11476885643) (lf 11476885643)) (node (lf 16174686377) (lf 927843783054671916) (lf 16174686377) (lf 16174686377)) (node (lf 1728707) (lf 990876589812301836) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 14765555780) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 136348368306230) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 8855355988668131672116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187843141784) (lf 127552879132686) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3195139)) (node (node (lf 34636696870927) (lf 15435874309) (lf 34636696870927) (lf 34636696870927)) (node (lf 127007083520195) (lf 8412724216084984234060) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243941) (lf 14765178902) (lf 62129454243941) (lf 62129454243941)) (lf 3211569))) (node (node (node (lf 1220741) (lf 3457393) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 95668115193886) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300559) (lf 1022408385884373028) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 7674728336952530599984) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 125351036813317) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 136347495645228) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482261) (lf 846753699920838668) (lf 16443482261) (lf 16443482261)) (lf 2007269)) (node (node (lf 711652314142883974) (lf 1116994970222804997) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 68723570860077) (lf 138550545711156) (lf 68723570860077) (lf 68723570860077)) (node (lf 6107619359) (lf 96766955749396) (lf 6107619359) (lf 6107619359)) (lf 3162383)) (node (node (lf 1843345) (lf 837756396002066460) (lf 1843345) (lf 1843345)) (node (lf 7047028807) (lf 8855464089352839921742) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 891797393312825370) (lf 136904835915977) (lf 136904835915977)) (lf 3391803))) (node (node (node (lf 335889) (lf 3441021) (lf 335889) (lf 335889)) (node (lf 34637904994343) (lf 117658348077086) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750395977) (lf 1130511271226540092) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057856721) (lf 120958627594296) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7600842263877932630150) (lf 1008901983103090734) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857885867424759972) (lf 927837185984872494) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 6124985643284297842702) (lf 119311441748119) (lf 119311441748119)) (lf 13872496543863466164312)) (node (node (lf 1253525) (lf 1135020364855738446) (lf 1253525) (lf 1253525)) (node (lf 12685090993) (lf 16912449590) (lf 12685090993) (lf 12685090993)) (node (lf 1859779) (lf 14765162516) (lf 1859779) (lf 1859779)) (lf 3293463)) (node (node (lf 125906229436579) (lf 95661135872028) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638143177) (lf 138552827412566) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 990888686051000356) (lf 892971) (lf 892971)) (lf 3375437))) (node (node (node (lf 1646737) (lf 102263507337244) (lf 1646737) (lf 1646737)) (node (lf 1071953480082866342) (lf 98959670804524) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123709085556937) (lf 6051171644292049518604) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 14765490236) (lf 679987) (lf 679987))) (node (node (lf 1450129) (lf 98965106933812) (lf 1450129) (lf 1450129)) (node (lf 11511025036863824265240) (lf 125356003328046) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691900403601495359512) (lf 6936768483318561112078) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1007707)) (node (node (lf 86871821664394) (lf 1106010) (lf 86871821664394) (lf 86871821664394)) (node (lf 112713432342723) (lf 8855446063959214129210) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 828744798969462806) (lf 1892455) (lf 1892455)) (lf 3227943)) (node (node (lf 8486285992611741450374) (lf 1008918473160097820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827885064449117683724) (lf 138553498501216) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056395) (lf 14765293604) (lf 2056395) (lf 2056395)) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 14362001436) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301387) (lf 131956697071716) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194661) (lf 8560081975002093977638) (lf 7584194661) (lf 7584194661))) (node (node (lf 1006739467) (lf 136347495137285) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 98962086723628) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 990869992742436876) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007251) (lf 13153894462) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 1116991671687872517) (lf 1812111379) (lf 1812111379)) (node (lf 12416622745) (lf 136351119769646) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509769) (lf 101164599672846) (lf 123709622509769) (lf 123709622509769)) (lf 14020088513050675347516)) (node (node (lf 33537051025429) (lf 1035953267547095140) (lf 33537051025429) (lf 33537051025429)) (node (lf 13758963909) (lf 126456320278586) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777095) (lf 103364159832086) (lf 131407277777095) (lf 131407277777095)) (lf 3375405))) (node (node (node (lf 1335435) (lf 3260777) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 16107044892) (lf 15637749925) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 15234875406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135039063399366860) (lf 14765309990) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 42333143932939) (lf 8925921324) (lf 42333143932939) (lf 42333143932939)) (node (lf 3959857203) (lf 1080966172666970156) (lf 3959857203) (lf 3959857203)) (node (lf 14564352197) (lf 6936714439023520940044) (lf 14564352197) (lf 14564352197)) (node (lf 8121131061) (lf 14765572166) (lf 8121131061) (lf 8121131061))) (node (node (lf 12147925139) (lf 918836583665713157) (lf 12147925139) (lf 12147925139)) (node (lf 103916399583387) (lf 117659824472116) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980386013) (lf 6125057704176870785044) (lf 16980386013) (lf 16980386013)) (lf 3383707)) (node (node (lf 4228112407) (lf 16643981317) (lf 4228112407) (lf 4228112407)) (node (lf 127007486173379) (lf 131955086458956) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227529) (lf 90170288537626) (lf 62129454227529) (lf 62129454227529)) (lf 3473717))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 963857187447685150) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405532684431) (lf 1130506871703568422) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856716849) (lf 8560226095687728234544) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723245044522893318) (lf 136347495268359) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 93091568007182266614972436) (lf 15301640236) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1098997070428668052) (lf 120955674804236) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 8121147479)) (node (node (lf 1253401) (lf 12483354682) (lf 1253401) (lf 1253401)) (node (lf 68723570745373) (lf 1080977167783411766) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510288977) (lf 846758097967349780) (lf 6510288977) (lf 6510288977)) (lf 3326223)) (node (node (lf 11208532131) (lf 1116979577059786780) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 136353267253326) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 107762474844186) (lf 136904835899593) (lf 136904835899593)) (lf 3309887))) (node (node (node (lf 1106053) (lf 8925708295) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122169894) (lf 125354929586206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 1859646) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8892402629997261095088) (lf 990910677626060856) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435957263) (lf 1116988374025961518) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930791) (lf 7600977388355065577518) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116066455) (lf 82472901722126) (lf 135804116066455) (lf 135804116066455)) (lf 136905775325369)) (node (node (lf 14564139161) (lf 1008923973335646294) (lf 14564139161) (lf 14564139161)) (node (lf 1597507) (lf 8855355991966666555450) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 6125057705276382412822) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277083)) (node (node (lf 1026919682161262724) (lf 1026919677798285340) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893214411) (lf 15301640282) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 8560118002699601379364) (lf 1958125) (lf 1958125)) (lf 3539277)))) (node (node (node (node (lf 286731) (lf 3514795) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 131948912263196) (lf 3288670245) (lf 3288670245)) (node (lf 121509793849485) (lf 9298240003512342544486) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501029) (lf 990893084231794726) (lf 8389501029) (lf 8389501029))) (node (node (lf 9597722763) (lf 1105948) (lf 9597722763) (lf 9597722763)) (node (lf 91882494582086001678942224) (lf 12080021548) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8855446076609906966672) (lf 666609714825691148) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023635) (lf 13959299134) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 12080021511) (lf 12013707411) (lf 12013707411)) (node (lf 16711622825) (lf 1035926877187260468) (lf 16711622825) (lf 16711622825)) (node (lf 15101272265) (lf 107761669537806) (lf 15101272265) (lf 15101272265)) (lf 139104664395965)) (node (node (lf 1279055281468424204) (lf 1117018060839911524) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8412634141899923931268) (lf 136351925076026) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608413863) (lf 972859988790198294) (lf 128108608413863) (lf 128108608413863)) (lf 3506477))) (node (node (node (lf 1597603) (lf 3441003) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 837756396002181150) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854109071898083468) (lf 1022420479438716948) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 990893084902883376) (lf 7584210991) (lf 7584210991))) (node (node (lf 80999653353768227677749252) (lf 112155286667269) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 13690830892) (lf 12148170899) (lf 12148170899)) (node (lf 14832836805) (lf 747674508118507532) (lf 14832836805) (lf 14832836805)) (node (lf 16980582645) (lf 127557308317776) (lf 16980582645) (lf 16980582645))) (node (node (lf 47832447049751) (lf 1008908577555300357) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224218816401005428890) (lf 9298167918430513791028) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510305367) (lf 90169885884436) (lf 6510305367) (lf 6510305367)) (lf 3260681)) (node (node (lf 10671546511) (lf 16912449541) (lf 10671546511) (lf 10671546511)) (node (lf 8486430125394151096454) (lf 8855401038958056620110) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205353373736) (lf 96767358402586) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473719))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 9150422816960100646942) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1071971074416656526) (lf 16845684774) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312605488510992432) (lf 127555160834096) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113811198713999) (lf 360455) (lf 113811198713999) (lf 113811198713999)) (node (lf 103915996995749) (lf 16107044908) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973401671) (lf 8560226075896518934540) (lf 5973401671) (lf 5973401671)) (lf 7986667575)) (node (node (lf 3825410069) (lf 1117004865827602437) (lf 3825410069) (lf 3825410069)) (node (lf 16980091061) (lf 737334) (lf 16980091061) (lf 16980091061)) (node (lf 15101305041) (lf 891794094777942036) (lf 15101305041) (lf 15101305041)) (lf 3277077)) (node (node (lf 12013854883) (lf 98959536521244) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 14362034262) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063176) (lf 127553684439066) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227973))) (node (node (node (lf 1646727) (lf 8925839388) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 138549069316126) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178595533) (lf 16846028880) (lf 132505178595533) (lf 132505178595533)) (node (lf 958563) (lf 891816085010497596) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 11678048302) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 113261375242286) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 84671925010446) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136904835801273)) (node (node (lf 50031738724379) (lf 123151745499141) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 8855364999165921312826) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 6936723451720333836310) (lf 128108474179749) (lf 128108474179749)) (lf 3473693)) (node (node (lf 88858040197222780681601030) (lf 136347495350300) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893197963) (lf 16912449626) (lf 13893197963) (lf 13893197963)) (node (lf 1941675) (lf 103365099356196) (lf 1941675) (lf 1941675)) (lf 3342673)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 15033171996) (lf 7046832169) (lf 7046832169)) (node (lf 130306960662733) (lf 138553901154406) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389500973) (lf 103365233573926) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403045515) (lf 10604290078) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 123151745204268) (lf 11879702673) (lf 11879702673)) (node (lf 6107619411) (lf 6125012663782550487052) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 108864805060676) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 125353386082358) (lf 14161207443) (lf 14161207443)) (node (lf 34638710399003) (lf 102266661453876) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711884953) (lf 114358739402766) (lf 16711884953) (lf 16711884953)) (lf 1139548161054572732)) (node (node (lf 17044242358287) (lf 15301910628) (lf 17044242358287) (lf 17044242358287)) (node (lf 98531217821732469624815622) (lf 113263388508236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076843046387410583718) (lf 990906277297782806) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457327))) (node (node (node (lf 303109) (lf 3375473) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 10603560990) (lf 3959808043) (lf 3959808043)) (node (lf 5436465167) (lf 16845553686) (lf 5436465167) (lf 5436465167)) (node (lf 16175194343) (lf 882802288551772208) (lf 16175194343) (lf 16175194343))) (node (node (lf 918813498284261508) (lf 6040158213) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482805) (lf 14362001452) (lf 1482805) (lf 1482805)) (node (lf 14564237461) (lf 828739301411323916) (lf 14564237461) (lf 14564237461)) (lf 16980549861)) (node (node (lf 84023517546408279848181766) (lf 1035930177802911802) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 33539064504349) (lf 126455917625396) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510272543) (lf 6936768486617095995412) (lf 6510272543) (lf 6510272543)) (lf 3244301)) (node (node (lf 15100797073) (lf 783713199668314140) (lf 15100797073) (lf 15100797073)) (node (lf 4899528773) (lf 8412724217184495861838) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803303) (lf 846761396502233114) (lf 136905372803303) (lf 136905372803303)) (lf 3277113))) (node (node (node (lf 598023) (lf 3375485) (lf 598023) (lf 598023)) (node (lf 90673421238057828838834188) (lf 112160789856286) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412365) (lf 1130506872911527992) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074449) (lf 882806686598283320) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113811198828687) (lf 837765197128482862) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716973625493) (lf 8855247898978539700270) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151127) (lf 1044956069225103372) (lf 5839151127) (lf 5839151127)) (lf 136356019618006)) (node (node (lf 1253527) (lf 13691314252) (lf 1253527) (lf 1253527)) (node (lf 34638576082975) (lf 15435874358) (lf 34638576082975) (lf 34638576082975)) (node (lf 843875) (lf 107762072190996) (lf 843875) (lf 843875)) (lf 3211543)) (node (node (lf 55528894341157) (lf 125351036813340) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 126458199326806) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579047833768) (lf 91270471270436) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227975))) (node (node (node (lf 1646725) (lf 3624108037) (lf 1646725) (lf 1646725)) (node (lf 96218744414351) (lf 1008901980485435436) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353743) (lf 15571116136) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 990906279847919676) (lf 974899) (lf 974899))) (node (node (lf 1187981) (lf 918833285130780677) (lf 1187981) (lf 1187981)) (node (lf 31339772813337) (lf 8855446057362144362542) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769431) (lf 6936723447322287325198) (lf 66526963769431) (lf 66526963769431)) (lf 1121531562716496056)) (node (node (lf 102815008776339) (lf 737285) (lf 102815008776339) (lf 102815008776339)) (node (lf 55530505183301) (lf 1116994970223067194) (lf 55530505183301) (lf 55530505183301)) (node (lf 8707908163813707907236) (lf 91269531746326) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227941)) (node (node (lf 127005338443943) (lf 1080966172666970140) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 126458870415456) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958059) (lf 11006361636) (lf 1958059) (lf 1958059)) (lf 3277145)))) (node (node (node (node (lf 1138823) (lf 3408231) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 1117019159478976540) (lf 12416524455) (lf 12416524455)) (node (lf 121509793800333) (lf 138555109113976) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 11140579366) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624369291) (lf 95666571690028) (lf 13624369291) (lf 13624369291)) (node (lf 16174686353) (lf 963872580610506796) (lf 16174686353) (lf 16174686353)) (node (lf 1728659) (lf 8559982881516640485388) (lf 1728659) (lf 1728659)) (node (lf 9224480056518695862450) (lf 127556503011396) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 136348502523958) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 112162266251316) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107586587) (lf 82473304375316) (lf 6107586587) (lf 6107586587)) (lf 3293443)) (node (node (lf 2080595983) (lf 15436128358) (lf 2080595983) (lf 2080595983)) (node (lf 118211393167559) (lf 123158993305676) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755045) (lf 127553416003606) (lf 66527500755045) (lf 66527500755045)) (lf 3244337))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 6862999530218191224862) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967751) (lf 1022418281489170468) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911023) (lf 8560172052492199690288) (lf 16040911023) (lf 16040911023))) (node (node (lf 43433863667727) (lf 125353251864620) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638464533) (lf 737324) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443285653) (lf 7674692288364302270476) (lf 16443285653) (lf 16443285653)) (lf 16443547829)) (node (node (lf 7895918115861830975622) (lf 1116994971095728186) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860061) (lf 1135009369000722486) (lf 68723570860061) (lf 68723570860061)) (node (lf 6107553823) (lf 828743699457835028) (lf 6107553823) (lf 6107553823)) (lf 3211535)) (node (node (lf 123155906756752) (lf 918821190502694940) (lf 123155906756752) (lf 123155906756752)) (node (lf 5436416069) (lf 125358150811726) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915945) (lf 936833390257618970) (lf 136904835915945) (lf 136904835915945)) (lf 3440955))) (node (node (node (lf 598033) (lf 3473789) (lf 598033) (lf 598033)) (node (lf 26941189316623) (lf 1080950779504443422) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 1022435875286089788) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057660081) (lf 12348538936) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7600842271574581174406) (lf 1026916381478387758) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 9002857885867424759956) (lf 1008901980485500974) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 666610814337318926) (lf 135804250415303) (lf 135804250415303)) (lf 13872496543863466164280)) (node (node (lf 12416393365) (lf 13825064965) (lf 12416393365) (lf 12416393365)) (node (lf 1548473) (lf 7600977394952135344186) (lf 1548473) (lf 1548473)) (node (lf 1859747) (lf 127553281785876) (lf 1859747) (lf 1859747)) (lf 3326231)) (node (node (lf 125906229469349) (lf 11677319196) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 1026943867054456922) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 8560081973902582349860) (lf 909387) (lf 909387)) (lf 3391821))) (node (node (node (lf 1384601) (lf 112155286536197) (lf 1384601) (lf 1384601)) (node (lf 8781442908838841073806) (lf 837768490630152236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178579145) (lf 6124958620587021942796) (lf 132505178579145) (lf 132505178579145)) (node (lf 111830139851395718072385586) (lf 127555966140476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1712273) (lf 1008905279020367877) (lf 1712273) (lf 1712273)) (node (lf 94300641405253634983526424) (lf 8855473078959908634670) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101272279) (lf 7674638246268285353998) (lf 15101272279) (lf 15101272279)) (lf 1007675)) (node (node (lf 102265185853586) (lf 1026943867054456837) (lf 102265185853586) (lf 102265185853586)) (node (lf 13490495683) (lf 9298167921729048674362) (lf 13490495683) (lf 13490495683)) (node (lf 57731273252903) (lf 7674674279463350894614) (lf 57731273252903) (lf 57731273252903)) (lf 3260711)) (node (node (lf 1035920284480454790) (lf 13690830876) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531386380) (lf 9150621013826612281444) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056363) (lf 127554355527716) (lf 2056363) (lf 2056363)) (lf 3440987))))) (node (node (node (node (node (lf 90119) (lf 3342687) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 123151745499164) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082829) (lf 9298276031209849946212) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389533805) (lf 96768163708966) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812045835) (lf 229381) (lf 1812045835) (lf 1812045835)) (node (lf 26941189365777) (lf 1008905279020367916) (lf 26941189365777) (lf 26941189365777)) (node (lf 132506252353681) (lf 78074720927756) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007219) (lf 936857579513495614) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 1116991671687872519) (lf 1812127763) (lf 1812127763)) (node (lf 16711622837) (lf 138550143057966) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930391) (lf 103363622961166) (lf 136904298930391) (lf 136904298930391)) (lf 1711436586065756220)) (node (node (lf 33537051025421) (lf 1080989262411497477) (lf 33537051025421) (lf 33537051025421)) (node (lf 125907840344261) (lf 9298239979323086733370) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777063) (lf 882787994900611094) (lf 131407277777063) (lf 131407277777063)) (lf 3391789))) (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 16643981340) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 16845488142) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 127554489745446) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 9060139052) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959873587) (lf 1116994970222805036) (lf 3959873587) (lf 3959873587)) (node (lf 14564352149) (lf 738667308863750156) (lf 14564352149) (lf 14564352149)) (node (lf 8389566565) (lf 127556637229126) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147957909) (lf 918836587491065914) (lf 12147957909) (lf 12147957909)) (node (lf 1126003273486450858) (lf 1080962874132348980) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103322218701) (lf 6493992585651732906004) (lf 139103322218701) (lf 139103322218701)) (lf 3178761)) (node (node (lf 4228112399) (lf 16644087928) (lf 4228112399) (lf 4228112399)) (node (lf 127008023044291) (lf 136353133035596) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642313) (lf 747682204699901978) (lf 66528037642313) (lf 66528037642313)) (lf 3522869))) (node (node (node (lf 581639) (lf 3375481) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 86867458834462) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071971074416656582) (lf 1022425978204897318) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129722499121) (lf 114361021104176) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 96216999387275) (lf 138547525812268) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025196665124454420) (lf 1135033558256893996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269451923604) (lf 9395748876) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 8121147447)) (node (node (lf 1677910037) (lf 112156226453509) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 13825065014) (lf 12685107381) (lf 12685107381)) (node (lf 193520556769360) (lf 8560136008302017871892) (lf 193520556769360) (lf 193520556769360)) (lf 3178773)) (node (node (lf 11476967587) (lf 1134993975837704220) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 138552290541646) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899561) (lf 114359544709146) (lf 136904835899561) (lf 136904835899561)) (lf 3350935))) (node (node (node (lf 1187975) (lf 136348368306183) (lf 1187975) (lf 1187975)) (node (lf 91277957880799342247591950) (lf 126454441230366) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 101553901283135817486237712) (lf 2056254) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919390896) (lf 118759604551736) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473613) (lf 1135002772669693998) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930775) (lf 8265060175009817395246) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108004270019068102) (lf 6125012664882062114830) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 136905641238745)) (node (node (lf 1269787) (lf 14362001413) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 9150503897146556252218) (lf 4765294659) (lf 4765294659)) (node (lf 107598382910851810972958756) (lf 6936714444521079078934) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3375389)) (node (node (lf 1026919682362613892) (lf 1080962874132037660) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13758980291) (lf 15435874394) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 101166076067876) (lf 1941731) (lf 1941731)) (lf 3178833)))) (node (node (node (node (lf 548875) (lf 3375461) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 737308) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301381) (lf 131956831289446) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 8560118003799113007142) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403029131) (lf 86870478733342) (lf 10403029131) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 102258474139692) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855446076609906933904) (lf 7231790286609372577804) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023603) (lf 14496235582) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 12080701492) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 12080037940) (lf 16711622809) (lf 16711622809)) (node (lf 16711950553) (lf 990900779202691086) (lf 16711950553) (lf 16711950553)) (lf 139104127525053)) (node (node (lf 10478020865789331144716) (lf 1117018059967332359) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630279) (lf 138550948364346) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 120956345892886) (lf 135805189808295) (lf 135805189808295)) (lf 3522861))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 918821190502809630) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1130511268542185492) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 8560118009296671146032) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000833945388945089052676) (lf 112159112134700) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 1035941170838618156) (lf 12550824099) (lf 12550824099)) (node (lf 16443482329) (lf 7231916387398939181068) (lf 16443482329) (lf 16443482329)) (node (lf 16712114405) (lf 14765719640) (lf 16712114405) (lf 16712114405))) (node (node (lf 84022336846697872777953286) (lf 1026922976333217797) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1126002723126591642) (lf 123157382692916) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510305359) (lf 747678906165018644) (lf 6510305359) (lf 6510305359)) (lf 3293449)) (node (node (lf 87421510402190) (lf 16912523388) (lf 87421510402190) (lf 87421510402190)) (node (lf 8486466154191170060422) (lf 117661569302606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404901) (lf 828746997992718362) (lf 132506789404901) (lf 132506789404901)) (lf 3522871))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 9297996769550045495326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071971074416623758) (lf 15235153968) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 111225344864161882050265136) (lf 846777889176649784) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 96217938911371) (lf 1105964) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996995733) (lf 1135043453861691436) (lf 103915996995733) (lf 103915996995733)) (node (lf 7986683991) (lf 114358605185036) (lf 7986683991) (lf 7986683991)) (lf 16712130791)) (node (node (lf 5972893717) (lf 1135019265344110668) (lf 5972893717) (lf 5972893717)) (node (lf 138551150198964) (lf 1080987063388209206) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101272273) (lf 936830091722735636) (lf 15101272273) (lf 15101272273)) (lf 3293461)) (node (node (lf 8338730055520019054755) (lf 102258474057756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 8855446079352376918102) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063144) (lf 6789149506826970382372) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342661))) (node (node (node (lf 1187973) (lf 95666437472284) (lf 1187973) (lf 1187973)) (node (lf 97318524477583) (lf 810743593928343596) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858316945) (lf 16846094424) (lf 114912858316945) (lf 114912858316945)) (node (lf 958547) (lf 12616974396) (lf 958547) (lf 958547))) (node (node (lf 1187983) (lf 98964972421172) (lf 1187983) (lf 1187983)) (node (lf 93696104730988573316399126) (lf 8855401021365870575662) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108004270018969750) (lf 6936714440123032567822) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1121531563521933528)) (node (node (lf 50031738740763) (lf 125351037190149) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 113262180548666) (lf 14161600707) (lf 14161600707)) (node (lf 130307497435301) (lf 7305658333195195957270) (lf 130307497435301) (lf 130307497435301)) (lf 3490077)) (node (node (lf 88859811084653856798556166) (lf 442396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 927853687049044106) (lf 8486529217773582450784) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958115) (lf 882795691482005540) (lf 1958115) (lf 1958115)) (lf 3178841)))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 1035953265466703900) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301325) (lf 9298276037806919712880) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 882796790993633318) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476787339) (lf 10603446279) (lf 11476787339) (lf 11476787339)) (node (lf 16174686383) (lf 138546787041324) (lf 16174686383) (lf 16174686383)) (node (lf 6107586579) (lf 6493947545257412608012) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 114362363281476) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 126452897726518) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 7600977391653600460852) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930377) (lf 118756785979406) (lf 136904298930377) (lf 136904298930377)) (lf 1139548160517701820)) (node (node (lf 34636696870935) (lf 15301927012) (lf 34636696870935) (lf 34636696870935)) (node (lf 98531217821735768226848774) (lf 117661435084876) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 114359276273686) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522863))) (node (node (node (lf 565253) (lf 3408241) (lf 565253) (lf 565253)) (node (lf 90067113590792198824411146) (lf 8855220868584682405918) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302181903) (lf 10335576090) (lf 5302181903) (lf 5302181903)) (node (lf 16175194319) (lf 120958090723376) (lf 16175194319) (lf 16175194319))) (node (node (lf 112159649513604) (lf 9060433964) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339638579221) (lf 123151745499180) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443449493) (lf 990893082486964236) (lf 16443449493) (lf 16443449493)) (lf 2072821)) (node (node (lf 87421443301523) (lf 1080966172666970117) (lf 87421443301523) (lf 87421443301523)) (node (lf 68723570860085) (lf 131953475846196) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510207007) (lf 792714902438805524) (lf 6510207007) (lf 6510207007)) (lf 3260685)) (node (node (lf 1843359) (lf 810734797835190300) (lf 1843359) (lf 1843359)) (node (lf 5436416071) (lf 8855446074954330406990) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404873) (lf 103364428267546) (lf 132506789404873) (lf 132506789404873)) (lf 3309881))) (node (node (node (lf 139269) (lf 3391869) (lf 139269) (lf 139269)) (node (lf 90673421238059478307602444) (lf 113260301500446) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62127843434573) (lf 15235219512) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074417) (lf 891813885987242040) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6420178585566483398790) (lf 918829990421299246) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915996881045) (lf 98967723868206) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839052823) (lf 14765096972) (lf 5839052823) (lf 5839052823)) (lf 2039929)) (node (node (lf 12416393367) (lf 963883579015348302) (lf 12416393367) (lf 12416393367)) (node (lf 34638307647519) (lf 16107044918) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876195) (lf 114359142055956) (lf 1876195) (lf 1876195)) (lf 3227927)) (node (node (lf 88253503491431971867082756) (lf 131948911886364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564335817) (lf 131955757547606) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052578913616040) (lf 6789194542823244169252) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260743))) (node (node (node (lf 1253521) (lf 9060139036) (lf 1253521) (lf 1253521)) (node (lf 131403384938639) (lf 1080959575597105196) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085573265) (lf 16846225512) (lf 123709085573265) (lf 123709085573265)) (node (lf 811091) (lf 114361826410556) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 963869285364187188) (lf 11879456909) (lf 11879456909)) (node (lf 66524279136309) (lf 123156980039726) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769417) (lf 990883187016384526) (lf 66526963769417) (lf 66526963769417)) (lf 1121530463204868280)) (node (node (lf 102815008776331) (lf 1089626) (lf 102815008776331) (lf 102815008776331)) (node (lf 11953832472922519257092) (lf 1135009369000984634) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003056068993060733092) (lf 96767089967126) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309861)) (node (node (lf 127005338427555) (lf 12482723868) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124497688531386436) (lf 131956428636256) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859787) (lf 114360215797796) (lf 1859787) (lf 1859787)) (lf 3342681)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 15435874332) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 1022420478901846028) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484325) (lf 108862791794726) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 98959536521221) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1080961229026295952) (lf 102260621656108) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134467) (lf 84671790792716) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 990906280519008326) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 442373) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124557991190806554) (lf 8265069185507607035956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6107521051) (lf 6789095454835348815892) (lf 6107521051) (lf 6107521051)) (lf 3416479)) (node (node (lf 4228112411) (lf 15436144742) (lf 4228112411) (lf 4228112411)) (node (lf 127007486189767) (lf 9150611993433217990732) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642343) (lf 6125057707475405668378) (lf 66528037642343) (lf 66528037642343)) (lf 3309873))) (node (node (node (lf 1613957) (lf 3539313) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 9297969747952281223198) (lf 12550758563) (lf 12550758563)) (node (lf 114912858267791) (lf 1022420480512458788) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040714415) (lf 107763951239216) (lf 16040714415) (lf 16040714415))) (node (node (lf 81604190059559036492267526) (lf 126452763508780) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538661720085) (lf 1135030259721961516) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269854691524) (lf 7969840193544191967244) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 2007221)) (node (node (lf 963853893275631750) (lf 1135009369739460666) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538661785629) (lf 12482723894) (lf 33538661785629) (lf 33538661785629)) (node (lf 5839118367) (lf 990893083023835156) (lf 5839118367) (lf 5839118367)) (lf 3244303)) (node (node (lf 1335331) (lf 927828389891653660) (lf 1335331) (lf 1335331)) (node (lf 5973286981) (lf 8855473096552094679118) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803301) (lf 972862187813453850) (lf 136905372803301) (lf 136905372803301)) (lf 3473723))) (node (node (node (lf 598041) (lf 3506557) (lf 598041) (lf 598041)) (node (lf 34637904994319) (lf 1116979577060278302) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 1130522266342981692) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 107764488110136) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187857) (lf 1080959575597105157) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 1080959575597170734) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 990873291411587086) (lf 119311441649815) (lf 119311441649815)) (lf 13872496543863466033208)) (node (node (lf 14563877013) (lf 13825515598) (lf 14563877013) (lf 14563877013)) (node (lf 1548465) (lf 7896125300132025040954) (lf 1548465) (lf 1548465)) (node (lf 1876069) (lf 6936669408524805292054) (lf 1876069) (lf 1876069)) (lf 3162395)) (node (node (lf 810740302977712260) (lf 98959670804508) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5302231115) (lf 1080987063388209242) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 96768029491236) (lf 811051) (lf 811051)) (lf 3440973))) (node (node (node (lf 1646745) (lf 6040027141) (lf 1646745) (lf 1646745)) (node (lf 1071953480082866318) (lf 918833285130780716) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 132506252353741) (lf 6789041407241773760524) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023669) (lf 891820483057057854) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 1008905281637974068) (lf 14027202705) (lf 14027202705)) (node (lf 11511308765289750265880) (lf 126455514972206) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14564384969) (lf 990888684574605326) (lf 14564384969) (lf 14564384969)) (lf 2072827)) (node (node (lf 102265185853578) (lf 1035951068658057312) (lf 102265185853578) (lf 102265185853578)) (node (lf 13758931139) (lf 123157785346106) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 990893083158052886) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309863)) (node (node (lf 1035923583082487942) (lf 1008919572671741980) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12249124496039062568972) (lf 9298194966416557129828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1663147) (lf 6789194543922755797030) (lf 1663147) (lf 1663147)) (lf 3473755))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 125351037190172) (lf 3825541159) (lf 3825541159)) (node (lf 121509793849541) (lf 136354743648356) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194637) (lf 6936804525309719674918) (lf 7584194637) (lf 7584194637))) (node (node (lf 2885787659) (lf 1089564) (lf 2885787659) (lf 2885787659)) (node (lf 62125695688749) (lf 1026919677798285356) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609906966728) (lf 6051198665889813790732) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056439) (lf 972886377069330494) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 12080021509) (lf 10134659219) (lf 10134659219)) (node (lf 136901614280873) (lf 837768490630168628) (lf 136901614280873) (lf 136901614280873)) (node (lf 136903762043081) (lf 120955809021966) (lf 136903762043081) (lf 136903762043081)) (lf 1711436586065690684)) (node (node (lf 33537050976269) (lf 1080989263820882020) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369576645) (lf 131953878499386) (lf 15369576645) (lf 15369576645)) (node (lf 135805324288199) (lf 891795194289569814) (lf 135805324288199) (lf 135805324288199)) (lf 3440941))) (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 16912449564) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132620) (lf 1022407285298987028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211047) (lf 6936804530807277813808) (lf 7584211047) (lf 7584211047))) (node (node (lf 42333143965709) (lf 102258474057733) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550840499) (lf 12482723884) (lf 12550840499) (lf 12550840499)) (node (lf 14832787653) (lf 90169349013516) (lf 14832787653) (lf 14832787653)) (node (lf 8389566517) (lf 118761215164496) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 963872580610506757) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126003273486450842) (lf 12080332852) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980353229) (lf 6936714443421567451156) (lf 16980353229) (lf 16980353229)) (lf 3211529)) (node (node (lf 10671579287) (lf 16643981319) (lf 10671579287) (lf 10671579287)) (node (lf 127008023109831) (lf 138552156323916) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751456828358694338600) (lf 91269800181786) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408183))) (node (node (node (lf 1171591) (lf 3408249) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 10603642910) (lf 33538393350157) (lf 33538393350157)) (node (lf 936862535504150670) (lf 1022435873809694758) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129454063665) (lf 118759067680816) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 96217938927759) (lf 360453) (lf 96217938927759) (lf 96217938927759)) (node (lf 103916265447603) (lf 15435874348) (lf 103916265447603) (lf 103916265447603)) (node (lf 1098999269854576788) (lf 7674728317161321299980) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 7986798679)) (node (node (lf 3825410071) (lf 1026932871938015237) (lf 3825410071) (lf 3825410071)) (node (lf 16980091067) (lf 14362001462) (lf 16980091067) (lf 16980091067)) (node (lf 123709890961617) (lf 103364025614356) (lf 123709890961617) (lf 123709890961617)) (lf 3195157)) (node (node (lf 12013838499) (lf 10603446300) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 1008923970718351446) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803273) (lf 118757591285786) (lf 136905372803273) (lf 136905372803273)) (lf 3547567))) (node (node (node (lf 1253511) (lf 1105925) (lf 1253511) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 131951999451166) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858317001) (lf 16845930564) (lf 114912858317001) (lf 114912858317001)) (node (lf 1085498367650955440) (lf 14765457464) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5435957261) (lf 11677319173) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 112161863598126) (lf 31339772698647) (lf 31339772698647)) (node (lf 972895731106496662) (lf 693632412101591054) (lf 972895731106496662) (lf 972895731106496662)) (lf 136905641238713)) (node (node (lf 32437673631771) (lf 14362386518) (lf 32437673631771) (lf 32437673631771)) (node (lf 13356277955) (lf 112162668904506) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 738672806421889046) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391773)) (node (node (lf 1368103) (lf 12080021532) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 16107044954) (lf 13758980235) (lf 13758980235)) (node (lf 2056429) (lf 846766894060372004) (lf 2056429) (lf 2056429)) (lf 3211601)))) (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 1080987063388209180) (lf 7046766629) (lf 7046766629)) (node (lf 130306155323589) (lf 9298276032309361573990) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 101166210285606) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476770955) (lf 1134993976576671774) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914660876304) (lf 117653515976748) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609772716176) (lf 8559955859918876213260) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056419) (lf 1802302) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 102263507337270) (lf 10403111059) (lf 10403111059)) (node (lf 1116994424494424216) (lf 8412553066105004310580) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101272217) (lf 108861181181966) (lf 15101272217) (lf 15101272217)) (lf 1139548161054703836)) (node (node (lf 1279055281468375052) (lf 1135032459483644004) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 56630687948871) (lf 8412643151291691417676) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 10066837526) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359023))) (node (node (node (lf 106501) (lf 3539307) (lf 106501) (lf 106501)) (node (lf 3154485291) (lf 86867458752542) (lf 3154485291) (lf 3154485291)) (node (lf 5436465223) (lf 16845537300) (lf 5436465223) (lf 5436465223)) (node (lf 7449927727) (lf 101166881374256) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017446539126980612) (lf 117653515894791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 1080977167783411756) (lf 12550824083) (lf 12550824083)) (node (lf 14832836757) (lf 990888684440387596) (lf 14832836757) (lf 14832836757)) (node (lf 2040053) (lf 127557845188696) (lf 2040053) (lf 2040053))) (node (node (lf 84023517438318590189256710) (lf 1026922978548154426) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548349) (lf 9298185932829023305780) (lf 1548349) (lf 1548349)) (node (lf 6510305311) (lf 91269397528596) (lf 6510305311) (lf 6510305311)) (lf 3326217)) (node (node (lf 1302681) (lf 16912539772) (lf 1302681) (lf 1302681)) (node (lf 8486466157489772093574) (lf 1080977167783510094) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835916005) (lf 990893083426488346) (lf 136904835916005) (lf 136904835916005)) (lf 3178809))) (node (node (node (lf 204807) (lf 3187075) (lf 204807) (lf 204807)) (node (lf 90673421184014633310388236) (lf 102265185058846) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071970524325265550) (lf 16845766704) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510795824) (lf 8560136028093227171896) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113810124955787) (lf 95666437537838) (lf 113810124955787) (lf 113810124955787)) (node (lf 99517816152213) (lf 16643981356) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401623) (lf 990910674673270796) (lf 5973401623) (lf 5973401623)) (lf 16712130775)) (node (node (lf 5973155865) (lf 13690830853) (lf 5973155865) (lf 5973155865)) (node (lf 34638576148527) (lf 15033172022) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709823844560) (lf 120956211675156) (lf 123709823844560) (lf 123709823844560)) (lf 3326229)) (node (node (lf 1351717) (lf 117653515894812) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 123159664394326) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 6936723459416915230756) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162439))) (node (node (node (lf 1253509) (lf 95666571690012) (lf 1253509) (lf 1253509)) (node (lf 131403519221927) (lf 95661135872044) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085573321) (lf 1859804) (lf 123709085573321) (lf 123709085573321)) (node (lf 958515) (lf 107764756545596) (lf 958515) (lf 958515))) (node (node (lf 11879456911) (lf 837768490630152197) (lf 11879456911) (lf 11879456911)) (node (lf 1515577) (lf 117659421818926) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 738668408375377934) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1121531563521933496)) (node (node (lf 85231410240267290920763402) (lf 131948912263173) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8338874188302428700867) (lf 117660227125306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 7674593214670058078230) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522845)) (node (node (lf 88859811120682653817520134) (lf 102260621656092) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 8855464099248444571744) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 891802890870964260) (lf 2056431) (lf 2056431)) (lf 3211609)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 1117018059967332380) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 136355548954736) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 936839987327385638) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624270987) (lf 10604306462) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849681) (lf 442412) (lf 132503030849681) (lf 132503030849681)) (node (lf 1761491) (lf 6789095450437302304780) (lf 1761491) (lf 1761491)) (node (lf 1859763) (lf 118760409858116) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 131950321729590) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 8265060178308352278580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930329) (lf 14765113358) (lf 136904298930329) (lf 136904298930329)) (lf 9335178535360133824700)) (node (node (lf 2080595991) (lf 1080990363332509798) (lf 2080595991) (lf 2080595991)) (node (lf 118210990497987) (lf 13690945612) (lf 118210990497987) (lf 118210990497987)) (node (lf 1908841) (lf 118757322850326) (lf 1908841) (lf 1908841)) (lf 3178801))) (node (node (node (lf 1155205) (lf 3441009) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 9297942726354516951070) (lf 11745452195) (lf 11745452195)) (node (lf 114912858300615) (lf 16845586458) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 11811668016) (lf 16175194287) (lf 16175194287))) (node (node (lf 112159850864772) (lf 123154362794028) (lf 112159850864772) (lf 112159850864772)) (node (lf 33538930286629) (lf 126450683035692) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832672917) (lf 101164465455116) (lf 14832672917) (lf 14832672917)) (lf 16980549813)) (node (node (lf 118208171532435) (lf 1080966174076698682) (lf 118208171532435) (lf 118208171532435)) (node (lf 33539064438813) (lf 136351522422836) (lf 33539064438813) (lf 33539064438813)) (node (lf 6107619407) (lf 990888684977258516) (lf 6107619407) (lf 6107619407)) (lf 3293453)) (node (node (lf 1843353) (lf 86865042718748) (lf 1843353) (lf 1843353)) (node (lf 5973286983) (lf 123159127523406) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404841) (lf 882790193923866650) (lf 132506789404841) (lf 132506789404841)) (lf 3359035))) (node (node (node (lf 204817) (lf 3416479) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 8855401012569777553438) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 16845832248) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 936849882932035640) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7600770206283894702214) (lf 963865986829303854) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 6936804533563976614036) (lf 918829986595913774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 127552744914956) (lf 119311441748167) (lf 119311441748167)) (lf 66527500640313)) (node (node (lf 14563877015) (lf 113255738097669) (lf 14563877015) (lf 14563877015)) (node (lf 11732412989545260630046) (lf 16643981366) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1892579) (lf 118757188632596) (lf 1892579) (lf 1892579)) (lf 3277079)) (node (node (lf 125905424130211) (lf 360476) (lf 125905424130211) (lf 125905424130211)) (node (lf 15638077641) (lf 136353804124246) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 6936768495413189017636) (lf 893003) (lf 893003)) (lf 3342663))) (node (node (node (lf 1384593) (lf 102258473926661) (lf 1384593) (lf 1384593)) (node (lf 792729753094504590) (lf 11677319212) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 132505178595473) (lf 5682236762817187397644) (lf 132505178595473) (lf 132505178595473)) (node (lf 811059) (lf 118759872987196) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 98962086723589) (lf 14026940557) (lf 14026940557)) (node (lf 66524279119913) (lf 8855464071760653877294) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691792317210438467608) (lf 91268994875406) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1024123)) (node (node (lf 837756402512576650) (lf 737287) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11953940561512800755716) (lf 12482986042) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003074083391570215076) (lf 6936804516513626652694) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162407)) (node (node (lf 783718705347707014) (lf 927853678659469340) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12248998395249496195084) (lf 136354475212896) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1859755) (lf 118758262374436) (lf 1859755) (lf 1859755)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 1117024657037197340) (lf 11879653541) (lf 11879653541)) (node (lf 130306960629901) (lf 120955675107340) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676941) (lf 990906278371524646) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 98964972404780) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1008908577555300396) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 6125057699778824273932) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 114362497499206) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182728842672787832836) (lf 1089590) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399648939) (lf 8855364995867386429492) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388194831515674) (lf 8559982885914686996500) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3514795)) (node (node (lf 34636696838159) (lf 16107044869) (lf 34636696838159) (lf 34636696838159)) (node (lf 127008023060679) (lf 125358016593996) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 6936714446720102334490) (lf 62129454243913) (lf 62129454243913)) (lf 3375413))) (node (node (node (lf 122887) (lf 3359091) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 98966650126366) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 15235055652) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080995317645164718) (lf 108863462883376) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81605370651179753903570950) (lf 136347495268357) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 93089501971846011145191444) (lf 15033172012) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990910679371776148) (lf 990895281510252556) (lf 990910679371776148) (lf 990910679371776148)) (lf 2023543)) (node (node (lf 963857191877664902) (lf 12482723845) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570810925) (lf 112156226453558) (lf 68723570810925) (lf 68723570810925)) (node (lf 1576312651909808158) (lf 8560117993903508357140) (lf 1576312651909808158) (lf 1576312651909808158)) (lf 3260687)) (node (node (lf 2617548835) (lf 1008893184392282140) (lf 2617548835) (lf 2617548835)) (node (lf 7047028805) (lf 9298239990318203011150) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388489) (lf 120956614328346) (lf 132506789388489) (lf 132506789388489)) (lf 3506491))) (node (node (node (lf 598057) (lf 3539325) (lf 598057) (lf 598057)) (node (lf 61027123601455) (lf 10603937822) (lf 61027123601455) (lf 61027123601455)) (node (lf 62127843418129) (lf 15235252284) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919587536) (lf 990906279579484216) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1140973581) (lf 1080959577006932014) (lf 1140973581) (lf 1140973581)) (node (lf 9002857884217955877012) (lf 11677384750) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 81373390077966) (lf 135804250415255) (lf 135804250415255)) (lf 136905775456473)) (node (node (lf 1515673) (lf 13825531982) (lf 1515673) (lf 1515673)) (node (lf 1515697) (lf 918836584605384762) (lf 1515697) (lf 1515697)) (node (lf 57731139018789) (lf 693636810148102166) (lf 57731139018789) (lf 57731139018789)) (lf 3195163)) (node (node (lf 1026913085091496068) (lf 837768490630152220) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6107537483) (lf 15033172058) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 828752495550857252) (lf 614443) (lf 614443)) (lf 3457357))) (node (node (node (lf 1646761) (lf 125351036682245) (lf 1646761) (lf 1646761)) (node (lf 1071953480082833550) (lf 927840484519739436) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709085556881) (lf 6936615359831718608908) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056437) (lf 936856480001851454) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 1026919677798285319) (lf 1204243) (lf 1204243)) (node (lf 11511308765289616048152) (lf 9298239972726016966702) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711885015) (lf 96766553096206) (lf 16711885015) (lf 16711885015)) (lf 2056379)) (node (node (lf 102264984453258) (lf 15033475168) (lf 102264984453258) (lf 102264984453258)) (node (lf 125907840311491) (lf 9298185936127558189114) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 101165136543766) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326247)) (node (node (lf 1035923583015338118) (lf 1080977167783411740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531337228) (lf 126459138850916) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9224444023323630321834) (lf 6936768496512700645414) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p31795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x254401b803d12a9274e28684c292ab31ac63383f318411ca6421872900c1121633f868713a61a3c2e485ef090a19944aa8f8a8ee301843b881d49f27158c3818f919022212c42c4f8f82aa02027c5ca8712621bc23f6c7ed0ea3213c3a84f898a2e0202498c15f126125562f785f9008e01342248f890dd63e2c4aa8c6b18d210c461249558d220124026868709d6255463684d118d13e2e0248c329f1301244908c331f120b9c62b4f898096312a242c68f13a61214343867f1f121bc432e8ee118da313c34886870bf617bc0248047009601346198c25189609ec63484eb04b6134446b47ef8fde1d1e4288746890b12142408f8a9f1b2a2c19a8aa69f1714a46384f899f12121423b84ff1f051d063ce88030e813e26375865d0b92144c04085ef008e17ec025827b0092315c6278c33184a312c173825b11a13e1e080812e9f073e0c7c2cf850a5614b45d64f85976e14dc5e74f8397be3e065e5853117613de60ab813897770eb42274b2f96b22e341a78b048f53212c3d44b0f8d52210642588410cf51fc642187f08e73213c39c4ac19ed61ef2550c7e70e6321443984a8782c224c607c80808d1f24c44e985ef0cc2197c347803b007a31d4620855f18cd227e19c8335113d1a3e07e867f0d0e1bbc1128f790d1e17bc0408efb009a16444ce8c75189615ec634493193a61a3c34385ef0cfe3e0449885bd0cc2197c2b786ef0ae2089407e803d0102007c112830503b9274e34385ef0cfe171c32f83d50dd924c64988bbb0dfe3024630830513a62a8458749d3866a2a1a4c7c0fb010124c67c08bbb0d0e19fc37785c90b8e3184498898f06620cd456049318bde1bfc498892f1f062cbc040498f8d2617bc33f8a8705b600e44e9898f01023dd4597c0fb0cc9274e19c833b13a52a1e5438b2e9f032eec34986870dfe19fc7bc85bd18c20c343788c5702ba0b6c61782b9165e2c3c543c339150d3de6343867f0dda058c3774aa1867e2a825ddc6870cfe3e0437885131ef219fc3438f810dde17242e38f7b17c626544c986f10bde3e147ba8bf10cca11dc2968bba9f0b26544c985ef0a2e3dec7ba84850cc93e0e498892f1ee91dc63b887268f4f1ee43d34f81860a1bfc1a6472b80c21cac3f94f7f8fe2210c3f44f7d86b219823b9c8430ee53dee4c9899501013de634385ef0cfe16f433083590ddd3dde078808082fb058c040417b82fa00840bd4f7585360a640404f738c6e09f2263c20b03a912fe25f8683098d3c8e15782ad1e613c5637e8f14904f17843248f23104d3dc62af8df49edf03f404046798df605ac33c47c18f8e1f027b6c7ab1ed720ec40f4f698df60a941a883149ecf122c4294f6590ae201a1c7c38f0af93d8e04981788e2318643884ed78c2a02a476b4f6188d611227afc3d301011d76427875c9ebb1cac03047b190861ec27adc2230ba51ed640187b49eb313ec7a447238e461e0a7abc61b0cbd3d5631b8664905b20b42f04f538c6e09e238ec71d10a93d4637f823906513d3e11c85fe9e9b034c2254f4b871210827a4c49709d13d1e342869909811fde43087f69e8b01e403e81ba901318d432f471f8e3e20227a1c6b509813d0624c849b00590cb637f832c89db07c414044e789da1a2c2734f3f87d60fa401645818aa6160279ec5570c720e9c36885949e77087410b85709e73155c2ad81f89e6f1c8c41385e09e6b17844298861104d3cce3f0880b0f151ffe38f87fe8ff3215c3fc4f3187ce0f940164f2f805205e2796c5590ab600b23efc83b0fbd3cae29286210e293ca635287029e4f192c792c85510ae20d23c7c6091e32192c3c78f2390c220ca790c61f0bfd3c7e2aa86b30c3a15c278ec1cb03fd3c6e0698795847209f2390c7210f292076425881c9e3308bc1438262905320a42f0431d84660a9418e4f1788a2192278ac5230d6a1c3a3c9c83b0f253c4e0fb863b03f53c4602581f70c763baa395c8310e553c3e1b383aa9e1b012c2c2826f03f10b8601d82170386078216bc2d70d0a0b82086c10d02161a6a785c2a7064902c631b80b70162186c048823b0bfd3c26346869909c93c1e01c815b01013c162c583cd1de93c0e0e181de9e0301341b583e307513bfe1e383c908413bf631c83e30bfd3bd60258ef49df7012c10d80809df304240934ef784220be23ccc10902b6049a000c20b0016000412181d50f320a2277ac1fb00560eb2779c04d079a0202778c10905a6049a777c03701613bb61af8e368f331e643b8c8510ee13ba60258ee89dd7085c02581c303f53ba60fd801901013b9e025821903f900160068005000201841c887250f9f213c3e7447988f20202772c72310a61c2233cc31b0cf2147a771c6fd0c3a1acc3884ee186160c340404edf87ae020276ec7870fba3b6e76185df07f93b6631e844e891721843db4487890e01e42454ed788a60f741fd4ed5874200b2761c6151d853af62a886a90c1e3af2769c6ff068e1c442f583249da30a9c16f4ecf8aaa15ba766c75510861cf2765c30505b53b261e886ec8e271bf4389437f86fe00b2763c555071215da762c6a70c260cfc38147b990ae1ee2761c0a904a53b0615183149d7f1bf43884ebd83a6159a75dc3d30ba53ae639c884f0fc920a642b88289d6f1a7c30887029d6b0a9418d4eb3855a07ea2e6c0a90315172e2e5807f0b99) (ReplayFast.packedGroup 6 0x154c2bf478590ae1e123b3c8570ecd1f6e42b87da901f215c407467b90c219ea405c86110311dee418877a8e6b20c439a47d59062208a39fc8310e7d1f4e41887d48f97210c3e5477990861de23aac8430ea91d2642187488f8f210c3e947ad8f8e1eb23d2c7c70f491e363e3878c8edf1f1c3b747e190161f823b6c80b0ed9204641d882c900b20ec41c4803909621223d0c84b0f411fd642588108f8b1f1440247cd8f8a1f323f5c7c50fe91f5e3e287ea8f931f143eb4235900608d23e1c80310491e7640187c28f03200c3ce477d90061df23bac8030ee91c6642887188eef21443e4475f90a21d7a397c84f0eed19ee41f867a8bc320bc2f0472d9056178211ac7810469018639780608e4f1cb403047258e4e018238dc72500c1004e38d80128e331c6400943158df60c5218bc6fb062d0c6e37d831a8e031bdc38047078dee1c1a75bc6f71d6d147e37c851e8ac715442b145658aa215922b3c5510acd0dae026836a886f013421b4d9d8ab236727bcc0491ef13e663588f989f37155c7cd4d4b88d6352a476c61b11d93ef630d8fbc890b1bf424247118dfa1c4278ec04b1e393c3610c8f0c9e23085c7884f1380963c4a7edc0f51ddd3cee2aa8f3a9e1f01347874f1b8c7a3c6a795c6fd1e553c2e37f8f0a9e07085c781479980721e62782c21d1e093be601c8ef89fb3023477741f7809607da0fcc04b03f107ee02581fa83ff012c0ff43ad809a0eb21d5c04d07550ea602683a8875f01341d741fd809607f20efc03b03bd3ace0258eb2816b00dc05a41cd8ab607321b7c55906dd049e01c812681b3011c06c45958aae165209dc049027504f6024813c828301240a0413f809204fa06dc04701b5035602380d481af011c06b40b3806e02ca05bc037016d04e602481388ae315542b845758aaa15d22c9c5570b2516462ab85908b1f155c2c741dd807607720f2c03b03c9078601d81e083c700ec0f1438b807a0e2a192c6ff06490c9e37f832686531bfc194432b8dfe0caa762c6f71d8915ce2aa85728aef15542bb47178dfa1c5a38ac6fd0e291c3e37e870e9f7f011c7df4b758dee2dd2347c6170d1d3ce60258f389faf091c1218ca69fab035404a8fd3812e17fa712ce250c8e38827e8ce4b1c8e1b5c7174fcf875a15641b6869a9f9b17dc11f823d0d363f2e24e849f00593f262fb85f5013a3cb27dfc0f108723efa21bc43706d70dac1d54fbf812e035a7d7c047009609ea5bac6f90df62dd27d1c6ad1f2716f43764f898c1e074c1264f65809a139a794c6af0a261bc2764cd0904b6386a2b7c6ad1d9215ba774c6cf09d21a0c3784ee58d9e1abc6e6c4ff0de12eee01283eb1775274e24b84c28deb1abc4e946f38de619f437a4d9d87960f441b74d638a2a3e22253c6af094e1a6a6a5c63513070f8c225493399b635342188d4a91e3006c00e817891db18d42358664903f1abc28886ec8e1318d423b866488e318d42e384710cbd018e0398071007600e4036806f135a018c4aa85b3103e1c2419788f1119f0c1416b470980c625542d989ad007a1a3c46786b11f320a7c46489930c261a9447682310e111ede37b8fae8e131bdc443870910a621843db831b02d625d2476c07300e201b4037881f1281233e03189ad007a1a3c464899312aa165c35285510c261bdc48481d31f25207e14a863704723ba413c4063935a00f4347803900c6006401d8071119e23b435883051f320b5c14f868d03ee0cbc3778fb70b2e207c46d893311d20d3c48f48db914622641a788a8903f1bdc45e8613126608c418a87b70f7a218441d8853103e260c79488da9307358c48889831a47154c6914d638dee3ca2691c62f0d92348a499c6130dee24bc469890f1266154435281e90c5e1b242bf8ee5103122f645e88a3113222a42a9862f0d9207a41198fa291db242401e868f132626b446788f111da247c4748d630076074c6f948ed923e226446788ed1ac70d3c4a048558a8a3d9442a48ed919e23b2691c1e90afd23c644f88f1067e22a264fc039007a3efa391c7230f6d23b635386f7007a1a3c44c88a911763b043058fae919f233c35882a71f31233e0318071003207dc7db803d0d1e233c47688c9067e2422476c06300e200640fb88c9007200dc01d88e91212264c4cd81d303d237446e78d23193e0d544498887030236740d3835b1ac60b946e648cf922223b446788a30c16074c117833f1f960934467806300e200640fb803b1f9209646e94fcb8dee1e343e3885f1d893f2601d8df29f8f1544406879f0ac60b042cb82ef0ddd3f16352860b0e071bdc3814fb78aae3eda7e1c7a30f1320ec3c44fc19bd6351c15d8e509f7f143425f4fbd806e00f423e842a9f7718d43304fb98c6a11cc22647058dee1c12760c2331d813ede2d986cd1f353ed631a84730cc93ece2d98fb18c6619827d7cee50f6d3eb626b869a9f3300e401d8f989f570ac434d4fa98df608cc1a783149f4f0b04409c81310761e8a7d2c81110961e1a7d1c57f15820c527d0c5f30cc93e7e3c987bc9a93352415d8e529f3b18d4239865e9f3718cc2c84f958d9e141437649558c6e0a54330468f8aaa1ab42de856e890b12143478f9512a93e6618282dc9f2b19747ca4f9789fe13927cac8c9006e00ec6104c419076204a610cc4f188209146104955890a00dc01e85f9084a)) (q (ReplayFast.packedGroup 6 0x1c4a8a0c231062944fe3109082939308c44e4513d87121a3a89dc6b50e2540c634c910320620caa89cc37d06dd44de34682d8a26b181438351338d1a0caa898c80f106944be2d0856322521b6a896c4970a3144ae2d08560a253203c423483d8f1a20f2893c33b0e0d44963028700a2471a9c19a8702a2430e242624fcd8dfe3f323d6cd2303d220843d682eca23f121c24780f1089d447637286df0d35428e1d683a91e02428a374c1550dd21b8c88dc13d2233044c088869aa22f022c0758eeea22b0e44889c7c90e85444611b910f83ea443631d8278a217009c0d59040a213040409051078bc641ce2f884248857173c83985d4884710ac2f48422a20b107c20585fea2070ab411e832a8eff055410d830e83db15ec0f683950f921dfa880c569081e0e2a87fc5eb0bfa109a87ec027004605fa87dc15f01da3d7a87cc77706ee15740f2477587a6186c3ba50f78c2e174287ac6bb0aed11363e4875a888f111c226428b8e4e1e0414550f380f61462878c0fd091d43be03a8518a1db03dc24650eb825a003c0f550c78112431c85c50e9879a0eba873c67d0d161302872c5e30be2109a871c4d51b2d43860b08518a1bf01fc03b848c9e4f1bac2e947178c0a3c9a20bc6b70e2d101620284170bfd437610680330082051c7ae50db84520f6437585d4a1b3146435786cd0d3512c625184b10d35435e21e80d88eeb15a41c54115822a1a6a3a6c101023d1cde10b81f683ab15ac2ea405d80ba016c02f81d50eea1d3439b90d5823a002405550d389ba04f2868c6eb061d433e0818181023d431e86380aea19b023405950cb813205e2864c083017e02b4863c7310e75431608e90a5025d430e04580eb01ad3b567e590b709ca04dc76a50c1843e0782793cf270e0142fe79f90a29ebf00f47af4c2d806200d461650bd8d7a3d0426150bb9f22158285cc089017d16ae39387c30b5542de7e584e8a16b1a3434c84e8907f0f1c41f50b38422213a858c343215f184c38350ad8152063a855c0f3016d42a60a9813ea14f03b406d50a58e8e1d4a851c6390bfd08d607580b6802702a411a8012a1431adc1a482a71d7e17ac195509f841e3d7284ec68d0659426e34f8704a13308e4196509787be0ff284acf5d0fe613e2550caa1015d2dae308870696c72dac2298b62a127073c1b88576a1231af434d508f8c721b441d3858ea11b0f642ea508b83a61aa42b15089866a20ba843c6b71d7d421607c81baa1071adc1a58ebea103125c34d507f83a60b0258ccb1908a62c7a7e6c2a71f9a3c2a83ec3210d35215e27f86af092e1b3c77284e90d360c3442b507b9f9a0caa83cc50520e141de35d8ecea0eb184c38050738d9a1652838c6cf0d61403e353900ea0df0a843539064a0db184c1a1824c8d631ac418286f0a0d7054409c5069854e0caa833c6d10b213db67b682eaa0cb154c3648840a0c70a9c193506186a22e1a421c6311085417e11f8328a0bb08e4815505b86821a9c382467b8cf6214a82cc7290e79415e1b384c29d971ac47655055854a0c5a829c157027d41460798424a09f086c0fe504d80ee01ec0dd504b898212fc35c838aa093125c260504780ea123a822c167062d410e15382daa083054c09c503f8e8e1c9281ec231063140ee31e85fea0730a9c34d503784620c6a81ac60b0d4a1c02819c23d206308fc7a0502f811e3bba816c76d031540ae1a28f0a9e3316bc78c5029860a1bba813c7c70fd1409601182b0a04718ec2c750218d561b342d7861d1dc622f42b8834b0616407e0e381dca03b188c2ff4fe18a4a3f8280dc21d0ba9406624b84bc818b08ec062827ca02f340c68c86d71a29405610e81f6a0272eec1c584c302b6404608682c9024d403e1a08702a01b0dd43e68060a0171874359870e908b1b6440588448adf170c2b743858c3e0e14767500984720a027f3c61d1fcd401e04980d4a00b1abc28886f0a0071c74423500182aa04e27ffc02907553ff60dc8ee09ff708a42e74ff984fa09fc11b81fa9fef056c0934ff584720c927f9c1d310753c6630f8f189fe304340934fef8e4e1e041464fed8c261c0a7f5c1311fd31d4438d4fe78d663b3a7f2c5210712125c27d86b909793d2e23483e30c3e14847a54fe38c3e3d2a7f0c6210e1d3f7e04980d69fbb11a41f184449fab0a4c14880809f8f18443804f878c3e1ae478cc3891d9d3bc630e8f149d833d9c18c4eb58c423afa5ddc6210a4e1c3a498c0fb0375236e2cb838d0af922f635586ee90c3089c2e74857822204e2428c10f0271213e3938781051d212e27986d89093089c2e94843845e2042223c5f1088d20fe1b383ac90771aa47e3483991b622f2418c0471fa91e3e00d8bba8cf30f7c33c46c7850e1e3a058c037016115be2aa856e871f1b1c1c7482f8df63b02416c0411f0d20ae1128930898f00cc26348258c563c62276c23709d90c761a7831c9047056c77843198df60c622b0c5510ac10476018811c8afb154c2be41d5806607521bac03506e902be01780ae815700bc05540ad805e02b2098c041026104be020812e82670104099412d808204b2090c031024102f601f80bc817f00fc05f40c3807e030a060c03f018107b602181ec83df010c0f741eb808607aa1bbc03506ed047e018811e90331bec75a4393808a0e4a1c8c04507210e5602283948aff) (ReplayFast.packedGroup 6 0x13541c851d984463bca44bc4630fd21f943e5873906ea003405f4893912e224c04051d787aa153428c51d5802e007404051d3838e0ac200ac015003602028e8c3d501f612228e7c3690715043609386af0219473636786cd0759403602283652019472e31c8590a393045c0bf51c785a21e628e2c08f012217fa8e1c56b0715470613080bca37f085c8c151bd886202fa8ddc19304b602f28dcc1932171465e0189196a36f020c1f980aea36b148c89d51b3892e13ba550c03701e60202232c3bb01c60fcc0418aa108c910fe21c843f0bfd46c61d98365072246be1ba87770fa146b634f87028887185c7ce42718882110c2ff426b84d609c42ff51ab89a204ba8ccc103057604722ecc07b00fa162c2e94255840e4662125c24b0bb209520eac3d303a91c9e39391a98f6a0be284fc033029201041e2909e8fdf047c3f784f6a34f0b9417c51a5804a03628d1c229044215c28d0c49709fe1abc2614edfa14a047a628c0fd1dbd30ee01a83bd1eb930a604480bc901f158c407881a984f309c61d8c51057a30a28cfc2b9029604728cec14523370404096519985c60be28cbcf5d0e96047a8cac0eb011603528c9cf5d0dae1ecc17f50c18aaa156c860519187a230ae293838a984f464461582b7184d464615c82bb1879014e1b28052a1ab03c4045841501651c9639487250e661d1c86a518f811603628c6c757025d461e40887bd063546163b687bea1a705242679027825e1fb427b40538996014a50ac59d0b42285277ac0df1eb9013e0a8804e98471ce405e46e98aaa156c374479f89161e7a50fc021024d286e344869509d1285e2ab855b03f5269e18d85df0a3d24162aa855b044607823e1c7c30e4d21b6436886f0101219620687f3879e0e2a3eaca17143e166450d47cd80c21f341bb477f879e03dc208848e8e9f104425e472b81ee1222374c22103c1169e354855f0581163603e807b0b9d001e020800719c512ee39584f680a70f042a1842f0722409c23140518bc617ac13e4007984a308c02280431a1e33dc3a7858b0b1a12ec00386ed0dde13743744007984630940218cf7008a343c3a7858d0976446400388631a29001e432855d000e010c67b877f1a06308c61280451a1e1d3c2c684bb2232162c68c857900a6014436b85a70faa1fcc8c8815302792196003804319ee1dfc6818c23184a0114687874f0b1a12ec88c858b1a320b8467888651a2a1b5c4829185131b0aec0938cde91ff072c1584865808633dc6118c25008a343c3a7858d0976446443144bb808a343c0218cf70e9e162c68c858d000e309461186850d5e1ae43bf82e11a0633c425d8d15096212d468588ff19bd1d3e0218cf7008a343c6128c230e9e07ec01381cb10ca138477a813c90cb0114687804319ee1d3c0fd802710c634547758cf1000e1abc35c877f1a0612ec68c83cd0ba112ee35c86af131a1b5c685890509760aec66f486382ae434a3a7c04319ee3bac67880451a1e01fc03d874f1a2a13741d6802902791d3e0218cf70436340c10e8d1900f6001c27886d70de6241415d8cdf009f041c0934007808633dc0228d0f184a308c35e8007009e13742708d1503961d3c0fd821d0436218c68c474f808a343c027804319ee137468a80070b1634643a7821b10c7340c36b89a68e9f01146878c23184a013c35e84e32232054c09c84dd10c6340c0d88864809f054c8c686bd008633dc0228d0f184a308c8c34007a31a1af4159804319ee01146878007009e309461186d5231e337c090874f0fd64644782918702aa055c3795191808a343c02780530992137427c8d14a31f041c0a8813d0d7a13841648ee4a31b46340228d0f07960f1c03e86bd0986125c24d813ca31b01f435e80451a1e30946118107231e340c164918ca31f011468783cb00fe01f403c86bd10c9263636b855f131923fe15d855f11fd461e09e8029223216341d64863808633dc0a980451a1e309461184e309c244640e5813903f6069c8c3839f19d61dfc0d8835b05923bec6828cdf0306218a432c04319ee01146878c25184621940fd802703964636270813c90cb34540218cf7008a343c0248c251846162c2c691871a32446436b813d10ca0e7c04044e189c2138c34d4ef580fa01ec77a518b843607ea8c4c10702a204f28c3c58b0b1a1bb28c2c15102aa337c15d8d02a307070c0ee4bbb8d6a2eea6ffc2611bfd460610c82270b2545fe156823d064945f60ac81269b9f165480a858e9b3f15dc1118ece95c7117422b8ae29a4f367c65181811a4d35966f38dcf05d235928bdc15d1df144ae350912aa0a303ec82843798c3611ec1bc8424a2f303b480351778092011c0d651758cce45ce1af86f2a2e33b8404085c90de545be3688fcca2db18cc2d9865ea2d7155c3689090a10f130c20d84c08ec71cfc3b143498692421a848c497212119a67ba86678cd2178c333438f8aa60e3a8b4c6ab0e21459e3809165a0061b628b1c3a7211e456c27785951ef208748b0c02703ed457e0aa813e9017202c429515d90b62014324515b874e1b4427251598b421b628abc6b51d7d45562938714a2a702341944efd8aae3bf28a8c6af17753b1e35c8ec6a25344a436c514f900620da40ac7e11029453611181e4a29712f425f868b093645267fb86f0a28f1a2c24c86ed228b0f4c1c551438696))) (q (q (ReplayFast.packedGroup 6 0x4b6a972ca6117be14ec5db4f4f8c6e3d3a057c08301be02ba971c3cd09cd4b8668281a11b054b7e19185fea5bb16b433152db8c3611ac65752d988d64b5e1f184249fd33fa409752d5a46e4a8a969c3a51b9d4b4630e8576a59f00f401d8576a59b154c31683e110214b2e2cd8ba0a5931e9442f52c7a22e1122962c04d1f96138408c52c3a38a02d260acc15063505b60b6816714194b0630f8424a57f1ab494252bd87861ca295dc6cd0b1d4ae62cb861f248d4ade025804d0b291dee0f5877b0ead302e3138c0aa56b1d7c0b752b387be0fea958c1c303f14abe313859d0d8215fa956c10302394aae2ce86c10db515ce30f8572a553063416287a10ed13eae014802b1f554a9e40e8d229067488441949a78fee122c4d352a58c7a111241ec83d0c9d4a8e08a817ea54301f403d85d48ce718240e985a1225e158c3398fa6a53f180c2d08648a53b1e743ac529b88aa1922898d12b226219226d4c21b04ed34de0b58a5e8d770f8c35d4caf87c6109a60ac67710210fb6054861504a10da61b483ec9817167432546bb88d2112a1bfc6bb06fd300660a8c010b36302a607c5a1181d107669b8da9030232ba204c409083a17fa897c603225d4a661ef851ea52f03d405b4f2f8bc617c42104daf87a6175269ec62b0c9515c6366859086ff187c767837f0ae11f5e0128f2e80c301843eb8462996b34f46d7818119690e9602683a500594a5607b8fd8a52716646094fdf84f209dc31e8fdea52316745ff41cd8c7607d40e6914d0b214a3e6e785f106dd4a365e08be70a6e2f52945c2ad24ca0cb2944cd9f0ba63b3a943d28500fe0f4c0ee85709d773cec2b88ebb0aed0dfe0ec837ea50b15dc6cf81dc9e9b18f47a645e187be178440887c10ffa19e2941c6b7054e3b4a940c08d01691eae11982a503d20bac13187930f5549fe6f98249198944de33e9136a4fb165c325527b84723c2a93cc0c9088d04ee083813aa4ef457c09f815105b549d62cb92738506199a23fc60b0d4a158a23cc47f08f13da63818f671ed149c69329102a30f08cc31786fb230d49be306855103a608bc19e8f370f063b0a936c59b1a4549ae35485a1228d4996011802702f1328e054833d1945454e05a808f22a5203e3018599101e4992934c33f045e0a1c76292679f12448e3c6885e9edb1b240f48f6d24c942268918f67211149962cc8d22a2830a8c1989140a28f0bd436286daa1b3155c86c50bf8aae42fa83dc6ff20f540361d9900c85f7051c17d44a38946451a0f6c3b903d93f3e0268fce955f053c557523f878a48fa8dcc193237146ee04491baa18f037c863506b820e41aa3d6c6c90f591b1e31586c6a49f055492747a780921e9a8ccc14b2331480e0719202a37b038c8de4585843a16128d5c149235546de07191b6a193037c86450fb845243ea931c14922113c9e1148f26a4ab055c92a5243879a490a880c3d7220148ce1e69232a45f0f3c91751d782c2475a00bc123002d075611181d4a1a308a486851c387a6470a8fec21d23f947462a691d086f30f941bc512b8c0644aa1c7c62d071d498610f81de9e331ab478c482d828a20b218ec6fb0639208e01c8822851b03841468c2398461e5a926c0eb2499001e01f8006a31f03ac8c751558c42455221bc3c9086d12162f384849e23070c7884f0f878e3c3a781c03b1e05497e31e80d3050148c615592308fdf05343f7525d8b7e0e120bec22502f9496e10f81dca4b30f5c32e9257844e175292ac4df0279494e07b80b6a4a31ae42ba524f861e1b3c09e524d8116430c31e80d4955f1b5c17e4aad955a18cc557524b80fe01f40fb80270279492602081490e5141de0ee907703bd491e3568570a48b08ec13a8fd2a487162c1d552418bd2112a91fc215029e1ca291ec0f51fb13ae675c84629e1b008c78691c4a47717cc2fe844ea47303dc20a90cc98a3089c6285237813602642ff520d8d72483291ac0fb091d48ce2c1843b075548c6154802ca45f103c2b6838a8e6f070c39b522d81e21222915c63507c6263e30d85fe87eb18441ef83f48f4f054c4c742ed854a0bb43d38314a0731bfc81c483185520aac79f426b84d603bc418522987ba0fd27f0c6ab1fc119ee80782a10cf5489e341868b0de1488e911922594b2295429b8a5ea447488c5d6853b1795488e29e85391761480630c8f14a37346e40829200a1df1ce43a880bf001204b213fc07921dd09de13f85f304ed48862a986271e6d487e38986ab0d6e2cda90ec5b30de527c619c89f0a437216c6208566a43303b47ef5217852a3dca18bc333062d48560798fd8a42705c43ae87449dbf040476f51db87760d9421791da8e9b05143a65211a2d6049a907c6390895483630b857085f70bec8cd812c822b045c08a520b8106482a763c61f1d8d482e06f80aca3e70d948f95209837e07aa903c03507763d72902c3cb0101480e04491bca17b03b48ea40178042007400b802721794806766812ca3ff058455045858b0a07e431b85d2a1a3058c86851fd8b1607ea8fdc3cd075947e62188464a3ef03cc77751f581ce0fcc05651f3876a0e428f8c229010147be0a38215025a47b617e919b8f6a1d6276fc1451dbe466a8f5c5e9089d47a606f83f3086643228f3c08301be02fa8f2c5bd23c7185c33051e1a23204ea8efc3cb07514776087813ca3b7) (ReplayFast.packedGroup 6 0xea2a12c5291d1d508e024804d09dd50860548ba2a83f348c5c1541d859245aa902c04d24094cae1f1837d2655506e5f494198a5e29a29e7c2a7279d40b619b80a9205a40f218bc2a3062d40f619b903ca82f0d2c8da5415868e46d2a09cf0f09cd098e3178262a00f0354803905e907b181c3158287107a0fb2a08c3c907594c9e3649326a81f155c36883a70c724d0c34d8595223223fa9eec3eb019e113a79ac5510c163cd47e247b78f6e0c6a2ebc7c110be1c1a1ffc23327b90fde1ff85d707ed50362ab85550ba1502e30892b2a813310484550378c0a1c0a7cfc16b206d098e1a78fa903d23e7c13154078d7a1cdc0fb821b05b1501611181dea8070ab411e832ca803184480753ff839e046c16253fd8d7a00ec01c82dca2df1af415392ef22dd3e067c28f80a7070f8c9c153fb86764cba9fccf671f89212e361884aa53718a494d53f78c5e15f29fac167063542ee30590bb20692f165e2853b17d54fce1a2817aa7e30d1419553ef8a562f529f6ce3d0abe37729f5d1c51ddd48660d49218a7d314d45d84f179e2e3d3294dc5a125354f9e31a8444a7cb094c072824ca7c702a466a4a95866e2a529f0d05d13b528de526905d146d4f7e118881897872f0c2968be8a7bb0d4c18c53db845e20a29ecc5fd08820a029ebc28304f94f562e88666a7a71a0c33e84ee8ed71f7c3b551638c72458a9e8c3a109dd4f3e1a28326a79b186c7a753cb8d8218142ce916690171814957880b0e014f260a38726980b16742cc8c04a78f143435786f08f8701f403d85cf0de516a63e185a8a78b11149e1c3cb075947c61eb91f0a783165c8454f938d721b3c27f8f92a77f058404083cb07aa111a9dec71d0e0d4eee2559106a773125c27f84e8a1d708640e4826903ed1de63aa877921d54ede04180bc827f04fc09c86cf22314ed6355870ea1031abc84053b382b23be29d8c2af065940fe0a68103207d4ebe26d8446a75b0a0c1254edd8152185476e4b218a5a2c829d5c0b5250208fc19553a9867a3e9a9d3c61b21321a5c7918f4ea65b3b1419f81d3265a216281dc239207511fe23f8f9120694e960b29098a7470ef41e083f4a7431efc3b6939f82d6062a001d027000612ea9c3c61b270d4e7625f849907154e6e1ef8810a7333c7c8df8590a61f15549874f4f8dfe3d3a945c23d25152abe10a8aaea37703848dd52dd8c2e4b7296cc61b25b1422e307908aa1f7011c87d4f2787b23c9a9cbc61921054e567798081008e111a809c68d202519ee353867aa7030c049c0539387ae175403b848e9f4f183c84581d31f4d4e4630d86608b5b16b47c3538f8b36300a9c6c333066e2a2a993c2a5264e3ea29c5c35114714e261ea8488939308cc4e4538788fa19929c2c7fb100221043e085dd06354e0e2358444a703088c16b4f698c263da29bfc33115a14df62958beaa6f747147ed44178c42105a8a1c52b17c51ade35b9142a30b187496745cd82ce41148c285cca6f31c8c761537781a63b6220bc34b082d4dd62299228a29f180c2d09159229e4dc29b9cf671f514116152835120894dc631484570c914dbe2968a00a6db0d3c56a536b8c3a420a9b4c5a114314d9e81a880b24d91c8639082669f530a947d450c5820243129b2c23306294a7e3148457253d4d0e3689342a6c70d9c1c5536188ba181c32752dd8c664b72813c149204d0c5e0b58316a347468c187535f8be210a29aec6b70e25451e3519146a127424c7614a5b82ce296a9adc37109e212f28acc6a122b12e3e22b845d171d2c5622e8b1493c70cdc4f153598d4218342b1535789f6153a9aad35515120ccc4ea535586620cdc4f253538d6a1c429a8cf0f09d54d3e274934d8da23c3a9a5cf0f098540fe81f8120a693125c27d915aa68f19d428f534582d64a629a1c3a709dd3d5e31a8f56a68318644aa502da05a1efa99fc6d10c76164299ec07700ea0c3a99dc6d1073e139299cc47d0ccd4cde2da86d10c660e7c2c753358bf609f2999c33d045e0a1c1f646c78b3a07a43635331845e0a1c127414182220502997c7b706293da619c8f689e6f18cc79b51318b4244c2996c7a105814cae1d0836ea653057c0dd532783d21eec3d482eaa64b009c0bb53238b3a1b1440e8803255e0b8c36d532181a64c82063c077018e3fe27abc46b1ead4c8631e908f074e3b6491d844707c609f41eb829521e14c7e95582e3255d2b062ce831d863a2b04691531d92aa4c6e13b821d1ff13cde30b8f36a6330f5c24451298b4244a48955317843a07f298ac1e9255d4c4e2ce857ca6230a544764c15866e08c43048c14a61f155c2e58c72a61b180c143908b1f4a3e22985c3c9091d4c260e9908b1027204c162479f854608c40e9831b0f3e0b12983c333066e2a12939c45124e54c1614a8f54a607034c31e8f4d0bfa09f2980c31b25ff122c4064f378b5a1982318c63107ba3cda97ec29504ed4bee30b8ece9d833b043824bed8b422fb2943d287259e02028c3c553230d4be607680d6963b086414e4b17963a2c5a97bce771cf61b5c72852f5815232c258ecb2908aa2c72979d253252e1992978c6190e1d3da61188f6898b70b2c34d415198b60542977c03b00720b7a0a8d2c3197904ee0a8813a9b9f0e9c36886391b9d4bb60698276a5d7032c13b52e98c6a11ac33152e781a6352a963c46b258e)) (q (ReplayFast.packedGroup 6 0x3c41e4843d234a0eaa77ac02f007e3bd2a2ac64707863fbaa29c1991851287e03b807b143e3bbaa28c0e3240d513625284b50d35351615d8d44a8971354097542f89aa46c2a08c4150a514ff60ac81ba80b70c4c4f4405780ae016c9fe812ea81b0d941c8477b8ef604b29fec7570fa60e429c7c3b91eb94dfe766919ca61f040c8cb530984523d7a965c6a926113dfe1e084631efe13da949c2e51dbd47760829026a2630cdc58350c5887a3c3a860c603226142ee0a290c49f87020c14647358bda17d422540ab8e6a02aa7c6c54d18c53ce619c87029e5b3b344164f078d4a42ea69bc15323b931ce07d8c6382c206ea62fc0f3037531560d381ba8ec71d8c0b84c4d85d22342624c25d051931161ea85188d031794340870e987b03dc20a80b69873155c2ac9410942f03b40dd455b8bda17dc2ab855b142e41340d4827d03fd272e12489ca984f10f42724a1b8866051c8dc41eb840e0b9c0f5499d8bda1794a2c899d1e7219824cec99d0bca2554982821d2819267634486811e5a267437749218b2e1bba3a7c04700960a020f0c1e118aa248463182e30aae156c3a781e1143631cc2f685f70aaa155c4ce8279052a30e42e54921984e0d744904c278aae156c61381ff187e2b7a613c1e10d1217b42fb85e50d0209e44ce86ef0cc230f2490c91f1242078434486970aaa156c3408c450dde1bc461c82270b8e0a6c04081df02ba0b646138b0c988b1a042f28ebf16b215540f086970ab6317c61e8299152e077c19f82d9161930f62ab8b530aaa2d449878b5698731a242aa85570d02512c3774c1da7fa2422608c9f5149e05a45bb4afd8c0a182c601416d82da34dc4e34a1b83c21a242f286810b2e25543779292935308c4997499d8aae156c4a1c21d03f52416482834106662e32482ca27066a27d2432cf8d171a4dfc59c47ab9f8a304a3a7c1ff18911ba6a3289d683c324146398f2d120a17b42aa85e50aae2bf40f0874f0cc24a4c6068b55060a07a43748c4518711d3e0f08afd10ca0bbc2fb86970aae0a0c192899d0e9e30345aa8b870d9218bc1a787aa8e9f08943a78163061e1a5c43285f7064a0a0c34085e51d7e241417785ed0aaa197c14d806307aa3dd47bd89af119a516c4a1499d844a21943a78163120a17b434b85550bca155c340830525de4a4c32f829b07aa3dd44d48f7a83c32bf4432874f02c624142f686970bca1a040f08225133a0c1497792930cbe255414d83d511d602024cec69710ca17dc192822505061a042f28ebf0e9e058c17785552182286c187899d18062e1c59a83351f862b2a4cec6810bca219475f874f120a17b432f89550536018c1ea88eb1dc1078657e86810bca219475f8f2d120a17b42aa855b0cc24a4c60e8b0106160c144ce81e1166a2e1c19a8c4518792bf6608830528a2155434085e510ca3afc62685f70d2e155c1928afd066a50bc5c04afd98be21964828c731e5a21941ac890528ba2bf461fcc49187e318a60ecc4d18312bf62aa855715fa2c042cc8af88e9f241434486810dda1d3c9c748658bda17dc432499d8bda17dc34b8ff510cb0d6413c474f8d2e2414a2e85f70bca17b433083250cbe03f414c86810e22255434486ed0d2a15542ab886509861d3c4ce847b18e6515ca2392cb0152519460e499d9e5a3c1c026899c90cb24142f285ed0cbe198407e829912aa3cb434a85550aae156434083cf10ca0e2c2608f571e0e0eac4ce538fa52631ca9b6cbf10b322fd2949cc110aaa155c60b938f181921962aa855910c9486e30586a5243640d2796c5570ab6462a626c5550aae4a4a623c17302ea3cb2622cc03289a2cd2618d36d1625286e2aa8b3928aa2e324cec557009224844ce88eb143607a44b48c47186213446224c3f84b23132482d469060a24142fb86970aaa1794340835b1d7e0c9462f9453187d51a62ab85550b9608a4a0685ed0bca0d7c3325467a8ca2b444eb833b154d5196a328b8d068627d2a32c339066e289aa31c78d04a54bfe84592ff2281250e4868fc31285518607a945f802a3bbaa2bc5550aae515c56152cb8aaa155c9658b9ea8bb17b42f28f7ca8a73e34a298b389f1b3e34a2dc33f06722c4a979c21d03f11d3e2f686950bca1a0497984150e9d51662ab855b05320a540fc52cba5962e92a2bcacf0b362b1a4d4c99d0b3626a2949d29318115156a298ad1066230f2a29cc0903a62b42a28c5550aae2cc42cc8b32a89f0a8c19a82c09e73087479c529188ba2afa608c557252216842cc8c10a52315542ab9291180d51360e98aca9f870a8c354823103a63e247e182c0a61f166c987544b8de20f6443048458d821a842cd88450afd51261ea848ca61b08bc986540d87ae5032a23ca251432166c50e54458bd617cc3304fcd8d7a4bbc7e65443943a28942ce8a229eef354469c825d19bd1e461ea8f768f0b1e143c854419d523ac47248df91d32335468b84330c8e0914232543f9c8a37d41228ccca483178c920543d892e3d0aa1dc0f1263550e627f86eca86f184434f859d22ba3f1aa1ac5c70b9202028f5c5e323d550ce68984351d3d4f2e34f93ca9ec318d4026804707c63d82a18cccd1b8a06046aa542f8b322e0aa16c3cb07aa1112a15cf4d28224ddaa14c341206d4b261a0905b25920b129edc61327b5476601d91d8a84f0f2c43184dd0052) (ReplayFast.packedGroup 6 0x34404e45d788ba11545b445738d56165c2cc86ed0d9a2e0a039ce49252e3352038c23904f101be00c808102fa089c377406d8c2e16f49234063829a133c0d084f70fda20b201ec01900923e3a01dc4dd10c600a41d6403785ca467200cc91f006e15cc01d8339003100ee00c803710d615ca00cc037003215cc7e2885309163ea446f4039a7f23ea201bc8c91281006646480390d7a19e40368037003200ec01e807100c6234c49790f5277a15d430b81f7121e2494454829d126e0a1c037893b0b5e21e45c180a903d232a2037c8c90cf2018c469803d007224bc454803b21ea185c49b82870c561af42ba85970ae61a7c38b406391be15cc01c803b007a242403790f511760ce44888fa90f7a1f04402885f00e6262c03189870c560a1c2eb4073a35a15ca037c8df0ae600e435e806f11764ef445188ad00e6230441c886b867621aa41ccfa91ece3ada039c03911460a9401d803d0d7a15d42cb88c90ae61bdc33c889f0b5e20e2037c90911be15cc19c806f00e618ac14391850baf00e47cc868d060a1af4490864a80e715cc19c88df00e6175c7d4406f8ae60ce446f8919106a01bc039834f1f521f0442f87030d3e23a44c540739222185c48b406f80721af4037806d00e201cc315828724fa3dea48cc5730f721c747d487030d3e2462484c573007200ec01e860121ea5172474c03b007a00e435e85750b2e43d430b85730cde1a7c9b28c170f7a16bc7b589171a46265a464d4770071221e3c4885b0e0d1ace117833707da1c8c7d445738d6626b2031c6b300c50fc62fe8424807324241f889a10ae62574443885910061acc4d686a7007200f44ba853712ce468448f89a505ea1b14a2d86da910f0fc44d086b3135a24243539429110d15ce1f889a11212327c60e897f11921acc4d686050cf223a43158ec524d2216c4c988050c9e192c22e85970ae6254264fc67911d20a1c4644c1d8d6626b433c88e9121201bc0368037007a01c40398c1d12a211a41f184251192187c19f822f1d8a499c7bd4c1d87e219e4036803700e20a7446492f5110d266e1a79088919f124c28f483ba282074c245883a87e3233c35980630c3600f434789090cf201bc036801900e201cc0fb8fb711d226b44648f7b12a20fc44cd48cf921201bc038830f28d601bc0368037007601c403989a5123e23244438f7b119e0bd40e98ca112a1238e8918ec2919f25d401b803d119e4b644bf852d12b9237e33c88e887e31bdc117862f07e123567188cb104923772131c23304c52266354907e90db351472782bd1a7d1ace3598bbb12a11ace43689090d66264c01b803b1192074ca2c8ca690db22644d2886d0d66264c036807100e64e5c89f85d5091e26844a885a1183922664ba886d12fe00f401c91a10a56259a436cc9f0d6621b4038806f00da01cc7bd486d8d6619e4037806d00e201cca3c88e310da48042ea88991776235244cc6792402237c2d080370a46334c0548898a8f3269490089a1236a505c2d0832f12124c3446445e18df217829bcc33703a64de48a052cf830236aa93ec03b007a4b3c2ba860124f93ef615d8cb29da31af47684d45856e35122b9c03b007a15ca408c45d1d510fc619f86110aa2074c7de8ebd1d8a216c3c483f110213ef63fa88591d890fc61f88252919f14847de489f807200ec19788cf113d51de01c803b0d7a0d1476854758bd61092814c6bd20514ef601d803d0c3e15da9acc61927693e467628f911d79327e2918c9ea30b4ef441a512d84fa3c4c13b4ccb8b423ac2160c2f505420b0260ec037007a335c74d83f31d551bd60e9847e8b4f169c75e46798dea19e4665895128ea26945dd803b1d8e264c350807100e617544d089a5135a516c01c803b1ab637ec89288591006461460e4ccb8cf2268403886f500e644b435985d5134a516c66582b3134a01bc038891f061e0bd47344ccb80e21bd40398679225a1acc2ea9475134a264c35089a10c0e0fbca2d806d006e242460e884d188220149ac941712fe123c22e8ccb1192091432854758dea51d44d2512da25a19e44d086f5134a26b434f945b1f8e21644018c1d28eb1b1448f4c1d92121af401c803d0db21b6c27882ef09861a6460e512d8cf2268437a89a5135a1a7ca2d8fc710b2200c896545b80de01b401d803d00e201cc2cb85a124a23dea896c6f5134a451c48f46798cf21af435a890928ea26b233cc6f5006e00f433c895125b225744ba912d0a4214b44bf512d80de00e401e8073097e13147de912c8cf3232437a89a500de01c433c89ad123e4e5c484830f05ea516a33cd46b132625d4a3a89091192183c37a89a50d4241744a083391e7208c442987f7091619e444354758dea2694a3589930d42232448f82a105ea4cb2a35c03b007a1ae430b8576a74b51ac21446f592ea00f401c91a112ce1bd4295897e961f154458752ef83a6328a37ac03d007246844b384930d5e327c37a85210a461a644438951135a18449d287ff10ba403c48492ef065e2daa9d2d34525324e944a054738d321312a38c67d0d161312a37c699098551b619e816b0f3d51ae1f1848ca8d3034c91d925ea8bb182c30988ba9353184c4d4545b806e00ec3598993110e074c650c0a9194151660548886a30b0aec36d46b38d66461258ec0ef16394d8e1e39362a8af05cc1579098a34b)))) (q (q (q (ReplayFast.packedGroup 6 0xd4018841707f223dc479889d02d618540c6876b212d105e0178033006a21f443d886907be185411882531e660ff21fcc2a3005e00cc018841707f222ca20bc02f006600d401884170ed23b740c6816b1289105e11882a3005e00cc01a80310fea1e8475e82c5057e19b4177896b128a25b47728ec312c21e2c3f0853108860fdc4ab841707b90b0e1618815088700bc01a89a6882f11442de880887f305ac33692a887bb00bc01a894912de185484b42c38c061592127c999082e26ac4d18567036a093c4cc83f91322224435682c31f2a2592161c605123a0f7428686f305861e8c3ef85170a7a256a1eec3dd11ce0d540f488c721021e1441243f9849e26441fc895b112214ec4b943f98b86165c30289990c4e14341fc88e70a2e247495387dc87f30fe440d87db0a2d0fe644883f90fb2145a161c03300620bbc18289070d4e0b0a1fcc63d0d5a2664245844307f21e2c3f085179e9625cc306894e8887219c7fe43f98de21a3435f857f123a079c1fc893f130e22121fcc02f006608e47fa8279065e4eb446343dd85420a94292424f9332154c37b802f006600d44c88867133e16f430b844312aa145c463895b11ce253c309822f07ba18c43c187d9049e49cc1fc45178d5a16f499c925d1eea145c8b144438b7a110a337c6171f3a3ed42df88e88c1b00bc01a90968acf266420b89ab006600d490d4525920e417449f4417805e00cc01a866f1de226242b3894b0a4a105c7958903065e0d1c45f8ebd1272183c40b823128c5159e33789711de2262430691b5282a505c19788830ace22fa337c66f10fe3bc44b6487f8cde22042a9852324023c548da941520161804197892d1172261443f82310c4e1782440cfe11de2251a337cfe10cde183430788aa8cdf00bc01a8fcd0cde22cc84b87dd0fea4804a0b89008cdf3f3401891b5065e0d2c1a391710ace23dc4949201054622044b74567806600d476e87f50cde159c33688eea2e3157490088709f9b3f8443d8945115646d4018834b068e23cc7e68922902700cc018889d1172229c35482a3102619ba440c5991ef521c6018888110ee21c443f859905463dea480c66f1202159601980350b3215924d3c45d07ed19be01980350d52159a336c66f0cda00bc018816b031a269c3b25163861a1bca897c02f006a184484b5081805e00cc9984887910e094a3c8c195028e0b94804919b1ded05569278155061e420409e401980321e42623c019188d44a600c9434a24700649024669803219a287ac019274d435e00c93bea17f00649ca50b780324b4a844c01925890e9600c83a486ff00641bf4479803211e23d3c0190f4d20c600c8830a0ff0064918417d803205f2628c01918a141ee00c9170a06700648195031803240c2822c019217d3b5600c8ed4a087006483d503b803242da7e5c0191f953f5600c8fd49ffb00647fe4fc980323f226b1c0191ac53e2e00c8f8a950f0064543482b803220aa791c0191e453dd600c8f749e7f006479f4f3180323cc27a0c0191e813bee00c8efa9de70064779402d803200b2040c019010140e60178247109d31e6123824318f1404ea0286f2a01b33041228dea9edf00641ea8f6ea013051c09649978212265a031c3c100c524be0b0892e9f9b1aa4a364fb784624de27d8c2a71f993e9e37b93da9e6b1bdc79a4f998c064a6a7c0c5411f013e5e353932c9f1f1aa49d44f7b8c1e4b2a669c63519a53d9e37f903a9e7300fca284c5582a63152770c6131e713b0631e93d890171a7c4054eb7869e4c9a3cfc3310f3d04760a2811c92a3040c4a8491981e22462731c3b3281903461f580d080770f2c01d4b1d84da2c72727c2032411127624e932a9c33037c9db4d458d7a410a69fc6bd20710b6635e82d885bf1af416f42db8d7a0b6a4b3c49712cd33f60d4917899eb1ad48094c158df6305233dc6f70cf5334e1f192c6995300ac94741cd846e0732339c6a30ce5329e35e927699431b448b145cd866e173264fc6a91f4d307635091288f3f1aa43cf4b698d4244ba4d6c0352019128e34184a283db08240f649a580320f641138a869343069c835411d820204724cbc1591df241740bb400d8342051408084d5001a4632031c54300c5264e10f8360931f0d0c19f89e693170cec7604987867641121ffc16707fd25fe6cc81931a2d234e24b84ff11a525d62f185e90891259e026804909fe1b3c275495d88d23f74223924d21c925460c1919e85bb1af416e49418b6e3ec206dc0191dc1035e7df80db01ae123424480950c6e263a49dc42d25ca14b452f4937803247c2497cf450a31249665b8cd70dae3342006c73f0fa602fc00683909243052c15d82f8923f00bc06f871a923310f406b4917825a4a741ab4911892e1b3c7cb490f8dfe0a9c8b5490980f201dc2e948e9803206dc7ba48df81a618f48044595803218f436883a70b2a4ddc9ee81f51e7e3f2c09b84ee91a71abc26048c989e64562460c20705ce22ee17e88ada33604ca454c25d04b63862451ccfd19ea0964683489f893605e244cc6cf0d5e50e2126c609045e0a1c1264879866208c415181d30d52183c42d885910a631043c487a109163af412693e504a6513c162831b077e08440c0814b261d21ae15082f5113120e6012802902fd1fb607890d68e2f05240a38e628cf3052409740d18476) (ReplayFast.packedGroup 6 0xb41b1801316660e940438ad5195218ac1b8838121822cc2043c90d0b2a2c82009c60707be1be42a986270b3a192441b8835103a1fe43ed8829262a4abc94c83fb010e070424a80128f4b08b42f98239047e2a2c56a90b7050e18ac59988330c9d1b761f787a520ba0a9c9cb93cf10e605945678be9102a305c36e8b028f4b0ac41a38b27165a2cdc1ef91690d562cd45458ebf08ba17ac19481650f4a227456a472da5060d1c15891551635158e1578173064d0d264128885068e3b8c443905d054e4e5c1a490a10c0205949d588a70d8a158c3968bdf15762f9c5f18af1141a02a422e85a1050e333466b92591961158e5cf8ba315ce2aac2d08563106e0f72396c6f9054e0f7c4558bf517e22bd455f85a10aa218ac11785630e5922ae1ef852f14ce28cc51c845d1139229e5f4941917ed221e1588a3f05622c9c2978b2c910b0ac41a386d5243e49c44428b27165a14bc51f4885868e3b8c15383051d9612bc80982d88feb14ac52c45638d421fd440185630db6073c17782d8904b0d1c8aa42b1868e3b8c158481597ee305c22e8ba4901f2d545a0845d169d1f8e5098a2308ba27ea3d1cacb25222aaa36ec3df1139194617a86c50db90ac61588651068e1aac3d18a9703a63ad45a082b322fe078c4f6915319451e8e15883470ca21aac75f85eb0bc645a415982a1101e23348bf832506521e943468699055e29dc3d187871fee20540ba802d104a1f8a40ac2ef0d321a3456581e10dfa28cc3eb83551eda2b1c3c5859121b633d2407c2b103a619441a386ab1d6a45a4159917f22a6078c4078a2319462e8a407c6510d560d1c75f85eb22fe0c9434682b30f4a1e8c157869903c60ac42f18713102a009400d8787061a203c8c88c2b07a61bb23d1c7a303ed2056159834722fe078c15881d3102a0124445833d1ac9205615986510f4a0d1c3558ebf0bd60c9415786990d1a45fc0f182b10bc63ad43899169005a20543c3c78706c12056159830d06163fdc412880f26c612ac21586ec901f0acc7fb81d30d524684261813d0dd635942c8833d13b6203c50e47a5868e1aac75f85eb064a0abc34c868d065245fc2f187a502ea205413c8281008e00b43c387dd1fee20961bd8511098520561a386ab1d7e17ac192868d009620543d18eb2902b0d1c3c588250fc706c406d47a58d563afc2f585e311e205e4049827d05020a443ee878b03f51e8e10d821d0ddd0ac61a386510d563ad45cf916918062b0c4ca8be31d7e180415981e1236a2fc450c845d01524acc3f1878d0a564ccc5e88af90d9e125c77284ff11323d44186879909860f4c15893088ca30d1c32887a317c62fa4506833d0f4a4d4c5f347a38ca21e8c1a38a19067a1ad440a8711180520563048347236a45545f88b9f08ba02a444292b315f21f8c7a8876f02ca062a3d1c8150ca20acc1a381d3236a455435a87110f462e94512917f22a6078c65147a385420bd43d18bf5110e284a3d1c6c505ea074c1508b691746288c295833d1f1e2f5443585970b361e8c60687df211e3b5c5e0481596a219441a3860f282a2d5c5a791550d6a2d0438889ed07be2d5405485a108ba422c40a83fa8ca32b3c3289415157d194654b8abb15860d1c4508acb0c061684935884d100a4a7c8aa8ab11556117432486510a5e18ac1418a331e3629da450c34726a5227630486f9045e18ac143864f106a1fe49a388288f4b168484588170f4a21ac5a548878b423e3a339c2f50ce52216117883c9107188466092531ce9220617684d50b0107be00881ee90ff01f4823487d844608a416e429788ee0a5c065879b92ea19923cbc637018d1dce2958be8848713fc27d8bf682df02140c2816e8003090c00044c781c21e6c3cb87730e72131c00580bc80030384105825d05120004611487b85b20aa40fb4877805e03947ae48738d563b4a3bdc3451f611de61099454801308143bc873d017a0024005877a90e305f46d4486988660302433c361043e0b62412c6cd1fea1a1437783610b7616e47c548138d9a16bc35686ee90130f2421e922c8fc305ac81e47859dc61aac37e83050d6222f425084af0f0a1a6a3eec29301b61e1a158cee30dfa1a6c67a802900560ac47a881b10fad1e2e36685b9103d1e1e35588bd134a1bc23c2c2d7055250123c1d1690c321b342d98fb306b222f23b5c14f0e4d1da695a873a8cdb085c95846318c321992306cecd23cd15fe35a84c28acf11141eb911e8acb0f5c24745258b123baa1fbc0a90fbe1e2484983f68a2f06c40d7808088872acc1189151172a2f2c20bc0a902d64e8418d43f98c2a1e243ef80a91db50f761438d3c85871be49cd42bf824e009c0ee424f80563d041b7418d9332093c0c6832f057e0d144d5803300620b0c3098869113a1a9c45082a125910b0e0198031120e1a9c161870310b21e8443982a105890b0e0178031201e21743b6818e857f26640c6832f1356231c15f8231127d0afe309802f0066221a0c6c32f005e00cc018834b068e454415f9359276a402c300881310e20b0c11882530f0e1e2c3fa876d0fc206340b583f907ba25121fcc03511f63af44bd43dd88860f72161c923125624d4161892c857f1aac37e832f006a078401980310e1a0fe4494892310ee23bc453892b1dba1e8429589270d9e125c772869b05de0a7c15f43f9805e)) (q (ReplayFast.packedGroup 6 0x99e55582f100260bac5b382b30c72099c36686ab05460cc48a0848b05e62e7a175c5c705460baa2e3c01316cd0bae5d0818d17462aac5cd82f10c1211945ca86cf05d62d022d5c59925fd11962958b9685d707848a087bb0f52122c19882b30d563fcc5cf861d1dc615bc1a489530d920bbc1ac80db1d6e0bac57381e725d50d26805861d0d561bf437888bd094212ac88e92bf038e15da179c60f1fe5099e366826685e32e6c5c9852d172d099e2d79398831b45a49cb832f0c5a203413382f3031a0bc458d846515550bc61789201031a1aac1a486f10d9e4e5c2d3cb2d08e32c8c2958b2686930bc44069169065e4e5c30c878305de2ccc1a48955161a3adc56a4349a2d20d6418682ef06920bc4406832f272e1e0c586890d13ce173475b9129147e1e5c56a434985e24e5c54542f1a2d20cbc316880d04ce063423292010c321e0c2d3834908e2226477285c705de0d6406d8abf0aba0bc431b943b260915762968ab088e30d249008f828693099c0c69201101a45a4197862d08ca169c30c84710de63b942cb834888e311c42ae45a7916e22d44b3852b116115761ac870901b50d268b4832f0c5a2034133818d08ca480455d83490a8f14ac559446585464bfc8a085970f7a1eec3798c410f420bbc2d343178eda22720c6c54722d218641798317068e1aac37e835d02c2474433285ed105e04fc37e86ab0f0645a430c939726b20d1c316880d04ce0bcc18b854706ba15240b090ab23a219942f6882f0376037407693050aba45342e385c90b2e0d6c32081fd02f6063426485aa831b12ac25786d5031a119427f83ae88cb11943d9884f115634a2427c1030202357a3d9c8a711561ecc7198e7f1ca6385473e8d850416052c02183b511111ece427820d0f66052c70b8e851b12010c1d98888915724cc6458d35048a29fa427ce291966091442747b3877608340a582ff0f66481c79c90dd008a3382453cdd11bbe34a46f68df11ace010c103814b077622261738fea88cb4bfc2328ded1be232946f791f919dd11966a484651f7a322a232c84f057624cc6a6846519b5213e72a8e571af236b4680843107e6064c863482f8dbe1f6c00d92a322ed16ae2a38597062e099c9cb85ab105e0d24596482f8a6a14cc5d645ab94aa29842988a588a8f151c1ae91688a8f45a49ac835b117a1b3c18b86670a8e3e0a18bd3970c3245a431a831721a23df218bc61922d218d418b835d0cc10c5e9ac831708ee151c2d58513272e44a447e8ee511f214ac47a45ab8b2e099c406862d25fe144c4669128862f18648b4863506ba1992178cab714e23adc5484285802a47540bf4267a2d24e5c9ac88a70b7a3f9c18b880d04ce18b414282f124023e4c7c243178b7a18d48f2835909561bca179c52726b10bc62de8fe706e201b40e7935922d20cbc1788b0922821ef41fc8527167d0bc611885bd1fce0dc403681cf22d20cbc15283150f7a0fe45dd8b9684cf20343169169065e4e5c17882f315062a44133882e85e720341788233050a18b48b4832f02d60c641338a9685e3229c14286190b7a2554406862d272e29b45378a71062e099e40688a70b7a18644aa8267046629da133c7bd1ed61e4c45385bd0c322554406862d0daa45a43c1818d065e4e5c3208a8b158e232c53b86c90c5e07a475b82631a46099c2c082f105e603841dc884e850b275c30c88a70b7a25548b4880d139218b41979397050a0c548a082a513b90a1645385bd0c32255440686d522d21e0c0c6832f272e19043de8f6b13da287444489db13ce1b2431781e91d6e098c1428d230b020bc417983b90b55229e50c8ac3101a18b45f187e10f7e1db48b4832f26b222742938b9e913b02a49cf45e1846218542f0480da2d20d1c406920111322df440ac81516ed20368b48347272e2034443cb3d05422c4a406d169068e0cbc9cb9201154e2c4c5be880d16ed22165bb88338a5a2db23fcc16b169518b68b483470c3218b43fc8955104b2a9c40bca97069e29da316d20122d20d1c19793970c5a2df45898b3d16ee0a844068899102b14ac5b7480d8b2e16f45c08c9f05de14ac7728b6e8c5b2eec3168b97141a25e45a585cd069e297c57887db268118b61188bbb240245a41a3832f272e18643c1880d16822d3c58689ed16a60f7c30a82a302d6154c2f0852b230e1894316844315be2d1424b86cf113213fc14a9305184e4c6a406c34f101a22644aa8aef0a562bd2406c34f0462165c2de880d1862276c5738af903a6422c7d28ec2901b171c1a88637052a4c1498d80f11012122448880d314b214ac53047f9a402171c8b483470f06233455f8aa7152e2aec1a8834f0a5628cc53b8ab31dca18dc14a80c701b51f6e0d781b122511e966f38e4d0576350a3c6c3470f0d1cb615481de8a2b06e40db872d225214542a686688e5b06e40db907b2252120c8ba46dd83c21a6a24acbf10b2e0d260098b7d157e08c415183310c1e074c8458f7b101a205c245878d0636094c0c08a128563004c5be83310462189c2a98609142617845ef41c18b32422a043c33d154d004e941801305622c32009d41505620d1c1a4872d0dba4a0c5938b2d07be228459a845d010e1a3400989e6810f3fd41938ad51516059444e40138a562c8c24b845d0c0e0f7c37c8907121624342b1917f06221e94194816502ea) (ReplayFast.packedGroup 6 0x110c4ed89ed143a275c511828704c5110e5dd8785027e0cbc0c682a30d6614ac221483ba4f242fa3fec1af03623d7a158cbbb1de22e6c175813f069606345968abf17e60ac45fa40ef81de02021c5c13f06962eec3c28347031a1aac37e838b0ffa3bc4417c53314c22f3c29c8bde8ffb451425180290c8604f4366858c8fc315ac8a6438b835e1e1409f834b00920f4c5dd86ab027a00a4013838b0c3a17140d892868fb314ac5784785827e0d6c7724643a28a18060f08faa8b5745dc0d680ed010116663fe88010fbe1e243e083fb07da190c60a45918a5e28322b9c04b043a0202253c0d31ff111d60d88080827f1aac7718ebf031a11d43ec84a70b2246d409f8bdb17c21174503833d0152220a09fc5910fb2129c23a813f0f0a014c3558ebf0bd63b8c75a8713031a16647db85ab0ae62dc22d5d1030656078c34682af105e12bc8a445998b221f6425380530d563afc300818d141616642d588610d9a28222ccc01313dd164655d84a780263b8c2c88b810b22129c23a80531dc628640b5902c8b23129c37c87d908ea014c3558ebf0c02164415191411f6e20ec3dd86bf0d9e2c3c2498a028b2327d425387d9027e1e140c687830ae70cf40e98ee30ae639ec8a68dea8ae71aac75f85e31dc63ad438985970ae616642578b83105e1b347818590894f2a9c09f878500a6129c4eb816b1b651f663c28a8b0f0a2c9c23a813f0f0a014c3558ebf0c0206348da801310e62cb44f3845d07be02a41fd87d909161f845894873962227949aa816b1b6920be19e81d32156349a23ad1b50f0a014c3558eb504cf099c58d413fa36a11d409f878509fe169a23ac6ab1d7e178c417813f1d6a4a0402985e9031a22748da887309fe3e1423a88a6913b1aac75a8053236a099a439cab5140a0cf40548cb890c30a8c41dc331107520be00986ab1d6a150409f8ebf0bd2178c0c6817b09fe11d47c0478d822a1a6c812817e88eb06a4417446f8b2e226209fc6ab1d7e04fc43085e30f0a1e343cc8eb50bd617a40c6846f08ea20bc07d81a9265111d63558ebf0bd2178c7718eb5088a112c9b1809309861a6443991c888df0c3418581b502f611bc2258093064a0abc0bc446f88ea11bc04048618bd2178c023804d089d04fe8da813e8d672bc45f38b9715762d2c14386b2827f1aac75f878d061a179437e88b3034e04fa3eec49516591e5e579845515d11e360c686ab0de21b34379878d0f0a3b8c2c68ef9244e22fa3c6c18d1dc61bcc35586f10d9a21841b0478788ba114c4ff4785860a1aac3898ebf0bca1e1434682db095e1bcc3668ee3031a44dc11185cf07ae5014772802b23f6505c2f485e30f2d071e50789f908aa27f2029c6ab1d7e179438981c700a60c1489b878480a746d402945d78d1a0c92253d38d13ad014e25381c70d563ad48558ee3031a175c0298787113a1f7446388cb0f1a1e8c7b848cb86620cdc4f3478d8d563ad4389818d0f461e3474a48c7831a37ec7558cd704921e8a3eec4a70d56014c0c68eb50fb92276561833113c5207e124855f15851e1e02984a70d563ad40c687870fbb43c41ea91728f0f014c73d86ab1d6a42ac66081c71bd6129c77187131cea1e1c737878d895645ca3c3c3f30abe2e7a029c4a70d563afc2f18ee3031a089c02985cf0d9a4adc7c540538d563ad4855807d07b20f5c1e683d30f0e1a2c3c68e75198239bc7388e7701ce0fcc029478d8bae1aac3c68ef909851e1e253806b06be1e1a3c6c313038e1aac75a90ab0f1a32746e18dc504920fcc555478d9bd60c4c6d145d7894e1aac75f85eb1dc6063444e85c70bae0c943468699055e1f743c68ff7103e436c45fc3d30985175e253835f094e227414982910d563afc2e381c71d6a42ac2f185e91dc606343c386cd117e1bcc4308565079a231c22285d6918f33346fa8e751cc2092415b8a7a917f1444543489d8d563ad477190ab038e004c45c8b671702227455348b998622c1a45ac079116922de07d90f1116b01fc14e48ab970e2c4c5c08aa7110e27d42b98f8e894f1aac75a8ebf0bc617a40c684a7115606d40d481a7105e22ce7c188b18d9e4ee2455c4a7114f004c0bd44a7894e071c3558eb51d7e3b8c2f5832921562a9c5898b671702227697789f48baf175c5b18b788baf175c5b0845716b522265158a9d02d22732253d1b5094d213e6d58dc50c8e372a253c361061a1aac75f85e50bc63b8c389818d0dfa129c367889909fe125c08684c307a630ac87d8ffb004a00a40158051216d129e3558eb506220d840e390ab1d7e178c2f4818d1f0620bc02380ed01b64ca428880d3102e0d242538e31109e37a41228cbc909f150c6f58245110520be225844f101b03ec98544a7902e0c4425347f598f233b41228c7e8f67034c02844a7894e0cdc61889dc8f5305fc8bb41c79dc6071c0f2830b1325071e77186ab1d7e178c2f48713060a0d8410f80f903be007c0e3878705b61b3c25781590de6505c04083d7079a1e5e2228f828bc30cdc2f0478380262e1a299c7830a6614bc5e547838fea297a3a7c19d0d93068c6b045cd8d9e1732316cd131c3233322e6d2e30dd9171e2f585e30e9d129e198881686932df45a7834f15e90bce179834905e62cf21a4c355149d0bce1a78353148d0bc62aa834885d71b342ab86fd201616bc81084a71fcd))) (q (q (ReplayFast.packedGroup 6 0x466c17c47fda0be00b23fdcc1708ba115c5c844eb8da213aa004c25b0011003621a800c8fc7051c46047dd876a10bc0064495886a12523c2cea919aa0fcc74c478399fe10c471f4725886610bc68746b3841a08446ee466391aa3f5c806436fa59e32c21b4c37d00590b2e2958a0c80a7014c34040b18b960f34787928880a7014c4eb82c711161acc3468685035e06c41658a23016244a437742cb93da014c163834b144e1acc0d781b106d20d744eb8613065e1c94509834f13b61a34342870310b6216440282cb14320dbc51286ef0de2165c1ec93710ae64bb4500436f9006222c362929f11924c8c500836f14050b2e02989d70696289c309832f0e4a284c16386b3035e06c41b4870310ba1c7c320835d05963b1c05b87e3287e1e141bdc3cf091d0da6445868d0d0a1a9434f8a19144a1bbc80285c50101014e4eb89ed06d2288c30482310e4a284c1a789db0df60a9c14f8053144a198c8aa8a2728ca1a7c1bd87b68cc71c941b489ed0d6606c41a789db141a284c445852d140220c47a6930b26ed15862948e7880a727b41b48a230e4a284c0298a27054e51943048231069e276c37d829f0e0e214c245831b06f71acc445870710a62834296852b0a3a2804501922106df165450e436993da0d3c4ed829513ae02c41828360816327b45129397144e1a7c3928a13069e276c31b82950d6606c40d782a70d2e1a4ca32861301621c0c42d885d18821f7c38f878313f60da41b787b31402114c91483710f090da64fd8a1311161acc15482ab0bfa3cfc13e8a01019a114c1b4878486df27ec5138a250d3e284c31b888b0d660aa415586970d2617fc11d802d06de0dc41c0837b26ea28640408a010ac24bb40f9944686df222c15482ab0d2e18dc34985ff047600b44fd8a130d661a641b7878508a2114c3318a0123fa4bb23c2c54509e214a417847838c6e222c15482ab0d2e1a4c798861b0bfe283411d802d06fa4b649b7424f849e00b2392c1b50d671a044e386ab86a227b234ac69506a60d444ec469593660d3c4db4681854e27d22e7c2c90f3115ae0af80fb126d129e35e8c5a8947125c27e84c28033011c00c449581be003223ac3cf21e10e2e0e281dc861b0f048ee42f18d0a1a6425e42eb80621c92158c41124a5099e2b58f02839b18f4253418d839607ea09fc34f13d9031609f834b018a1434251849506b61bca0aac16b149103163c280c5105d031e0b58a44818b05545dd813f031a0bc431e80d3018a1b340e6835d1ff2031c03f848e818b18f409f80c50f164adc1ad88bd1e5216ec23a40c581a618f409f80c506ba22f41858ff8839b055417880d30c7a1e1409f84471e9a17f41f48ec104fa3c141ac88bd0de614448e64155839a055413341cd84ce1e1409f8347039a205c3fe41cd8716099c5dd8785027e0d1c0e68b5f0a562d720e6c38b177604fc1a5834711720ac409f8347031a0734570878313ea2e0437c83df0c5649ba158c13f06960d1c355861d20160bac15880c51d9e12ac1c386ed0de60c2c18681dd0046009c0bf924f0b550e2e1338bbb0f0a04fc1a3818d0ace0d3c0e6852b168d0bc63c28f8284cf04fc1a383491776099c5cd42b18d5618742bb838b1e3d099e09f834b068e0ac45f88b2d16fa284c7db8abe84c708bc22e883c839b07345bb415597761e1409f834b068e0cbc0c682670a8e169c40a91410f7e05540e6c6b3141905562958317140504360138126818b04fc1ae80c50696125425187850d560434221917d02b2009c4a1815504ee03b40dd827701a63e0a086cbbb092a04fc1a584a30dbe0314178818d0a22173c10e904d00ee15940e6835d021a055609f84950696055425182628c874fbc5f341cd8f0a06ac01d84471f05055609f80c5069612543558155039a110a2b7c1e12231110e91384c2839b128c36f82f10fb9055609f834b092a03143c286ab02b205543448681095e1bc20aac4a3024e126c08580270d561bf488e84bd0e1a4afc221410d84ee034c45940c5827e0d2c24a86ab0dfa0c3437086eb018a130c0f0810c818b1bac370813f061a0c2c1a5849509461e141a386fd0d321a5424d8155021a12fc38680c50ade4afc01191c90b5620ba062c495027e0d2c370849106b2128c5dd86430f1603140e687850d532afc2a3c547157507362cb81cd0dd60bbc09f834b068e0cbc0c686a9193e22ac3fd86b3140d073609f834b068e1ffa062c6990c76073495b8f41018a036a321c495027e0d2c24884a317760d1c32187ff8ffe221c1528b0c8fff0a8c443464385de165c09f834b068e0cbc32186a9193e2f8c3fdc785027e0d2c3ee852b17a11aa619789e7162608c4593816b06361efc3ff93451635190e09f834b15862a2c3c2813f068e2aac35487fb0c862a7c3feca9d0a562a6a3fdca91152614ac5474643958e1bec83287fb0c862aec2959345139d190e4e893451569128e35585230a1a452a24acbbb027e0d2c1a3818d0d561bf41c59145094600a432184950a4614349e384c10d9a163409346438dc2190a3ecc34f1681159e3ec8aee84cf04fc1a58266892b04fc5dd838b07a6473c9b1834b0f0a06344178f8326ee159c31c8263088712542d3438b87160f4c5dd8785031a0bac77885c5107e20bc45981af1076159403287fc84c71e1409f834b068e0cbc0c685a7102a) (ReplayFast.packedGroup 6 0x25ba5d2c563279e049a5ccc72d03c92e4666e8c83030233a25c7c0231ddd2de6817832896d31e145b1cea91b323a8c74c842f285d2d861ec92890b952c5658a8e9c96bf0f64424478fa22e1e3c0594b5d895a4a8a392c725286525ce07180e919fd00264b9800896b717b425884ad14fd2cfe1dc8876966733fc0d28e3690ff0f5443f4b3181ca039c722493381ca24ca590c20d040e374a58ac4351a212c2e6e48d5903023352584c3d50845279669f817a935727944d54449a6c6473c2244b079dbe34e257cc175055a00b2579d3bb21c92ba63238e9495cb29b45054ab7839207da55ac145029635fa548ca911c9527964f28d31056e34924d8c66313612a760c0818319812a6e68f818719352a4e6cd8d750c8e3652548ce050af638fa547c6471d2129fe2f1935e93ff17c42f180fb01e627fa004ce451c4239846ca80091a2529ee6e98d2f1c36383c6b98a718576205a4ddce4113760384688400981c2051c0044a6d85d20b9c72d4a0b9b1e35cc1718d7e93ff27fc8284811902225fe4bf8dc89377282c7204811937620444df4a51896a26da524ccb119ae191c6664a4580d6019c28c4a17942e34e243fc87f0a31285e6ad86471aa928567548e490c8e3ac2507d3ed1c9527de1ea848e9393204c77548a98b760202451c8a9114627dc71a48b3939212b425084ab11661a6a4e4c1e11391282e6c98e5f1c3e3444504c14713c50fc62f583f087cf0f9c04e4a07829626b2502ceeb031a0b722f2c5e50bea10a2396c72d05b527fe25590e486d33cc41b4824e8ffb45fc2b187fc93fb08fc01649f9864e3c8ca3a83288e5b1cb416b49f784c238024f7d07f05b527964d582bd057237524f1c2e70011240e020890293b30aa416e4961806a00bc4b0496b805607ea4b3c96712d637541078e2c939f058c18749c5937226d419a89c4924f01fc8794855932a249c30288550e0d26dea2682cd136d273611380ee915322a445147d5971e2ecc5c7845517311e1e32087d4838f19040e3878708ae27da3eaca150fa927262588422936f05747f849b3838a078a4d5cdd71c4e0aec69949a795ae117456d49a3855e00b24cfcd771c9a0ba470347fb8ff62fda4ccc14b232d26566028c0f17f9264e0119324932301fc0f2498987b23d6a4c3c031006a00bc6464903808a240a4c2c641162e115c58a497b83c2473c80e4975840207f4453496792d6259a4b0c961195916960188033005e321a2d1c8ff0d35167e2d185a50b3e2fea4b9c9731cae36241738e1692e725cc6bd82e31add25ce17282e91c1125c617282e91c151806342947288c318041d5445b88c2116c528405789aa041402b496f839600b24b6c5d30b96088c96843ad888e0fa41d649538082254a4b5c213041608444b28de292c333243238cc6927f258449f496792b625961009183114d25861dd83c31c75256e10682151bb51f36019855f077e1f324abd36306ce428a4aac57b1615254e02280431ad9253e02582190101252e8f390b91929252607380df1a25251e10a88f4924f249c5fb40ef808e03ba4a2c04b010124fe72183bf1c7124e66858d051a32207c67842fb820a0bea49ad38b15bd24ce06f80e719f524b610f822505ad24ae79f8ed892533d04262811906d1249e2ce8bec92470f6428c491da74a123a311c5e70bf2109a2b4c5690c45243611d8fd304f51e5e3208ae30f2e2b92208c4112385242e02683c70101241e082819721a523f602588fc920700fc6704901820204c21b6c36d098923f683f802d03860b7a47dcd5b11aa366a47cc045271d23de07080e518f923d61e2919291e7096412e8cd891df03dc2474791820a1e420f5c00f03d523a63568ece91cf255414a805091ab146426488cb905a42943a648bd879613740ab8518888b31ac63888bd0d0e17e42f7867f0a82150c4178f8318da0644222844b285a058425784ab009a03b40d590e1185e319c616808100de319461983bb0402313c020814501d21c6c3a8803701b6315a45ecc6b0dfa150445e8c710a520fbc264854318da13742558c6918ce10bc8d848678602219a463c6910d0e0f641e684e4917b1a4434394230d261bfc37e84ef09d20f2c45e832f18e212bc463882b05b62192463c54118e21a4434384e9119222f41978361118e1a4434384e909de448c37f86fd0602219217dc2e505f522f6348868709d2150463888c9117a3192464c5f90bce1bf429484ab20a122f663586910d0e13a427788bd118e13242fd85ef224608044658c6124320d74612827d189e10cc12e8aea917b319463585f90bde11141cd86910d0e508c22580ed118e020445e81ab035213a410084c91192232e6388c33186e3184020810506ba313c1ad84ab095e03a462b8c67185a0b940a383bb1fd5232637f8c33186e0c4c59e82e905ca312c10d8c56918f1a44343815302c213a245ec5f90bde22f422548c18abe2f4245fc52f27d122f62a08a16916717942fa8424886310c490191131cc51cce073871b0e521ce439991e708a602b2167c6bd059e1a6a455c8ab1c56082c6f048ab841a08446ec48a7914e22ac10982051c1922ae4538dfd041238b2453c207042a0844701489d9c1e0814717488785720af46ef4873a52e3bbc30f91c490c3085495e483da2460f64811483b84da20c610c81f6902f051417280370fff)) (q (ReplayFast.packedGroup 6 0x35543168f2d1b2912567228d75196234e471f8cff076a1252574c1a3034a338a4c1cb331c5e2c844b6ce2f1aea34e440b8e3692cb354466281811b810dbe1b78d3892c325844b281950332338a4b2cceb033e35824b0cd091b1e064c6e0493f92da14a2499c5e70bf21092453c5cb0c3e2d8242ac3a5236515de37e870d06961a6c6cf901f0aed1f3e25684ab1866104c6cf801889b30d941d9839288c33cfc952445b8116190419784f1099213fc22d845107aa125c28084ab191648d4498842d211e0fbc2098f870a4e215463a8e9b23623a9426e84db087610f40d69237114d116e0458983095e116c2308a17034e06ac64a90ab109e1f3c524446188b6260c27f8a932156022c2578a17028a04040c884c9105a1d4c3a3812105661d443ab850109fa23540208031095629240c0884f035224cc5ae846115d1116e654808b08b6137c26c445b9952022c4c18a93095e12ac2648a4912c2010450b814518c60374076835b194620b43a987570ea21d1c39f8ad90566259438d893f08b6344c70c825d1d15260e27f808b09920fbc4c188bd095632cc57481ab0e4a46c46554cb39952022c4c184af142e292465981a70356213c64a87ce9967260c26f808b09b329242578a1709b212b425a884f030232b2655ce9f1d4a191c71f4c9b8302213a4c1c983195203cc637d1171fb206b24c1ca930082022c2648a49005e260c0c884ab095e285c0a2882d16622ba43a987570ea21d1c56c82b308c22d761ad896488c3118438d498381162a4c255910718c603b465189831275229e2568c7916b91f3e0c08c5685c3083c10a88a705c23752002c0070e52001438d873d0f9e02fc7318d0a88c3481c1df8eaa838f441c22540af89ae1182045cc6f0c82022c27f8c9b092e02bc631904d1212423436886b9096902be320808b09fe326c63189090da232ac3208c9b09fe022c631904d211a03b4639849719522d5c05788bd088e071a057c4c9015d32b62c889c6995731c45284ca981e6318a652d3f31df1326e64d8a14994706840d18d089937140404589309023423440885ca98fb2d842b98f3c9867172c84690df1023087479e40af815e2c2c40840af87de25fc6198cd51c9202bc68b4c339ab220b46cc45918b22284a49dc93b14a9309e3428c2697c3413c5f04af982e62be2464c5491191305637c92cc96c70d3c9c5486981c621a214bc637052d0f7630483dc923f00fc48f4921841a248256cc145221124060a2890092b708444ad4a8f82b2317a53fc6352705000e0a4800293c7009c8444929806240fa3bcc0e90ef123ee313943691df2edc22a8b9a917f37240ce8e8e8c4732741228da28bcb2a3c74544b598f205ea18fc8bf25c9032600f92848183020483f887c81170d6c06480f30116030418f84df03590c7e18f84b518e231bc4db431f89fa140406480c1063e03cc6ac8e67142a052c2b985e50117022c77745e59d1e388c1718e4904b23aa40748191192a345c13b89e31b3213743928ad8887f2eec05b431f89fa125c06480c10c8203dc3bf88ef098a18045dd86bd17d20d32064c31f019212d4259878518e231bc4db84db09be2d8a064c64107aa032491a43e78bde17e422740c987aa114418f864109e20cbc5dd849709fe12cc1f38c7d0192247430f81ab2686172c42a8eb087cf0c7c25985e501822eec3208a7f19150c7e06081910c82140427e84ff036210fc18f81c71ab22c2c64a88d50356366218fc641018206c421f84ff09fa140424b819116ae0c7c0d58b0b0c82305462b8c330c8e4d0c2e588fa863f190406081b1087e108c1be862321fe125c5ab8bbb03c213fc27e850107ce326c02484df09ba04dc040831f11662ecc494907f23a608aa64dc0c1035924a62ea8069134510fe0f084ff09fa140424b8c8b091e2eec5ab9177010229fc21e81ab019e46cc9a1867d0d0e1a34a3885cb1252103c21f81c9038a08aa53fd177093a0f8c0d684df09ba48ec22783e70bde29fc4d184b08b8b1ab42e286ee838f3aa458581c6992b111c26e81ac99170f54643c0fb091903060d49215018129c66aa8df51cc23a2c5388d948e83115c64540c18a020644643842d0e823be416a8d171cce392466a8e8f1bf2084412e824501811d06643842d032213243a04c8d90720eaa643c4fd0a02190464384b3034e3be4166810903620d1424688390f0a2d8c63892110755321e0d881a709fa064432084c9091a321a645c43306923422643c60d1907345c2198ea88e83069c30640c181c203043a082888c1b33546ac8d171b3218344164c7f9c6e35d41728e2e98fb03c4a244967888e1cd47d6496592ca259a63cc6ff20f931ae37f8321188e1a6a62dcaf10a5a2baa057c7530eae1cc439f80af050e386262bca13140214b45064ae99d362ba471e4c4b85ca0b8c6b84c339c5e34e471b92931ae930be12d8caa985b1abc3774c2b885e38fa613c6930d2e26da611cabf050e2bd260acd551d1639849498d94981f47341b39470980b01340168f4106ce13125abc6b922412c0e5818b8b069e2d5a5fecbd122862fc22fac5590aae17d42f693c484f3178c2f58278863f0df425882ad055e0c7c1f3802c97f7284c5f6c2cb14052fa6817832c97c31cdc0ff82a905b12f6e10f8b989767012c0e58368934741fc1a69403134525be02691cb0746) (q (ReplayFast.packedGroup 6 0x17a42f8865e838f06c40b08191038e248c37286df07b215cc4d986ff1f0617d445390bf11be446c4d28201044616ec1b089b718de2ed40d483211f9e111a5daca1314f60dbc4b2825915e926ce0e383d902c2248c0d88f83217e16ec4d981a9088e20e49e149b3838e0f647c18161114e26949818923036242fc2dd85f50dbe1b945fd89b3035a00ec22349b386c20d2463289b7222e25921d6cbb5179a14dc5ee41c79f06229c65581b117f62fd40e38bf721c2249c1e890d70352034c9e794030d52169c0ee833d24a22ff42d0930d15e9071e7c188a719562fd45fd86ff036205846b6835d068a4c0c6af86a9136606a41908fd9088e29241e580a921b22e6c1d6883f038d26ce0d881612806144461680810d1a1b345f4832d03fe326c2f5822b096623a44d94d6d99563e0c453856322fe3cfc6b681a9089617cc2eb8c2c9adb0c9c6b2c68d185932ae7c188a7036232ac49390d70352034c5fd8bf51ada0d746b24d6da1c222d41b04cab9f0632ac1ae8d670352111c1e58c2d107247326b3cbfb17ea35966a1884e99570d840628f83114e058465545f98bde17e42254d498d7a0b6c34686ee995714447ea89d11a912ea687083cb0e4a2ea45da8a9309aa32aa6afc6830d161bba6adce371b1e342472d8a091c35353e0288f549a9b4db45f94d49869239b24adce7b1a8e39446c18fc1042a205a3eac48f0faa44a2170c95b05c2378c1058e2c9a872f7c0b58b7c8bcb179471b4d3d816e34d620f93ea9937285c64d8a489a673a3c6cc8e671c921e446e4436da78620fc1b64d31865a0d32696d0050ae630b2693c0df2371349610382111c0917661e685d90ae50b8610982e09a3f40cc1964d11847e0272680d39d1e85196e03e8075091917067a890068aab155435c81148b7f17042df8080838b07149304657810a0224642426b9f7e196c32b826a99f702240cc8c4899eb440c194823f06d13206235863523c61fca5bdc3d30ae51b9e07280e11901159607e865d0ac91b8637386e10d352cae0819213255928461729008867f2cac508833e9307473c4c14abd879a111a542c101204d2846595834106862a124e8c9d113e327c41a1833b153d27c655e833716f5274650889f113a127863618bce867f278419f89d096572af4508833d16551e1e3c38a2299db03dc6764cef80a60b6a676d253205e1012510d1bf0716497a4f9c68b0979260e9b1898293ab27cc510833913a92c469aa8aa3067a2c4266dccdb13b52c36513898f13ad24164828b0c99d32414589833b167112d625a845299cb2d548308a6699c32a8c19f8b10926b24d45704b0d98622c324a3c14f128d337607b90cc99b7271c1aa89ec99b308e490b46b18d621a3476547cf8c261f3a664c1f504f52ade10d8ab6861312d45fa430786120c1a240c48108f60202663c2131eb932f639c891e988f0dcc78346978bd217c433245f78bee1a5c623832c9973445c05a92530122112a659c0f108064f3406c4ca3957e2df45ef8bf9169e08c4309816b0d3e0a943db4c7d9266441c96a4c7b8a5212ac96c4c799a9e36fc0c08cc298eb2e6c619c0a9157d114e5d18453178130be31a863091e723cc617825904ba31ea617cc2f190123ce47981811866096412e8ce49867339c12d8da491e723cc696825b19b52d8657387d916cd29f615d824514f9259e9d7896693fb0464a0189fd06592d7647793d481af03c406b4b339b22366c2bd8d7296134d8c96e8f0e94e318dc98e49ff8c2627fa328cbf9165a2afc5a7869f1d8a400c32849ff84621eda4c1c635089d24fe7518d17086a1832477c3d907aa199a464c3d1161122f674c91b11d45229e023804d088d21e620186649023186c9744307860e02023fdc25d1f851f5645188d88f9f182c5614797969614b45a24741a15633522bbc85b10f25022280c3a1005912d65ae88ef08ae2e4a24ac2e51a81116e27e85010029022e1ae81e10aee022c24b84ff095a116c320849518c6242436884b4892b1904045845b0aee1d0494083d9246a0d6c257849702c206440d481a703620f642b9827700121f3c26d84470f2e12523e7c57304ee508c277808123b2080453d87a315ca269a3a0c35b0aee022c25784ab092e13fc256816108b60f6432088a70da231e425a81910352069c0d884ef268615cc8ec8c8b04ee00243a08aeb0f473ddc5908e2f130619ce15d8ddc8aef022c255849709fe12b422d86410ce6318c8268909211a1b442bb8529095a318c464869b01da01946548161126212ac4ff83f10c3e3b1c2ff8efd094e3c8c8e9811112c224ea339c08b095613fc256845b07b2190433986d1114e24fa339c45b07b205840d8819106b6022c25784ab092e13fc2568641065e508c0408201044622f43e7923514e214a4386834b0aee31f44c287fb0faa19043d18673101d1f3e0d6845b07b205840d8857303220d6c04584af095613fc25686411d8e229c3e7881118ae29ec63783f106de2594886825918b6308a45ec45b07b205840d884972846020411182010ae60d6c04584af09fe190445e81ab166648d464a87250a5209dc21f8a0128620dbc3cbcb210f2d2d7622e88ee96670f640b08573035609dc27f88bd095e12ac32083ef1d8e30cc4088a078e4a281c5758b219d92096412e8cf6940f38bc7228d391c7e38f44b98a068c5b) (ReplayFast.packedGroup 6 0x109a335c66b20b642bc541478fa15e426c55c467ba15e426c5b58aa88813165c204467796720cf4568466b86860d0454145e18c7609f22ccc609046205ac37283df0152166228fc3df0bc20cdc335851e846f08dc664467599aa39e40c38d588ce30f344e6464b932a30022f6c639073a16e495d45bb8d16130a2b8c1f30b7615c22efca7f1a9648ac41f911707e115f6313859d255e15f40f3838d28d1147e33a86710cee1e3c28f45dd854a1a9499745db81023dd44a04537836a0052269cfa915e113362cb85a108133e1c5f1437fa5b220fc53f42658c3e1f52128d02b206634fa039c123023100ee34686f0802b2fec01d8013007601cc9e7803b179e0054039896302ea05cc0b28bdf17f22afc1a1861307de26040c88bf5226a102429b885b10a60f8c2f687890f2620143fb88cf0bbe176c128864f0c96029422883c308c6165c7a687e506fe2bd439c8bf11a9a479c2d0863904ca2fdc0f3857080e72fe455f8613002a07845e7803b0dfe2cb45ef8493201e14dc5db84cd00e62fd4915823d169e186c42c8bcf17be124c5fc8b2d0dee1b2c1508b0f0faa2fc2266c5dd169e0ad6365867a80e72fe455f8613201e216c3c483430bda3e248368bf1039e3b1a00ac03b00262fe455f834318ea01cc5cd8bcf007600545ef8529056a2cb41a284d3279d0ad624983430dee1a9ca00885910a621747c187f70eda18d494c8cb902ca307c65f8ccf099a42b4420835b02360ad465a40738076004c01d852918ea2fd47c185ed00e5262e11c8637052a3ebc87a48d98dfe11ac476922b1fb608f446c497d868e0c9c342871092c73e0c6a580cf1ec211ac1a2917f1e16158c88b88d9805a0df41f847d587121f52464c0a919723352400c2f51f2d1f5635c92848f77038c75c90b88f671684845469b9cee133c6c1403b96fa1a6c5fb89e1007600545e78d4317be124c3d98b2d069645545cd929910021f045a78abf066e4f7a3d9c6fb06660a8c351878f268a2e6c2938abf04620c6c3dd87a1161e2fc41c48ec727fe12fa3c7c6fb27091b9624993448d37031401d442181a61ecc538403b96fa00ec5fc43f98c6e0a548f2403b867600ec6518bf680770cec01d869b10b61084036868f227a073c1b88b9b07f22afa210cb4f0d3621645e786cb054a1bec5f885510d4a108234dcfc517e244f45b58b9a807727c45be8bf5169e0a946a1803a884321042498bde881314dc5db4091816e3bbc67691050812186c04884208cd31a7c8b2909a82bb23240ae85188c9b1b2c15288408bdb0a0c78d8c228b931a3488d45c583e64432269cc75250232fa176c55303d21eec42084d305d912c66a38319895e39e20e3c5130a223f5201dcbf9226a214c245831b04622afa00ac03b002a0c641af892702c2071c1b9d3cf061d0c6601d801506be071c01d91d702c2248c00a835f0cce359a0e3c1611246475c333827f148a249c0d48d3721ae2ea2037c6991a3d00ee0b081b1002a0c2c891835f0dd61b8c2888efb01b6164c023897d04ee2a4459088d8802b05840e391d701f60f5400a803b00de06a418c89811ee90c668eb8cd907aa1abc06280fb02c20d841a292951df23e0c31a846b18f647944c184c528e2357c69687d480df45dc7ba9129288a4274616403b838e475c00a83d5018a03ec0b0806f1a6e00ec1ae829505323dd41a489d12246258c73584d51b0100ee0b081c701f6475c1ea801500de34dc0d480c5032200ec66e91d1085a18d48f2898306320d242948e591a0e36346618e351d02051c8f38b9b17fa08441b98cbc867f331471b80e51ab50c66473857325d901be00a81c723ae0f5406280fb02c245dc7ba9129185a1b3401d91d10a5218d4330878f0f660d246618bfb173602a4354403b88d63e0a00ac1c723ae0f5435780c501f6058491a848d002a0d744a783190076158c8bf88df02ea12c4026912318a201bc10f8f870d9a44dc19f85c4896326041b4431986320db600d801d0f510c6635780c507aa31440408fd500de3e1c10f89d10d9a44dc2e24015838e0f5407d848d246a0f8c8eb86af02c2005437f8f1b007606a42e484b10876448c1b0834506463be42ff8413181e0c641b644b1a3ae0f5407d848d246a0f8c2e486ff0d5e48ec8f5902b1dfa0d841978321252a12c436f8f870b8b2fd457a86a90b4e2ff46a6930c89631a6c25884a1085100ee37f83d501f612348eb86af02c245dc2fb803b035a446c09e868d0d9a00a419693c3247500eea0183d501f6123491a81ab019e10f488b83691e820abc08c832d095e12cc2f5891c802b071c1ea80fb091a48d41f191d7018a11440b0803b035220e42e485ed06c20cbc00a91232786473418cc5bb185900561f1844f07ce189400a411581c2282200ac34902ca2df457a823306321ef440280150dbe3e1c372401597ea1abc61681150b2e05fc00a85c517fa180c334864c8dcb0d245be8bfb15ea2ff41198bf90d4a262a334cbf515ea0a1c35445eda5da3b64a1581f3224500ee0e383d501f648d40b085ed07aa12341f19177010206b401d8bfb231204f41a480211dde25922f6c1c707aa03ec24681ab01a610f41a48b7d17f6363c7448dc109aa05ac5e345c98bda30e4227403ba5da3b640f9803a838f05840d881c71f0619a449183d90b9242fa334c635114e17d4a1686688beb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x200636b880094ff13a434186992085211e193868d065208fc7a89177035a211c06c441d98f210745c8821119f631240418c98948b16fc7c34a21a1fe109c791832c941340bc7b949f185ca1b5c8f749e187e63dfa4e8c04f095e45f47ff84e693471b444a1498589562c2427349778d822d4a212c4251e1e33d2484c6d1266e4adc2db851691d30c9c194868d07e212ac9a848e391b21a0c26144ed84b213b246cc4ab282522ee88b82768cff0784261867f238922e617a8c3091530b8c49048a18dfe4b7a443c1471001220e1e0890690ff426411c82770bc2063242ac49f055e0462423d17f0ac6211a425d1770ffa0ca41d0923a908f00b47e593d08a03229c28084468d1f20e426b868f0755210e273804d20751aee2118f2f222e1aea235c1a708d613a2341c67d0d0613a2407c4e7009a1b44887903a80070104001480185ca22ea235c699093e11aa3eac4db1f591efe58a842f086634323c7c0f10c611b667ec8b788bb317642c58908874b0e940ff442587e210941928f230d1a1a64a1146c38da22152347c5570f1919ae87e855b03fe1b443c644cd965a4c1c19e8a9e874713341d1460f8c1e2092318c43d07f9183e19b833d117109c65b08349101e11745c3834f1601090606c824104e1177e39b8f110f2914262848507010116e62d788e88b5b16e4454433386660cf454645a780d2019c187458d869a268c4fe44cd86660cf42664577910e34a415b8d3a89db097467944cd953e2c4422b8a98896b088c0ee4309896a0c2225dcb1f165214b4592447196862ef45df936717710a8657f8add15ee29d4150880088d70234192817e882f013c25784e888130f0425d4407a2fe43f21d1c3a3162d0ff61e4848c87f74684787891087bb37fc67c43a38a82261458c43598972094a18dc0f51a690c5e26084070985098e6a08db1030232da126c24d1b69094e0ac8ff0849b2a746a3424b83a6183c12941d78a5a2f220e3c29503830d341b04087810e3e0429b4151869e08cc15293fa826b23b414d82991eae3d8437f85f7245608fc81792d925b63d7c46c9033096e05cc15781350231021e0e0815103ae2c8c0438ab31776228419e8b9516de2f2c1518231082d021e29b85410b4e2acc5eb801317aa021c5b782a304622f2c0b5831b0f7a1efc6208805062e1ecc0e38b9483af07040a885370a822f64591905b10b6075c1258b2320b6216c6208ab313020dfc96c85ad06e23af45fe424b97961f7c29b8bd91566184c2a08529172a02a484b92b306e21144855878483af14dc5ec8b2320b6216c4028c4117ae2acc5ea89e10f66071e5e88ab31f0e0994763859703ae0f745108aee82a305445dd85370a82169c29b81c102a2092c0e3859706b22044141852b0cee2aec5f58b770cd608c442d87891f0e3e245f1424b8a6e07040a8824b0dfe19dc0f0922b1eae08f42cb824d0d46212c426884718821c743828ad121160994604424d98362b3c762885b1882422c1328c06849714dc0e0867702a21dcc36184f30d4614ac5f38beb0f1e13348b24151838214dc2a0824b0b4e004c3b9808709e61bf40f0854113e2093435a87110a562f9c5cb826308ba2bc4441863d2586054443f8cba849b09341d1863506ba475c31843a38a8209fc05b887f199a119422e8642849b1dcc27989f121563342125c53713e242ac2a0852919a9021e9c68086838f33a40e38b39166e426c36184f30d3e45920e3cce90ee61b0c27986a30db2211c38e870526f907060f080c5038212140e3846b0c3645b42ef41c78cee071c5ec8b2317962acc5ca88430c260f7c054885b18821f7c3c483fb07fa11441b8868f04962f420e3c6770a6e11c4126852b16ee2fac55d8b970462210c0e388e2849b09349be424b83a6422c93a824a849b210c42d87890a562aec5cb8963038e3b0c125822f05063c6c57841c7839e074c0368be28383031433b853713a2071c0e08bd916462f2c4b48ab317aa3b1442d88530f122014245824d15de0e8c5b782a31f3d0e8e8bf8f5128ae3c6c46f8ff502ea0a4457c8eb307460da20e0c0c503820d662958b7717d62aec593897717ce3b1442d880508122bc4069863d0aee2f8c1328ec709da28820e0c0c522fe14ac2b18beb15762c9c5f38ec510b63104402826508122f8c578908b03823d4446f8ff50b2e2f940ba868d12de2eca0e3c3e3018a19dc0f0834d0b1a2f645918ab317aa3b1442d8789100a09345778f1b11be3d9c1ac861f038d0936934824d07ba1f545e8458d8a6e14ac50441c780961abc0e386f10de61b34782858d18a24a92504c0c5069a0f8c0f08beb15762c9c4bc8be71d8a216c620880508122bc478d8f6706b2071c30f86f327822f8a204d26908120f724e8c0c50cee14dc2a0852913c227442958be7172e258c22e8cbf24a639ca4f8c52b12c7258c55d49d18a6e03144f089d1069927865ec8b2317962acc5ea8b950c0a210c054845d10b61f7c95946778cee263c1a08a8a93a327441ae8f1a93a30cbc29b852b15e2098e55d8be704c62e5a1c2c6ad0b860e12339c6731c5d2736429848b0a56134e5bb84d3169526de60c8afd170e306459a8b0113362d524d9c02304c926560d5844a930318d488b8d4b1971258e0548b968587154c31782c290873b14a008aaa8fcb184c42147d5839e4ae23c9c47d0c36) (ReplayFast.packedGroup 6 0x139a1f8c04f095e12dc29484e70c620fc223dc425010e06bc09380ff009e13240c8834d19d233047188d831ca203940208211028e39e409784af096e1d5c73b8c3b1cdd10960d78127083b00848fb436b89ae136c3c687350d1d04360fe81ff00f60432142cbbb090d03be50b882d152503262cf8d18812302440d38087019203bc14c829b035e0d74388868322464f4a121c04d036206bc77985170792199a077c0c90c32021c0da81af0d6a1c3c0d8809106c20d1c0d493b30322125c5dd841d09560a1487e898b1b3e08040f1821d04ee29ec3d18ae515bd032621280ef009a0f2c06481af1ee90326048842501de021c26d84d706c206d402683cb0a2e03249408201035219040c885291c92345c66a87fb1d1d032602683cb0a2e06a430d8d4b12820eac1b580c9004a156445086ff064231ac8fb8b5a81df090c0438091084a45ec0d784fd09f60a6407791b306ba1b4491e84c9032211ec0438425035e13f47ba801f24b60a6477282650ba2024491e842522f60644240867712b512066a88cc5030e39b2121c091084a45ec0da81a904864a0404384c9032211ee294893e8487109404381b508f6090c278865088f702440d4808706c210940da81af11de46cc368861b14e2352c1f7832f036245ec0b286410992064423d817523ee12040f3804b0e6e07f42b98b15148a08049c884510c4a240c2788673127e151425580a1100e1d9c55c818903162ad4072856104ba338c4438d02814313c42558545100e1c743b3909b0312062c55a80e50ac2166c0508245189233c22cdcac3108a2b122b0ce911be61f3474144818c3629c46a5845a88f702440d48087036a46cc368861b14e2352c343849727a619ac22dcab9084f2c8471b8e0504c233fa212c091010e4ecc0d781b103521076273804d0d06125c82484c309d20d9c1e386d11eea0e0c58b8653083a260a142c1af09fa0a1220ec5bf19010fee27f8ee88707125c4718a82819323b46464091810e024414c829505360324023911706ba06bc0d58517108e04d49a983fa826b049c27e802109ce0e6c06c40c981220a6c14a8087035e0324048835d26a6024409a9297035e06d41ae8383174a14a433a4383836a33a42b041359776021c0488909035e0d7414c847b07060fec09a85630c36021c20e80490902109220ed40324b63b1c0438ee50c36109c1268b01083a282c1728964884f0c9c34c83290bfa23a4213441d8cba120454d891b1226166c48a43fb99d209321c1c47b010e024448481af06ba0a6c14a829916f247dca308ce91a96186c24b83fb08b60e0c33f865506b339b497b8b0281933b9c99b894e8123021c0da81af036202444be8359035622e435a841d092e262c4ce808701220d6402381b1035e06d420e897d035622e424b898b0b7e453488b819101924c641eb92ed0a2e08044b2826306de29ec12c82e315bd0326043809112120d6402381b1035e06d420e897d035622e430c86b50e1e125c4c585bf229a445c0c89305185e2614064820112ca0dbc58c8a7a9173186437e812717761ad401380210e1e12bc20b84e70d122024982824086b302441ac86b525e10d6620e808701220d840da81b1035e1c2c24b88b906b2262c4cec57316f6128a4c5c6190cce198431a938909120f3c2bf4359933a186437e81af22fa2c7c1ac802713464d0245cc091083a42ac4be80c5035a013c0e3c27712ca098c0e38b0311722b7a064c497018a18642bf84a316ba032428b44ef9c7e33fc71e84311b5511ee02781ac883b2eec04841c796420dba048c1b1035e06d4043847b06c202440d5841d038e262c1a6940310aa281c84c80cd0d0a1a3434c8c0509dd281e0ff9015266e373c244866693170d8430d8b0e883b02441b0847b035e107411a834d1616049ca2b9403024e042c1969445096a22ee7478e231cce392466a8df905c609641228a6e883b021c48488ed083a0d3430d81ab008e06c44c58a2101b2469411f832d0d1a46ca20ec8bb231d02461b081b1140e267420e8a0901212c8e12e8ab8883b06bc50381c708f619040c8841c838f0d8409381c7021617ac6984b0f869a500c4c58b0e838f049c58f9457038d107620e8cb481230d3481786ff2806024431981fe963f049c0138b0f961e07da503c47b140e06b4027898116152bce2f58fa0940f11ec0da827711462ae2484c6331212419a329c6352482199223dc087036a06c40d7852911da186c0e086ff1316500c13281e322ee17dc5038af308f6100c24085db03fe274411586530bfe08fc65988f295e7186c4768665220e17cc3198af31e1e3c241964a07838245dc2fb9403010e06d40d8852904ca262c37f861b11da0fbc7728c6f222e504420d8be923ee34f40278667162a1a140128633094617441d58201140d2c6612c8ab891e70dbc4798ab8962f125c27486d10d06139c47688d90986274423d83cd0ccd19ce4b686731a712c5633286670c664c5a057c4db015d2c3e4a081fe822b36647118e671c92045468b4b09876e0ef47494a7fa26629fa20bc497082d2c065808185030e3472580cc890306325a54dca9b030606146474aff933e0b941718d6a94a329447a44afd8b164bca25ec4970dba12f49a684e695ef125c2624af592e2312c6be4ab998b62bd254fc2110ff52a661b283b3235e0e4a541c6832091)) (q (ReplayFast.packedGroup 6 0x2bc5dd90aa815f06d404380af09fa12b42948415083e00241ad80f302be468c36c800906be4344333835b019a33a414240cd8012057c18785a701e626dc43880cd1ddd02be043800906b6043407980af034e2de2086c087036a00240af830f04520d7c29484150cce3e1c10d835b064204340d58277136e0c5c2f243218012057c50f830e862f33a41a48e770543150c73a4135826a3a9a104c20911f10a1673a8e310c8e39ea0f3c6c512ed07062a18e6082e700c401a8d5281930ba470740afa05e02bc2eb846a815f139c0268a7e81232bfc4cf8d8105ce3842004c1b500120d740d881af010e3b9404884c9032202bc0e081a7035248f424081e7019205cc0ba917f0d86496c14283830cee13f45af8ee322ae44ec4a784ab0bc617ac140829d1572080453d826112723212142c28500d2012c46f829c850b00b412984fd1faa12741d088b7088d094e24b868320ae139a064c35d19d2032430785c722ad079e7288d051b0633046a380df01060b9441687590eae1ed439f8921238237ac8df8e12838302bc004835d036207045bc8329049a17ac8ab86768383002405781c1035645dc1ae81af0122021c0f3824d12ca33a43078bbb0d6a455c7ea84a308ea50c492083a283cf002405781c103560d7494b8fdb1776008c674925b1ca234146da8fc11bd6351c06c8103041a052c090941108361d2c73a8f391cdd07068bb835d0362021c0d69117049a259442380c9810e06bc1ae8ce90c1e2eec35a8ee322763f5425184ab019102be004835d036206bc0438ee50122013c9d98127174a06b4013883b222e070437e8bbb0d6a3b8c89d82530b9612bc05781e701a609c618482419cea33340c28dc483cf0d6430784cd038f3a342a18e8a8383013c0048087099206446748e511b06384c3f18e79095e139c33892f681df0e2435c84c2815f139c31881ac8143371c66881811aad002600480a106c206c421f86b5010e125c1a380c50dfa02bc0778049026e069c0d59255038e3f242d140ef812202845dd81b5010e0d84004808b036227dc27e86b5068e1bf405780ef03520dac3928447178103be5dd843f068e2594a1881ad04e2034c1844009836a02845dd81b1012202bc04384970afe0dec1b0943d0e1a078421f86b5068e031437e81af001204dc0d381ab2862071c18488ff09c2111a004cbbb092e15fc1bd86b50322139c06484e912161b4479d8383260603bc0d4833f04e20022077c96504e250c2064c49709ce4d8c2bf40a1810e3b940578191050a069c0d480a11d1e35647248e671b3204541088817057646fc6fc40a1850a06a40d38361015e06d40488087038205d4191852923ee028478d805104fa178412088d9191641ca050c1b5050a070429483ef010e125c1b083210dfe02440d48007034e059419780af03220324278808b09fa12b42558c1701de4d0c4b38c0d08a2104c94485cb054225d4317831703ce177c422867301422fba18bcb21187e1f5454840ef8122021c1b081b50192022c60b8285038212b40ba91f70a520c8437f81a908b6322c2ad85df11661f5476386d115721c9423840c9810e06d414281c1092e0d840ba91f70a520c8c37f80910352001c0d3832f015e06c40d784c903221a0c27381e109d20c5c261838d0d7e1b4420c8389081a242c46c85ff0b9608042168625074a2a4c50b80ef14920514018875712921cfc7ae91e701910e962e58c17181a3f441508b2103ce160440d871d21363062150c2a115a50a160da8091015e070414283a51e363a3c5858e491b92399c88b821104ee21fc68b821d21be285467d43a5850a02bc58580870382105c09b81b5036202bc0489177050a06ac1d2886306c2022c5f486010efe32543928bc0874b125c25f84c121ce3d1c27286b917d20e949b14417850a02bc0d88c6f16150a1604381c1280606d40488361015e14a4132841728ae426478d8239050a06ac13b827d0bc221fc0f3862521be1094278808b10c6305c6068725108a2ee2212c685092e4d2c78444178382500c04381b522ee14a413284970bee1bfc0488361015e06c4142813703560e945f49411205e4414212829f192a18fc04588630af212ec3928aad177e2ee420b8f96874b500c7988d11005a0da424e83a511e510965f48685210d0a160e08087036a45dc294849701220d8405781b1035a31bc13182850116105c067849d0b19105e60b84bb05ea2d245a6852d16850a1624b868309ce13a426183670d1a27f2120c80f0705078e2a181358c8e3aba086c4970d06421a085cce91cf103666ac8dc9030639e2057c08701b21bf435a8253035e049c0858ed3004206c45dd80b3276603fc013804f036a02440c88361035a04340698285026a12f425984fd015e2da209ac2850dfa1ad41298bbb009e1c3425784b713a2139c94283cd03c604d454983091d4e1094745413597ea2b2c229943e821b4ecc02781ad0dfa1ad412981270042009c772810d026a16ac120900b03c6172c11542418dfa013c3868417095e1a2412084e6884b39844f88eaa87e313bc72242538aae1b4412940d9810e06bc093810b0042007401393b3009e06c40da8091084a11ec37f85630bee426419685eb0bfa29440d686d101b204d408683f109ae48d47478e491b32388c45d897104b212d450a8adc89af32bc21486310966) (ReplayFast.packedGroup 6 0xdde2908e4883a3068c71b4061912e34e40a288df1c8a23642a088e900c2445c6588b311c9215244538e4680c3237c72288971a72051447488d9077600d4020854112e6118c03087e90fce08043a487cb15b20ddc15981d121f23772474c42d2432238e2198cfe912f237c72288d90776150445d8cff12e60684219889691b30fbc1f988d891bf152c72448d9a50232c245dc10903523d8a3f1c7e3276522e61df8e4a916700bc88b8cb086d72b64159836b1ddd229e2678f7e863f0c7c49d48a1840e42523b3c1b9036e0202282c5051141186e30d86350ece23b2450c8710a2922765758b4506aa2952443ceeb03863c4c95d4881833e0ba49bf91c090ff0f649c0808090f733dc1738ce290f3143c2858f7490e715bc7bc48578432215a25dc4bb10591f9637b87e490e301247b241dba79e0022036c1db00d9209e7718ac28e6b33649828fbf0e691ebe151823127e91cbe36786af092e1b7232ec5510b42209a17ac2f513d90956166804e83d70b940a3825504c21ebc3a8872f03d6402232ac6550cb9215e39b887a908f2c8471b47cd89f6148c5dd87cd282a150429b90ab108e258c66a484782f6211c5b393e3154d211e0b58dc88f9b06d427d851e881f3d2c290846907c6257422592411dfe17bc2f987cd1e5d100620784010bfd211634f916682db05b4608427b95e609ea41ec21b1fbd20ee5ea8a670a722f9a09fc9db027e27d2407c2f31269202e9f39222893f0ce451941f5893e07d42304665a3120b6a1fbc66508a20fda0aac16902a90e8e0b483a2825704ac59943a58a7628020f0c1e1074903d60f080f488f7078423d40af83c202ba238c1e108e1201e0f088a08fab07843ea425183c20942135c1e104d50b3e0f082ce8ffb078463e47fb83c247823f1c1e113c91f360f089568f47078496a44a783c2129a3c6c1e110e51dfe0f0890c8eeb07847b340d783c2035a3b3c1e126f51cd60f08f4e8e6707844f1472b83c248da38ac1e11e191c360f092448dc3078491546cb83c234fa361c1e1238913860f084e08d77078484846ab83c2428a347c1e1223910160f084048bff07842ff465f8cbe29aa344c1e10dfe215a14ec867053908161028a648cff275c76289e68a3f183c4e3434182d6147a19ec341067a28c21a0c0090681115622a8a668ce30d146a2466b868619aa18bd17f062d19ae19d8a2a8cbf2f6429c8bea8cbb2e2419b8acc8c630d0c5194569a796132c2fb445f8ad2275a102c69f224a2164401885b100a18149e5880b11f6302c9558043040a117c318465586860cec552465186862b2a2fbc6c10bed18ce1088631829e10220adc1e102b64044370462d8a8214da307ca030a7228322fbc6272625175e2f590768b9b087450245cb947e29a417a8a4688ab294c22a8a548b931aac4fa403b8d0a00ea2d1c4690d75166619b859888c3229c23041418282329a2cfc07d0b45141e283859e846f18ec11b45718c7615c201fc03f0e65171e36588808b77053c47a45a78d1a25ba2d1c07f1079110e35784428b3f1a0c2e6459b8566251a0bec7110b9503f607e83d502f916368aa90aa8b0306ac8354569867226a218dc9a715b903d607a831b016d158647785188abf05ec8658f0a8ab70cdc1a18a4c8ab307f40fb80272421155e39b89d903ed14060288a7089db1acc39344db998a37cc1228e3689af0acc69944cd9b8e365c7468e650f22391a25ed1fb0b6e3bca25dd0a515b112d657a8e8e895b282c17280c8893b0b946cc44818e6e276480a447b8c3621e42ff44758c2e186c3ba87f30ccd11c635e85c885370a6c2f985eb1eea16fc32f83cf25f511ae4568ef688b7349444e433d867a28f2229c68d184d10fe6488d610302346a212c0f90539107e20c8568882f291c3628a6886830d041a18a2887bb399c75686d71d610e96209840311410e361e4838c874705ac52543a19c3629b46c7438d882a1caa1c1c66721ee19921bed16102710dee53e8df886d7008c0ee43598cca199c31985d0867f16242e54321a0960f4c25f427984f2292a01ec03d0a510a1633e85ba84f305ac52e410d81e64ca2057c38b1e420792043c3a709d500f696c84b725b5002604380af001206c418588b1113224441e6803c815f043405740cd91de090c27340af801203341ad80af04f2158c7fb867484f3002467480cd06b639e2066c0cd021b00240af830f0442086c11480af00fe169c1ad8ee306be06d404384c903222eec35a91570e2217ac13c9235021a158c76983291fee1a3457c81a70352198c8d983a106ce2b0c5078b2114e629d4571862c821b06d4004815f061e01fc91a821b06be09e41108229015e0d6c33188251cda179458840cd8012057c187807f0b4e06d41ad8087019a158c8bf8529050a0434643849d062f1ff40ba802c821b021c0da800902be0c3c0668529015e0d6c8bf82650ac6169c18b81a7035205d428086c311b2043218bc7fd06fa27e2142c1b50a5202bc004835b22fe0994114835f0cce1034086424d89da0f72086c009044208a41af835b0cc619dc7378ac31bd6157c73d40cd8012057c1878221043608a4057807f06be0d6c0438ce90cc639b441292ed267e09dc4e881a9049902be079800906b602bc06687150c4202da085c4972366448c27440cd80120d6c07986d9001202bc1ad810a815f))) (q (q (ReplayFast.packedGroup 6 0x1ce4219894a86df0eec1b7437580ae016c100819100c208d44048cb11c8a00bc59880051aea38dc0208147020a28443ab92071eba0dbe71e83c11c9212ac7234057832238fc02b836f1b56016c0028d75020a0ed43ab873f06ea32c47248235187a33fc9018e4486eb39241b78dab005e016c71f80051aea04141da8757028e0dd40df8b3086eb011410083751eb90ed60028d75028e0644a25436f9c92015c71f8077219a32c41b78375876e0ecc72384ab1c79015e7248e3f008a016c100819100ae32c401780051aea051c1ba8e4516620ed47ae836f0eae36ac08283bf942238da1bac05b000a35d402b8cb107de38fc0c8840d1c7a0ecc1b2836f1b56041471b8a110ea61ddc1ba436f80b600146ba814705de08040c881a919fe31fc06f891f086a43ba02bc3ef082a106c7228e3d1c7e0d9402d8191000a35d40a38c2b06de25cc0d480571b550dbe10089ac80b7016c71742fb883e34e202dc0051aea08846ee807700fe01ec77d8e0506b63bb41808e3105d200244ee82bd1a721e646d58ba500b506fe0df8459196106fe03d8061126206fc0028d75028e080403d807f01f6064417d8e4b044615cc6ee8e0505ce0dbc6d58105025a1d643da89211a7212dc724436f83220bbc0028d75035233fc71b867303d60acc9d942fb832200bc1778201000a35d417d8dab035233fc63f80df06de34e44b683f11dbd0dbe0028d75008212cc9d9859b1c8d0bee0c8809f000a35d471b810502ca27c45088e470ea612cc3a38d3906de1d320dfc2ef040200146ba8e3d0332392c1df81bf032215b400482b30cae36ac2778e3705f639242578fd08caf00bc0028d75028e0bbc02081a919fe31fc06f87268adb06441df802f000a35d40a382ef0402010472486571b5606a467f8c7f0ada037c76f872701fe34e4159917c8caf06440028d75020a15b61778d751c6e31fc4f88edf1c8e12bc69c41bf80f60184498419980f60184498807b00fe03ec2b98e05000a35d40c88199020a04046d58d3903524ecc67f8e37056607aa0ccc191000a35d403d807f01f615cc70282e7044637740df802f028e0804020812d0eb21d4c3be87b51c9e248417c82571a720acc9d981271b5600840428e370e3209841b28cff0fda38fa002c0610092054c0028d390332391407d8c55126236ac0c881ab0206001c67f8e3701121124040820109de195c7248c3d1962037c2558e3d0e1238bc0a58999023e0efc2b687448e13054c00281991c8a03ec0308c55126206ac0038cff009234e46d581030892020410086571c9212ac71e8c3d19620d6c2b582211c62392c6ee9251103d195e69c8dab0206112471b8e491c8e13bc6d580891a72040c0c88c3d1962037c0a6811f232e1d141e2856d8e72392c8e085731c0913be1b78459987a3922224cd3907620f541e783c91c8e38f471f814d06ca10d426583910fa21d1c08f812107e30acc00442558446392a0ccc0051a7209541ad8e2f029638dc2318dab0062054c0248061033206ec0c881ab000e33fc4b9843321721cf43d888611c960fc410e82231c0a22a46ee43f181023d7c77983d909de38fc2658e468333001469c825506b638bc0a58e3708c636ac228803100c201e407680f30362238c67f865719620dbc0cc90c9137e26f41f783f308ba116471e89c1007e1c2431a86b30ada112212ac0051a72118c6d58e310306040c71b831304aa06440d58cff12e6022421987692171095671884631b56054c09c8111064e38dc18980051a72060c4fa4005800a09543a18360800b1d0c71789a1020e3924257917d096e391c8358e3d029e06ac1de8cff1c7a00d4627906b032212e4717836105aa1acc8c484c909c238fc1f88435000a30f406f8cb08e8741ac0838e37189e26846d58153009206ac67f9189009e125c35e82c922d60b4483184e10dba38c471f9255062610d47238b8303620c043a181cd16d91d0e03081fd06922a442a189371c8914fe3b180be88830f5c2b9406180c239220d9c21511f1018603085491c8d01860308d750a96110426484cb1c7e46240308d751a6e36ac72283c10a8234e40a681b3196203cc88b8cff08661fa20d9c03100c235d469b8dab1c8a054c59881810a7e06440d981ab000e33fc21990b923d21cf471e87290402242a29fc061215235d2220c0611aea054c22081a710a111063e580611aea152c29f8cb10e8641ac22081ab19fd1d0e6d585411c8a0f0469c81030fdd14fe6d5854b1c8a150488b8cff12e610cc044819b017e1d0c3e2853e8f9701846ba854b1c8a0f042a087cb01e6445c67f84330fce36ac3f4c19b0f760fbc05b47e7821e02340d381788f9701846ba81530f9606ac835885106dd1f2e0308d75196233fc220836f08c7043c0d39040888301846ba854b1c8a10cc1e0854120d626840c884b71b5638f41f987ba883f12bc7244377a3ea12dc71e40618a82237c72280611b56041472485491c8e065c26783c1204d0186724837719fe018471e88df1c8a15042a484b71c8e34e40d084cf07822a121bbce4911be39141bb8e3f076a06a467e8093132e34e408085410a92391c26a81d1204d0dde0d48cfd0126265c69c814511be445c6588b31243222cc0308e3d1c8a01042a0836708820ddc9b18ef11c9215240bd8e470eea133c2048475083e15b4725820f1bb9) (ReplayFast.packedGroup 6 0x6740cb8d80821f03b407c84770c6a01dc03c8383074e1e6a086c63d0f290346855824081731b0c06840b381da4ff2056c49726b5029643984df20a501ee2198d0480c71a24417406185560b6a02fc67d13e5007e00f806700d601a4032945e803f321400f8d030096007402f8cdf1fee0b4c1688cf11a0a09241af800504ee2c8444d405f803e340c025835b06be34140028277030e2c84437401f803e017c66f804919c6018c025887b1202051c67b82070ffd017e03080630096012443d8ce3028e019400d80b300f61d64099819100bd01ee00f804b009221ec67b820719c6051c8d44061803e012c024887b19ee081c671804d1a1e001c642802f00c24f2443a80a5114901861d983b71a1612cc68a401f803e01a4159806103ba33c2030c2b300c1018e0268d0f00921354671406180ce00744c6405f82b203cc0dd85211a2d00fe4e383a51419001601f800503a235d201fc0051aea017c72381490082003c03080631a72056454793fd126232c406e80ed1c8a00bc67f83c1007e38c41ad8e2f1c6e31fc03d93b3024e36ac01480ff1a4e40244f8842d0f061d5c725924308b63bd203dc2b305aa13b201fc061001e018c69c93fd01da33fc0ac89311c8a03745478cb1000a35d402f8e4702920cbc01f81851c9236ac25b8e3d11b2150c26784331efd00fe030800f00c634e45478cb127fa03b467f808300be391c0ac89311c8a0f0401780051aea05244df89b1007e392405682d31c5e116c10a81c31c9601ec39d873106ed02b6030800f02b2413415f406380c2003c02f8e47000a35d40318e31015a32c40c389bf136202e415982b91c5e4ca477680dd01da33fc0418881237e381205cc11b136a42ec35884f3138502b60078061021a0d84031c0051aea0404018800f00c2413402f8e4706b638bc71b8c7f13e228444468e4b0eb21d4c3ab87b50e8e24846ee806300ea0dac1ad800518fe35d40808e2f1c6e28443ac87b51242377465880ad1c8a043c05c8cfe821f00146ba81011c5e38dc50887570e7e020c06f88811c32381412b87368173003c030835b000a31fc7a2805f1c8e35d462780d7087a139c2678a42815b003c1ad800518fe38bc6ba81011c6e28443ac87b5124237743ab873f0ea61d1c3ce805f1c8e27c47258031029201041e080e71eba116c0e1807b19fe433c6d58cfd04ae0d5c188817a80f7020c8de8e191c7e095c57e40638e7e003c0308f45209a00146ba805f1c8e0524020893103762a8472280dd01da32c41e08cff1eba020c8de8e1908b638fc12b81c315f9017e0028d75001e01840b08e4900be38bc49881bb1c8a03b40798cff196212bc69c81011c6e28443ab873f0866479a02fc061001e39242578d3902c200146ba81bb1e8a0434776835b01ba03b46588e3119fe061c04189b111aa220418280c51c0a177c4e2405ba22a42e202cc2cd0db9015e0048a22801f00146ba80570322003c723816100b233fc02380ed0032448c0408e451c7e0f4426a8e3d23b61f243ad882d05f5016602c8005017206b202cc00f1c8e0bec0d48cff00b239144b9800f1c8e00146ba80570fba38fc02683cb0a2d016671b81a919fe003c7238161000a35d402b80fb07aa25140408e0504ee0984626400f800a35d42678191001e36ac08286790ea61d7c02d8e4500b238dc0d6835b1c623924189816f21aa32c202cc0591c5d016e2678543061901660028d75099e003c0d781911b56041433c875b0fd6052402b8061036202b471b85ab0a8627c472283d71c95003e0028d75035233fc007805900be016c0ac815f1a7238bc22d800d042a1acc71f8e4b038647f202dc0632766016c71786b305aa0d8202dc063276606a4278800500ae018462788230b9e377410782031c963814025856b1c8a150c00a84e7116250742ac85010bb1003e0028d75099e016c71781b102be018c9d982b31046471c71b81a919fe00146ba84cf029201040c8807b025e04cc00782e91c0a3bec1d892151bba00cc658866301be1dc203dc063035233fc0028d75099e052402b80610eae1d6c3f580ad0a86392403d8e44815b13c400a84f710e20ec4040407b800a35d40a48041096e48e471e8cb101be30ea031ce37035233fc0028d75099e13c402b8d390202018c72280fb089202044a288711c0a09dc13088d680b738dc0028d750292064417281330eb21ed417c82b300124ecc58340578322080402d82ef00ae391c0a7807b1c6e00146ba84cf0ce6200412a407b80b6015c723814f015a36ac1778201032200149d98d7518fe0acc26788ad05f1015e03d807f0322018472484af1a72015c6ba810f0a3223542648009056612ea087c05b1c9212bc69c80571aea040410081910331015e0568dab00ae043c43140ad800a02b40b291170359066636a8d75028e0bbc71b8c7f23da2842056c199196202140df83ef00ae016c1778201032201840028d751c6e31fc0a3810514221d643a987b50e620be41598009015a2cc421e8c56833332c40df805b0402064467f80051aea051c08281991dea1d5c1df4199800a35d40a380df00f601dc03f81991c8a0f0c72585731c0a0b9c21991b88333066471e840d1c9106660cc88b8837f0dd467f800702ca06fc8558cb0837f016c1b781bf1c890dbe06f809f005e016c0028d75028e08040c8836f0e36)) (q (ReplayFast.packedGroup 6 0x1d7411a417181121cf43b091e70a5a05c205ec5430029004600880858a9239e2008c153010a0d8c0088137126100461b183d50f4e118c6da808509be13742648153027206ac6828e6d051e12c46828089032203ec1ea8e71023607b4002825d01c202f4008873d07721d2473d844909da088c7288009233237aa0f6ce71044a0db4496894f089a46047288e7b1c263f041718954802300c468280890402011405f85ab0e7a0044394814b1ca208a4112821b1cf609340f68e1286c7118c6da808509ba39c42648e7506c606440d58d05086239bc2558e7886c7021426e84631ce239d42178db51cda067452a8267088d02160a9813d010a414a133c0ed18c5021669b8db5083a330404281071a8e2a7407f81910356341406f8266851f10b421a94271ce1099e5098a030a6214ac29f423582e2284c106c52b140506ce2318db482df394410682671bd504be07d848f0c8208d4660843d1ce21354020842d18c204140cb812f0eb21d5c3c087d31cc639bc3268e5102de09ac0d98e6c82df10b421e8e7109aa04140cb812f0eae1f4c7318e6f0eb21df43c08641046a034c73682e50366159473d8215077205bc1c883951c260d8c2bc866d09b106ce660802f000a0394108879103660a3c1598e7b0fc2198a326c44900ca39ec0028213167d09660a18147003e394411082588bb7012496042679ca2081c10a8e1304ce39ea26cd20d0fe5096610d8e1300fe0194002904d06020024736825913b609dc88b84438cc6275a183c3b7077a39c41b38e6e81d7152c73c407d8dfe1bf41a6886518c101d61c4807513024b6203acf8709b21ae41c480750d22130c1ec85ef0c3e367c1f185d30a2611b400f92d701d6112a03ac64d0bb601f403a8f870c3e1ae41c48d9f0cae174c18384d90a26110a32bd2d9205e1b82326c5db00fa136430f86b90712367c7a58f871d8e0e2c37085d323420a5a2efc67f144d176e1c4861f1f0e1ae46cf85db08db0f5c236801e8bb7187c35c83891b3e3e1c96b9117157a0be226cc61f0d720e246cf8f8709b20f5c2368159003d13661c48ec70c3e4b5c26c8f8701e6445c8ec844689b301d409289b31ddd134626f86ba889b087c0334437a356113426884d883930d9c919910123fa162c0e484370bfd173e11381568b7f152463145ad8432019a2d5c43500b515668268f4502a642f482042eb9e4a3e6208ecc57036a00fa055c54b090d017630f85588017010410682bb05d6047402e874b001602aa2cdca0d13ea3f1442c86a50aa21bdc249864d13d916562b183168afb00648ad456d8a5e294a207c40f244515ae24d82af0db915661f187748a2b08e42e24477a6c636bc81142978a2a20ba13dc36b08ee032c14b8f0504f514f60278f588a2f18ac119865c8a2b00245fd450995e61124a224019874e0062277c32d064e0d7457943158d9a1e2c03593c682b71b3c0ad889883bb0a9418a415b892e1abc772815b11a5003e00781dc89db003c43f448d801e21e223cc00f0ecd1166007877a862f003c18b40fd801e03f214dc00f05351126007856a883f003c2d643ed801e14221f5c00f0a2d0946007825087d3003c2ed406f801e01ba1f3c00f0b7d0c1e00783068183003c06043db801e27ba127c00f049d0da60078368877f003c49543b5801e14521d2c00f0fb50e4e007866e86ef003c7b74375801e16521b7c00f23fd0db600789a486d7003c8944357801e45ba1a9c00f21ad0c36007847885f7003c83f42f9801e2a8212dc00f18a1083e007903282ef003c8184157801e3d7a06dc00f208902ee0078ed48123003c7e54081801e3f52035c00f1ff901a60078d6280cf003c5434065801e20aa026c00f1ee9012e0078f3e8093003c7984047801e3d02016c00f0059007e00780808037036c007c047009a003c223895f02ee003e007801a803b45748d6400f836a003c1b6801a801f003c032806b091a222c0338065009a011c0dd8009247640aa00dc01b00ce0194034806b1125006e02680490036139c4b4853912f1006e0c8806700ca06ec2a68549008e013422387bf12bd003e00e806500ce006c007804d008e01a4035896911263ee429e895e803b055c007401b836a003e445806700ca06ec004801d0036003c1a287a8801f019c03281bb0096011c00f835f04ee003c59088ea803f02ec445820f003e0d0c466401f8092012c023809111a2007c73682611c2505de02680470e4902ee05d89af068e4e5c3888685111600241a388f1064d02ee17c88c5003a006c0bf82f922ee083c472888b003624f419b8233003a011c0bb888f02ce0d4c1ff87bd0f12096c4a68f6112b202ec673425b9116019400d8eef0096011c05483ed18ee096c64942f991164e5c03280670012186478a81ba8587384c1738e50857f115c7554255845e0b0a107c04b008e4bf20abc4fb10e100669a4908f07b23cf410e86d10c724adc24b934302ae020400c844724f2032c6504019892e4d0c0ab908f09fe1b4431c92b707b23cf410e808108ee11b400c908d223e0f9c35c83e907d61b742b781dd005a0ab4a074203901a47aa0f7d3730e09077635e907f0db9074619d9373224d06fe2be881d106e034c0df8c0b045a4f5a0dfc5530c4e16742be881b103a20a441b83db1e2d06662738683092e4d3c80c416f877215ec0f783928267) (ReplayFast.packedGroup 6 0x36d40cb807b1cea016c6a38101028a058407e8009023e232c3a2874b099213543a88e71079614640328e51142239b207ec1610022360c01b8db5032e01ec73a805b1a8e0acc56c84bb0e8a1d2c26484d50ea239c48ce83cb0a3201947288d4905ce053201bc07b1cea016c6a380111b0603f40c881610352341473680e30fba39c41e5812d00120acc56c84bb0e8a1d2c26487510a3200dc090412d80b6351c0088d8300f639d407e81a91a0a038c3ee8e71079639b40b081910202051408f8edf11aa1d2c172812180ca394207ec26700f639d40088d8300b6351c08081451a0a4b842198e7902c2317c2df8cc1209a03e48f3873d0e7612ac3a487311cde04848db83bb07e60acc87c866280cb00446c1805b1a8e0514018804100ca1bac0028e7b01d20f0c66340bd856600446c1805b1a8e051401880411ca23f04226800501d208447ae9207078639bc3f08e7a80f70f5402d807b02c203ec00f81bb001224b41808360816b00446c18099834639b203dc0fb00f6132402d8d470022360c6318191119501ee02d807b07aa058487080fb1262007c00d8009125a0d8203dc3d500b6351c0088d831cf2438407d85bf0036064476f812f1ca1016e05a8e7500aa36d405e805b07aa06ca02dce7900b601546da80b51cea056405e8931035201ec293915726a6080c7c1405b80f602f402a8db5016a39d473c80fd096e39bc008869b02123184294883902fe3e0c1f78413013210b423386ab00b503f602a8db5016a39d40ac80bd01f64ecc03d82a70a523e0c4338467003d02f605a80eb1ce901560088d83032e00446c18105016a39d407d807b00aa02f48eb854d07aa096400d812d01fa0d8205ec0111b0602f473b40fd816a39d40088d8307aa03f42d682c280ab1d643da80551cee02d473a80fb02b20f5400f82010022360c2a6825900f6475c36a801b1ca20bf4097c2e51cd901563ac87b50022360c08280b51cea03ec03d815909e2052402a8d05025e39e410a869b1cda280c00482b3037a007c1008301234e39420dec6bd1cda13c4008869b1cde02d473a807b1b060f5c73d89f11ca20b4c6f58575118104be73c80b51cea0f3c07d80111b06152c206812f091101560088d83020a02d473a808903d6015406f80e1198238c40de82b11cdd06f605a8e7502b2096c73d87590f6a1d4c0088d83037a384c0f68e710792019472882e7155d07b62bd8436837b02d473a80fb02b200446c1804118c2253c10c83c91ce20d9421b87190af206f40fc826f04d2101492941eb811200446c181490eae1cfc3a98105016a39d407d8159008230a412b81eb1c62096c73d909f1bd6087c00f83cf079239bc738803506ca10dc10487190af2384c0de81f883d700446c181490e7e02d473a80fb02b201048dd8e13088239ec1e2821318763bd473782b1198105367828e12816b0c6405a40bd8d3619e205ace770a8639dc1e080111b0602d473c807b095e39dc0a680bd095e004434d8159029a06ec0768d05096e39bc5478cc10022360c2578e77029207b20a6c0111b0612bc73b8149096e39bc45d85210d36341494081ed198101ee0ac80111b0613240a68e6f063239dc0a481eb27661af480c92151982081c10a8e7501ce08942a088bb00f62782112c15903d6053418c93b30d7a406410382151cea485466080111b0639dc0a48e6f099206ec07681ed1a0908562a58930840f07ac0a683192766485466084970022360c73b81491cde13240d484e709d2341434681ed1cea0f2443383ea83db037c2a1843313c107ae0a68e6f063239dc1de80111b0636d448384c9063239dc0088d831b6a04140cb86790eae139c0a68e6f077a05240ac80410a82150c73c8e7512620f241f58c3d0402330443b8ef51c623414026878e83674ecc15981590022360c07d8931003e0c040c881a91ca239b41b08d0503d616b4709414d896e39e205ac9071b69016e8d88e708023016c73a80b5002210cc2c08d04802302d48358c61016a26846da8107002239dc02d8e750782150c0f684c9032206ac68280e321721cf43e387f11cf212e48be84b71cde13dc8f9814f1ce2394416484e0816b004473b805b1cea0f042a18d47044a05346828433016a06440d38db5153a1eec1f790aa816b016c73a814d1a0a004473b8543016a29840cd81b2816b016c73a814d1a0a10cc00880b50a9d05361128d47222e08d205ac0111cee351c0a6803100b639d42a181ed099231840038d0501c60934660836306be03d472885e308123dfc10a820707de39ec709871501690d8e73681a51cee351c0a683c10a86001412e88690e7a1fc427b424d844a351c0c081b2846b2a740d94225844a06d42318db5138e06747364225802239dc02d8e750a86284a02dce79044a041c11a8db501f607b40088e7702a6318425c917d096e41ac1598e6f032206ac01a80071a0a016c1e484e1003e30f41648201198239441b080df04b616ec73d405b9cee0ef42648e7106ca10d402d91b101be0fbc8558cc0844b08d46da80eb002239dc6a3814d020639e4112811f14261d24126428f887a39c2126c2351b6a03ac0a98931187a06440d58cc102e2341211ac0eb01f631520f6d0a91a6e36d40088e77035634148c48d471cf218b405e8e7503da089661e8a9c83db351c0818e77029a02240c8811f0e8a)))) (q (q (q (ReplayFast.packedGroup 6 0x3261ae80f906be05bc0ca819f001a032423190410042044406a83271c1e36c4681831304c22b82064c35f06ba05bc0ca819f019235fa0cfc83122fe203a0cac35d001a0a4412b816f06ba0d7c0ca806105b63514396936b037a35fc1748e0f04da340c0cf8a370cd6014a0cac16f02aa0d7c0ca82bd1bca46fc92d8e0f004e0ba48208d7e833300ec342868d06da1bba0cac35f06ba06646bf82e91c1e09b4681819f147d05be0aa835d06be0b940b780e3057206640ca867122fe3d4492d9215151635a41248c90832b05bc0718155057206541af835d05b6066417281b3242a32440c38052837b0d4424f8a6a83670d7c1ae815501c60ae40ca816f05221cb40cc82e503660c4c6b041b383664dac526866b137106ce1af8a0b04da25820ccc46300c23d440caca3f06a22c4a0b7c15502de0ae4071416f85ca0d7c0b7867115aa0d5451f416f96c60d741af8ae106aa28ec42b8061141505560aa8d5106be0b8c6a041559a5e0554033835d06be06540b78d50832b03e40a9894f043206ec004885705b62814349868d0d3211c41cf859f09c905be1ae835f19de46fc0b7417d869e27d20b7c35d001a05542318d2106260d7c6a090eb06520b5c69582b713bd05566a88d1b06be12520a6c36d04b6153a0a4c35d0e221092099cee302f9047e08f8d8e8263396c74686d71d2104be342946e80cf0d7403391b501d6003207ec0fd166d049e19382af208104860bd80d881fb15dc3d240f190ca0032073cdc103063542063ccc5030e3542030d06b00c24102033c1b5018e271c1af835d01fa048483591b501ce142c03384a5089a219c89b82a70fc603c2073c0c7036a0d7c1ae80fd024241ac07382f10a9e219c23c83c90261039e0da80c706be0d7407e812120d6048c073854b0abe06d49e781270a8204ba098c4e70a3d049e4ed89c70d2a0d544f440c786be0d7407e81210246039c0da854120d6031c093854b0abe4f3c407812f9d1a363c74588831b8104b613c83a302ce2dca093c35d018e03f4178886708f2039c45a84830a9d031e0da835d01fa46d435e80f90a1616fc033836d091a143422688670aea0a9c00680bd0caa332c06341218d7a0b6c34c86010a92130a08fc2e71c3503f607c81b70b9e0d748da81b506be047c25b84b301fa11e443382a720d604841ae847910ce03e40db894f06be1bcc0298e5b1d1a363c70d8e9114da1b5c4f540fd81f206dc2e7835f023e12cc25b835d236a0e1c07e913704a20484374800c82431bcc00683dd0ca903f61ae91b501ce06d407c81c524c240ac011899320d603544b089c701fa003208fc35d06be0b5c4968b99070e11e2078c6e901e103fe080800c81fb19ac2ad8a3081cf039c1ae80fd24f603fc0718101a8ca2a9c19d8ad081ff0d7400680e706ba03f493d86e881fb0d748da40e786ba46d407340f1826636cc0d18d5c81d719dc58640e7852206dc04081b506ba038c432917f1fea3d44231868d0d320abc07384e90cee147a073c50306ee0f2c230922281c70d7400640c795860cdc1a18b7e817b02f419d8337159102f65518343170902d629083891fc6187c6cf830c80d315c420f80690de5015688b8054813313ec0cc405580aa3722042c15514b62dc202ac0551d1d01ee444816b02ce28ba02acb0b19aa061402a807b05660b442c0835d1a6501ee0c2805502b203b4004804f024e366401080ff06b6065406a8e6704ae0b940a380c7122d01963678dcc80b713fc838403187b215ca006c00d0062341406f8cc101c639d461e8e788063445c03280111b06016c6a3869b006206440d48db5153a232a018c00d1982039471880e71cea01940088d8318c21a6c075826b0f1e39b427381a314b100360328e7700f60a840188d0500f615040328e770022360c02d8d4702020514042800d1ce21a6c97086791cf21d4c3ab875b01f60e343a387eb119612ec660809909f20acc77a82f700124ca4728400d806234140328e770022360c02d8d47076e0032042c42d006234140328e770022360c02d8d4702021a6c97086791cf21d5c39f91e7187a3302018c07b0a82019473b8c610a8639d407e803107620edc14780d68063019473b807b0a8639d407e80f100221a6c6c1805b1a8e04040a280310082047c216843d1ce202147318e6f016a02f2042c06500221a6c73b8d8300b6351c08087c90eb6021208fc05b1a8e00446c19219218636d454e8197119503f60328e7700221a6c6c1805b1a8e04040a281910cf21d4c3a3926307e2047a05ac3cf016902660088d8300b6351c08081450132047a05ac20102de057c00f407b80ca004434d807b00ca39dc0088d8300b6351c0808099016a409a05ec71b0ea2021204cc0651cee00446c1805b1a8e04040a283c1077a0f141db83071cea39bc73d8e710892394404c81310ea61d1c05e8fc115b102f68e18411081a19d204cc0111b06318417381c91c25021604c867880f701ec0328e770022360c02d8d470202051463087ef023e0f041de83c5076e1d1473a8e6f1cf639c43a889010392384c1748e6c80f70194008869a80cb021401bc0111b06016c6a38101028a00dc6da812100ca047c6548a9c80cb01ec73a80111b0600dc6da8197024203f40b0805b1a8e1d143a58751105a132426a8e710796146403280bd147d04860088d83006e) (ReplayFast.packedGroup 6 0x5f61d3801909cd05460db81b900160f9c333409f84620524391824a80f7054404f80a90d6e00246e4801300f5027e35b93b302a2027c0be83470ce905f635b8171801205ea0a8c3ef0e8103e603c807701f603e41ac40f18a8205ec41c85370a9e1fcc80c40df96123a5c1d98ea080db0d340784039860a03d4182800b00b600e433386f302e218b41828345001600e433386bd0de605c402d86ef0d9a1afc477832f018a0fac036801504ae037c5a389cd0329037e12b815101be280c4fa8a271432287437d82331f520a9435282ec82a3005412b81931036054431781e902fa2b445c68bd9165e08c42e3417d83d218bc3e7881504660a941a785c727f61a945e8415197fe2e0c609860b0d4a05420b8c3b518e500e61a2832f018a095c2cb85bd0b6605c41da8183101e061c01c818d0f82217c0ca817d0f562ffa0cacb591f8a2d4201cc5b30072291a0c3c187149d060e0c189c682e306442d98345065e031401c83a5148d00e62de85970326206c691817117fe00e460941938f721c747d48b8d1f8a2e020c6c3ff030f2df42978b7683071644282860e82fb0a94119862f03d2348c18e87ad1042064c39041718b2e16cca0f4045808a010c70e406782be019a0b7c00b048502f605e89d482ab002419e414b8d460b0205cc72b0171052619887ae8267085c443412787ca44e208fc2910a29042e37f856a820f1a4c238410380f2167a07ac00b06c1038e010873281571444289801e80fb17f4225831e80cf05843e1400b81c60d74006800b00fa02ac1af80f501f2019c9fe835d1a8a01f433b800c80fb004c1af835d01ea03e403393fd00fa00340058333226229e207ac1af01c6002407a835d001a002c59e8337152d03d635e835d06be45fc82e902b054e219c16c842505364982071c00b13d903269b48a2480fb24b403e40ab81560cec54a40ab951a0d0c59d409d95c20cec582408193923c0a026c49709fa0e7c275400b81ea0d7c1ae80670016032407c8159037601340718295010202ac136800d035a040400580c92312125c08390eb01ea0a5402680e301f2019c0ac81bb00120d741af86fd1dc64d74841858d096e17a404e40ab801a00240619189021604049ae9083227e163405585e30bd2040a085c39b28d103d602680c901f2019c00581590376002435e835d01ea052407f40f586ba032407c8067001605640dd800906be215c02680e3053203d4841913f0b1a178c2f488b70207030c1208995061103d6064835d01fe013606480f900ce002c0ac81bb00120d74941905d009a0a9c14e40e78a8e0cdc40a40e38016042407c806702b203240dd81a9034e00241ae835f018608644a78857080e07ec07f8ee324c244dc0858f83073a0efa064c00b02b2019c1ae80f906be06ec00680c901c6069c9d980c321d640ac37440e381920d74006806701f2002c0ac81bb174a1ba2064c0f900ce002c0ac81bb06ba0d7c9a980c901c6013c0618b1d0359038e1af835d00ce002c07c81590376032400993531dc61bf400686bd26ba420c89f84b70952178c2f485eb2156048c04e80c30b020a040a480df043e089c6f98cc51d06207c748409d8432253c7818b1d05b244dc04e81cb031a003c1cc824e81933b8c0d393b301864d7478184af095244dc2748bfa809b002c0ac804d052a03e403381bb06ba0d7c5d2917f0ac60c5c36c81a710620de429484b4818f3a3c24e8e66818712b41d0407d9dc61cb2005c15506ba0d7c00680c300fa12b4231800b0306369c1718db080170d7c061835d001a33bc00580131619002e1af835d0016030c677807d001a0d7406f88650d6a3afc2f5925f023901f6061835d0016055487580c701920c9403e80df82fa276a03ec00b06ba00340aa80c721d60324192835f018633bc8df806714260a54137807d10ca3b8c06286b50e2603d406f81330f0e37ec43689cb19ad037e08e932117d903261af835d0016030c0aa80c719de03e40d7894f04320034033868d0d32072c0cc818d10620a542cf80c90ac60c5c1cc84e5052d03260c686990d1a1a144328ee31d6a11dc2bf40c781f206bc4a7821906ba00341af8009030e215c16d82d71a8a05bc502826f0d261a34781859f1dc616c43c689250ca9030e1ae800d001606bc0c8815501f20d7c72d82b90192086406181a71b1e037c85d923d018d037e26784d51d1a448c74440c3819205541ae800d06be396c15c800b01ce370406181ad04da037a061c35f1cb60d7400689510e8a1ce4033819114260ae40a581ab1a120224595852d0186095c06fc85713cd03260aa835d001a0d7c72d82b902963194005819100ce0e8470d84630356039c6e08d091426040c4a8808916561d143a4852d1d1e1ce40b880c3198a07a407a8c570c722872005c15506ba0d7c06480e30ce245fc07e800d1cb62ad46c783a121d620c413691bf065234246f99215198a031c93f80df001503f6231812681c7047c14a80c900ce0d7407c81bb1e8a03f40ca80e30daa4a84424863b001a31943c680c70dd106561ae8ee3018a495a071c35d01c605bc07840fd81f2019c631811f052203241ae835f0de604c407e8ee301c7038c32a86e881fb2f6c39680fc823f019c0ca80c906be396c1ae800d10ca03241ae835f10ae018408f4195a09a1ad40a4416f86ba0d7c6a4836d0d61)) (q (ReplayFast.packedGroup 6 0x32019c1b50356002c008801504ee109c2b34011835606d400581af036200441ad80b90d7a00cc8c4813d020e009c16e82170e6e3c4477581df07d601442f085b11d9e17f4485844f1f0500ce01981ab0016085c39b81711dd500ce00880b900b604dc1a581a7279e1af4159835b065e02240d581b50016001405d811b059a125c05f81cb04ae014402785010d7613442708ebb067e00cc3c3864b030207340f8804a8067001c7578dfb1cd234646e58ea5076e053c019820b01c24164a29418183221f3c383885d0eda063c12180e50302082c1228289098e405a0e5c005027e2cbc4128b0303fe4c5c34f8fed004621748fb876d1842063c2688245030337946fb86d71bf502fe24b800522d615f40278b23184902ee00880b900b60d2c0d393cf06b60cbc04481b505ba02ec2408349165e20945818f1d0d3e42bc84788531572090424581ef1066134a05dc0b900220d6c16e82a9034e02240d581b5001602ec05f81f302e302441f540bf85ba014c28085cd140a01fc10090df01fe02fc8fb802507563c24392808b178102fe0028623193633ec0b840b9835e02240d581a7036a002c0d88009017e0a5c05c801f03e202ec62b40bf801204fca0180be820711046a7404f8bde4cd2008c0110e6e06ac0da81af0362013c80a93170b1611042b980270396111c92588c718ae484416f8008809f004404481ab034e06d400581af0362013c1288efa817f07fc62b8dcf052d013e39b8103017e00240fc804f052e276c4d5908f109609740ff8825171e1fd205fc0bf211e2f82081c1030012315a081d3cf06921e5c62d834f110903fe55f855d157502ee09b863d077e09f426e84e3047602ea05cc07f0122073462b40918bc217ec028863b046e1b441cf8181020602442724089817200241248089035606c4113824d034e4f3c0058301049e03fa128d04f249613f424b933a849f1bf48ab8051209e07dc92581cb22d509360d5800b017200240d393cf04ee37044238ae1049705ac5784249811203d2025c57d00964ddc0ff424397862fda120c797169d08fe10b87371dd60fac081933a831b06342368fe2817f041c33240b9801606ac044801113b606c40d781a7108e03d410d8efb0e6e2adc0fe81f724960ca40158023004e072c05c86fd018a484447e830e81733194036921105bd004607a81ab034e002c0d78f5104ee014410d80b728ce004205bc0c521060c3a044c0890012002c0d5835b03f2013c72d8d51057637cc8df8277108e276a044c1b501122fec04481a7035e462409e841d12c902260d393cf036a02245098d431b8102261a581a7035606d400581b1032208fc62b842d000a31946e08d090112038405f873b0e6202dc662920b07de509205bc9d7016e47dc30d8a23050e276c028863d017108fe26481a7035606c40c8823f016e3a3c6e08d09083630f47418e8b0862150c74484dd1d1908fe0da834b06b61af40d381ab00163a3c29483ef000a31944b28e5b0dce12bc16a82cd096e1acc74684e11d06053c4d68e88846b0cdc0064019874e00646e784472216139a119c0f500161424785422786060c0400f422581262464273421f847e00b20f2c5fd047e08f412741c981f6007a0afc00b06b606e40da89c7043e336c2e4822506b6002c0af8f51047208540f281c9061d08968bf927b054e276c8039407084d087e1ad800d001600140da89c713ae091c66291f7242a445c010900112c108666a882bd1be508567a882391fbd082613b842713b5081e1b58666840741ac824415582be05520fcc00913cd07b6005800483d712ec1f888ca830308ec3bf870d04f905c666f8181190905560b881ed01da0d6c0f5800d0012219407e896102a907b60f481eb06b607b20b8c35b001a05c4009867683db0024432815501fa17044b041eb86b60024062830f236a41320f4c35b0019079603b883c83af07dc78987948393002c8bf81f703f608e47a885e1243203b42f6801e8383070473241c5901a113c24341bd81f63e320d9c1b3175e14ac5d541b38a62075a0cfc19f00121af457b862d00121af4262849b15ee51c430084bf0366058462280fb205221f405541b38016005400482b302c206cc211921501b20d6c09e8d32836742ac3c284651729067e25f81bd209a3d140d9836f0cea0d140cf41bd897e153427d81bd0b46488a0ded0ab0f0a19d45858d3706b63a3c0638d99034629020d9c4bf036605840058005209a3d14498892f06de2bdc21187850cea1ae41ad81e51cce35641bd8cd48367234c286882e833f05ec585419581d20394666419394662aec29c8ab2831b3e1c1c4861f1fc610a41eb90ec830f28340c38311032a1a0437f818d13ae067c39781931405067e2908a13144a1a7c83a885b1ed641744ed89ed0596280c4878a1d1a46165c7c39446832b1484509820d030e06344f389d7131e149c2ef8195144a21643d086a70dfe1cbc14f82ad04ca28647c881d306e20b1408d91a0832b216440187a1032a28640ccc86b13d906567c38597228e27b20c9c5210a56284a0c6c527144d061e2938a270a42315c4fa8521030e275c2168a1307de0ce429789c7144a426c165885b14063dac24b857d143a01d4360944714323c1c8d885f727ee288c97389da830f060c50c852728ce00341a6805b0b36280a0c1cf1900e9) (ReplayFast.packedGroup 6 0x12c50c8a0d13ea04742958a0313ae181c37d845d07be145c4ed82310a5e19744e3862706ea2872026c033009a014401983ef00262df435a807b14c22f7c0418bf5272e18640058b2d271a2afc63a809f029208c41a08bf10f7a18941fb408380a22f7c0098b7d00662afc1a085990c4e18a45e78bf3176e125c2be407b801201441a5801316fa08d455f4051802601449cb8009018a1504019807b01061c2c005861907de0d6c0438f37012230bc18f40918a8241347a2817b02da06f449887a702b214cc27389d3218a140440789610b9636b2043c541209a3d1407c835918c61e9c24486350a66198424b80870ba1020e9a9805180a22b2c028803308ba012c3038013154e2aec37d83df0a5614bc5598a33092e00241a59083152e209c2f186c50a5a145c5588a770afa06fc5634051806601ec2a083ef0026012c06280a901061174048800906964dac0068051066e30f45c085a12726335a048c16d02f6371461e8c9c8107004c5c3833717ce0034297834b0012299a028c3ef08ba03449408ccc809b148c03d403380662eec5cf8ef100662eec5cf936b17762e6c02689fa8067004c0198b6700a2188478a4051802644fc5be8b7713ea00242978a4e80672eec019920113f600cc9cb8b9b009b0024529852f172d00ce0258bbb13f62e8c0198b1b0012294c0b3804d155500ce5dd8b97282e2eec4fd816b1746012c5cd852d172614ac5ca856d0c06125c5a086c500a213c436286fb22b62e84560803315cd01462648c1d22b2453c8d8884d17263dac2fb857d1741013615187b304620cc4980404b977603145128013018a01345fb804b0012506a025c0c500962e2c19b8ace809b1ad40629415282e148c3e68ef1166e0144004807b009a03c40968b65173a1e7c0e9811b1b4226446804051818a2892026c0c500f62aa2025c34b001900ce31e81be800f001c07a8033000e0034008800b035e06c402580090602089c048804d00a202dca33404d801a020c213804d03f90246003801108b21654785868b072e17f46ce84e681072b8419b8a76809700cc003800d001600440d781b10412275c77d8005048e08246378c851fae331412e81c313b602448c540338096001c006800b000a00440da81af036206a4041807f06e600cc637809d13ae091c6628c9d062627d204ec00d0012040489f84fd09ce0f241cd8270810706c41138009035e007c1108011001631bc221404b800e00440d880f50a0e006a019c011001603341f54007836206bc00581b500220d6c00383fb0066284c02584e7010601fc1cd839f079a0f241e3816f14023f9c5118787057d020e0d881af001606d4008800706b60fec019834713ae31bc00f8bbb013a04fc4fd8a0d0c2a1be4041409d89b6085c06189ec80970d1c0c8808b1446186447786b50e1e0fa40c384af009604fc21084892609012e6c788d51aa100ce005835b00220fec00381b5000a012c0198a2713ea28944f682a50d3e117a025c3fb009604fc51389d70dee184c041cc5702fa18f45128a1d0842079c0df8a2280970014019cc5702fa3c6c4ed89ed13ae030c14380c7262e288c7ab8528800f00cc02581a9001206c400881b500b631bc159835b0992002c0d78191000a001c04e825704ee013c04180bf1922338c6bf802f01ca2a7c70c808b0e7a139c6cb923f0bb2366a05fc2b30176340c7338cb711ee3864017873d0eaa20b46a084b705aa12bc72e8de51cca0ef4105924881770b940a3846a8107001c6848e5b198a363c37380831c32084401781470e7a0a343d8872901160bfc27a8e8c813b00cc0d48007001600140b280090362004402d8c6f06960d14159835b065e06bc0c88089013a319472d8cc51b1e3a3c373802f0176354409182cd242212bc98b8e8d128e3a4205dc4c9017306440f5409d8e6e0acc5818b2f104a426c42e876d0312062c08d82450aae37946b48201102d0226061842715bd013e13b810311cd012e0da801109920cbc00483450696059402d8bf700962fe40d4800b0322001484d885d0eda06240c581eb1b1e0d2455f8277048a013c7818d6880972fe434f8b9b0c221c0c42e876d1866062a019c1b5001200440d6803306b60d140c8800b099206c4637834b00aa012c1a480d3157e001429482410186013c7818d430c4500ce0048011035a06c4637835b0992002c0c8803300aa012e15980051cb637044b28cc51b1e084425784b7005e03940208105028e133474183bd1fd100ce0da800900b600440d681b100160cbc1ad8345069631bc01980d304861e5c07f8885036a00241a58011035a0d6c02a852901a606c4637832f00160014061827304ea013c781862302d62fac5d8909b1e4a012a027c4971d8e3e1c292823e80973c0c5f18c21253e11ec5f3403380120acc5978825215e001469988530a52122c01980c30e6e188c763804f00962b82027c613045e074412f8b8116ee147479a4033800a2b7c120828711da2d52008c00b034e06ac044801104ee00cc197820900124f3c1a58b2f104a42bc213885315c2122c025c23115be092c40c4033806606ac005801104ee02240d381b5009604fc4258c568097069c00493cf0356002c0088277009e109c025404f836a069c9e781ab0016004413b808906921af475a93972106178c2f481c5132a109c62d404b813a))) (q (q (ReplayFast.packedGroup 6 0x418c78582a70faa33f491d8725113908ae10e821f18c6226499e407784560d6c0b0821f210a08bc03b80ed04ee01b48bf81d6845f08ac1ad8161043e4214117821b042a05f4006422f87da273a115c35b001a41740df421f800e00545f6835b043e43841e88161124e09fc89180090452158c0f28f0a845300340738014844304b40cf421f83620c2c055421d845205843758059043a3c9c1ad830f121e06fc006421d84520584375836d0a120d6c006830f205606fa10cc00b036e12f433341ef860a05520c7c18f001607bc2f8938714a507be0f78793031e294a0f7c1ef0a9e11f485541ef831e002c477854d0cce1a5c23c82230432445c32981ee843337e4002879319aa091451641ef990629520c7c219031e002c2a686970cce23bc23c89c70b6e13ec0f7421987de271c10c86752502036210cc3ef0e8200340c28dc902f603e49d9418f94be3ab400580050c820cbc5b5885b10ba1f7c3b6912f2746086408d89c720d6366407e90ad031e010438b8e6701ca42ca10cca5f16d6216c3ef854f08a20fd41b884be84231b541da8a68840f0ce44ff4201843200320ffc305068a03d204cc29301960432001ca6703fe08040ff86050c5210b427d8541099211545298a5f0132152c4e38ea703f2216c3ef880507ea502c9d186490c9e0dc405385970506084c4e9800320d62a4a100c69d0d5e1ae45348a5314c60bac7e341ff885a004a04cc4fb209241ac04c406b9dca13ec24b86cf09ca0e6c03541f9a16228ca0f8c5b108f107be2a48079033e20fc40540398072280a0d5c03914061b3c0d5811d144506ae04d81f4823b00e4501811d00b6289208ec14d0072280c4fa869f13ae06ac11881ef1fda276c42d885910a63dac401848b13da077498f8a1d03e2047201cc9ed13ae05340d58201040e288c0368039144a1a7c0fc89f4807327d4118814d0c2600e44f681ff0bba2862103c1ab029a44d410081ab13ae214c24589ed13ea08c40ff81dc83f33da40fc42018596284a01cc03907f2276a0ffc9ed13ea0d440fcc1b5138d0066239801883eb05340fa8a0300b601b20fac1f51432182c4f689f503f2276c0368305205240d42d98a1d0b2e18dc264800b10b63dac1c78f2904f628020fcc0391336279a0fac9ed001627d435683f90b7a3cdc4ed86ef20522874177817d1d6d07c61ba85c9138d07be0d5814d13ea1a7c7f6885309163ea44f641eb8d7a02920f3c2ab05520bec1b38368839742a44b041b39cb6457c6c7415d99fa109a070d2150ce9026e01c93e08033038400c4073855601ca04bc52f17e9025604d8095012e3d4c9f390a68137035497c8f530bfa4f9a03cc09b00f205640ae81b90a31057604d850d036220ba04dc15d036a026c28f415d81362fea09ec1b3075904ee0b5813c8137026c07a81cb27fa0044004800b02760c142578c6f02b9072e04d81ca827742ac09d41cd840e158209dc09b0276318c0e5c0f502aa142c11341c9937612d4451831a82ff0c1407a413b895e04ec0d4805481b7111c92080db278504ee25784b3013614dc2a0800901ea0b4c113805907aa510204dc13b036a12bc09d8009068a0054259815900160b5422980fd094a072c90a81090392144405581e7107205fc87e809b0399079e2f38445090a24720e6c68f21b208ac0ff942b1f05072609d81c90396485425981590016002416a91d7124651020e5c0fd02760044004800b09ad072609d81a9095e015209dc5bf039204ec00581bd01fa372402a8e671d5236647478d1705ca25cc50d41c982b2329207ec2d102a903068558b0a810b06d42a58521001606dc0dc8085068a4f3c15380fd10ce157c273890b002d02160bd80c1010a33946e040c182f6001435e849702da371c6e28dc1109e07240d281a319d635842c09041098600a401083d301810726322864701d213242a08a6914a6105c07f8a5f0d3e1c0442d88590fbe200c89788950c661b6a0e2c15502bd058e1ec8163003d024637b906e8027004c04841c38026197a036c01300d906fe00994668357004c37440eb802603aa0c3c013174d00f6009803c817b004c05e4181802625ea0bec01310c905c60098b7482cf004c5fc414d8026289a0a4c01316b1051e0098c18827f004c568413d80262faa09bc013069904b60098528820f004c4824105842616a2081c01317b104065238535168903fe0098a6a81f30d1411940f180aa25fa070c57d1e7a0e9c0fa40d1800e4132066cb470a562d2a064d1bf229a3e6a063c61504a90316a108aca801f1b4c00740bfa806087c19640b7844e03d204fc5a70b1d02762a786970bea05840a64091978a29aa015c667079a162c10e9243070600ac2c240878a4211a49ab408387ae0722017c02f01520a2a00ec605003901ee366859280b3058c375892280a31af402c404d8c82406a025c013030e14a2019c1450ef1004e03d804d00660474041861d1e2a284c043863d0096014400989f50d6a1bec30386fd141a14ac2978a03138e125ca078a1d03ce06fa043c04d13ae01ec4ed82870c5601444f3801313ea00cc9b088350f7204fc8a04083802601344fa804b00a2279c03d80c513ae286406482a306620bd464f407b809a01ec9008a0d142614bc4e38a130a56001c501407b809a288a028c04d272e288c1a58ee3282e013450980130066) (ReplayFast.packedGroup 6 0x511401440ef8c82510a074d38700510386669802881bb3cdc01440dba43a00a206cc64103a90356320911e81a3190421540c59f6a00a205ecfa3005102d66a58028816319042e940af8b7a00a2055c5b7005102762da8028811f1964014408d8c6e00a2043c635005101d630b802880e719042ea40598cce00a202bc69f0d4e2cda024c0070ace14da023c4030259011624d80728087126409340358cfe0532014c03507de0114014804317ce288c0b4885d0eda03140c5403580862f9c29c8bd50a762f0401a8087174500d601a8042808b288c32881468053051c7e28b6b0051010e02181b514cd010e02180070089010e5f3804700862982023c643002900a65d180291805010e2958a56806b06440224029806a060c01a8f871d8e088c02385d30c720f8c0148147015e1bfc021809c808f00d47c385b100e900d601a928c8087338419a8339151100a67638029017a015c01480470086012402c840b222e02349078074811b011c29080350279016676381d90712187c35c87fd0bb624cc155849b0ade0462024c0471f0e0f5c2908ec704460fac02240479d8e07647c382230712187c02c8b57097e1a4424d804707b201247f1842901ee023c055801f1312143c77e865a80b33b1c0ec8f8704461ae40918125009202d40c6404380520e247c380bd00863b1c02bc2d50019010e35f8597028e0a1427886df0cd2305a014cec703b200d47c383890c3e1bfc0148f19030643a402186df002e01240f285ff20ba18fa021c3451d8e07640148f19006a3e1c0c190e90d72042c1b4838900921b2c30f8177011a10a4290813c80531bfc01a8f870c3e010c2d880290b0e3c042c186cb041e17fa014c0351f0e0e2435c834500ae00a4010810b0246005c1ed94710a42016202bcec7071200d40ec8345054e07941b4832b02ea20ea021c2a71d8e07647c382230712174c4c483d7079a005c2ed81e506d202349f840359d8e3e1c11183890c3e1ae401a86ff00860a9c0ec890f0e5e01d42e989890162128c1eb801703ca0da416a85db011a0caa01ac03500873f9402b8044806b125c1c48ec7006a010c36782cf2341010e0688ec71f0e088c1c486b90ba6128c16a804281a300d476384970da2129c021c0bd001900d67f2849707123b1c30f8147017a00d42dc8c17001a426c5fa82d510ba1114077871f08a213c42a2403581a21a1c24b8f871d8e187c35c8eeb006a02c44c484e4806b13247638f8704460e2436a84ff23420e1409282d305aa007c6298c5918ba310c06e8035029e0ef402188a081a313241c483ef00ea0e9c2bc8c691532319a052c5710bda1b3400d8f29003d027e99480f4813b04dc00640978d923702045c01101da410401080d480631a1401d8065006101de3028609027d00ae0188007004a002c019816109fe24c40dd904d01da01dc087808b1a9e00ac061842702022b6a015c66703fa00ac2c491b2811700c426e800b02c2001c0128931037603b403b8d4f09fe043c826872506fa109c5754077804a00c4003808b008b2f9c04b8a668063003c0128bfa801f01dc012803121c20f2c03c804500120f440cf84a1024e05846228927036200547c183e306a61114a1680cf0c72003a018c031013901ee213872515d500c60228079004a005403b800b11da00240d8803125da159c2a38643050e07b203bc03300f2011400486710d7a06c400880250322002c0b0809d00ee00c404f80a506d63eec0e68d5f00f61314917883900aa0452052c09f008a01e400481b100ee0274005801100624bb40128191006627dc0528055039102960d8802513ee01e4004800b002200c49768191006606a40e4409f804a04b204ec0251f0500c60198161006201ec0998217224501ee6b282dc80ef009487083d100f20882022c82f004b15240da802509f601e401c817b01822c2c88b840e80830694675402589f6009401bc1b50a3d00960da854902c2002c2a681b900f200dc0128b0b0fae0c8c85480332446064c020883b142a00141ec8573050e3f7c0618ade808306e404e821927cd009637f81b5037215347ec91f7222e40bca0180250042036c8ef80410e4a2952020c1b5039500de2a48079036a147c07080d8806700cc2a481b9036a0d6c0e2815f0602089c0b1850307a201e4090902b22fe175c768403382c200cc07d83d5003e0c2c01983d521c203ec0b080d1003d00ce10f8077125e0d6c01b804102c2087c842800500ee01e410e82ef0daa0c1418581ef014a007c89183b107a205cc074807b006601148ca9007032a041c0d98e910bca354470d8e89028a15ec0824033a152001433382ef084e00cc04f8a931c4a0ba456f40e983ee45fc0be40a581da279c1048cdb0e6e080204fd0a9209e2d542138afb15da04ac51a404186b6087c03b892f060a00dc0b0821f210a010413b80ed042a05f2020c21f0dc60584842821d00da086c8bf8f511fea0abc8c58f1303ae024c04f92f8806706cc7458e911aa20104019407784561af403b835b02c2087c842821d006e08bc07482f3014903a61ab9063209e0572052c161210a00143338c651d163a442f280a501d20f0c1098b5514ce363c0209085000a04a462f9039198908be00286bd0cce08bc6328e8b1d22179405280e90786084c51a8b5511ba23846c781291fdd08be35e89350dfe)) (q (ReplayFast.packedGroup 6 0x28644f381d30a5637e450186d10191006601b8069143a006c512800b01ba28644eb801901f2279c075803510b21e840cc4019806e01a450e8039036a006401f4069803628943608579141a275c30980691432511c37a89e70d7a01f4509804b0a563c1c42280ad140501f64eb80691432006c2bc94470dea279c2a98a25141a00dc03e89db0c5e0254500808713f60f7c04540958c5e275c0348a190036154c5128a0d07c2022e7d3881b24da27b203ed05d012901a64eb8553141a00dc005807500d201b401a885b00fa031450083e10fca276c0da814680fb01a401a885b00da002c03e89db195a3c6c62b407d8036012c5098f6b13ae28943608a0d006e002c31780c70a5a27ec500811511b60382034c03701f2275c309801b144a1a7c506803713ea00e41188ee110b630545008101142614bc0038002803700dc00d809b13ce01a42cb80af14321bd44eb4069806e28340a78a131132083201bc08b17f6022c01b403b847206dc005807d03721bcc01d8069065a250c7ef408b815602f404b81b5011502f605580cb0d1202ae003814d144a275c05589e71d8a216440189ed228e165c077908f007d02ae04b89d7144a001c1a2905d13da276c66d86c706ae287204bc11d00d902560da805e81171bfc025815a810b02f46c884cf1d4101f60f7815e80df000c030cae91a1206846c74033806603d202fc17b00410116055809d003d010e02f812d004206b4030801500de033c021843d00c2071c00a4043885a017c030804317f60a5c17d8045017e205403e8dbd1b163a1c0b584d5179501f62a1807d099e132c6c3407d87de2f2c0b58dbb1b7210348d88db680df3e0c030c0070041017e0138003036a009c00181ad000e01545fd4041887a0f2406b4027832200860138021000606740cb8d8e804f008401393cf02d9009e0108003033a066c036807d1a1100860018097000600840208dc08043017c8358021001606e4012807d00da1af4037817f02820184820815f044e009c088811301c6022c99d854b2316021404a406f80fa01b4037808b917e000a03ec08b047203fa037c0210a96410401090a920f21af41ad805f20d6002c01281110ade038c16e806f109e0364142406f801606e40a88f030129017e61b86ff02d9008602f904d1e8a054c2ac87a7004201bc09c8111065617cc03e406f8042017c8268f450f4e002c08f8003005642a4344806f0d0a1ae40b080730bca0674427406f80de500c7a2904d02a60be43d38559001641ac10184c3025a012c20c8389027203fc0eb81690222038c2f980d11935008602f8153023e01b435e80210d16125c3fd402180be047c0a98559209a3d143d3806d0d7a41ac417831f03d6111c82484c302721384096802103cd047e37f869100da047c02f831f0ab217e208fc6bd126206f409284c309821034096405f80be000c4b080f501da4ca202fc11f000600ac4b080b3222e017c01c804b1505017e02f8002823f20bc001896101da02cc631885504a642d405f41199f7e046206ac1e101a903fe23193b12081032e0d5806c803b189c2ce801c81232a4c0d1806b8bca0162032c4150259017e3a789648053055407a401b80721b3c0b74003803603fc44a89c700be294c001800b02ea0014534869f00523f1c2a5885d00b20544012876d0b2e298c23f820b146642ac054834303a642b40ca8cd10316311c494400381fe271c02f8a5303f2216442987f70006296452f84930dca293c0358a6903fe291c51f809100c901ae4e380ff03f2000c52c885b1ed615a4032ca65138e017c529800300ca489431c88c9146501964e3805f14a6000c52c80ff03f2214c3fb801b14be1b94527806514c6152c0058005146642ac14380a91472292408f81f0800703fc02f8a531122006c2a084c9000629540359349040a29a2032c0ff138e017c52981f910a61fdc52c8a5f07be1b944678a4f02ca4f3c4e3805f14a6296407f8a5f092615443088a3f056a291a02fc9c700ca03fc00d805f03f2216c62092251e96298c290895d0b460dc441f912b062a29a202fc065003614844e380ff1fca298c63881f910b6310402f83712256056c534405f89f6406402f84bf0d7a14f205ec4cb21c5019600d852102ed006e07f8a4702fa28fc52f8a331d8a216440187a110b61f7c0c0800b065e001400d8a69029621ac8a381cf14c6165c07f925102e63b1c1b8864707ea294a00dc00b000a03fc530817d147e297c762852b14b2216c62086cf09fe060c35680bd0dda0194143852d0b5e170c00d8a3914aa032c0c6c63d2635060e51f8a6308de422a0bec17d149e0d140c0c0ff001a18c44e3417d8622291c07f89c7067628cc11890b110a6122c0b6881882ef00a407f40e9871646fc0a240878016021c07440038c82000a014c18f0051006600c802882eb08440144095812a00a2042c641010905ce90680288137026c014416f83ea00a2064c0c9005105a61ac802882c7142401440f981f200a2027c04f0051019e320806682a30544014416189de00a20a7c3b50051051e39a8028828b3d4c014413da7ce00a2099c475005100f601e802882570e0c014412982de00a2093c64107f9048e1bf8028824319042ec41198d2e00a208ac8110051043e3209234821719040c04107a62200a2082c3a5005104061c9802881ef) (q (ReplayFast.packedGroup 6 0x4bc34887a3003a0d6c16e8f11003f09dc044401d807208a400bc01b0002475c01c8009002604b420680170826011c006801d03ca40aa00ec0fb0792049c21d8807006d004e01a801b007200040069215002a475c0d481a708a2064487e8d991d1e3ab47c18815099e10b4306801d004a04241e483be801b000401c801b002600a400680651b92001c8eb88150062007c756400d8072001c00d8001002605c40148039102a0034096802d004701548c481ac801b006c8eb803100463e0c07d845108ce00742798ead081a104c006401d803600c47c1803902060334302833b03a200742b3800b07d62f4c0f992ec804730dc636801f82d613cc5e5400d803600c47c1803900121af400686bf0da60a1477e811b02b208b4020801f054a367c5fe86030d42168401984f30046040c5e5833b0a361eda019cdc7108a04ea006c01b006200e400480330142371c66884a900a2061400640338d7a13cc011849102061b74261833b059a0032018c77317ad008e27981031796033430291270d3e05ac36282a510b230d442040018072006c00080130052002c00380051f061aa49818022805b04b4060401383b600e2000c0330072000400380148003000400981c6800300e40d481a700120acc0c8801b005200cc018800b000e00140e3803b1b2a344c753802d099e355400080bb01fa0702000c2b3001a03d400082d31be900ee0028457007e0f340f14031807206a40d3803b00621c94273803f810a012201dc039001200de0d880b6806300e40188839000e0ea2018c35b003600a401c81a9034e0024159800b03820644981803702420222016c4cf0171006e02580071f06012c00486bd0076006c16880790de21b3400586f3002a00c401681ec8063034c0c6402d805a008e1438566803700ec01581ef0096008c00581b1009600c400486f310fa0fac1d881af0106004416e86bd0de21494159801b23b2055c4a9898703da1334061845b04c606543b540238062012c004803b005603cc1ad82dd1dde008c379887d007d00c6025800900760b1c018404b80360082024c447175900b654b802d027e29dc553807703a1006e00d8009060a00ec005804900620b7401581b1035e06a404086f323b209dc43e8083088e01ea00dc003003601b402d882e809300ec024802d004d0126036805b00760cbc08d816503121dbc42f9135238e012437991890292030c78280850205012627f80788083052419d913510ba1db43fc8188807f077c2e183ea807700e40bf80088073000c00d805e806f01640028a930bca04d426780ba805f0024013813680532df45fb81670d3e2d3c1528d43040e2afa013c01b000500965b78b47069e2bba00dc19100360094031401b8016009c23180370066009c90a8463005200940c8801300360d14191835b276641347a2806119fa486408c8fdf011a03a40268225005d006e01480250322006c07a4029807200a4019c02b006500e60138463006f03b40304029804a064404f8027004a4854231819100260d14191835b276641347a28061012633f47ef91bf005e00a4368911110850096012803580263a3a012c02708c60184013802503723f6400581912516152c231801319fa22ec11c905d1fbe07148df806b23fa139c017c4db1b1e35446f98e5b1d1a0aec2678a8080531694058800509b635446628df31cb63a340988e9101ca230c15d89468027002c0098029054e4f3c815834519fa08f4a03846302ba01840248002805300a40aa8018805b0d1401c402981ea0d1400c80090042000c0098cfd00c203d41a280190012118c0104013801600fc001905d0472004c01a8029276602cc4b04029805200ac82e801902aa00fc009904d047200d4016802f006e05140a380db12d604ca01bc2390052417400c8155002600d4015802d005e00c4196803f209a00dc90c804a806f00a4015905d003205540098239006a00b4017803f209a18f404c8071037600dc0528066806f204c94581fa805f00fc7a2904d000608e437f805300424864049863d005e00ec02e810f006e227c1c0812d064100ee039810b080200da017c03f0042051c3eb8132805b00a4015905d0032055401f80131e8a413411c80350dfe00b4029802101da486488b81bb1fbe18f40a191bf0076051c08c8075009a0894020808f05c2041c015825703da021406f8bd7172a249405380a9115e00ba026c12b00b2162c09e403ba43218f411c80ed1fbe024c7a2904d00061bfc01d8037016201340bc85890aa900ee90c842d1e8a1bfc21c8041021e035404283ef117900b6014802b0026417400c8155007e08e401a8ee9105d004e014905d037200940db8239006a00641978013007e000c010816524ca3f7c3eb803b00ae014c90c809304ea00b408b80690a9600dc4a191fd0ae615f404e8fdd206e021442e8b950eda062c0548ab280d3068c6cc4053807e01ba014c01920ba00a2025d28b2259004e009803fa0ba00e600480188027417400c815501ea00ac9458003047200d400580210026070c31e810d09ce01c411291fd006f024402c4035802203fa00cc0190299006e0058163265240ac99e4019803200dc0348a1d0016037450c903510a6122c00d803913ea01b44eb804b037e08c463889ed03ba014c8b5401b806e284c506804b01f2275c01b800b01ba) (ReplayFast.packedGroup 4 0x32000c00080f90011000e001817b000600040da80070352001405a8f82800b06fc0018001036a001c036800f001a4a04002867b002a04b466a40058006059400081b510ba1db40c58853091607a40d481af03620644231800b000a013c00f80110e6e04b405188ab1d1e312468b400d860a0032008cb670006059400888250fb24f7c56b40118006059481e9055152d000e0108023000600041ad802b0019000e011801d00060d6c015802f20560acc00b8013005200840f68263014225940c881af0022006c27980bb087d005e00b80208047004c010801d001241a4003822880130024013806c803b004c01081b1000e06bc000801d0016000c07b8b0b008a04b40918f82803b03cc81740038026008400b80071f06000c000803c803700249e78001001a001c0d8801100162f5c0d68043010a2c0c09480d300fe0ebc02280f70b89005e0d8801118dd00560c380a9027d004e0da80208007004c83580f10005004e0038022801b04143794001807206d400080070071000601c8015002e039c000811b0072003400b801502ca06243b2876f0916217c89a8149027e4f7c40a4001803600e40048001001a069c0d491d7002604b420680170016104c35e84c3050a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31795 : (runProg 6 (evenMask 217) (s31795,get4 s31795 0) p31795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h63 h64 h78 h80 h86 h91 h95 h96 h106 h109 h127 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31795 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,(R (R (R Z4858 u63 63) u78 78) u127 127),Z970,Z970⟩,⟨Z1951,Z5858,Z1951,Z1951⟩,⟨Z2753,(R Z7574 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z174 68),(R Z4033 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1181 u95 95),(R Z5079 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2072,(R Z6722 u95 95),Z2072,Z2072⟩,⟨(R u121 Z2932 121),(R (R Z7772 u46 46) u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4297,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1431 96),(R (R Z5309 u63 63) u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2272 106),(R Z6983 u95 95),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z657,(R (R Z4672 u63 63) u127 127),Z657,Z657⟩,⟨(R u106 Z1746 106),(R (R Z5576 u63 63) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2639,(R Z7248 u95 95),Z2639,Z2639⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3792,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R Z4899 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1971,(R (R Z6028 u64 64) u128 128),Z1971,Z1971⟩,⟨(R u117 Z2787 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z236,(R (R Z4129 u86 86) u91 91),Z236,Z236⟩,⟨(R u57 Z1239 57),(R Z5109 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2163 106),Z6795,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2948 57),(R (R Z7826 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4368 u63 63) u91 91) u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1479,(R (R Z5372 u63 63) u127 127),Z1479,Z1479⟩,⟨(R u106 Z2385 106),(R (R Z7067 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3339⟩,⟨⟨(R u47 Z723 47),(R (R Z4718 u63 63) u127 127),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1802,(R (R Z5701 u63 63) u127 127),Z1802,Z1802⟩,⟨Z2677,(R Z7316 u46 46),Z2677,Z2677⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1070 u86 86),(R Z4954 u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2016,(R (R Z6400 u64 64) u128 128),Z2016,Z2016⟩,⟨Z2859,(R Z7674 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z306,(R Z4178 u86 86),Z306,Z306⟩,⟨Z1310,(R Z5181 u86 86),Z1310,Z1310⟩,⟨(R u106 Z2185 106),(R (R Z6847 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z545 u91 91),(R (R Z4418 u63 63) u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1519,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1519,Z1519⟩,⟨Z2454,(R (R Z7127 u64 64) u128 128),Z2454,Z2454⟩,Z3388⟩,⟨⟨(R u1 Z823 1),(R Z4747 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1836 4),(R (R Z5749 u63 63) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2705,(R (R (R Z7369 u64 64) u95 95) u128 128),Z2705,Z2705⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1146,(R (R Z5041 u63 63) u127 127),Z1146,Z1146⟩,⟨Z2047,(R (R Z6568 u64 64) u128 128),Z2047,Z2047⟩,⟨(R Z2907 u128 128),(R (R Z7722 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),Z4239,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1340,(R (R Z5234 u63 63) u127 127),Z1340,Z1340⟩,⟨Z2230,Z6910,Z2230,Z2230⟩,Z3087⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R Z4589 u109 109),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5525,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2581,(R (R Z7187 u64 64) u128 128),Z2581,Z2581⟩,Z3445⟩,⟨⟨Z914,(R Z4792 u78 78),Z914,Z914⟩,⟨(R u53 Z1885 53),(R Z5824 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),(R Z7518 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R (R Z4878 u78 78) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1957,(R (R Z5862 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u53 Z2757 53),Z7582,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4047 u63 63) u78 78) u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1203 u32 32),(R Z5084 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2078,Z6737,Z2078,Z2078⟩,⟨(R u121 Z2936 121),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4310 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1436,(R (R Z5319 u91 91) u109 109),Z1436,Z1436⟩,⟨Z2278,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2278,Z2278⟩,(R Z3183 u46 46)⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4681,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u106 Z1755 106),Z5584,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2648,(R Z7259 u95 95),Z2648,Z2648⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R Z4905 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1975,Z6126,Z1975,Z1975⟩,⟨(R u53 Z2809 53),(R Z7634 u95 95),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z248,(R Z4134 u86 86),Z248,Z248⟩,⟨(R u121 Z1270 121),(R Z5135 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2169 106),Z6806,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2955 57),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z499,(R Z4389 u109 109),Z499,Z499⟩,⟨(R Z1497 u95 95),Z5399,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z7086 u95 95),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3353⟩,⟨⟨(R u80 Z733 80),(R (R Z4728 u63 63) u127 127),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨Z1813,Z5718,Z1813,Z1813⟩,⟨Z2691,(R Z7339 u46 46),Z2691,Z2691⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3860,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z4975,Z1093,Z1093⟩,⟨Z2026,(R (R Z6446 u64 64) u128 128),Z2026,Z2026⟩,⟨(R Z2880 u64 64),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z316,(R (R (R Z4186 u63 63) u86 86) u127 127),Z316,Z316⟩,⟨Z1317,(R Z5188 u86 86),Z1317,Z1317⟩,⟨Z2189,Z6861,Z2189,Z2189⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z555 4),Z4497,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1533,(R (R Z5484 u91 91) u109 109),Z1533,Z1533⟩,⟨(R u80 Z2493 80),(R Z7137 u95 95),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3415⟩,⟨⟨(R u65 Z849 65),(R (R Z4751 u78 78) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),(R Z5792 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2710,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2710,Z2710⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z3977 u78 78) u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1156,(R (R Z5055 u63 63) u127 127),Z1156,Z1156⟩,⟨Z2058,(R (R Z6652 u64 64) u128 128),Z2058,Z2058⟩,⟨(R Z2911 u128 128),(R (R Z7732 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4250 u63 63) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1358,Z5261,Z1358,Z1358⟩,⟨(R Z2238 u111 111),(R Z6928 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3094⟩,⟨⟨Z603,(R (R Z4620 u63 63) u127 127),Z603,Z603⟩,⟨(R u65 Z1692 65),Z5535,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,(R (R Z7214 u64 64) u128 128),Z2598,Z2598⟩,Z3454⟩,⟨⟨Z935,(R (R Z4799 u78 78) u91 91),Z935,Z935⟩,⟨(R u117 Z1909 117),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2740 117),Z7526,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R Z4887 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1963,(R (R Z5867 u63 63) u127 127),Z1963,Z1963⟩,⟨(R u53 Z2761 53),(R Z7588 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4117 u63 63) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1213 96),(R (R (R Z5094 u86 86) u91 91) u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2083,(R (R Z6763 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u121 Z2940 121),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4346 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,Z5336,Z1447,Z1447⟩,⟨(R u106 Z2282 106),(R Z7023 u46 46),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3206 u128 128)⟩,⟨⟨Z705,(R (R Z4689 u63 63) u127 127),Z705,Z705⟩,⟨Z1787,Z5660,Z1787,Z1787⟩,⟨Z2661,(R (R Z7277 u64 64) u128 128),Z2661,Z2661⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3823,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4919 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1984,Z6182,Z1984,Z1984⟩,⟨(R u53 Z2822 53),(R (R Z7651 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4156 u86 86),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1282 u91 91),(R (R (R Z5147 u63 63) u86 86) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2176 106),(R (R Z6828 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2976 121),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z517,Z4400,Z517,Z517⟩,⟨Z1505,(R (R Z5407 u63 63) u127 127),Z1505,Z1505⟩,⟨(R u47 Z2406 47),Z7107,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3373⟩,⟨⟨(R u96 (R u80 Z792 80) 96),(R (R Z4733 u78 78) u86 86),(R u96 (R u80 Z792 80) 96),(R u96 (R u80 Z792 80) 96)⟩,⟨Z1818,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1818,Z1818⟩,⟨Z2695,(R (R Z7352 u64 64) u128 128),Z2695,Z2695⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3868,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1100,Z4995,Z1100,Z1100⟩,⟨Z2030,Z6494,Z2030,Z2030⟩,⟨(R Z2885 u64 64),(R (R Z7696 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z323,(R Z4196 u91 91),Z323,Z323⟩,⟨Z1326,(R (R (R Z5192 u63 63) u86 86) u127 127),Z1326,Z1326⟩,⟨Z2198,(R (R Z6877 u64 64) u128 128),Z2198,Z2198⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z574 68),(R (R Z4510 u63 63) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1565,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1565,Z1565⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3422⟩,⟨⟨Z879,(R (R Z4761 u78 78) u86 86),Z879,Z879⟩,⟨(R u68 Z1859 68),(R (R Z5806 u63 63) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2716,(R Z7492 u95 95),Z2716,Z2716⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3985 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1165,(R (R Z5065 u86 86) u109 109),Z1165,Z1165⟩,⟨Z2062,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2062,Z2062⟩,⟨(R u57 Z2920 57),(R (R Z7753 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4258,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1396,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1396,Z1396⟩,⟨Z2242,(R (R Z6958 u64 64) u128 128),Z2242,Z2242⟩,(R Z3101 u128 128)⟩,⟨⟨Z621,(R Z4637 u109 109),Z621,Z621⟩,⟨Z1712,(R Z5562 u109 109),Z1712,Z1712⟩,⟨Z2608,(R Z7223 u46 46),Z2608,Z2608⟩,Z3489⟩,⟨⟨Z944,(R Z4819 u78 78),Z944,Z944⟩,⟨Z1931,(R (R Z5842 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u117 Z2744 117),(R Z7533 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4893 u63 63) u78 78) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1967,(R (R Z5871 u63 63) u127 127),Z1967,Z1967⟩,⟨(R u117 Z2781 117),(R (R Z7601 u46 46) u95 95),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4122 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1226 96),(R Z5104 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6775 u46 46),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2944 121),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z436,(R Z4358 u91 91),Z436,Z436⟩,⟨Z1471,Z5359,Z1471,Z1471⟩,⟨Z2293,(R (R Z7036 u64 64) u128 128),Z2293,Z2293⟩,Z3319⟩,⟨⟨Z719,(R (R Z4705 u63 63) u127 127),Z719,Z719⟩,⟨Z1794,Z5687,Z1794,Z1794⟩,⟨Z2667,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2667,Z2667⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3829,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4936 u63 63) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2007,Z6350,Z2007,Z2007⟩,⟨(R u117 Z2844 117),Z7661,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z281,(R Z4165 u86 86),Z281,Z281⟩,⟨Z1300,(R (R Z5169 u86 86) u109 109),Z1300,Z1300⟩,⟨(R u106 Z2181 106),(R Z6839 u95 95),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R Z540 u91 91),Z4409,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1509,(R (R Z5417 u63 63) u127 127),Z1509,Z1509⟩,⟨(R u47 Z2414 47),(R (R Z7117 u64 64) u128 128),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3382⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z4737 u78 78),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u4 Z1828 4),Z5739,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2700,(R Z7363 u95 95),Z2700,Z2700⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3876,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1134,(R (R Z5028 u63 63) u127 127),Z1134,Z1134⟩,⟨Z2041,Z6540,Z2041,Z2041⟩,⟨Z2897,(R (R Z7701 u46 46) u95 95),Z2897,Z2897⟩⟩,⟨⟨Z330,Z4228,Z330,Z330⟩,⟨Z1336,(R Z5211 u91 91),Z1336,Z1336⟩,⟨Z2219,Z6888,Z2219,Z2219⟩,(R Z3073 u64 64)⟩,⟨⟨(R u80 (R u68 Z583 68) 80),Z4548,(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨(R u96 Z1643 96),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3428⟩,⟨⟨Z899,(R (R Z4769 u78 78) u91 91),Z899,Z899⟩,⟨(R u68 Z1864 68),(R (R Z5816 u63 63) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),(R Z7508 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3994 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1177 u95 95),(R (R Z5073 u86 86) u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2067,Z6717,Z2067,Z2067⟩,⟨(R u57 Z2928 57),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R Z4284 u109 109),(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨(R Z1415 u32 32),(R (R Z5302 u63 63) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2266 u42 42),Z6972,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4648 u63 63) u109 109) u127 127),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1739,Z5568,Z1739,Z1739⟩,⟨Z2613,(R Z7239 u95 95),Z2613,Z2613⟩,Z3501⟩,⟨⟨Z966,(R Z4842 u78 78),Z966,Z966⟩,⟨Z1947,(R (R Z5852 u63 63) u127 127),Z1947,Z1947⟩,⟨(R u117 Z2749 117),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4875 u63 63) u78 78) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1952,(R (R Z5859 u63 63) u127 127),Z1952,Z1952⟩,⟨(R u53 Z2754 53),Z7576,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4037 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,(R (R Z5080 u86 86) u109 109),Z1182,Z1182⟩,⟨Z2073,(R Z6727 u46 46),Z2073,Z2073⟩,⟨(R u121 Z2933 121),(R (R (R Z7775 u64 64) u95 95) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4301,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1432 96),(R (R Z5311 u63 63) u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2273,(R (R Z6991 u64 64) u128 128),Z2273,Z2273⟩,(R Z3180 u64 64)⟩,⟨⟨Z658,Z4674,Z658,Z658⟩,⟨(R u106 Z1749 106),(R (R Z5580 u63 63) u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2645,(R (R Z7256 u64 64) u128 128),Z2645,Z2645⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3797,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4900 u63 63) u78 78) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1972,(R (R Z6098 u64 64) u128 128),Z1972,Z1972⟩,⟨(R Z2805 u86 86),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z237,(R (R Z4130 u86 86) u91 91),Z237,Z237⟩,⟨(R u57 Z1242 57),(R Z5111 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2164 106),Z6796,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2950 57),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4373,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1481,(R (R Z5389 u63 63) u127 127),Z1481,Z1481⟩,⟨(R u106 Z2386 106),Z7082,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3341⟩,⟨⟨(R u47 Z724 47),(R (R Z4725 u63 63) u127 127),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1803,(R (R Z5704 u63 63) u127 127),Z1803,Z1803⟩,⟨Z2678,(R (R Z7319 u64 64) u128 128),Z2678,Z2678⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3854,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,(R Z4957 u91 91),Z1087,Z1087⟩,⟨Z2022,Z6412,Z2022,Z2022⟩,⟨Z2869,Z7676,Z2869,Z2869⟩⟩,⟨⟨Z307,(R Z4179 u86 86),Z307,Z307⟩,⟨Z1312,(R (R (R Z5182 u63 63) u86 86) u127 127),Z1312,Z1312⟩,⟨(R u106 Z2186 106),(R (R Z6852 u46 46) u95 95),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u57 Z3002 57)⟩,⟨⟨Z546,(R (R Z4420 u63 63) u127 127),Z546,Z546⟩,⟨Z1520,(R Z5460 u91 91),Z1520,Z1520⟩,⟨(R u47 Z2459 47),(R Z7128 u95 95),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3390⟩,⟨⟨(R u65 Z840 65),(R Z4748 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),(R (R Z5751 u63 63) u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2706,(R (R Z7376 u64 64) u128 128),Z2706,Z2706⟩,Z3611⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3895 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1151,(R (R Z5046 u63 63) u127 127),Z1151,Z1151⟩,⟨Z2052,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2052,Z2052⟩,⟨Z2908,(R Z7723 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z341 4),Z4242,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1346,Z5247,Z1346,Z1346⟩,⟨Z2235,(R (R Z6916 u64 64) u128 128),Z2235,Z2235⟩,Z3088⟩,⟨⟨(R u68 Z592 68),Z4596,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1659,Z5528,Z1659,Z1659⟩,⟨Z2582,Z7202,Z2582,Z2582⟩,Z3446⟩,⟨⟨(R Z915 u86 86),(R Z4793 u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1900 117),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),Z7520,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R (R Z4879 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1959,Z5864,Z1959,Z1959⟩,⟨(R u53 Z2758 53),(R Z7584 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4048 u63 63) u78 78) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1205,(R (R (R Z5087 u63 63) u86 86) u127 127),Z1205,Z1205⟩,⟨Z2080,(R Z6739 u95 95),Z2080,Z2080⟩,⟨(R u121 Z2937 121),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4311 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1438 96),(R Z5322 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2279 106),(R (R Z7015 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3203⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4682,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1761,(R (R Z5585 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2649,(R Z7260 u95 95),Z2649,Z2649⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1018,(R Z4907 u86 86),Z1018,Z1018⟩,⟨Z1976,Z6130,Z1976,Z1976⟩,⟨(R u53 Z2810 53),(R Z7639 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z249,(R Z4141 u86 86),Z249,Z249⟩,⟨(R u121 Z1271 121),(R (R (R Z5137 u63 63) u86 86) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2173 106),(R Z6809 u95 95),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2973 121),(R (R Z7842 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z512,Z4393,Z512,Z512⟩,⟨Z1498,Z5401,Z1498,Z1498⟩,⟨(R u47 Z2402 47),(R (R Z7094 u64 64) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3355⟩,⟨⟨(R u80 Z736 80),(R (R Z4729 u63 63) u127 127),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1814,Z5721,Z1814,Z1814⟩,⟨Z2692,(R (R Z7342 u64 64) u128 128),Z2692,Z2692⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1097,Z4976,Z1097,Z1097⟩,⟨(R Z2027 u111 111),(R (R Z6448 u64 64) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2881 u64 64),(R (R Z7687 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z317,(R (R (R Z4187 u63 63) u86 86) u127 127),Z317,Z317⟩,⟨Z1319,(R (R (R Z5189 u63 63) u86 86) u127 127),Z1319,Z1319⟩,⟨(R u47 Z2194 47),Z6872,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z560 4),Z4501,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1539 96),(R (R (R (R Z5487 u63 63) u91 91) u109 109) u127 127),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u80 Z2495 80),(R Z7138 u95 95),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3417⟩,⟨⟨(R u65 Z851 65),(R (R Z4752 u78 78) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2713,(R (R Z7397 u64 64) u128 128),Z2713,Z2713⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3978 u78 78) u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,(R (R Z5056 u63 63) u127 127),Z1158,Z1158⟩,⟨Z2059,(R (R Z6672 u64 64) u128 128),Z2059,Z2059⟩,⟨(R u57 Z2916 57),(R Z7734 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4252 u63 63) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1363,(R (R Z5267 u63 63) u127 127),Z1363,Z1363⟩,⟨Z2239,(R (R Z6931 u64 64) u128 128),Z2239,Z2239⟩,Z3098⟩,⟨⟨Z609,(R Z4621 u109 109),Z609,Z609⟩,⟨(R u65 Z1698 65),Z5538,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z7217,Z2602,Z2602⟩,Z3455⟩,⟨⟨Z938,(R (R Z4810 u78 78) u91 91),Z938,Z938⟩,⟨(R u117 Z1913 117),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2741 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4888 u63 63) u78 78) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1964,(R (R Z5868 u63 63) u127 127),Z1964,Z1964⟩,⟨(R u53 Z2762 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4118 u63 63) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1216 96),(R (R Z5095 u86 86) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2095 57),Z6766,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2941 121),(R (R Z7802 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4348 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1450,(R (R Z5339 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u106 Z2284 106),(R (R Z7026 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3207 u128 128)⟩,⟨⟨Z716,(R (R Z4690 u63 63) u127 127),Z716,Z716⟩,⟨Z1789,(R (R Z5662 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2663,(R Z7279 u46 46),Z2663,Z2663⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3826,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4920 u63 63) u86 86) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u47 Z1986 47),(R (R Z6232 u64 64) u128 128),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2833 117),(R Z7652 u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4157 u86 86) u109 109),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1288,(R (R (R Z5164 u63 63) u86 86) u127 127),Z1288,Z1288⟩,⟨(R u106 Z2177 106),(R Z6830 u95 95),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z2977 121)⟩,⟨⟨Z518,Z4402,Z518,Z518⟩,⟨Z1506,(R (R Z5411 u63 63) u127 127),Z1506,Z1506⟩,⟨(R u47 Z2408 47),Z7108,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3375⟩,⟨⟨(R u80 Z793 80),(R Z4734 u78 78),(R u80 Z793 80),(R u80 Z793 80)⟩,⟨(R u4 Z1822 4),Z5732,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2697,(R Z7353 u95 95),Z2697,Z2697⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3873,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1101,(R (R Z5001 u63 63) u127 127),Z1101,Z1101⟩,⟨Z2032,Z6496,Z2032,Z2032⟩,⟨Z2891,(R Z7697 u95 95),Z2891,Z2891⟩⟩,⟨⟨Z327,Z4198,Z327,Z327⟩,⟨Z1328,Z5204,Z1328,Z1328⟩,⟨(R u47 Z2202 47),(R Z6879 u46 46),(R u47 Z2202 47),(R u47 Z2202 47)⟩,(R (R Z3050 u91 91) u127 127)⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R (R Z4512 u63 63) u127 127),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨Z1567,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7151 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3424⟩,⟨⟨Z882,(R (R Z4762 u78 78) u86 86),Z882,Z882⟩,⟨(R u68 Z1860 68),(R (R Z5810 u63 63) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2717,(R (R Z7500 u64 64) u128 128),Z2717,Z2717⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3989 u78 78) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1167,(R Z5066 u86 86),Z1167,Z1167⟩,⟨Z2064,(R (R Z6710 u64 64) u128 128),Z2064,Z2064⟩,⟨(R u57 Z2922 57),(R Z7755 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),Z4265,(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨Z1397,Z5294,Z1397,Z1397⟩,⟨Z2248,Z6961,Z2248,Z2248⟩,(R Z3103 u128 128)⟩,⟨⟨Z637,(R (R (R Z4645 u63 63) u109 109) u127 127),Z637,Z637⟩,⟨Z1724,(R Z5563 u109 109),Z1724,Z1724⟩,⟨Z2609,(R (R Z7226 u64 64) u128 128),Z2609,Z2609⟩,Z3491⟩,⟨⟨Z950,(R Z4822 u78 78),Z950,Z950⟩,⟨Z1937,(R (R Z5846 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u117 Z2745 117),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3786,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z4895 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1968,(R (R Z5872 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u117 Z2782 117),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4124 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1228 96),(R Z5106 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6777,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2945 121),(R (R Z7817 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z440,(R Z4360 u91 91),Z440,Z440⟩,⟨Z1472,(R (R Z5362 u63 63) u127 127),Z1472,Z1472⟩,⟨(R u47 Z2308 47),(R (R Z7052 u64 64) u128 128),(R u47 Z2308 47),(R u47 Z2308 47)⟩,Z3325⟩,⟨⟨(R u47 Z720 47),(R (R Z4706 u63 63) u127 127),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1796,(R (R Z5692 u63 63) u127 127),Z1796,Z1796⟩,⟨Z2668,(R (R Z7292 u64 64) u128 128),Z2668,Z2668⟩,Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3830,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),Z4938,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2009,Z6358,Z2009,Z2009⟩,⟨(R u117 Z2845 117),Z7665,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z301,(R Z4166 u86 86),Z301,Z301⟩,⟨Z1302,(R (R (R (R Z5171 u63 63) u86 86) u109 109) u127 127),Z1302,Z1302⟩,⟨(R u106 Z2182 106),Z6842,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 Z2981 121)⟩,⟨⟨Z541,Z4410,Z541,Z541⟩,⟨Z1510,(R Z5429 u91 91),Z1510,Z1510⟩,⟨(R u47 Z2416 47),(R Z7119 u95 95),(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3384⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R Z4739 u78 78),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨(R u4 Z1831 4),(R (R Z5742 u63 63) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2701,(R Z7364 u95 95),Z2701,Z2701⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3877,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1135,(R Z5032 u109 109),Z1135,Z1135⟩,⟨Z2042,Z6550,Z2042,Z2042⟩,⟨Z2901,(R (R (R Z7704 u64 64) u95 95) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z332,Z4230,Z332,Z332⟩,⟨Z1337,(R Z5215 u91 91),Z1337,Z1337⟩,⟨Z2223,(R Z6892 u95 95),Z2223,Z2223⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z586 68),(R (R Z4549 u63 63) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5521,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7172 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3430⟩,⟨⟨Z905,(R (R (R Z4783 u63 63) u78 78) u127 127),Z905,Z905⟩,⟨Z1871,(R Z5817 u109 109),Z1871,Z1871⟩,⟨(R u53 Z2728 53),Z7510,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4001 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1178,(R Z5074 u86 86),Z1178,Z1178⟩,⟨Z2068,Z6718,Z2068,Z2068⟩,⟨(R u57 Z2929 57),(R (R Z7768 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 (R u68 Z378 68) 80),Z4285,(R u80 (R u68 Z378 68) 80),(R u80 (R u68 Z378 68) 80)⟩,⟨Z1418,Z5303,Z1418,Z1418⟩,⟨(R u106 Z2269 106),Z6976,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4649,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u106 Z1740 106),Z5570,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2623,Z7242,Z2623,Z2623⟩,Z3503⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4848 u63 63) u78 78) u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1948 u46 46),Z5854,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2750 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3757,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R (R Z4876 u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1954,Z5860,Z1954,Z1954⟩,⟨(R u53 Z2755 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4045 u63 63) u78 78) u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1185,(R Z5081 u86 86),Z1185,Z1185⟩,⟨Z2076,(R (R Z6730 u64 64) u128 128),Z2076,Z2076⟩,⟨(R u121 Z2934 121),(R Z7776 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4303,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1433 96),(R (R Z5312 u63 63) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2274,(R (R Z7000 u64 64) u128 128),Z2274,Z2274⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z660,Z4677,Z660,Z660⟩,⟨Z1750,Z5582,Z1750,Z1750⟩,⟨Z2646,(R Z7257 u95 95),Z2646,Z2646⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4902 u63 63) u78 78) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,(R (R Z6100 u64 64) u128 128),Z1973,Z1973⟩,⟨Z2806,(R (R Z7632 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z242,(R (R Z4132 u86 86) u91 91),Z242,Z242⟩,⟨(R u57 Z1248 57),(R Z5112 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2166 106),(R Z6797 u95 95),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2951 57),(R (R Z7832 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4374,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1495 u95 95),(R Z5393 u109 109),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2388,Z7083,Z2388,Z2388⟩,Z3351⟩,⟨⟨(R u47 Z725 47),(R (R Z4726 u63 63) u127 127),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1805,(R (R Z5706 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2683,(R Z7323 u95 95),Z2683,Z2683⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3858,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R (R Z4958 u91 91) u109 109),Z1088,Z1088⟩,⟨(R Z2024 u111 111),Z6422,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2875,(R (R Z7677 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨Z310,(R Z4184 u86 86),Z310,Z310⟩,⟨Z1313,(R Z5185 u86 86),Z1313,Z1313⟩,⟨(R u106 Z2187 106),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z548 4),(R Z4481 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1527 96),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7135,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3412⟩,⟨⟨(R u65 Z843 65),(R Z4749 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),(R (R Z5752 u63 63) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2707,(R (R Z7387 u64 64) u128 128),Z2707,Z2707⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3963,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1152,(R (R Z5050 u63 63) u127 127),Z1152,Z1152⟩,⟨Z2053,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2053,Z2053⟩,⟨(R Z2909 u128 128),(R (R Z7726 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4248,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1347,Z5251,Z1347,Z1347⟩,⟨(R Z2236 u111 111),Z6919,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3092⟩,⟨⟨Z599,(R (R Z4617 u63 63) u127 127),Z599,Z599⟩,⟨(R u1 Z1663 1),Z5529,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2583,Z7205,Z2583,Z2583⟩,Z3451⟩,⟨⟨(R Z916 u86 86),(R Z4795 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1903 117),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),(R (R Z7521 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R (R (R (R Z4882 u63 63) u78 78) u109 109) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1961,(R (R Z5865 u63 63) u127 127),Z1961,Z1961⟩,⟨(R u53 Z2759 53),Z7586,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4064 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1207 u32 32),(R (R Z5088 u86 86) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2081,Z6740,Z2081,Z2081⟩,⟨(R u121 Z2938 121),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4312 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1439 96),(R (R (R Z5326 u63 63) u91 91) u127 127),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2280 106),(R Z7018 u46 46),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3204⟩,⟨⟨(R Z677 u46 46),Z4683,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1765,(R (R Z5586 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2659,(R (R Z7261 u46 46) u95 95),Z2659,Z2659⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z4909 u86 86),Z1023,Z1023⟩,⟨Z1977,Z6140,Z1977,Z1977⟩,⟨(R u53 Z2818 53),Z7641,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z250,(R Z4142 u86 86),Z250,Z250⟩,⟨(R u121 Z1279 121),(R Z5143 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2174 106),Z6821,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2974 121),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z514,Z4397,Z514,Z514⟩,⟨(R Z1499 u95 95),(R (R Z5402 u63 63) u127 127),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u47 Z2403 47),(R Z7098 u95 95),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3357⟩,⟨⟨(R (R Z757 u95 95) u111 111),(R (R Z4730 u63 63) u127 127),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨Z1815,(R (R Z5724 u63 63) u127 127),Z1815,Z1815⟩,⟨Z2693,(R Z7344 u95 95),Z2693,Z2693⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3862,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,Z4977,Z1098,Z1098⟩,⟨(R Z2028 u111 111),(R (R Z6490 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2882,(R Z7688 u95 95),Z2882,Z2882⟩⟩,⟨⟨Z321,(R (R (R Z4188 u63 63) u86 86) u127 127),Z321,Z321⟩,⟨Z1320,(R Z5190 u86 86),Z1320,Z1320⟩,⟨(R u47 Z2195 47),(R (R Z6873 u64 64) u128 128),(R u47 Z2195 47),(R u47 Z2195 47)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z561 4),Z4508,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5490 u91 91),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u80 Z2498 80),(R Z7139 u95 95),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3418⟩,⟨⟨Z859,(R (R Z4754 u78 78) u86 86),Z859,Z859⟩,⟨(R u68 Z1854 68),Z5798,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2714,Z7490,Z2714,Z2714⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3982 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1161,(R Z5057 u86 86),Z1161,Z1161⟩,⟨Z2060,(R (R Z6688 u64 64) u128 128),Z2060,Z2060⟩,⟨(R u57 Z2917 57),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R Z4254 u91 91),(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1367,Z5281,Z1367,Z1367⟩,⟨(R Z2240 u111 111),Z6949,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3099 u128 128)⟩,⟨⟨Z615,(R Z4625 u109 109),Z615,Z615⟩,⟨(R u65 Z1700 65),(R (R Z5541 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2605,Z7220,Z2605,Z2605⟩,Z3456⟩,⟨⟨Z940,(R (R (R (R Z4812 u63 63) u78 78) u91 91) u127 127),Z940,Z940⟩,⟨(R Z1919 u109 109),Z5838,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2742 117),(R Z7531 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R Z4889 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1965,Z5869,Z1965,Z1965⟩,⟨(R u53 Z2763 53),(R Z7597 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4119 u63 63) u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1217 96),(R (R Z5100 u86 86) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2102 57),Z6767,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),(R (R Z7807 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4352 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1469,Z5352,Z1469,Z1469⟩,⟨Z2285,(R (R Z7030 u64 64) u128 128),Z2285,Z2285⟩,(R Z3208 u128 128)⟩,⟨⟨Z717,(R (R Z4692 u63 63) u127 127),Z717,Z717⟩,⟨Z1790,(R (R Z5679 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2665,(R (R Z7282 u64 64) u128 128),Z2665,Z2665⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3827,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1044,Z4933,Z1044,Z1044⟩,⟨(R u47 Z1995 47),(R (R Z6289 u64 64) u128 128),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2835 117),(R (R Z7656 u46 46) u95 95),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4160 u86 86) u109 109),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1291,(R (R Z5165 u86 86) u109 109),Z1291,Z1291⟩,⟨(R u106 Z2178 106),(R Z6835 u46 46),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z520,Z4405,Z520,Z520⟩,⟨Z1507,(R (R Z5414 u63 63) u127 127),Z1507,Z1507⟩,⟨(R u47 Z2410 47),(R Z7109 u95 95),(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3376⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4735 u78 78),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u4 Z1825 4),Z5734,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2698,(R (R Z7361 u64 64) u128 128),Z2698,Z2698⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3874,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1102,(R (R Z5011 u63 63) u127 127),Z1102,Z1102⟩,⟨Z2033,(R (R Z6530 u64 64) u128 128),Z2033,Z2033⟩,⟨Z2892,(R Z7698 u95 95),Z2892,Z2892⟩⟩,⟨⟨Z328,Z4206,Z328,Z328⟩,⟨Z1331,(R (R Z5207 u63 63) u127 127),Z1331,Z1331⟩,⟨(R u47 Z2207 47),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3052⟩,⟨⟨(R u68 Z580 68),Z4520,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1570,(R (R (R Z5505 u63 63) u91 91) u127 127),Z1570,Z1570⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7162 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3425⟩,⟨⟨Z885,(R (R Z4764 u78 78) u86 86),Z885,Z885⟩,⟨(R u68 Z1862 68),(R (R Z5813 u63 63) u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2718,Z7501,Z2718,Z2718⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3992 u78 78) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1174,(R Z5069 u86 86),Z1174,Z1174⟩,⟨Z2065,(R (R Z6712 u64 64) u128 128),Z2065,Z2065⟩,⟨(R u57 Z2926 57),(R (R Z7758 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4280,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1398,(R (R Z5297 u63 63) u127 127),Z1398,Z1398⟩,⟨Z2259,(R Z6967 u46 46),Z2259,Z2259⟩,(R Z3104 u128 128)⟩,⟨⟨Z639,(R (R (R Z4646 u63 63) u109 109) u127 127),Z639,Z639⟩,⟨(R Z1734 u42 42),(R Z5564 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2610,(R (R Z7237 u64 64) u128 128),Z2610,Z2610⟩,Z3495⟩,⟨⟨Z956,(R (R (R Z4825 u63 63) u78 78) u127 127),Z956,Z956⟩,⟨(R Z1945 u46 46),(R (R Z5849 u63 63) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2747 117),(R (R Z7556 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4897 u63 63) u78 78) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1969,Z5990,Z1969,Z1969⟩,⟨(R u117 Z2784 117),(R (R Z7617 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z225,(R Z4125 u86 86),Z225,Z225⟩,⟨(R Z1231 u86 86),(R (R Z5107 u86 86) u109 109),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 Z2123 121),(R (R Z6778 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,(R Z7819 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z461,(R (R (R Z4365 u63 63) u91 91) u127 127),Z461,Z461⟩,⟨Z1473,Z5366,Z1473,Z1473⟩,⟨(R u47 Z2310 47),Z7057,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3331⟩,⟨⟨(R u47 Z721 47),(R (R Z4708 u63 63) u127 127),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1797,Z5695,Z1797,Z1797⟩,⟨Z2671,Z7307,Z2671,Z2671⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3832,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z4950,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2010,Z6362,Z2010,Z2010⟩,⟨(R u117 Z2848 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z302,(R Z4170 u86 86),Z302,Z302⟩,⟨Z1305,(R Z5176 u86 86),Z1305,Z1305⟩,⟨(R u106 Z2183 106),Z6843,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R Z543 u91 91),Z4416,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1517,(R (R (R Z5430 u63 63) u91 91) u127 127),Z1517,Z1517⟩,⟨(R u47 Z2419 47),(R Z7124 u46 46),(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3385⟩,⟨⟨Z811,(R Z4740 u78 78),Z811,Z811⟩,⟨(R u4 Z1833 4),Z5743,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2703,(R Z7365 u95 95),Z2703,Z2703⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3878,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1137,(R Z5033 u109 109),Z1137,Z1137⟩,⟨Z2044,Z6552,Z2044,Z2044⟩,⟨Z2904,(R (R Z7711 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z334,Z4237,Z334,Z334⟩,⟨Z1338,(R Z5218 u91 91),Z1338,Z1338⟩,⟨Z2224,(R Z6897 u46 46),Z2224,Z2224⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z587 68),(R (R Z4550 u63 63) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5523,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2560,Z7178,Z2560,Z2560⟩,Z3441⟩,⟨⟨(R Z911 u86 86),(R (R Z4784 u78 78) u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u53 Z1874 53),(R Z5819 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4017 u78 78) u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1179 u95 95),(R Z5076 u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2070,Z6720,Z2070,Z2070⟩,⟨(R u121 Z2930 121),(R Z7769 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4288,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1419 u32 32),(R (R Z5306 u63 63) u127 127),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2270 106),(R Z6978 u46 46),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4656,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u106 Z1743 106),(R (R Z5571 u63 63) u127 127),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2634,(R Z7244 u46 46),Z2634,Z2634⟩,Z3505⟩,⟨⟨(R Z968 u91 91),(R Z4852 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1949 u46 46),Z5855,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2751 117),Z7567,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R (R Z4877 u78 78) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1955,(R (R Z5861 u63 63) u127 127),Z1955,Z1955⟩,⟨(R u53 Z2756 53),Z7578,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z181 1),(R (R (R Z4046 u63 63) u78 78) u127 127),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1186,(R Z5082 u86 86),Z1186,Z1186⟩,⟨Z2077,Z6734,Z2077,Z2077⟩,⟨(R u121 Z2935 121),(R Z7777 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4309 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1435,(R Z5313 u91 91),Z1435,Z1435⟩,⟨Z2276,(R (R Z7005 u46 46) u95 95),Z2276,Z2276⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z669,Z4678,Z669,Z669⟩,⟨(R u106 Z1752 106),(R (R Z5583 u63 63) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2647,(R Z7258 u95 95),Z2647,Z2647⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z4903 u63 63) u78 78) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1974,Z6114,Z1974,Z1974⟩,⟨(R u53 Z2807 53),Z7633,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z243,(R Z4133 u86 86),Z243,Z243⟩,⟨(R u121 Z1268 121),(R (R (R Z5114 u63 63) u86 86) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2167 106),(R (R Z6805 u64 64) u128 128),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2953 57),(R (R Z7836 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4385,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1496 u95 95),(R (R (R Z5396 u63 63) u109 109) u127 127),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2391 106),Z7085,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3352⟩,⟨⟨(R u80 Z732 80),(R (R Z4727 u63 63) u127 127),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨Z1808,(R (R Z5707 u63 63) u127 127),Z1808,Z1808⟩,⟨Z2690,(R (R Z7331 u64 64) u128 128),Z2690,Z2690⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3859,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R (R (R Z4965 u63 63) u91 91) u127 127),Z1090,Z1090⟩,⟨(R Z2025 u111 111),Z6430,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2878,(R (R Z7681 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z315,(R (R (R Z4185 u63 63) u86 86) u127 127),Z315,Z315⟩,⟨Z1315,(R (R (R Z5186 u63 63) u86 86) u127 127),Z1315,Z1315⟩,⟨(R u106 Z2188 106),Z6857,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z554 4),Z4489,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1530 96),(R (R (R Z5480 u63 63) u91 91) u127 127),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2491,(R (R Z7136 u64 64) u128 128),Z2491,Z2491⟩,Z3413⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4750 u63 63) u78 78) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),(R Z5789 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2709,(R (R Z7391 u64 64) u128 128),Z2709,Z2709⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3970 u63 63) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1155,(R (R Z5053 u63 63) u127 127),Z1155,Z1155⟩,⟨Z2057,(R (R Z6628 u64 64) u128 128),Z2057,Z2057⟩,⟨(R Z2910 u128 128),(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4249 u63 63) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1349,(R (R Z5257 u63 63) u127 127),Z1349,Z1349⟩,⟨(R Z2237 u111 111),(R Z6923 u95 95),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3093⟩,⟨⟨Z602,(R (R Z4618 u63 63) u127 127),Z602,Z602⟩,⟨(R u65 Z1689 65),(R (R Z5531 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R Z7206 u95 95),Z2585,Z2585⟩,Z3452⟩,⟨⟨Z917,(R (R (R Z4798 u63 63) u78 78) u127 127),Z917,Z917⟩,⟨(R u117 Z1907 117),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2739 117),(R Z7522 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R Z4885 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1962,Z5866,Z1962,Z1962⟩,⟨(R u53 Z2760 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4116,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1208 u32 32),(R (R Z5093 u86 86) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2082,Z6746,Z2082,Z2082⟩,⟨(R u121 Z2939 121),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4314 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1444 u91 91),Z5334,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u106 Z2281 106),(R (R Z7021 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4688,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1782,Z5657,Z1782,Z1782⟩,⟨Z2660,(R (R (R Z7264 u64 64) u95 95) u128 128),Z2660,Z2660⟩,Z3536⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3809,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4913 u86 86) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u47 Z1982 47),(R (R Z6168 u64 64) u128 128),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2819 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z251,(R Z4155 u86 86),Z251,Z251⟩,⟨(R u121 Z1280 121),(R Z5144 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2175 106),(R Z6825 u46 46),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7848 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z515,Z4398,Z515,Z515⟩,⟨Z1500,Z5406,Z1500,Z1500⟩,⟨(R u47 Z2405 47),(R (R Z7106 u64 64) u128 128),(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3359⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R (R Z4732 u63 63) u127 127),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1816,(R Z5728 u109 109),Z1816,Z1816⟩,⟨Z2694,(R Z7349 u46 46),Z2694,Z2694⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3866,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1099,(R (R Z4978 u63 63) u127 127),Z1099,Z1099⟩,⟨(R Z2029 u111 111),(R (R Z6492 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2883 u64 64),Z7695,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z322,(R Z4194 u91 91),Z322,Z322⟩,⟨Z1322,(R (R (R Z5191 u63 63) u86 86) u127 127),Z1322,Z1322⟩,⟨(R u47 Z2196 47),(R Z6874 u46 46),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z566 4),(R (R Z4509 u63 63) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1564,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1564,Z1564⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z7141 u46 46) u95 95),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3420⟩,⟨⟨Z864,(R (R Z4759 u78 78) u86 86),Z864,Z864⟩,⟨(R u68 Z1857 68),(R (R Z5801 u63 63) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,Z7491,Z2715,Z2715⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3984 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1162,(R (R Z5058 u86 86) u91 91),Z1162,Z1162⟩,⟨Z2061,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2061,Z2061⟩,⟨(R u57 Z2918 57),(R (R Z7747 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4257,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1394,(R (R Z5284 u63 63) u127 127),Z1394,Z1394⟩,⟨(R Z2241 u111 111),(R Z6950 u95 95),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3100 u128 128)⟩,⟨⟨Z620,(R Z4633 u109 109),Z620,Z620⟩,⟨Z1706,(R (R Z5558 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2607,Z7221,Z2607,Z2607⟩,Z3458⟩,⟨⟨Z941,(R (R Z4818 u78 78) u109 109),Z941,Z941⟩,⟨Z1924,Z5839,Z1924,Z1924⟩,⟨(R u117 Z2743 117),(R Z7532 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R Z4891 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1966,(R (R Z5870 u63 63) u127 127),Z1966,Z1966⟩,⟨(R u117 Z2780 117),(R Z7599 u95 95),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4120 u63 63) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1218,(R (R (R (R Z5101 u63 63) u86 86) u91 91) u127 127),Z1218,Z1218⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6768,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2943 121),(R (R Z7811 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4354 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1470,Z5356,Z1470,Z1470⟩,⟨Z2287,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2287,Z2287⟩,Z3209⟩,⟨⟨(R u47 Z718 47),Z4694,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1793,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1793,Z1793⟩,⟨Z2666,(R (R Z7286 u64 64) u128 128),Z2666,Z2666⟩,Z3545⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3828,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),Z4935,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2004,(R (R Z6292 u64 64) u128 128),Z2004,Z2004⟩,⟨(R u117 Z2836 117),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4164 u86 86),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1299,(R (R Z5167 u86 86) u109 109),Z1299,Z1299⟩,⟨(R u106 Z2180 106),(R (R Z6838 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 Z2979 121)⟩,⟨⟨Z532,Z4406,Z532,Z532⟩,⟨Z1508,(R (R Z5416 u63 63) u127 127),Z1508,Z1508⟩,⟨(R u47 Z2412 47),(R Z7114 u46 46),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3378⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R (R Z4736 u78 78) u91 91),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨(R u4 Z1827 4),(R (R Z5737 u63 63) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2699,(R Z7362 u95 95),Z2699,Z2699⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3875,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1129,Z5025,Z1129,Z1129⟩,⟨Z2038,(R (R Z6532 u64 64) u128 128),Z2038,Z2038⟩,⟨Z2895,(R Z7699 u95 95),Z2895,Z2895⟩⟩,⟨⟨Z329,Z4220,Z329,Z329⟩,⟨Z1335,(R Z5210 u91 91),Z1335,Z1335⟩,⟨Z2217,(R (R Z6883 u64 64) u128 128),Z2217,Z2217⟩,Z3072⟩,⟨⟨(R u68 Z581 68),(R Z4521 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1574 u32 32),(R (R (R Z5507 u63 63) u91 91) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7166 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3427⟩,⟨⟨Z894,(R (R (R (R Z4767 u63 63) u78 78) u86 86) u127 127),Z894,Z894⟩,⟨(R u68 Z1863 68),(R (R Z5815 u63 63) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),Z7502,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3993 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1176 u95 95),(R (R (R Z5072 u63 63) u86 86) u127 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2066,Z6715,Z2066,Z2066⟩,⟨(R u57 Z2927 57),(R (R Z7762 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4281 u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1409,Z5299,Z1409,Z1409⟩,⟨(R Z2264 u42 42),(R (R Z6970 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1738 u42 42),(R (R (R Z5565 u63 63) u109 109) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2611,Z7238,Z2611,Z2611⟩,Z3498⟩,⟨⟨(R Z964 u91 91),(R Z4838 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1946 u46 46),(R (R Z5851 u63 63) u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2748 117),(R (R Z7560 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R Z4898 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1970,(R Z6013 u46 46),Z1970,Z1970⟩,⟨(R u117 Z2785 117),(R Z7619 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z228,(R Z4126 u86 86),Z228,Z228⟩,⟨Z1235,(R Z5108 u86 86),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6793,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),(R (R Z7822 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4366 u63 63) u91 91) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1478,Z5369,Z1478,Z1478⟩,⟨(R Z2320 u46 46),Z7066,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3337⟩,⟨⟨Z722,(R (R Z4717 u63 63) u127 127),Z722,Z722⟩,⟨Z1799,(R (R Z5697 u63 63) u127 127),Z1799,Z1799⟩,⟨Z2672,Z7310,Z2672,Z2672⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3833,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4951 u63 63) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2013,(R (R Z6398 u64 64) u128 128),Z2013,Z2013⟩,⟨(R Z2857 u127 127),(R (R Z7672 u64 64) u128 128),(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨Z303,(R Z4177 u86 86),Z303,Z303⟩,⟨Z1309,(R (R (R Z5177 u63 63) u86 86) u127 127),Z1309,Z1309⟩,⟨(R u106 Z2184 106),(R Z6844 u46 46),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z2999⟩,⟨⟨(R Z544 u91 91),(R (R Z4417 u63 63) u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1518,(R (R Z5446 u91 91) u109 109),Z1518,Z1518⟩,⟨(R (R u47 Z2426 47) u63 63),Z7126,(R (R u47 Z2426 47) u63 63),(R (R u47 Z2426 47) u63 63)⟩,Z3386⟩,⟨⟨(R u1 Z814 1),(R Z4744 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),Z5748,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2704,(R (R Z7366 u46 46) u95 95),Z2704,Z2704⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3879,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1138,(R (R (R Z5035 u63 63) u109 109) u127 127),Z1138,Z1138⟩,⟨Z2046,(R (R Z6566 u64 64) u128 128),Z2046,Z2046⟩,⟨(R Z2906 u128 128),(R Z7719 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z4238,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1339,(R (R (R Z5221 u63 63) u91 91) u127 127),Z1339,Z1339⟩,⟨Z2225,(R (R Z6900 u64 64) u128 128),Z2225,Z2225⟩,Z3086⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R (R Z4552 u63 63) u127 127),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5524 u109 109),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2576,(R Z7179 u95 95),Z2576,Z2576⟩,Z3443⟩,⟨⟨(R Z913 u86 86),(R Z4785 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1879 53),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),(R Z7513 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4025 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1180 u95 95),(R Z5077 u86 86),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2071,Z6721,Z2071,Z2071⟩,⟨(R u121 Z2931 121),(R Z7770 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z387,Z4291,Z387,Z387⟩,⟨(R Z1420 u32 32),Z5308,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2271 106),(R (R Z6981 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4670 u63 63) u127 127),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1744,Z5575,Z1744,Z1744⟩,⟨Z2635,(R (R Z7247 u64 64) u128 128),Z2635,Z2635⟩,Z3506⟩,⟨⟨(R Z969 u91 91),(R Z4855 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1950 u46 46),(R (R Z5856 u63 63) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2752 117),Z7568,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31795 ok31795)
