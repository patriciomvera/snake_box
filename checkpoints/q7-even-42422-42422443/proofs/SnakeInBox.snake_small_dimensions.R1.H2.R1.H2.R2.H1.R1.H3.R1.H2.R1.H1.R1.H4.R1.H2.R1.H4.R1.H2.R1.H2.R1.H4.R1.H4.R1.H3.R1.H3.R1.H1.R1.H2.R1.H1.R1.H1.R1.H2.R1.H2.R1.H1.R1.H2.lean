import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s36637 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359055) (lf 7969687075554907602964) (lf 90117)) (node (lf 90673421238059478307651596) (lf 125351037140997) (lf 8560172059089269456956) (lf 90673421238059478307651596)) (node (lf 122609439694991) (lf 1135002771931168814) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941613) (lf 10335576090) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3252619) (lf 6936723451720333836310) (lf 13624254603)) (node (lf 103915996995733) (lf 15033172012) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419557713788998) (lf 1008918473160097850) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974947) (lf 15235219512) (lf 974947) (lf 974947))) (node (node (lf 5704687637) (lf 17046741118) (lf 91270202834976) (lf 5704687637)) (node (lf 17114325167) (lf 15435874388) (lf 17114325167) (lf 17114325167)) (node (lf 140202699579599) (lf 1135020364117213262) (lf 140202699579599) (lf 140202699579599)) (node (lf 13872496542763149099064) (lf 990874390789013516) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2885984291) (lf 1035926879268028468) (lf 127554355527716) (lf 2885984291)) (node (lf 14564270279) (lf 963882476215304236) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394278) (lf 1022407284762116108) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277077) (lf 1044956069225103372) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3490135) (lf 990882087907393556) (lf 1597587)) (node (lf 97318524477583) (lf 139647037456468) (lf 990910678028714046) (lf 97318524477583)) (node (lf 62128917192781) (lf 963869282075623476) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484301) (lf 15235022880) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171471) (lf 3383707) (lf 114359276273686) (lf 1171471)) (node (lf 4228325415) (lf 131953073193006) (lf 4228325415) (lf 4228325415)) (node (lf 135804653068439) (lf 125351037141050) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056419) (lf 15235317828) (lf 2056419) (lf 2056419))) (node (node (lf 3825410071) (lf 125351036813317) (lf 104464342564896) (lf 3825410071)) (node (lf 103366442483872) (lf 138553498501216) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025179297) (lf 1135032458745249876) (lf 123710025179297) (lf 123710025179297)) (node (lf 2072701) (lf 7674566187574735667212) (lf 2072701) (lf 2072701))) (node (node (lf 1026919682161262724) (lf 8926167098) (lf 8560145025396877279270) (lf 1026919682161262724)) (node (lf 13893197963) (lf 1080981565829988396) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 1022413881966198798) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375405) (lf 6493974567954688507918) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1171591) (lf 3514795) (lf 101165002326036) (lf 1171591)) (node (lf 62125695672361) (lf 1117018059967332359) (lf 14765555780) (lf 62125695672361)) (node (lf 132506252353741) (lf 1008905279020630068) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 1022421580158320678) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 12080021509) (lf 91269800181786) (lf 2214731789)) (node (lf 12416622745) (lf 13825065018) (lf 12416622745) (lf 12416622745)) (node (lf 103971162662587912732344344) (lf 1135032458745249850) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564533) (lf 15235481688) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563942553) (lf 95666437570606) (lf 127554087092256) (lf 14563942553)) (node (lf 8412634141899923931268) (lf 139654889193596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811043) (lf 8855473100950141190230) (lf 811043) (lf 811043)) (node (lf 1720444884563640382) (lf 7010555458514021908492) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3825541157) (lf 139646903238714) (lf 103365904662576) (lf 3825541157)) (node (lf 121509793849485) (lf 1144052852273938476) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052579048063176) (lf 1022425976996937748) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375413) (lf 8560081961807954444302) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253509) (lf 3391851) (lf 122060555845652) (lf 1253509)) (node (lf 12148170915) (lf 1144046255204073477) (lf 14899871824) (lf 12148170915)) (node (lf 14430134467) (lf 9150611980239078457396) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074417) (lf 1022425978875985968) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7674638256168252850316) (lf 14362402902) (lf 104463939911706) (lf 7674638256168252850316)) (node (lf 4094124085) (lf 131955086458956) (lf 4094124085) (lf 4094124085)) (node (lf 1117015867454455960) (lf 1144026463994544204) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 7986798679) (lf 5903624713299868942348) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093861901) (lf 1144009971924451374) (lf 101166076067876) (lf 4093861901)) (node (lf 8486466154191170060422) (lf 1026919677798285356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 9372026978707803340900) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3514795) (lf 103363488743436) (lf 3514795) (lf 3514795))) (node (node (lf 3154485291) (lf 1144026464464650316) (lf 7969840217733447778360) (lf 3154485291)) (node (lf 1695823) (lf 1080959575597203502) (lf 1695823) (lf 1695823)) (node (lf 13355938164704931299370) (lf 1022425977131155478) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3473723) (lf 8560181040999756775438) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 84672327663636) (lf 1138821)) (node (lf 26941189349415) (lf 126452763508820) (lf 108864268189756) (lf 26941189349415)) (node (lf 8781650092566125297862) (lf 9371954891426951331886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194605) (lf 1022408385615937568) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476885643) (lf 3449251) (lf 6936804516513626652694) (lf 11476885643)) (node (lf 134702591025317) (lf 16643981356) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110882003) (lf 1135019264605519930) (lf 122610110882003) (lf 122610110882003)) (node (lf 811059) (lf 1022425979681292348) (lf 811059) (lf 811059))) (node (node (lf 810731505810817156) (lf 95666571690028) (lf 96767761055776) (lf 810731505810817156)) (node (lf 12819341473) (lf 17046683732) (lf 12819341473) (lf 12819341473)) (node (lf 139653010940110) (lf 9371972923417646891086) (lf 139653010940110) (lf 139653010940110)) (node (lf 136905641238745) (lf 6789095450437302304780) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11476983971) (lf 1116991671687872517) (lf 96768163708966) (lf 11476983971)) (node (lf 15638012101) (lf 1144026463994478636) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243941) (lf 1130511268005314572) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227927) (lf 6124985643284297842702) (lf 3227927) (lf 3227927)))) (node (node (node (lf 172037) (lf 3277145) (lf 7010510426915794632724) (lf 172037)) (node (lf 96218744414351) (lf 1135024762902249558) (lf 14899724350) (lf 96218744414351)) (node (lf 101553901350691461298454544) (lf 1135006070465839156) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211023) (lf 1022420480512458788) (lf 7584211023) (lf 7584211023))) (node (node (lf 113811198713999) (lf 3506559) (lf 127553416003606) (lf 113811198713999)) (node (lf 4228177943) (lf 12080070708) (lf 4228177943) (lf 4228177943)) (node (lf 9076770979996205891734) (lf 139646433132602) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859763) (lf 15235334214) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 131950321729580) (lf 107762877497376) (lf 5972893717)) (node (lf 13624713411) (lf 136354743648356) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 1135033558256894036) (lf 123709890896033) (lf 123709890896033)) (node (lf 208915598770236) (lf 87970325725196) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 127005338427555) (lf 125353251864634) (lf 114360350015526) (lf 127005338427555)) (node (lf 44535388872717) (lf 1035953265466703916) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835916005) (lf 124809334865934) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506477) (lf 7010501416418004992014) (lf 3506477) (lf 3506477)))) (node (node (node (lf 139269) (lf 3457381) (lf 8560136008302017871892) (lf 139269)) (node (lf 11879702697) (lf 1144039658604183652) (lf 990910678565584966) (lf 11879702697)) (node (lf 132506252353681) (lf 1116991671688134708) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718383) (lf 936839988602601510) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436088337) (lf 1089594) (lf 999895884634652698) (lf 5436088337)) (node (lf 16711622809) (lf 15301640250) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509769) (lf 1135043453861691450) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712114357) (lf 2056412) (lf 16712114357) (lf 16712114357))) (node (node (lf 3959644171) (lf 95666437783598) (lf 8560036937906308562980) (lf 3959644171)) (node (lf 1630279) (lf 95663149137964) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 9372081014206750490710) (lf 1859747) (lf 1859747)) (node (lf 140204310388959) (lf 999895883695128588) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7046897705) (lf 112155823800325) (lf 7674728336952530599984) (lf 7046897705)) (node (lf 130306960662733) (lf 810743596075876398) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052579047833768) (lf 124809334915092) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506485) (lf 101164599672846) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1384593) (lf 3285391) (lf 6125012669280108625942) (lf 1384593)) (node (lf 31339638579237) (lf 1135043454599921784) (lf 14899937368) (lf 31339638579237)) (node (lf 48933972369429) (lf 9150620987438333214772) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057660081) (lf 124809335144496) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 15435874309) (lf 122060555894810) (lf 10134659219)) (node (lf 8389107771) (lf 13825114190) (lf 8389107771) (lf 8389107771)) (node (lf 23220273178) (lf 8855464088253328293964) (lf 23220273178) (lf 23220273178)) (node (lf 16712130791) (lf 6936642381429482881036) (lf 16712130791) (lf 16712130791))) (node (node (lf 4093812749) (lf 98965106671668) (lf 999902482375606308) (lf 4093812749)) (node (lf 4899528773) (lf 1144013269854748716) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 9298240003512342544486) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 8560145011103226118156) (lf 3211529) (lf 3211529))) (node (node (lf 11745452195) (lf 963883579015348302) (lf 104465953177656) (lf 11745452195)) (node (lf 100949364581849158054887438) (lf 9298077843139431333934) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941707) (lf 15234940950) (lf 1941707) (lf 1941707)) (node (lf 3547567) (lf 14765113358) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 7969714097152671875092) (lf 1138823)) (node (lf 34637904994319) (lf 131950455947348) (lf 999917877149237308) (lf 34637904994319)) (node (lf 8781650092566125265038) (lf 9298194936729743179822) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389501005) (lf 1022421579755667488) (lf 8389501005) (lf 8389501005))) (node (node (lf 5167521805) (lf 3375485) (lf 7969840199041750106134) (lf 5167521805)) (node (lf 9002857885867424759972) (lf 11677417518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653084887) (lf 1008919572671742010) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056437) (lf 138003474776124) (lf 2056437) (lf 2056437))) (node (node (lf 10256777027746147745798) (lf 8925954092) (lf 101165807632416) (lf 10256777027746147745798)) (node (lf 12685090993) (lf 131955757547606) (lf 12685090993) (lf 12685090993)) (node (lf 53332287299617) (lf 9372081009808703979598) (lf 53332287299617) (lf 53332287299617)) (node (lf 1121531563521933528) (lf 990876589812301836) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1351717) (lf 1135006071204577332) (lf 101166210285606) (lf 1351717)) (node (lf 1663051) (lf 123151745450028) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 1022435872064864268) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490077) (lf 8559955861018387841038) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1220741) (lf 3473755) (lf 7674638249566820237332) (lf 1220741)) (node (lf 8781505959783715651750) (lf 1080987064797626464) (lf 108864805060676) (lf 8781505959783715651750)) (node (lf 114912858316945) (lf 8265060178308352278580) (lf 114912858316945) (lf 114912858316945)) (node (lf 7449927727) (lf 1022424878559035428) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 9060384773) (lf 7969714100451206758426) (lf 7600842263877932630150)) (node (lf 1515577) (lf 117659824472116) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 1135024762163740730) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389599349) (lf 124809469624400) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893333) (lf 138547391594540) (lf 7969930276531855818784) (lf 10268893333)) (node (lf 1613893) (lf 136354877866086) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764448) (lf 1144046255204073556) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104127525053) (lf 90169349013516) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1035923583082487942) (lf 131948912001029) (lf 14899527718) (lf 1035923583082487942)) (node (lf 100344827885064449117683724) (lf 1080990361923141676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835915945) (lf 1022405086275698708) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440943) (lf 90169483231246) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598033) (lf 3408231) (lf 999903580813508628) (lf 598033)) (node (lf 16174686377) (lf 1117019160351539302) (lf 1044957172629045318) (lf 16174686377)) (node (lf 8855446076609906966672) (lf 8486466143189543338036) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856716849) (lf 11140882470) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456911) (lf 13825515598) (lf 999900282681229338) (lf 11879456911)) (node (lf 34638576115739) (lf 16912449594) (lf 34638576115739) (lf 34638576115739)) (node (lf 136903762043033) (lf 8412643151291691417676) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023543) (lf 16846225512) (lf 2023543) (lf 2023543))) (node (node (lf 1269906) (lf 1035923580733145134) (lf 7674638258362913259556) (lf 1269906)) (node (lf 98531217821732469624815622) (lf 1116988373152940076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280612) (lf 9371981940512506298464) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1148555360443678910) (lf 7969822179145682452492) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15637749927) (lf 1026932874152804428) (lf 990906279042613296) (lf 15637749927)) (node (lf 130305886822541) (lf 9297969756748374245422) (lf 130305886822541) (lf 130305886822541)) (node (lf 893003) (lf 16845537300) (lf 893003) (lf 893003)) (node (lf 3473719) (lf 990896381156114446) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646761) (lf 3457393) (lf 6125039690877872898070) (lf 1646761)) (node (lf 33538661720085) (lf 1144052852877934716) (lf 15571075176) (lf 33538661720085)) (node (lf 12544182333624451366932) (lf 9298239976024551850036) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8892402629997261095088) (lf 1022420481854636088) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403111059) (lf 16107217008) (lf 14899429402) (lf 10403111059)) (node (lf 8389107757) (lf 126457662455886) (lf 8389107757) (lf 8389107757)) (node (lf 15034196172) (lf 8855473095452583051340) (lf 15034196172) (lf 15034196172)) (node (lf 16577781975) (lf 990873291277369356) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279055281669701644) (lf 927840488210939956) (lf 999903581887250468) (lf 1279055281669701644)) (node (lf 5436416069) (lf 117653516009516) (lf 5436416069) (lf 5436416069)) (node (lf 108203214755541699262988326) (lf 9372081023002843512934) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3326217) (lf 107761535320076) (lf 3326217) (lf 3326217))) (node (node (lf 24741897609229) (lf 1135020364721520718) (lf 14899675192) (lf 24741897609229)) (node (lf 122609573945547) (lf 8486430111093989425198) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958091) (lf 1022418280818081818) (lf 1958091) (lf 1958091)) (node (lf 3162439) (lf 5903633724897170210836) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 6936714443421567451156) (lf 1204363)) (node (lf 97318524510375) (lf 138547391594580) (lf 14899707964) (lf 97318524510375)) (node (lf 62127843434573) (lf 9372080992216517935150) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980517101) (lf 1022435873407041568) (lf 16980517101) (lf 16980517101))) (node (node (lf 79174300680324) (lf 3473789) (lf 104463671476246) (lf 79174300680324)) (node (lf 9002857885867424645268) (lf 117659421818926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976631495) (lf 1135020364117164090) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056439) (lf 16845865020) (lf 2056439) (lf 2056439))) (node (node (lf 117657878806662) (lf 113254932512773) (lf 7231979448788838760480) (lf 117657878806662)) (node (lf 104466222612656) (lf 125359358771296) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025212121) (lf 1144037459110920276) (lf 123710025212121) (lf 123710025212121)) (node (lf 1121531562716496056) (lf 6493974566855176880140) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88255274378863047984037892) (lf 1144013270459334708) (lf 990895283255083046) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 138546787287084) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738601) (lf 15234859020) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277089) (lf 82472901722126) (lf 3277089) (lf 3277089)))) (node (node (node (lf 122887) (lf 3375457) (lf 7010591491709087449108) (lf 122887)) (node (lf 8781505959233624260750) (lf 1080989263820882020) (lf 8560226106682844512324) (lf 8781505959233624260750)) (node (lf 123709085573265) (lf 927840484922605620) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194343) (lf 16845668388) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 1105964) (lf 6936714446720102334490) (lf 1140973581)) (node (lf 8120639529) (lf 136351522422836) (lf 8120639529) (lf 8120639529)) (node (lf 66526963769429) (lf 1117015860944044090) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566565) (lf 16846028880) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780629) (lf 139646432804871) (lf 122060555943968) (lf 10805780629)) (node (lf 97926681079912863791333380) (lf 138554572243056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 8486529212276024311894) (lf 1859683) (lf 1859683)) (node (lf 1139548160517701820) (lf 7674593209172499939340) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3288670247) (lf 136348502523962) (lf 7010609521500759752752) (lf 3288670247)) (node (lf 121510062301387) (lf 1135039055815114796) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835899593) (lf 1022418280415428628) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211569) (lf 8560036925811680657422) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1253511) (lf 3178857) (lf 107762072190996) (lf 1253511)) (node (lf 434227) (lf 1144040758115811430) (lf 118761215164496) (lf 434227)) (node (lf 5839167571) (lf 9371909858729212428340) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992432) (lf 1022420481317765168) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940557) (lf 1106004) (lf 999902481704517658) (lf 14026940557)) (node (lf 11584825526706189451290) (lf 117661435084876) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1008925627905540248) (lf 963882476215369804) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 991351) (lf 7010402336126691033100) (lf 991351) (lf 991351))) (node (node (lf 2214813709) (lf 1135002772535476270) (lf 6936804524210208047140) (lf 2214813709)) (node (lf 127008023044291) (lf 918833285130780716) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307766132901) (lf 9150621013826612281444) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162371) (lf 7010609501709550452748) (lf 3162371) (lf 3162371))) (node (node (lf 12416589993) (lf 1117004865827602437) (lf 14765391920) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 95663149236270) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909355) (lf 1022413882503069718) (lf 909355) (lf 909355)) (node (lf 3277113) (lf 7674728318260832927758) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1812062219) (lf 3424627) (lf 999887088273063958) (lf 1812062219)) (node (lf 93091568025196665124454420) (lf 13690830892) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486509076) (lf 9372080995515052818484) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974965) (lf 124809335210040) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 16912449541) (lf 999889287967440928) (lf 14161240211)) (node (lf 4228341807) (lf 139651802185806) (lf 4228341807) (lf 4228341807)) (node (lf 138553499295948) (lf 9372062994310682837068) (lf 138553499295948) (lf 138553499295948)) (node (lf 13872496543863466164312) (lf 5682272791614206427148) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15100813465) (lf 1026919677798285317) (lf 107763145932836) (lf 15100813465)) (node (lf 7047094345) (lf 136347495383084) (lf 7047094345) (lf 7047094345)) (node (lf 128108608413863) (lf 1022398488668962828) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244303) (lf 999913475881435148) (lf 3244303) (lf 3244303))) (node (node (lf 33538124849165) (lf 1144027563506122759) (lf 999903583497863228) (lf 33538124849165)) (node (lf 114912858267791) (lf 963865983540953134) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056395) (lf 1022435873004388378) (lf 2056395) (lf 2056395)) (node (lf 3375437) (lf 5903651739295679725588) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90119) (lf 3408207) (lf 990876590349172756) (lf 90119)) (node (lf 90673421238057828838834188) (lf 125353251864660) (lf 107764756545596) (lf 90673421238057828838834188)) (node (lf 131406606491847) (lf 1144009971320127534) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584194661) (lf 15234973722) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403045515) (lf 3375481) (lf 990883187553255446) (lf 10403045515)) (node (lf 103916265447589) (lf 15301640236) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713788950) (lf 1026932871938015290) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974931) (lf 16845832248) (lf 974931) (lf 974931))) (node (node (lf 83418980840614172431630340) (lf 17046683655) (lf 7674638256163890004000) (lf 83418980840614172431630340)) (node (lf 17047216302) (lf 16107044948) (lf 17047216302) (lf 17047216302)) (node (lf 1144037465621446862) (lf 1144027563506171982) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 136905775456473) (lf 999881590043754508) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11208532131) (lf 1035926879402246196) (lf 6789194543922755797030) (lf 11208532131)) (node (lf 15638012103) (lf 1026932871938015276) (lf 15638012103) (lf 15638012103)) (node (lf 9076843046387410583718) (lf 1022408384273760268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326229) (lf 14765096972) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597603) (lf 3178841) (lf 90169885884436) (lf 1597603)) (node (lf 105015240155279) (lf 1026938369496236039) (lf 118760007204926) (lf 105015240155279)) (node (lf 62128917192777) (lf 1008905279020417076) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 16845635616) (lf 1957999) (lf 1957999))) (node (node (lf 43433863553039) (lf 3408255) (lf 118757322850326) (lf 43433863553039)) (node (lf 4228325399) (lf 136351119769646) (lf 4228325399) (lf 4228325399)) (node (lf 9076798002144061571270) (lf 131948912214074) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056403) (lf 16845930564) (lf 2056403) (lf 2056403))) (node (node (lf 5972893719) (lf 125353251864620) (lf 7674728328156437577760) (lf 5972893719)) (node (lf 1597507) (lf 139653010145376) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 1144039658134208596) (lf 123710025113761) (lf 123710025113761)) (node (lf 208915598835820) (lf 7969714092754625363980) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1026919682362613892) (lf 117656670355514) (lf 104464745218086) (lf 1026919682362613892)) (node (lf 927853687049044106) (lf 1144031961552699436) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 108807751488355205487591464) (lf 1022420479036063758) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391789) (lf 7674566188674247294990) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3375461) (lf 7010609506107596963860) (lf 1237127)) (node (lf 11215841098488869093392) (lf 1135032459349426276) (lf 127556503011396) (lf 11215841098488869093392)) (node (lf 123709085556881) (lf 1026919677798547508) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911055) (lf 1130507971215212582) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 12080685108) (lf 7010555466210603302938) (lf 3288473613)) (node (lf 16711622837) (lf 688186) (lf 16711622837) (lf 16711622837)) (node (lf 103972048106303450790821912) (lf 1144039658134208570) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7852433461) (lf 16846094424) (lf 7852433461) (lf 7852433461))) (node (node (lf 14564139161) (lf 918829990421299246) (lf 6936723459416915230756) (lf 14564139161)) (node (lf 1026930679425286276) (lf 810743593928343596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876195) (lf 9298194958719975735382) (lf 1876195) (lf 1876195)) (node (lf 210015244697662) (lf 7231916387398939181068) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 7046766629) (lf 139647037456442) (lf 990896383437815856) (lf 7046766629)) (node (lf 121510062301381) (lf 810743594331045934) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063144) (lf 1022431474555158548) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391797) (lf 96766553096206) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1384581) (lf 3457387) (lf 14765162516) (lf 1384581)) (node (lf 12148170899) (lf 1144046255673950320) (lf 127557308317776) (lf 12148170899)) (node (lf 14430134419) (lf 9298185932829023305780) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 936845486160740400) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 15301640197) (lf 108861986488346) (lf 1543675923)) (node (lf 68723570860085) (lf 136353133035596) (lf 68723570860085) (lf 68723570860085)) (node (lf 5570650139) (lf 8486466156383682871372) (lf 5570650139) (lf 5570650139)) (node (lf 974951) (lf 6051198665889813790732) (lf 974951) (lf 974951))) (node (node (lf 2214764557) (lf 98959939239941) (lf 7010609514903689986084) (lf 2214764557)) (node (lf 8486466157489772093574) (lf 1035926877187244076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8707908163813707907236) (lf 9298276031209849946212) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3547567) (lf 7231979437793722482700) (lf 3547567) (lf 3547567))) (node (node (lf 3959791659) (lf 1144026464598868044) (lf 990895284463042616) (lf 3959791659)) (node (lf 44535523106831) (lf 1135002771930955822) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 124809334931478) (lf 1958125) (lf 1958125)) (node (lf 3506491) (lf 108861181181966) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 6789122476433113088020) (lf 1204357)) (node (lf 26941189349391) (lf 126452897726548) (lf 999913479102660668) (lf 26941189349391)) (node (lf 8191291231262545068174) (lf 9298185929530488422446) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501029) (lf 1022413883174158368) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624369291) (lf 3473785) (lf 990893083158052886) (lf 13624369291)) (node (lf 103915996881045) (lf 16912449580) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 1144026463994478650) (lf 119311441748167) (lf 119311441748167)) (node (lf 679987) (lf 1022431477239513148) (lf 679987) (lf 679987))) (node (node (lf 98966046916740) (lf 98964972404780) (lf 7969822190140798730272) (lf 98966046916740)) (node (lf 12819308721) (lf 123159664394326) (lf 12819308721) (lf 12819308721)) (node (lf 1144037465621446862) (lf 9371981930616901648462) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 136905641238713) (lf 6936669403027247153164) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013854883) (lf 1116991672560844852) (lf 6936804525309719674918) (lf 12013854883)) (node (lf 14564335817) (lf 113255335444524) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755045) (lf 1022425976460066828) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277079) (lf 7010429358823966933006) (lf 3277079) (lf 3277079)))) (node (node (node (lf 303109) (lf 3359067) (lf 7305658332095684329492) (lf 303109)) (node (lf 105015105872015) (lf 1144031962022789206) (lf 127556100358206) (lf 105015105872015)) (node (lf 101553901350691461164236816) (lf 1144013269854797876) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584210991) (lf 1130506871569350692) (lf 7584210991) (lf 7584210991))) (node (node (lf 113811198697611) (lf 3539327) (lf 6789122479731647971354) (lf 113811198697611)) (node (lf 11437512784544570687526) (lf 112162266251316) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 9076798002144061472918) (lf 1026938369496236090) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1728691) (lf 16845946950) (lf 1728691) (lf 1728691))) (node (node (lf 3825475609) (lf 136347495268357) (lf 7674737335355692335136) (lf 3825475609)) (node (lf 14161584323) (lf 138553766936676) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 1144040757645852756) (lf 123709622460577) (lf 123709622460577)) (node (lf 1711436585663037500) (lf 6936714439023520940044) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 783718705347707014) (lf 125353386082362) (lf 8560262118987189125158) (lf 783718705347707014)) (node (lf 59928551661581) (lf 1080989262411497516) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803303) (lf 15234875406) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522861) (lf 7305649321597894688782) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335877) (lf 3506533) (lf 103364025614356) (lf 335877)) (node (lf 11879702673) (lf 1144039658134208519) (lf 999917877820325958) (lf 11879702673)) (node (lf 8855446076609906966728) (lf 1135006070466052148) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040714415) (lf 1022435873809694758) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436219409) (lf 1105978) (lf 96767358402586) (lf 5436219409)) (node (lf 1116994424494424216) (lf 15435874362) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930391) (lf 1144050653250650170) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980549861) (lf 1859806) (lf 16980549861) (lf 16980549861))) (node (node (lf 483355) (lf 95666572001326) (lf 91270471270436) (lf 483355)) (node (lf 56630151028807) (lf 963865983540641836) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 8486529217773582450784) (lf 1876069) (lf 1876069)) (node (lf 140204310257855) (lf 96766418878476) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11342766245) (lf 112159112200268) (lf 990899681972748336) (lf 11342766245)) (node (lf 121510062301325) (lf 8264952088618760306734) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052578913616040) (lf 1044959918052671508) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522869) (lf 990895281644470286) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646737) (lf 3375473) (lf 7010456384819777716246) (lf 1646737)) (node (lf 33538930286629) (lf 1144050653720461432) (lf 127557845188696) (lf 33538930286629)) (node (lf 46734814781461) (lf 9298194940028278063156) (lf 46734814781461) (lf 46734814781461)) (node (lf 132506789224625) (lf 1044959919931719728) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403094675) (lf 15435874311) (lf 1044956070164627482) (lf 10403094675)) (node (lf 4094074925) (lf 117661569302606) (lf 4094074925) (lf 4094074925)) (node (lf 190221015138330) (lf 9150611993433217990732) (lf 190221015138330) (lf 190221015138330)) (node (lf 16712130775) (lf 7231790286609372577804) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279039888104259596) (lf 918833285130780677) (lf 103365099356196) (lf 1279039888104259596)) (node (lf 5436416071) (lf 112155286781996) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 9372026979807314968678) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227913) (lf 104463000387596) (lf 3227913) (lf 3227913))) (node (node (lf 11745452171) (lf 1026933973664432206) (lf 114361557975096) (lf 11745452171)) (node (lf 12322920481182758551566) (lf 9371864819434403758126) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941675) (lf 16845553686) (lf 1941675) (lf 1941675)) (node (lf 3195205) (lf 1044957168870948878) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 990879888884105236) (lf 1204359)) (node (lf 34637770711055) (lf 136347495596037) (lf 118759872987196) (lf 34637770711055)) (node (lf 8781650092016033906830) (lf 9371981913024715604014) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389500973) (lf 1022424878290599968) (lf 8389500973) (lf 8389500973))) (node (node (lf 5167751181) (lf 3391869) (lf 990895282181341206) (lf 5167751181)) (node (lf 9002857885867424759956) (lf 112161863598126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 1026933971449659450) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007267) (lf 1044959920737026108) (lf 2007267) (lf 2007267))) (node (node (lf 83573018345606) (lf 9060171820) (lf 990895282852429856) (lf 83573018345606)) (node (lf 12685090977) (lf 136353804124246) (lf 12685090977) (lf 12685090977)) (node (lf 193520556769360) (lf 1080981565829988436) (lf 193520556769360) (lf 193520556769360)) (node (lf 1121531563521933496) (lf 999883789067042828) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 55528357437477) (lf 1144013269854748677) (lf 7010609516003201613862) (lf 55528357437477)) (node (lf 5302231115) (lf 126450682986540) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243881) (lf 124809334849548) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522845) (lf 81373390077966) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1351813) (lf 3490139) (lf 990888684977258516) (lf 1351813)) (node (lf 8781442908838841073806) (lf 1144037459580928096) (lf 7969930296323065118788) (lf 8781442908838841073806)) (node (lf 123709085573321) (lf 8486421107193269551156) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523735119) (lf 1130511269615927332) (lf 8523735119) (lf 8523735119))) (node (node (lf 927837190414786694) (lf 139647037456389) (lf 990879889286758426) (lf 927837190414786694)) (node (lf 3825639465) (lf 123157382692916) (lf 3825639465) (lf 3825639465)) (node (lf 66526426882133) (lf 1144031961552699450) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131109) (lf 1044959922079203408) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780631) (lf 138547525812268) (lf 999913477223612448) (lf 10805780631)) (node (lf 55531042054213) (lf 138553901154406) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714698912) (lf 1135043453861691476) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139548161054703836) (lf 6494001588452941152268) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1035923583015338118) (lf 131950321729594) (lf 127554489745446) (lf 1035923583015338118)) (node (lf 12249124497688531386380) (lf 1117019159478976556) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136905372803301) (lf 1022407285298987028) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457327) (lf 7010510423617259749390) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869320014184452) (lf 3424615) (lf 8560145015501272629268) (lf 79791760605869320014184452)) (node (lf 16174686353) (lf 1117019160485757030) (lf 14899789894) (lf 16174686353)) (node (lf 8855446076609906933904) (lf 8855401024664405458996) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722695761) (lf 15235072038) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14026940559) (lf 13825531982) (lf 101165404979226) (lf 14026940559)) (node (lf 11584834534455804051498) (lf 17046683706) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136904298930377) (lf 8486430127586663841868) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523817079) (lf 5534662810227242549260) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269898) (lf 1080959577006932014) (lf 990888686051000356) (lf 1269898)) (node (lf 118211393167559) (lf 1135002771930857516) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598382910851810972958756) (lf 9372026976508780085344) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 1148555360443547838) (lf 990893082486964236) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 11879653541) (lf 1035940073407561804) (lf 114361021104176) (lf 11879653541)) (node (lf 130306960629901) (lf 9371756733043346669614) (lf 130306960629901) (lf 130306960629901)) (node (lf 892971) (lf 1022405086409916438) (lf 892971) (lf 892971)) (node (lf 3522871) (lf 8560145012202737745934) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7379454317793767374980) (lf 3482023) (lf 6789122477532624715798) (lf 7379454317793767374980)) (node (lf 64324987297813) (lf 11677319212) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308436063486623764) (lf 9372026952319524274228) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1085498367919390896) (lf 1022421581366280248) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013723795) (lf 16107233392) (lf 127553684439066) (lf 12013723795)) (node (lf 16980091061) (lf 131955220676686) (lf 16980091061) (lf 16980091061)) (node (lf 16913268957) (lf 9150621000632472748108) (lf 16913268957) (lf 16913268957)) (node (lf 2039929) (lf 999880490532110348) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 98961684070405) (lf 8560145024297365651492) (lf 1318945)) (node (lf 5973286981) (lf 123151745237036) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 9298276037806919712880) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195149) (lf 990900779068473356) (lf 3195149) (lf 3195149))) (node (node (lf 33538393350181) (lf 1135020364855738446) (lf 7231979464182001549372) (lf 33538393350181)) (node (lf 114912858300559) (lf 8855364992568851546158) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958059) (lf 1022420479841370138) (lf 1958059) (lf 1958059)) (node (lf 3211591) (lf 6789077440436839301140) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335435) (lf 3408215) (lf 7010501419716539875348) (lf 1335435)) (node (lf 105015240155307) (lf 138547525812308) (lf 127555966140476) (lf 105015240155307)) (node (lf 62127843434569) (lf 918833285130829876) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177933) (lf 124809335013408) (lf 16175177933) (lf 16175177933))) (node (node (lf 918813498284261508) (lf 3506557) (lf 107762206408726) (lf 918813498284261508)) (node (lf 4228325427) (lf 123156980039726) (lf 4228325427) (lf 4228325427)) (node (lf 122609976631447) (lf 1144027563506122810) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023651) (lf 1022431477373730878) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 113258623778860) (lf 990896382364074016) (lf 1253401)) (node (lf 104466222612640) (lf 126458870415456) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025212113) (lf 1035953265466703956) (lf 123710025212113) (lf 123710025212113)) (node (lf 1121530463204868280) (lf 6789122472035066576908) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 810740302977712260) (lf 112155286781957) (lf 103365233573926) (lf 810740302977712260)) (node (lf 13758980291) (lf 139646433132588) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642313) (lf 16845471756) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195173) (lf 6125012664882062114830) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3408225) (lf 7969822183543728963604) (lf 188423)) (node (lf 1450033) (lf 1080989262411497479) (lf 114362363281476) (lf 1450033)) (node (lf 132505178595473) (lf 8412643138097551884340) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114734831) (lf 1022413883576811558) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731791) (lf 11677319173) (lf 999889287564787738) (lf 2214731791)) (node (lf 8120639513) (lf 138550545711156) (lf 8120639513) (lf 8120639513)) (node (lf 66526426865689) (lf 1144037459110920250) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389566549) (lf 124809335472216) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393365) (lf 139647037456428) (lf 1044956070567280672) (lf 12416393365)) (node (lf 125907840311491) (lf 139654083887216) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 8855464093750886432854) (lf 827491) (lf 827491)) (node (lf 9335178535360133824700) (lf 7969741114352389636108) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3825541159) (lf 138547391594554) (lf 7231970450385677025328) (lf 3825541159)) (node (lf 114912724082829) (lf 1144046255204073516) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899561) (lf 1022420479438716948) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244337) (lf 91268994875406) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1384583) (lf 3309929) (lf 108861583835156) (lf 1384583)) (node (lf 3959857203) (lf 1144040757645852679) (lf 122060556337232) (lf 3959857203)) (node (lf 696403) (lf 9371954894725486215220) (lf 696403) (lf 696403)) (node (lf 111225344864161882050265136) (lf 1130506872374657072) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11879587985) (lf 14362001413) (lf 8560136011600552755226) (lf 11879587985)) (node (lf 11584834533905444192282) (lf 123158993305676) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1117015867454570648) (lf 1026932871938080844) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8523800679) (lf 7674485122781442850828) (lf 8523800679) (lf 8523800679))) (node (node (lf 4093911067) (lf 1135002772669693998) (lf 7010591500505180471332) (lf 4093911067)) (node (lf 127008023109831) (lf 927840484519739436) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474179749) (lf 9298194966416557129828) (lf 128108474179749) (lf 128108474179749)) (node (lf 3416479) (lf 7231970430594467725324) (lf 3416479) (lf 3416479))) (node (node (lf 15637815465) (lf 1117004866700378188) (lf 14899609648) (lf 15637815465)) (node (lf 8707854109071898132620) (lf 963865983540740142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811083) (lf 1022418280549646358) (lf 811083) (lf 811083)) (node (lf 3359035) (lf 999906878945787918) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597722763) (lf 3473779) (lf 87970996813846) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 13825065004) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 927853678659469370) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 138003608961080) (lf 958563) (lf 958563))) (node (node (lf 7748434236364146507923) (lf 16912523388) (lf 90170691190816) (lf 7748434236364146507923)) (node (lf 8523341883) (lf 14362001492) (lf 8523341883) (lf 8523341883)) (node (lf 123710025162959) (lf 9372081008709192351820) (lf 123710025162959) (lf 123710025162959)) (node (lf 13872496543863466164280) (lf 6124994649384040972300) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15100813457) (lf 1026919680013271092) (lf 114360215797796) (lf 15100813457)) (node (lf 7047159881) (lf 138546787074092) (lf 7047159881) (lf 7047159881)) (node (lf 131407143297191) (lf 1022399588180606988) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260687) (lf 114358605185036) (lf 3260687) (lf 3260687))) (node (node (lf 90671650296583557193433100) (lf 1144027564110495822) (lf 8560145037491505184828) (lf 90671650296583557193433100)) (node (lf 131406606508239) (lf 1008901980485746734) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056363) (lf 120956614631450) (lf 2056363) (lf 2056363)) (node (lf 3440973) (lf 6789095454835348815892) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548875) (lf 3440975) (lf 999883789603913748) (lf 548875)) (node (lf 90673421238059478307602444) (lf 125351037140999) (lf 990900782289698876) (lf 90673421238059478307602444)) (node (lf 122609439662223) (lf 8855401021365870575662) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389533805) (lf 16845586458) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476787339) (lf 3408249) (lf 91269531746326) (lf 11476787339)) (node (lf 103916265447573) (lf 15435874348) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511405016791359471638) (lf 1080976068271767610) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974899) (lf 1022421581634715708) (lf 974899) (lf 974899))) (node (node (lf 810731505810817156) (lf 17046757502) (lf 990888685782564896) (lf 810731505810817156)) (node (lf 12819341497) (lf 16643981396) (lf 12819341497) (lf 12819341497)) (node (lf 123160269340878) (lf 8855464089352839921742) (lf 123160269340878) (lf 123160269340878)) (node (lf 136905775456441) (lf 82472767504396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11476967587) (lf 1080962874132037637) (lf 990888686185218086) (lf 11476967587)) (node (lf 14027399365) (lf 1035940071326973996) (lf 14027399365) (lf 14027399365)) (node (lf 9076870067985174806694) (lf 1022418279878557708) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162391) (lf 14899314700) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 6494001592850987663380) (lf 7158066364012550996100)) (node (lf 131403519221903) (lf 1080981567239487574) (lf 14765506622) (lf 131403519221903)) (node (lf 101553310987325458780586000) (lf 1026919677798334516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584211047) (lf 1022408385884373028) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961448974183116652550) (lf 3441023) (lf 14765178902) (lf 9961448974183116652550)) (node (lf 3825524759) (lf 138550143057966) (lf 3825524759) (lf 3825524759)) (node (lf 8191327264458147414166) (lf 136347495596090) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056371) (lf 124809335324742) (lf 2056371) (lf 2056371))) (node (node (lf 2214797333) (lf 126452763508780) (lf 7969876233336327274528) (lf 2214797333)) (node (lf 4765294659) (lf 126459138850916) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 1080990361923141716) (lf 123709890961617) (lf 123709890961617)) (node (lf 1711436585663037500) (lf 990879888347234316) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1368103) (lf 123154228576314) (lf 7969876236634862157862) (lf 1368103)) (node (lf 1679437) (lf 1117015860944044076) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205353373736) (lf 936826794463068174) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440941) (lf 999887087736193038) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1368199) (lf 3391845) (lf 990895282047123476) (lf 1368199)) (node (lf 11216124826914795094032) (lf 1135032459483644004) (lf 8560226107782356140102) (lf 11216124826914795094032)) (node (lf 132505178579089) (lf 1035926877187506228) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911023) (lf 1022424878693253158) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 12080701492) (lf 7969786158045244817434) (lf 5435957261)) (node (lf 136901614280873) (lf 14362001466) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048137830297584074776) (lf 1135039055815114810) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980582645) (lf 1802339) (lf 16980582645) (lf 16980582645))) (node (node (lf 7969822190145161576596) (lf 927837185984806917) (lf 7010510435711887654948) (lf 7969822190145161576596)) (node (lf 1026932878448541828) (lf 95661404307500) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892579) (lf 9371981935014948159574) (lf 1892579) (lf 1892579)) (node (lf 210015244632126) (lf 7674638245168773726220) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 3825606697) (lf 927853678659469317) (lf 999903582692556848) (lf 3825606697)) (node (lf 130306155323589) (lf 7527082325669036064814) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 1022435872601735188) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424565) (lf 7305739393590442262542) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646725) (lf 3506539) (lf 14899380244) (lf 1646725)) (node (lf 98968060313746) (lf 1135043453861691397) (lf 122060556402776) (lf 98968060313746)) (node (lf 117661905731730) (lf 9371972909123995729972) (lf 117661905731730) (lf 117661905731730)) (node (lf 132507057856721) (lf 1022431476434206768) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1812111379) (lf 15301910628) (lf 114359544709146) (lf 1812111379)) (node (lf 4094124077) (lf 138552156323916) (lf 4094124077) (lf 4094124077)) (node (lf 23220338762) (lf 9371909871923351961676) (lf 23220338762) (lf 23220338762)) (node (lf 974935) (lf 6493920523659648335884) (lf 974935) (lf 974935))) (node (node (lf 4093911061) (lf 98964972453940) (lf 7231970443788607258660) (lf 4093911061)) (node (lf 8486466157489704943750) (lf 1080962874132037676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003056068993060733092) (lf 9372063007504822370404) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3383707) (lf 990896381021896716) (lf 3383707) (lf 3383707))) (node (node (lf 3959808043) (lf 113255335444485) (lf 103366441533496) (lf 3959808043)) (node (lf 43435743043599) (lf 1144009971319914542) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941731) (lf 138003608682518) (lf 1941731) (lf 1941731)) (node (lf 3522875) (lf 114358739402766) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 6936696429023057936404) (lf 1335429)) (node (lf 34637904994343) (lf 131948912214021) (lf 114361826410556) (lf 34637904994343)) (node (lf 8781587041621250719886) (lf 9371972905825460846638) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315693645) (lf 1022418281220735008) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 3187075) (lf 101165136543766) (lf 1155085)) (node (lf 134702859460757) (lf 17046683692) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748119) (lf 113255335444538) (lf 119311441748119) (lf 119311441748119)) (node (lf 13651122103079349665842) (lf 1022435875286089788) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 98966248267908) (lf 98965106622508) (lf 990893083829141536) (lf 98966248267908)) (node (lf 12819308705) (lf 125358687682646) (lf 12819308705) (lf 12819308705)) (node (lf 139652943757518) (lf 9372026966613175435342) (lf 139652943757518) (lf 139652943757518)) (node (lf 136905641107641) (lf 7674539165976971395084) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013887651) (lf 1116991671687872519) (lf 990893084231794726) (lf 12013887651)) (node (lf 15638077641) (lf 1144027563506122796) (lf 15638077641) (lf 15638077641)) (node (lf 57731273498697) (lf 1022431474018287628) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375389) (lf 7674512145478718750734) (lf 3375389) (lf 3375389)))) (node (node (node (lf 565253) (lf 3391835) (lf 91269397528596) (lf 565253)) (node (lf 131403384938639) (lf 1144031961552699399) (lf 990900782826569796) (lf 131403384938639)) (node (lf 123709085573325) (lf 7600977391653600460852) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735143) (lf 1022421580024102948) (lf 8523735143) (lf 8523735143))) (node (node (lf 783705509597364358) (lf 1105925) (lf 6936696432321592819738) (lf 783705509597364358)) (node (lf 11437512784544570687510) (lf 113261777895476) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 9076798001593970114710) (lf 1080981565829988410) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 1022435876628267088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972959257) (lf 136348368306220) (lf 7969885240535582031904) (lf 5972959257)) (node (lf 13624729795) (lf 139653278580836) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764496) (lf 1117024657037197396) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1711436585663037500) (lf 7674584201973245181964) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 8486285992611741450374) (lf 126452763508794) (lf 118758396592166) (lf 8486285992611741450374)) (node (lf 12249124497688531386436) (lf 1135032458745249836) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789404873) (lf 16845488142) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359023) (lf 7674584203072756809742) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598021) (lf 3539301) (lf 7231979442191768993812) (lf 598021)) (node (lf 16174686383) (lf 1144039658738401380) (lf 118760544075846) (lf 16174686383)) (node (lf 8265082710607389065360) (lf 1144013269855010868) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1974385) (lf 138003608813606) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 13691314252) (lf 6936804518712649908250) (lf 9731956877)) (node (lf 34638710399019) (lf 16107044922) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709622509721) (lf 1144052852273938490) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980549813) (lf 2056414) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403070090) (lf 963865986829303854) (lf 6789194542823244169252) (lf 10403070090)) (node (lf 56630687948871) (lf 1008901980485435436) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 8855464099248444571744) (lf 57731139018789) (lf 57731139018789)) (node (lf 140203773386943) (lf 6936804511016068513804) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879653543) (lf 963882479369502796) (lf 107763951239216) (lf 11879653543)) (node (lf 130306155323533) (lf 8486313017503677579310) (lf 130306155323533) (lf 130306155323533)) (node (lf 909421) (lf 9932922900) (lf 909421) (lf 909421)) (node (lf 3408183) (lf 8560136005003482988558) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384601) (lf 3408241) (lf 999883789738131478) (lf 1384601)) (node (lf 33538930286613) (lf 1144050653854679160) (lf 1818844) (lf 33538930286613)) (node (lf 48933972254741) (lf 9371981916323250487348) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587536) (lf 15235153968) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 15436144742) (lf 14765211674) (lf 12013707411)) (node (lf 68723570810925) (lf 123159127523406) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218701) (lf 9298185946023162839116) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114783975) (lf 7674512144379207122956) (lf 17114783975) (lf 17114783975))) (node (node (lf 1279055281669750804) (lf 918833288956182580) (lf 7231979450987862016036) (lf 1279055281669750804)) (node (lf 5973286983) (lf 113254932627500) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798918) (lf 9298276032309361573990) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260681) (lf 7674728317161321299980) (lf 3260681) (lf 3260681))) (node (node (lf 95668988559498) (lf 1080977167783411717) (lf 118759604551736) (lf 95668988559498)) (node (lf 12322920480632667160590) (lf 927837186387722286) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958115) (lf 1022405086678351898) (lf 1958115) (lf 1958115)) (node (lf 3227973) (lf 14899331086) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 999887088138846228) (lf 1335431)) (node (lf 91277957943850287122169894) (lf 136348368306260) (lf 1044956072446328892) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 9372026949020989390894) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 1022425977802244128) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 999902481436082198) (lf 81000834017446539126980612)) (node (lf 9002839869819446395028) (lf 113261375242286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1080977167783411770) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007251) (lf 12617277500) (lf 2007251) (lf 2007251))) (node (node (lf 963853893275631750) (lf 112155286667269) (lf 999902482107170848) (lf 963853893275631750)) (node (lf 12685025441) (lf 138552827412566) (lf 12685025441) (lf 12685025441)) (node (lf 193520556769312) (lf 1144031961552699476) (lf 193520556769312) (lf 193520556769312)) (node (lf 1121531563521802424) (lf 8559982881516640485388) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 55528894341157) (lf 1144013270325116980) (lf 7231970444888118886438) (lf 55528894341157)) (node (lf 630859) (lf 131948912214060) (lf 630859) (lf 630859)) (node (lf 66528037642341) (lf 138003474382860) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178785) (lf 6051207674188580175886) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1613957) (lf 3539291) (lf 96766955749396) (lf 1613957)) (node (lf 8781505959783715651726) (lf 1035953267547095140) (lf 990906280384790596) (lf 8781505959783715651726)) (node (lf 132505178595529) (lf 8855355988668131672116) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735087) (lf 1044959919126413348) (lf 8523735087) (lf 8523735087))) (node (node (lf 927837190347636870) (lf 360453) (lf 999887088541499418) (lf 927837190347636870)) (node (lf 3825639449) (lf 125356405981236) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348809) (lf 1026943867054456890) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121131093) (lf 13959454800) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393367) (lf 139646432804869) (lf 114359947362336) (lf 12416393367)) (node (lf 55531042086981) (lf 139653412798566) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976446263456) (lf 1144050653250650196) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1139548161054703804) (lf 6936723446222775697420) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1384489) (lf 136347495383045) (lf 8560118009296671146032) (lf 1384489)) (node (lf 12249124496039062568972) (lf 1135033558256893996) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789388489) (lf 1022408384810631188) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522863) (lf 7674593210272011567118) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1106053) (lf 3457383) (lf 104463537258516) (lf 1106053)) (node (lf 1080961229026295952) (lf 1135033558861054054) (lf 127556637229126) (lf 1080961229026295952)) (node (lf 8855446076609772716176) (lf 9150548929844295155764) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129454063665) (lf 16845684774) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715085) (lf 688133) (lf 7969840201240773361690) (lf 10805715085)) (node (lf 11584834534455804051482) (lf 113263388508236) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136904298930329) (lf 8855365009061525962828) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121147495) (lf 5903597691702104670220) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403070090) (lf 1116988374025961518) (lf 8560081973902582349860) (lf 10403070090)) (node (lf 127008023060679) (lf 1144009971319816236) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076771388835266596) (lf 9372063005305799114848) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 1148555359906676926) (lf 999900281741705228) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416524453) (lf 1080976068271767557) (lf 118759067680816) (lf 12416524453)) (node (lf 8707854109071898132676) (lf 918829986595946542) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909411) (lf 1022407285433204758) (lf 909411) (lf 909411)) (node (lf 3178809) (lf 104463134605326) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1006739467) (lf 3359091) (lf 7010483406417541988374) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 12080021548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 9298276004821570879540) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1085498367650955440) (lf 1022425979412856888) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161207443) (lf 16644087928) (lf 6936714450018637217824) (lf 14161207443)) (node (lf 16912982196) (lf 136353267253326) (lf 16912982196) (lf 16912982196)) (node (lf 138553499295948) (lf 9371981929517390020684) (lf 138553499295948) (lf 138553499295948)) (node (lf 66528440164409) (lf 8559955859918876213260) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 6509830161) (lf 98964972666932) (lf 104464611000356) (lf 6509830161)) (node (lf 7047028805) (lf 125351036928044) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777095) (lf 9372081028500401651824) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244301) (lf 999907978323214348) (lf 3244301) (lf 3244301))) (node (node (lf 26941055082509) (lf 1144027563506122757) (lf 7969849227131725791292) (lf 26941055082509)) (node (lf 122609573945543) (lf 9150512897748741242926) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859787) (lf 1022425977399590938) (lf 1859787) (lf 1859787)) (node (lf 3260743) (lf 7969669061156398088212) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597579) (lf 3424599) (lf 7231862348601457147924) (lf 1597579)) (node (lf 97318524510351) (lf 139646903238740) (lf 990899682912272446) (lf 97318524510351)) (node (lf 62128917192783) (lf 927840484519788596) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484325) (lf 1044959918857977888) (lf 16980484325) (lf 16980484325))) (node (node (lf 112159649513604) (lf 3539325) (lf 990900779739562006) (lf 112159649513604)) (node (lf 3825623079) (lf 125356003328046) (lf 3825623079) (lf 3825623079)) (node (lf 135804653068487) (lf 117653516222522) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023635) (lf 15235268670) (lf 2023635) (lf 2023635))) (node (node (lf 1677910037) (lf 5637505029) (lf 999903581618815008) (lf 1677910037)) (node (lf 104466222547104) (lf 131956428636256) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025212065) (lf 1080989262411497556) (lf 123710025212065) (lf 123710025212065)) (node (lf 2072827) (lf 6936696424625011425292) (lf 2072827) (lf 2072827))) (node (node (lf 1026913085091496068) (lf 112159112134714) (lf 7231979452087373643814) (lf 1026913085091496068)) (node (lf 13758980235) (lf 1026938369496236076) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642281) (lf 1022398488803180558) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 7010456380421731205134) (lf 3227941) (lf 3227941)))) (node (node (node (lf 319495) (lf 3473761) (lf 990893083023835156) (lf 319495)) (node (lf 26941189365801) (lf 1117018059967332357) (lf 8560262135479863541828) (lf 26941189365801)) (node (lf 123709085556937) (lf 8855364995867386429492) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194319) (lf 1022418281623388198) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288473615) (lf 11678031918) (lf 90170288537626) (lf 3288473615)) (node (lf 11511308765289616048152) (lf 139650057355316) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769417) (lf 1080989262411497530) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389566517) (lf 1044959922616074328) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877013) (lf 810743599364210734) (lf 14765260832) (lf 14563877013)) (node (lf 125907840344261) (lf 138555109113976) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 9150611998930776129622) (lf 843875) (lf 843875)) (node (lf 2089087) (lf 8560036924712169029644) (lf 2089087) (lf 2089087))) (node (node (lf 7046766631) (lf 138547525812282) (lf 990895283926171696) (lf 7046766631)) (node (lf 121509793849541) (lf 1135043453861691436) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803273) (lf 855765299705135124) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260721) (lf 7674638246268285353998) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1646727) (lf 3342697) (lf 114359142055956) (lf 1646727)) (node (lf 483379) (lf 1144040758250029158) (lf 14765654096) (lf 483379)) (node (lf 712787) (lf 8486529193584326639668) (lf 712787) (lf 712787)) (node (lf 13577312605488510795824) (lf 855780692867924016) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027071633) (lf 14362386518) (lf 103364428267546) (lf 14027071633)) (node (lf 1548349) (lf 125358016593996) (lf 1548349) (lf 1548349)) (node (lf 1117012018962432152) (lf 1080976068271833164) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523800663) (lf 990869992742436876) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111373) (lf 1144009971319816197) (lf 7231952429390097743908) (lf 1812111373)) (node (lf 7896134315035445444742) (lf 98961684070444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705543946405) (lf 9371981942711529554020) (lf 134705543946405) (lf 134705543946405)) (node (lf 3449251) (lf 990895281510252556) (lf 3449251) (lf 3449251))) (node (node (lf 15637881001) (lf 1135019265209892940) (lf 127555160834096) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 1008901980485533742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811051) (lf 1022420479572934678) (lf 811051) (lf 811051)) (node (lf 3391803) (lf 107761669537806) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10403029131) (lf 3506547) (lf 6936714444521079078934) (lf 10403029131)) (node (lf 103916265447603) (lf 688172) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106587207) (lf 112155823800378) (lf 48934106587207) (lf 48934106587207)) (node (lf 958547) (lf 1044959920468590648) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 16912539772) (lf 6494001599448057430048) (lf 1220629)) (node (lf 69823216705583) (lf 15033172052) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862871) (lf 1026933971449708622) (lf 140202833862871) (lf 140202833862871)) (node (lf 13872496543863466033208) (lf 7010438364923710062604) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 123156108083344) (lf 1026919677798285319) (lf 118758262374436) (lf 123156108083344)) (node (lf 13490512069) (lf 139646432919596) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 1022401787203895308) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178773) (lf 990910674673270796) (lf 3178773) (lf 3178773))) (node (node (lf 90673421238059478307651620) (lf 117653516222469) (lf 104466221613116) (lf 90673421238059478307651620)) (node (lf 122609573945487) (lf 1026916379263664174) (lf 122609573945487) (lf 122609573945487)) (node (lf 1663147) (lf 124809334964250) (lf 1663147) (lf 1663147)) (node (lf 3457357) (lf 6936669407425293664276) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 8559982885914686996500) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 125353386082388) (lf 999907981544439868) (lf 1433647)) (node (lf 131406606491791) (lf 9371909855430677545006) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584194637) (lf 1022407286104293408) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624270987) (lf 3424633) (lf 96767089967126) (lf 13624270987)) (node (lf 101716973625493) (lf 16107044908) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 1117004865827602490) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 811091) (lf 1022424880169648188) (lf 811091) (lf 811091))) (node (node (lf 83572884127876) (lf 95666437472300) (lf 999895885037305888) (lf 83572884127876)) (node (lf 12819341489) (lf 16912449620) (lf 12819341489) (lf 12819341489)) (node (lf 139653010940118) (lf 9298185947122674466894) (lf 139653010940118) (lf 139653010940118)) (node (lf 136905775325369) (lf 5903651734897633214476) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013838499) (lf 1080962875541815348) (lf 8560081975002093977638) (lf 12013838499)) (node (lf 14564270277) (lf 1117004865827602476) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 1022420478901846028) (lf 1908841) (lf 1908841)) (node (lf 3211543) (lf 127552744914956) (lf 3211543) (lf 3211543)))) (node (node (node (lf 106501) (lf 3227993) (lf 6936723450620822208532) (lf 106501)) (node (lf 105015105904807) (lf 1117010363385823237) (lf 1044957172092174398) (lf 105015105904807)) (node (lf 101553901283135817486237712) (lf 1080962874132086836) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523751535) (lf 1022418281489170468) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961593089371192508422) (lf 3473791) (lf 14899396630) (lf 9961593089371192508422)) (node (lf 3422871575) (lf 139649654702126) (lf 3422871575) (lf 3422871575)) (node (lf 9076798002144061571222) (lf 138546787287098) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859795) (lf 138003609075782) (lf 1859795) (lf 1859795))) (node (node (lf 3825410069) (lf 126452897726508) (lf 999906880153747488) (lf 3825410069)) (node (lf 13356277955) (lf 131956697071716) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 1117019159478976596) (lf 123709890961569) (lf 123709890961569)) (node (lf 208915598835772) (lf 999887087601975308) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 6912598055) (lf 125351036928005) (lf 108862791794726) (lf 6912598055)) (node (lf 42336231399437) (lf 1144037459110920236) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404901) (lf 1022431474152505358) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457325) (lf 87970459942926) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3424613) (lf 999902481301864468) (lf 1630343)) (node (lf 11216124826914660876304) (lf 1144039658134208517) (lf 114362497499206) (lf 11216124826914660876304)) (node (lf 132506252353737) (lf 1080962874132299828) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718415) (lf 1022425978204897318) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288604689) (lf 475141) (lf 990888685379911706) (lf 3288604689)) (node (lf 16711622825) (lf 15033172026) (lf 16711622825) (lf 16711622825)) (node (lf 103972048137830297449857048) (lf 1144046255204073530) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712114405) (lf 1859804) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 95663149137925) (lf 7969741127546529169444) (lf 1269787)) (node (lf 1026932878649892996) (lf 918829986595848236) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859779) (lf 9372026971011221946454) (lf 1859779) (lf 1859779)) (node (lf 1720444884563640382) (lf 990888684440387596) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7046832169) (lf 927853682350473292) (lf 104465416306736) (lf 7046832169)) (node (lf 114912724033677) (lf 7600869301964008489006) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150634525732254580904) (lf 120956211978260) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473717) (lf 8560117990604973473806) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253521) (lf 3539307) (lf 127553281785876) (lf 1253521)) (node (lf 1482805) (lf 1135043454465704056) (lf 14765719640) (lf 1482805)) (node (lf 48933972369477) (lf 8855473082258443518004) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057856689) (lf 1022435874480783408) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812127763) (lf 15301927012) (lf 118757591285786) (lf 1812127763)) (node (lf 68723570860077) (lf 139651667968076) (lf 68723570860077) (lf 68723570860077)) (node (lf 23220338714) (lf 8486529206778466173004) (lf 23220338714) (lf 23220338714)) (node (lf 17114800375) (lf 6789068428839538032652) (lf 17114800375) (lf 17114800375))) (node (node (lf 4093911053) (lf 98959939239943) (lf 990895283120865316) (lf 4093911053)) (node (lf 1646665) (lf 1116991671687872556) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 9372081021903331885156) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178761) (lf 999903580276637708) (lf 3178761) (lf 3178761))) (node (node (lf 3959775243) (lf 113258623828046) (lf 999903583229427768) (lf 3959775243)) (node (lf 12322920481182758551622) (lf 7600977388355065577518) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056429) (lf 10067140630) (lf 2056429) (lf 2056429)) (node (lf 3350935) (lf 118756785979406) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 7674566191972782178324) (lf 1597573)) (node (lf 26941189316623) (lf 131950321729620) (lf 990910677894496316) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 8855473078959908634670) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315693613) (lf 1022420480244023328) (lf 7315693613) (lf 7315693613))) (node (node (lf 3020005387) (lf 3219847) (lf 7010609507207108591638) (lf 3020005387)) (node (lf 6936804533563976614036) (lf 98967723868206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 963883575726948410) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023669) (lf 124809335242812) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 3892674565) (lf 999900283083882528) (lf 1237015)) (node (lf 12819243169) (lf 126458199326806) (lf 12819243169) (lf 12819243169)) (node (lf 1843297) (lf 9372062995410194464846) (lf 1843297) (lf 1843297)) (node (lf 136904835801273) (lf 7969687071156861091852) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8338730055520019054755) (lf 1135006071070359604) (lf 8560118003799113007142) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 117653516222508) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642343) (lf 972854491970469900) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440925) (lf 990873291411587086) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1155205) (lf 3440987) (lf 7010555462912068419604) (lf 1155205)) (node (lf 7010555477762724118670) (lf 1144031962157006934) (lf 999907982081310788) (lf 7010555477762724118670)) (node (lf 132505178595533) (lf 918833285667848244) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449927759) (lf 1130507971080994852) (lf 7449927759) (lf 7449927759))) (node (node (lf 927820697673220230) (lf 113258757996549) (lf 7674566195271317061658) (lf 927820697673220230)) (node (lf 11437512784544167936022) (lf 12080283700) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1777753) (lf 1117010363385823290) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 124809335406672) (lf 2007157) (lf 2007157))) (node (node (lf 5973155865) (lf 136348502523948) (lf 108862389141536) (lf 5973155865)) (node (lf 14161600707) (lf 131956831289446) (lf 14161600707) (lf 14161600707)) (node (lf 8302034753247350751392) (lf 1135039055815114836) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139104664395965) (lf 999889286625263628) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1035920284480454790) (lf 126452897726522) (lf 14765309990) (lf 1035920284480454790)) (node (lf 12248998395249496195084) (lf 1144039658134208556) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136904835915977) (lf 1022401787740766228) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408175) (lf 8560027918612425900046) (lf 3408175) (lf 3408175)))) (node (node (node (lf 204817) (lf 3359079) (lf 990896381558767636) (lf 204817)) (node (lf 132503030849681) (lf 1080990363332509798) (lf 14765572166) (lf 132503030849681)) (node (lf 8855378520966094717072) (lf 8412679166894570913844) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856913489) (lf 1044959919260631078) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715087) (lf 13825064965) (lf 990893083426488346) (lf 10805715087)) (node (lf 34638710399003) (lf 16643981370) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043081) (lf 927853679062138956) (lf 136903762043081) (lf 136903762043081)) (node (lf 16443547829) (lf 15571116136) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403070090) (lf 1026916381478387758) (lf 7010555471708161441828) (lf 10403070090)) (node (lf 98530627489893313900199942) (lf 1035923578652311596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 9371972933313251541088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1148555360443678942) (lf 7674674273965792755724) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416524455) (lf 1026932871938015237) (lf 108863462883376) (lf 12416524455)) (node (lf 121509793800333) (lf 8855247898978539700270) (lf 121509793800333) (lf 121509793800333)) (node (lf 893027) (lf 15234924564) (lf 893027) (lf 893027)) (node (lf 3424567) (lf 103363622961166) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646745) (lf 3441009) (lf 84672461881366) (lf 1646745)) (node (lf 31339638464533) (lf 1144052852743716988) (lf 15571058792) (lf 31339638464533)) (node (lf 12544308436063486623812) (lf 9150666023434607001652) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1085498367919587504) (lf 16845766704) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161191059) (lf 16107044869) (lf 1044957169676255258) (lf 14161191059)) (node (lf 8389107765) (lf 125358150811726) (lf 8389107765) (lf 8389107765)) (node (lf 138553499295948) (lf 9371972922318135263308) (lf 138553499295948) (lf 138553499295948)) (node (lf 17114783959) (lf 7969660049559096819724) (lf 17114783959) (lf 17114783959))) (node (node (lf 1279055281267048460) (lf 927840484519739397) (lf 7969849213937586257956) (lf 1279055281267048460)) (node (lf 7047028807) (lf 5637619756) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798886) (lf 9372063008604333998182) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293449) (lf 8560172032700990390284) (lf 3293449) (lf 3293449))) (node (node (lf 26941055131685) (lf 1080977169327194190) (lf 14765457464) (lf 26941055131685)) (node (lf 114912858300615) (lf 7896134300734210031662) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056431) (lf 1022413882771505178) (lf 2056431) (lf 2056431)) (node (lf 3342661) (lf 127552879132686) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 87970862596116) (lf 1597575)) (node (lf 91277957943849737030778894) (lf 136347495596039) (lf 14765490236) (lf 91277957943849737030778894)) (node (lf 53331750412365) (lf 9372062977818008420398) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177957) (lf 1022431475360464928) (lf 16175177957) (lf 16175177957))) (node (node (lf 112709673787531) (lf 3441021) (lf 103364159832086) (lf 112709673787531)) (node (lf 9002857884217955877012) (lf 11677630510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 1117005965339246650) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007219) (lf 15235252284) (lf 2007219) (lf 2007219))) (node (node (lf 117657945956486) (lf 112159112134700) (lf 103364830920736) (lf 117657945956486)) (node (lf 12416589985) (lf 139652339056726) (lf 12416589985) (lf 12416589985)) (node (lf 193520556703776) (lf 1080987063388209236) (lf 193520556703776) (lf 193520556703776)) (node (lf 9187586568371679461560) (lf 84671790792716) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88253503491431971867082756) (lf 1144013269854748679) (lf 7969840207837843128358) (lf 88253503491431971867082756)) (node (lf 647243) (lf 136347495596076) (lf 647243) (lf 647243)) (node (lf 62129454227529) (lf 1044959917515800588) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244321) (lf 7305586271203111387150) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3318163) (lf 6936804515414115024916) (lf 1105927)) (node (lf 8781505959783715618958) (lf 1080989262411497477) (lf 999913479639531588) (lf 8781505959783715618958)) (node (lf 132506252353743) (lf 9371864822732938641460) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 15235055652) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 1089580) (lf 87971265249306) (lf 1187857)) (node (lf 8120639541) (lf 131953475846196) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769431) (lf 1080987063388209210) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131061) (lf 15235416144) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563877015) (lf 139646903238700) (lf 118757993938976) (lf 14563877015)) (node (lf 97926090784102505085681668) (lf 136355548954736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013430876934635680) (lf 1144052852273938516) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1139548161054572732) (lf 7010510422517748121612) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2751782949) (lf 136348368306234) (lf 101166881374256) (lf 2751782949)) (node (lf 12249124497688531337228) (lf 1144040757645852716) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132506789388457) (lf 1022413882368851988) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178801) (lf 990883187016384526) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1187975) (lf 3539303) (lf 8560172037099036901396) (lf 1187975)) (node (lf 1466419) (lf 1135033558995271782) (lf 8560262142076933308496) (lf 1466419)) (node (lf 1728595) (lf 9298122882434240004148) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 1022418282294476848) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456909) (lf 1089620) (lf 990895282449776666) (lf 11879456909)) (node (lf 11584834534455803985946) (lf 13690896460) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1117015867454570696) (lf 9371873843126332932172) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147479) (lf 6124958620587021942796) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214813717) (lf 1116988374160179246) (lf 96768029491236) (lf 2214813717)) (node (lf 118211393151171) (lf 98959939239980) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307766132933) (lf 9372081019704308629600) (lf 130307766132933) (lf 130307766132933)) (node (lf 9408965512754617893054) (lf 101164465455116) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15637749925) (lf 1080976069681348684) (lf 1044956071641022512) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 927837185984905262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909387) (lf 1022408384944848918) (lf 909387) (lf 909387)) (node (lf 3227961) (lf 7305793436785970806798) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1812045835) (lf 3391859) (lf 7969714098252183502870) (lf 1812045835)) (node (lf 93091568025198314593337364) (lf 475180) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308434414017740820) (lf 9372062981116543303732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085497268139327664) (lf 1022435875017654328) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013756563) (lf 16644104312) (lf 7010501426313609642016) (lf 12013756563)) (node (lf 1564735) (lf 138552290541646) (lf 1564735) (lf 1564735)) (node (lf 16913244364) (lf 9372026965513663807564) (lf 16913244364) (lf 16913244364)) (node (lf 66527500640313) (lf 81373255860236) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1297089471455625232) (lf 1008905281503756340) (lf 990899681167441956) (lf 1297089471455625232)) (node (lf 5973352521) (lf 131948912001068) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777063) (lf 1022395190134030348) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162383) (lf 108861046964236) (lf 3162383) (lf 3162383))) (node (node (lf 33538393350157) (lf 1144027563976278094) (lf 990896384243122236) (lf 33538393350157)) (node (lf 131405666967751) (lf 9298086850338686091310) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859755) (lf 1022431474957811738) (lf 1859755) (lf 1859755)) (node (lf 3342663) (lf 82473304375316) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335443) (lf 3473751) (lf 7969732111551181389844) (lf 1335443)) (node (lf 105015240155303) (lf 139646433132551) (lf 999906882167013438) (lf 105015240155303)) (node (lf 62127843434513) (lf 98961684119604) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676941) (lf 10738229280) (lf 15906676941) (lf 15906676941))) (node (node (lf 112159850864772) (lf 3359103) (lf 108861718052886) (lf 112159850864772)) (node (lf 3825623063) (lf 126455514972206) (lf 3825623063) (lf 3825623063)) (node (lf 122609976533143) (lf 123151745450042) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023603) (lf 16845881406) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 8926167084) (lf 8560145022098342395936) (lf 2214797335)) (node (lf 104465954111648) (lf 136354475212896) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025179345) (lf 1117018059967332436) (lf 123710025179345) (lf 123710025179345)) (node (lf 2089211) (lf 7231844329804901122060) (lf 2089211) (lf 2089211))) (node (node (lf 8412526037914533249156) (lf 5637619717) (lf 990896382766727206) (lf 8412526037914533249156)) (node (lf 13893198019) (lf 1035945568885194796) (lf 13893198019) (lf 13893198019)) (node (lf 108807456308923179341512744) (lf 1022405085873045518) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326245) (lf 990876589946519566) (lf 3326245) (lf 3326245)))) (node (node (node (lf 581639) (lf 3490145) (lf 999900282278576148) (lf 581639)) (node (lf 62125695688749) (lf 1117018060839911524) (lf 118760409858116) (lf 62125695688749)) (node (lf 132505178579145) (lf 963869282075836468) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194287) (lf 1022420480646676518) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957263) (lf 11678048302) (lf 7010510430214329516058) (lf 5435957263)) (node (lf 12416622761) (lf 13690830906) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769369) (lf 1117018059967332410) (lf 66526963769369) (lf 66526963769369)) (node (lf 7852564565) (lf 14496325720) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416458905) (lf 95661404307461) (lf 14899478560) (lf 12416458905)) (node (lf 918844288368394372) (lf 139654620758136) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811075) (lf 9371972927815693402198) (lf 811075) (lf 811075)) (node (lf 210015244697710) (lf 91268860657676) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 3288670245) (lf 139646432919557) (lf 999902483180912688) (lf 3288670245)) (node (lf 112713566560397) (lf 1144050653250650156) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803241) (lf 1130511268542185492) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309873) (lf 990888684574605326) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1187973) (lf 3359083) (lf 118757188632596) (lf 1187973)) (node (lf 417827) (lf 1135039056419192944) (lf 1044957173300133968) (lf 417827)) (node (lf 680003) (lf 8855464075059188760628) (lf 680003) (lf 680003)) (node (lf 132507192074449) (lf 1022424879364341808) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027202705) (lf 14362001415) (lf 990896381961420826) (lf 14027202705)) (node (lf 33539064504365) (lf 126457528238156) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150593986187843141784) (lf 1117004865827668044) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1040503) (lf 5682263784414951669772) (lf 1040503) (lf 1040503))) (node (node (lf 4093861909) (lf 1144009971790233646) (lf 8560118002699601379364) (lf 4093861909)) (node (lf 8486430125394151096454) (lf 963869282075574316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229124) (lf 9298240002412830916708) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3482023) (lf 999902480764993548) (lf 3482023) (lf 3482023))) (node (node (lf 1400875) (lf 1144026463994478597) (lf 7010609525898806263864) (lf 1400875)) (node (lf 8707854109071898083468) (lf 1026916379263451182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 614443) (lf 1022421579084578838) (lf 614443) (lf 614443)) (node (lf 3440955) (lf 7969885230639977381902) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11476770955) (lf 3539315) (lf 90170020102166) (lf 11476770955)) (node (lf 103915996995749) (lf 14362001452) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 963882476215304250) (lf 48934106488855) (lf 48934106488855)) (node (lf 958515) (lf 12348842040) (lf 958515) (lf 958515))) (node (node (lf 5704425491) (lf 17046683653) (lf 7010510433512864399392) (lf 5704425491)) (node (lf 8523341871) (lf 15301640276) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862863) (lf 1035941170838667342) (lf 140202833862863) (lf 140202833862863)) (node (lf 113643491687329514818043960) (lf 7969669056758351577100) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2617548835) (lf 1026919680147488820) (lf 14899511332) (lf 2617548835)) (node (lf 14027399367) (lf 112155823800364) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394310) (lf 1022405085738827788) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195157) (lf 118756651761676) (lf 3195157) (lf 3195157))) (node (node (lf 90673421184014633310388236) (lf 117656670355540) (lf 990899682778054716) (lf 90673421184014633310388236)) (node (lf 122609439695047) (lf 1080959575597416494) (lf 122609439695047) (lf 122609439695047)) (node (lf 9224444023323630321834) (lf 1044959918455324698) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490125) (lf 7674539170375017906196) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p36637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4434c93c10e2616f438a93cf27a6132c9e653d389b24f4676485191d994f3e348869927821c5426a93cd89e63b229e5c445279313bc76453c78a063b329e2c80f08e54f0e4d589a9275d4f0616182f48edb131c029876d10514ef69de876aa77f10ac41393bd910220229ddc3110cdd4ee62fd85ef0f3601cc02082388f3b22043ce4a4d9492293403953b781a601ca9dac8a727324cea9d9c14300e54ec6126831e90671b7422e84e7106621043f188a905ae054e2ec874682a3054c00c8150a75f094c1288072a75b078c17382d6a75749dc35d85d10e454ea63f287e910694e9e38f86ed0c821d429d2c2fb252d2076444881ca2ff15348bf53a38b8249c29d0c14303b24e7e06f8072a5a7052c969539d8fd21f929cdc7d1273321cc42a539785f64c2a9cac89f0fb61a163a0868505a520ee41d8514a7274aec4485391869a3aa2400c89111422002988c53d26214e3e36d862d0e7d4e3635c860b05ee4d8299dc34d0ad920fe41f933a8e6b186439a538b81260cd41da5389885e10329c3c39907a94d4e1c4807290c320b44309352a70b10542c3866ca7070e5c9c0c45d09c94dfe3b680528faf22043eb537d88ba120a3b2c7650f414dee30d866ca6f3189c39f53778c7e19ca9bac8630bc14dce31d874ea6e31bbc3a7475b8eb6224a9b7c4190cb94c3644f88a30eca1d6c448882d261a4db62e88728a6d70e5493b5325872a18449925369914220aa99dc4e909ce175c99d536780d601bc0be53338c661d1298dc63b0ea920fe44f88a30eca1d6c448882d26351d863b0883ea5fb014c97e82bca63713a427385d10cfa1c8a8d8c6272665429e8d882a5214d136e27a926c89af184c98d44ab89ae01bc26d44a589561a7425253658c6a1b7c17f8740a6c70e841cf8024a6c31c8c9afc75f26bb1b6c9adc62d0e8115ce29e8572a6b31514321835b0de21612396c6bb0e5947e67b3816923f14d5e0e881cb0ac14d562a2854903594d4e27286870bc14d461d993050ff21a1c42fc76510be17823d7c5e1042a218444a87aea69f1cac9a6c5e11122228442f534b8ec220ca9a4d3470e464a8e44887651056227c9515347872e18cc33c867d0e7e4d1622884e4a687225441653278c0a189c993873ea6831cfc228c45110594cfe010814ea67b4c54452533b8d061cfa99cc6dd0e7d1ff643987fca66f13b43108738a66b182420c839301260eca999c6df0e7d4cc635c8724a65f1964996c893112a21b2995d27310d51eb630493130cb21eb4450886aa6531ae43915327872a4c96451875b105a227c3b288910e4619f427253238c4e1d02990c8a50e814c7e30f85fea63b150c365861d0ac14c6e394931991221d9444f873e8f6b448482a81631ed51d7e980889e87cb14f43ee87e10eb61d7c3d7885110c6085c2b983e50bc11d8e3b187b4a62f1ec498ac88910a54c4e0f0823f042949f693e85e0a6230d342b9481f90aa21cc40f530f8bc220c44398862a55b4ab43a352af82964aba986c4e50cfa1c9a985c25d05a54c262e985df0cba082c1f5530783ca097416d530589ca0ecc41588a10ff14c0e41593019142224297fc8730f654bf63ec876d90d21db214cc32706bd0a3e01981cb0306067a10fc28f0d2e0a62077c045039a087c0d540ed81de03b435652fb80621b24086512d89121244356512ba25644b41b59130a2570db41bb912aa5f300c409d8072a5d715e41c192eaa5ef060c0ce52f5808e0cb41cc835c87ff0ffc196835ca5e706240f652f18b864bc41b1836107ea0c9c1ea52f186fa0dfc1ea45c387fe170a977c64325db0e642ff52eb808a4baa3cdc045039e01ca082c0eb0209090e3cd8242a5d706bc01183608933127424c86aca5d30dfc1fa8452a5cf011c1c18072a5cb450432a9134813300bc04c479b8f72223c3cd52e3839601140c181aea5c3087c96fc045039a06c2001c00500060004029834f0ece1fc644687f0a5bb1c7c37392d4a5b74b5c27482d5105619fc96cc76511221caa96bc7db0fc61d943b088911066139c274867d0ba21caa96ac64906021d42969c2d90d1613aa968c19505d61d72967c71d0c3a1b2c39a52cd858e0b2403952cba5961cac44887650fb621d416985dd0d194b2e2e785d30d1a0b4c964c87911121f7a963c0e902151d7619a86bf012614ec2aa88470eba4b163d287fb25874a34960c5df07694afe03384d8a57b1ffc2f0876110c94aee45087daa5734a543a052b788fe0f9a94dd29b0a2511463ad88a28897112c0358450a56b105c959c39307654ac63ee87e30eb61d8445188330e7e175c274528d8c2a4a32957c2fd0c6a07943a292ada52a0b5a943c53b0d82183c94352ab8c4213c2954c82b08b60cd43b2880f08dd4a9e2a1855ea54b1e244408778a54718cc1cb873f0d061392950c2e503c60b5a94fc2c305254a761c38710a53749cc41c47378e3a1cda94cc6bd0c260bb439252978dbe1d0a948d2910eca224439386790cfe1d0c16a929591464a4e44a87dca5231f6c44f928f85aa1a143a1528d8126080a945c25b05a54a2638e8734a50f06542aa528587121722941c82b105a1d943ad889111461c8c2e6873ea5031d0493fc5e1114649f644a8860a4f71ac43088724a4f3097416c527788b6139293ac32706fa1b1c1a152739142227a2e1c32d06c917062e080710b85) (ReplayFast.packedGroup 6 0x21cc418839524ee28624a6c60d0b0e14ec38f86b9129a3622631c02f0066318a6cdc8731091318e7378e3903ea366a4eec9e113a626744ee89170db618b417384d68fbb063c0178035130616ac2c3897f0a761c7c2fc85ef0ce60f643ee860b0d7209346318d899342247c4e58a1d14120b9c0f1862d072a4d3a631c6b90e3e25344f089d3133a245c4a186db05ce116c17e89ab84ba4b2a4a6c6b90c1600c40178033006a14ec3528691066a153c6c48dbf1c66211c44488970e560b740fc8271052e242a3eec53b14de26ec52a89dd0db618b4126860d072a24c44ac81e305fa4a023b5c62d0ad91a66440876b00a5131e21482ada77a014a0c7cc630d2226ac4c185bf0bde1f74339897f055a25342d585870a961a9435085fb0c9a131c387825300e604dc09e8de5049a068c34c92df031d379635c860b0a760a54149819105ba33b62a8889f8e4a209e4238889112d1a666f58e83035a227a263ceb90d221a644c88e2301921bcc38a8ec306ee04b428884291012220441384c7098a11ec676836100420c9c751846d1ba204ec0834ced88f61c7c2fc85ef1d5611fc6f58ecd026a01cc068840d0a19318e1f089830fba25342f7867313561c7c34c869104a64ebc966871509a213549e34991975a264438a4b6190461e1644687849453135403949e9a73220c24c8c13f16c125362f785f90082011c20689910e1e253451489e890ef225443b868c94533ae475583e31b5927a63518043008e1a6425489e91d8611fc755494d808637aa3eec983135628a434c86910fba1c54335894d259930466768788929b3b0c73786a30d3217ec2f78043008201140238deb1b5a39541198eab0952083c23f894c8eff223c3bf4bf796d20b8c5be47dd8fba28a622493ca8fbb1c3c2df87dd0a3e38ac0218de514520a9473d4a29808a39323eed3c9085e1f744c8c04500863a0c6f5889f854a3952416c0e302211f7638f807309a24f1a156c9830b5616fc2c3897f135617bc5148673055a1a6434887150bde17ec38f87dd18c638ac4c885f9105a227c11981af0046007c7538e2f17d304dc089489f8d321a4438a8e2b0e3e034c115807309a204dc2838e7b1bca0a94726482d8d321a4438a85ef0bf61c7c3ee8c63105a3b4444f83fd1d99227e06980b2905b12bc60c8c110c5a1b6c3a3889f1146228444a880f105a300435f845b08de139419a839717d210bc5fb4ed18d321a4438a85ef0bf61c7c3ee8c63036239546d6820f1cdd3a9e715843b00e613442838361082538be38f86a30d3214241af84ad1d4e2c54599834d15ed38ae26a8d07889201ca631c53b008201145388a57046618b436d895b034e318c2b749918d321a4438a8e9f0fbb0bdc3ee899100e6050418f499185ee037418f42ad8bde28a433989ab055a1f7417b85fb0bde264411a80d32599264638f8991199a2dd617f8be293230bec17c8c188fbb1c7c53882fb13790ab64c1870f0bde28a433985ab0b7e161c4bf89ab05860b242a581a3055a26f44998e2b13210ab62a581a30a761c7c351869900e6112421d8d0706c60ab40878e2f0fba31e45ba8c6a9c5f2ed45ba8bc08fbb38ac3ee4d079a0e043c156c2b10e3e3b443ee8e2b18f231ac36d82ac9c570b7c0ca8e2b060a38ba3eecc29032a38e2156c25d03c61c7c15687cd0fa622543f487dd11560b4c16f935b18f13b465bd8bb517821b7c12e862d0e8e0ab445287cf91121f3a683c71f0d461a646834e5b8d8221e644488790d19341e25493c68f8722543e14777911a1dda676c8810f2d28a64c1897f13561a643488ced0e2a0b245144b758db618b45ba84a898c74cf43a34b7586921d1c99e856c945316fc2d586990d221c54683866b0b0e14ec35185f90bde2dd412793b900e64b9c17b82230086295c254840d0c5a1b6c6318a2896eb16ac34c86910e2a341c18593af25be26f452b895b05fa2dd2721d3990fc1341e38f8a7105924eba40fc6e10902207c2b64ceda7a24f32631c747276a27ca3b9c88f0ee52eb60a08b6181b601ca4c1c97f13561a8434c85ef0d2219bc336871327a6076406f898316c201cc3cd80470b022eb452b498393062d8601980351da238e42a68ea2935f0b9c171890a9307037c34886990e2607649e9871f0d4217bc039879b002a011c2c082c306220c2c5b08bad135e29744c18927032a0b8c17d9162975b3b4472a856b1d552dd60d38e4292ff26ac35086990bde1a449ea897f0b6619bc336855f0e2615840ec80df006a01cc00a8b6183b20b0c0cd497f935617bc9e1897f03b216fc33749ab8d3217bc34885bd0cda0e2c388497fa7864f549e789ab27ae3a64129897e93574f0c9ea93cf0bde19cc33785ab175a3a6416189ab16ea30924d5c2e316c125fe161897f259a26a4171897a92ff26ac171897e975b105438f8d671982290c5228d5b00e60b0c316843b088a318c6838ced175a068c1cb861503c60b7c715935103ea396a9e1d3d5279e1a6434887130b7e16f49e153d7948629149d753c39d324f0c9ec82df05c62eb29e1c5ef135626a49e193d700e54f6635285ef0d222d84149803105d2291403993af27af19cc06e832096c32d8463153d5a79e1a9434c869127a616cc74c82c90e2a3a0c09e82931ba209b46318c2516c30b9c5b053d38d321a4438881430e252dd61768b74a79f)) (q (ReplayFast.packedGroup 6 0x1d4a3a8c71f0ea11d5638f87548e9f1c7c3a747578e3e1d5a0d8c04503610676019819c813b00bc04e410b8062042a083c031020d02c602080b0816b010405a45858a8a1612963c031258d045602181148233010c08c41178086045a059c041016502b602080ac815f0104057409b805e026a04fc02f013d042601881088227010c089410d806204322b0c5430ac115962a185648b0715142c145818a8a16022bfc5450afd066e019819a834700cc0d1419f8066067a0d0c03303410d0601a8340867f00d419f4345806a0d121a1c03506850d1e01a83468ac7150c2b145678a86159a39dc71d0e751ce638e87388e671c7439943ef80820fba0c7c617031d4d560229354a4eb00d493a41f383ee07cc798475985ba0c82003c759000d4fc6056808527df021c2ff4893912a224c39253ed8df24fae44293e9912a224c39153e7a36619548d453e5a3ba475437b91b6a7c70d842a3832f0d594f86230846300494f7688b920d0a22484a1f9c3f10a3611321f7c0d307e64f72196c3ef065a0d7a9efc6930d361c429eec087015d4f6e020804504654f6636385b30e214f56307819503f94f4e02384a4a79f0e4c20b83ea9fab3f5410791a28abf1b1c94e855ea78f432c0ac8f4aa77b41040ab90d28e371bac25386950e291c6638c868f0e351c2e38587090289446e7b2904f02c6446a514c4d314514d7e0ab81631e214cc609b81350e294b6626884a8a2b318f4717c399081d33b626884a4930343e480a826f221d21560088013029d1ece31e842f0ce510ee31e843b0ce510d631e85bd086a19b202ac033006223ec02a82dd27b21cae161821e80ab01543ee85ab25ba23ec01a818f10aa1b2443082570f661cac4d48a351492078c17d93970fcb1f943f48e2e8e57184c35c898103c61cac44887db91421f6c4d6c14b05b1260696e89ad13821b6c431c62d09ad1ece01a818f124a244449189370d721eca42ac0550fba16ac96e88fb006a063c42a861310c626a44bd8a351492078c35e82fb22b1218e3ee85ab0c7e161c96e886325b233b417d898099db1ae429d8613132a065467648638d72184c3ee85ab0b0e18fc96e82f710c64b6635c853b0c2625944d689c1032a15449c78dbfa4e6210a4c0c6130d7236fc431c1e310c626544c091598c5a3b0a431c1e3032a096c43193bc9b7f00cc8ac896490ab01543ee85ab25ba23ec4858925122224dc35e87b385f64d7c01a818f278e248a02ac8fb006a063c0188055001a00cc03180a10f661b241618861043e095c34f81ab05ba1c4c429858710aa0bdc9e191751b7e0be417d895ea2eb241c17c891090ab27ac3098dbf03c60b4c3ed87e1114221cc448885522ea4cc44a75175a66228d46f2c53d0c621b8c9ed4dbf8c2626a44a089ad0a761ae40d386310dc615bc96c884e93d7249448389110a7a18c437181a703ca36fa3d9c0a111f600d40c793d90f664f0c4f5893d12f625944ca860b0d7207948ba49eb81421ecc9e188fb27b200d40c786bd1bca184c4f5894f135229240f0917585fa4f524f5c8fb01424f643d98de5278606544f5894112be0bec9e749eb93d600cc8acc19522e937969e1890727a627ae17c82ff13811ece47d93d9006a063c02a800d00c60bdc0d5885313d624f44bd8965130214ec30581e504ba0b4c0d386e30c621f841f288730f6625c24f5c05500c6003447d93d90356214c17b8035031e4f743098de5129e26a451a81e1251614f40d386e30c621f841f2887313d61ece3d988550c7a08548ac856e9bcb23ec9ec93dd0c26096435e82f71bca2504751c1e31cf5379647d93d927ba003430986bd00aa018c0d582f71d46065442980331bca26b29eec2f727a54f6e0d3856ea7b326bc4b293d785da24429eac6351d851d963b287daa7a71af401a818f120e2444491928b0c1639529e8d31704294f3e0199174a79714ec42187c10aa209d42c382b10e254f2635c93c78c161c92429c54510a54f0e373894ca77b14ec42187a10aa207f48acc587047619ba83ed15920fa0a948a153b98f8e1e9e43987a6a76b45ac825826f23c94e56017803508820f7a9adc39724ed4d460ae8deca60318f433752c98c7a10dc208528b83ca4a2a429c5ab0dd2214a95cc23b04294a0680b91fb9e52057485b50ad832a45aa78ec63d086e19ca785c5ab0c7219ba768c19522ad3b3622e84e69d871c9498093949d733ae48fd480790e6201a75cc54d23e53aae7538f1d02ba42b2753c15702c63c2a751c1e504b639ee1698e55a5b21f6a430c03100662182726d39705f64ae271cc2650d5938ce0f282f905a538be455935c9c5709d4424c84910e61f1a6f2c1a722951e9642388890f4936fe2b78e4305a5362697f87e098c74b2434649f189f614d24eec1951c51260e0db8e4e92ff18f421b866c929b18ec3a8486391421f6c16948538c721602415c82b114220e428948058dd6132c38847dd8c7e0934337418f8a86063a3a3c853111220120c7c6c70b66157a050c18f130616ac2c3897f0e3e17ec2f787dd082a19ac431842f01421d1c631893690c30b0c14a47478c16318c9a4891a814314ec53789bb14aa24c44f881e30db618b4307839710c22254401885111460fac2b787470142084c0d2823312b1218e2d5853b0e3e2774306894d14de26ec52a8931072a078c31685e110c6) (q (ReplayFast.packedGroup 6 0x43c2a8ac6e70ea5544e03d8024a9a71924a6955118c261c8aa87c635181d20ce0a58832aa1b1ba4a82550b8dd65412a44c6bd291154263739504a9df0974a7755078c22514aa82c6c905861c52a81c6e30dca3502a80d33d1bc94e6e37181a71bca4e6c15554ff8dbe52e2a7ec53d0dc621e2a7dc5df09d14b6631b92d8a9f30bbc35e8726a9ef210444854e382960ba4a7154f580e201b427054f3a75213a2a78c6b1285953be12c8c26a9db1774a3a529f8d924a7aa75c45d08b6344aa74d2d705a9539e09b8116a9cb03541ec4c71a9ca31c41708cc4a9cb0bbc1748c26a9c74b5c42754e18f961a32a6fc3990a0953760e781b0a9b701a4036817ca9b304fc0be80690595535e0338454a9ab04cc08954d386021d5aa41c45929051dfe3bf8768a9a31aeca16930326d5533e12d82d8884f0ab421353198da64c62a66d3e911454ca63059328a997021405a54c980fe0262a5cc45b297152ce37494b2a98f0d6c20454c586560cfaa61c6ed0c821d3aa60c45d0dba4c663589283a50613942e885d726321c8aa5fc6c310f152e635d93ab2506139445194b8a97b0b0c38954bba4e61394a5cc5d70e7d52de2c38710a96b161c1a4857ea96716a4a5454b1a696139aa54c57f0b06178c3229357295206aaa57c587095e1be2a56c75f0e4952ae08082ef08ee1c9440b889aa953060c2b054a7864e0d72a0ad42d082e505444d54a58d6611742599402a94713b4a2454a18c821bb41c0838f0afd527e43c949d905e1392a4dc6410dda16142bf81d10b95523e35c948ea933508c93b549789a616bc38854958c164d22a49d135225e0f8c7d3549183a206aaa47c60b284552360c581aaa9170404823548985de1c92a43c6bb2859521619b87e700a5520e2598480a90318743658732a8ff2204206547d8fea220aa3dd137225e11fc83d455f8b72157aa3cc61f067a4a9aa3bc74110ee228aa3ad34b10e9512e30e944aa8070cd4a014083810602b2a39c6c528120e3c38a54718eb62212a37c393269d51b6010835ea8d705ec966546983ba1712a33c6b30b161beaa32c4b110774eac41d41e9846a08dc0f481aea8c7120440e882ea8c304ec084545f832a2232a2ec0ed0211516e8a091370dee44423dfc76f0f7e0912a2cc58b279718349e55403a8064daaa2bc8a326864daaa2acea724e1514e9818724a8a3184c392544f866a49029d5d3430eb64eaaa26c7850ecd512e36592a6a89318843995447810602baa22c5270e31510e216839908115106324943f8dce1d3a3b5c6e1114e1dac452424b84960924039476ba73220743b58481287b161c2578718a87719249b85439860250de3248754a86b153ca19c46f2863205c425542f89e21ccaa16c6110e4550ae37792d4a8430794a1054298b82162c93854278d625096308941328474c0c391542185d21c949c982d6a83f034c059541d8c424a22a0dc64726e1506606e817ca82f123c26f501f897204040ca901ea82b1d84289541388ba50461ca84e4a81f191c27f874ea69f0794174934ea81b145417b8173063d502e0e981a2a8131b14389540783b61712a02c39709c9500e2379401902620ba9ffc02102254ff635a84b90df14fee3b787bf048d4fe625284a308c6044a9f8c5870a9d4f2e19a854ea6eb12dc37c533b83a6066a989c1db0b914c2637393078c8e1d3a978c0d101654b660f08870881717c420552d3a35a15ac9264ea7a3e21bdc93449eb864e0d82450d27d10a122561ca8870911f12cc37c488d8d824f2a444d17513d50f9631b83e4910f18dc984488180824fc240fc53d103d21fe1ca92d28f5b08fc3d6455f8a86157a43ec6e1267521ee02392f08ebb18543ae43f387720fca439c1651d4d20b601d882c8ed714f43b548698dd64b62432c62b2625213e17c93068ae314f42b8454f8a76153a2b6c53d0ad906660158198832f00ac0cb4339805a0ce219bc02d066d02560138094822300ec08841038052040a052c0390149029e01c80a686a300fc1a8434f807e0d3a2b7c53d0add1e8e44a87a2902322544084845912a2112420c8a110c91fd6450884e8f7b21a43de477b90d21dea3f6c8690fe91fa644087ec8f1322043c447d38fd21f4a3e5c7e90f951eae3f487aa8f271fa43c948219082208240bc841102d1ffe42087fe8f2321043c8487190e64dd242ec87310e1211e44488868f8b22243e248139112204a3f7c889108d1f9e3f387ee90b71f9c42e480d8fce20323fbc7e70fed20de41b885a8f7f20dc3df47eb911e1faa003c88d000d1a3643f868c90eb21f4346486790f61a32432c8750d19178643385e08ee321942f040538ee2014a3b7c76f00a51da63b480528ecf1d9c02952ad85fa18d40a581e52559154629d85508aa714ec2a945558a761552968c61525a10cb6023832c97d3010c5f453c38e3e4f0a4a6c71f129921863648860a2b310bc8ac47b38c361eca9cac61b2729028638e80a0a6371c7c98d47358e3a1cd29b9c71f26e54dc638f9370a7ef035c04c53578a864d5a14cc04705314cde38e9336a7eb18cc99c45c3808e170a1ffc04707fd4bde0e592f6a5d707449754105806204129f9c07d01314b5638f92d4835701140d541ad808a06b20d7c045035d06ce02281b286c3011c1b04365808e0d921afc04706bd0d76023835c86c7011c1b147538e3e) (ReplayFast.packedGroup 6 0x3641e38454acb7150c2a2805d00b61712b2ccd9302c63722b28c1af0461570606c95c0ab9f1a64b2d527581b211327f3c1d5033d3ec6452935c9f271b042a682749b5b150c2a2806f00da1712520c835273a0b52511c39709d1285e06f8452940b1b2c39d498d8c4e1b4c3a0428980760a247cc497d8bc617ac11a457d870213722bdc6f70a9a29022aec32706850a2601f8fe32cb20a240378116851325f47f3803f1fc600f47dd92eb1fde04642be803f1fc6008400f80e906c23e4c2bd855d0d9e0d0c7ee846d142e281437b854d1f920a247d8455d8afa00f47dd95cf1f921bdc50b898d08da09bc7ee8fb10aba0d0a2bdc03f1fc600f47dd857b0d1e1b2493a86c72ca23f747d8846d0a9a28124bec03f1fc600f47dd92eb1fde15f409b8381022a137407486c924ea1c343638f931fba3f241478fb104de15344be457d807a3eec01f8fe31b5a36ac5118137092a0e0408a80212bba15f41b0565dabba044a511ca23007e3f8cb2cc49f1fd9288e01e8fbb007e3f8c511857d2cb1596e3cb8176acb336ac6d695dd0231288e7f3803d1f7600fc7f189eb1fba596497192eb1f6215947f7854d140a288c2598a40acb34bacb2c81350e31596608a92eb003e1c64b2bc1cf035d595607481310229594e0c1819a8b0707340ed8582ab171174ac55651833e0a3c0eb8580a9231614a48857eac9f159c0eb92a6abeb42e4795815d203146fe35995f4a2d33d7c8b481f5237d539606e94e4ac9b19a433185feac9719d418b8718ac934b3403985bf0e31591e36f8740ac8b0e6421794c6ac8718e42d5866c907712e441d56418dba11749415507aa0e504ab1fd4ad0e7d58f622e9634ac7758ec38c84d309aa19de9d786758cee178c33a563b8892147c22392cd0e3158e630d84410cd921f629e887cac6f1b1439a56358e464c0ca02563390565012b18c6d7096e4fb2b17c6e5108158b61ad9543094612b42c28be903a258ae00f81aaac530d2420a8408ac4f1fd444856259132217432b44a386b61bc4251562387260f9ab10c5950df14bbe2a292eeabe757cc2a8547d8df251f42b6561f84c603b414b47c38f862212b0ec45b1081586e3a085d905a511a63e2884710f209dc23486fcac33211c4375617875a105433656158b4e18e433656138c764dc2433c87110cd584627f94c2ac1f13fc984560d9b3620c2b05c54f075a1ffe3ff884aa53b0d1c1c4929cac13075c0d15607a696226c3945605856212bc38a560385e61cdab00c4210cad57fe0f182d2abfb1884a985387885a4e1aafdc69f052157e63028728abdb57b445355f7908a21b2ac6d58d114957d62ca854eabe7211444255f185d21ca2af7c5890a9d57b642e8658abd7181439155e98d7a0b8c39255e78c0a5222995d32b0cad1f4e35d8722855f37940d388570fa60abaa46c5b1291a1612079c0f317d157962df805500e503ce07980f52bc71c2438186acabc303b4ae855df822a577607a80f30d59576e03d80cd013157663228230abaf007ca6a55d588da038c08143df8bc617c41ec43d787be17a41eb55d387a60f042ff55d18272041aae7c135039e0b2a976c343067e187c97643c58aae0f141a055cd871a1154332865f0bfd572e30b85c6ab93149433955c78d9e159a208c46d064a0cda205c40b082157163208756a4d3144493455c381be1152969c06709bd49ae969926aab830f2c22a55bf81b2114aadec38306c538be3238e2eab77178c2f883daab731f9c3c155b780e201a422955b58b120ce2ad9d571020e138436480eca65f181499755b18d9a1cea1ddc3bb079a17faad7c1c1005600ec090937eab5b005c03955aba732219aad4c55b068503de07b86acab4f061c0cf55a5839606aaad1c55b0b9556860758106ab3f1c3c165559d80fa026aacdc6ef0ea1566603d80cd015d1a1693992bb0d09565e34086892b2b1d04ac9d29505a556460e9819ea65f4cbc3915563a6c6558aac7c11f2b06039c3bc878902214d4e01a9352ab1b211c37d558b8dae12dc24055899082220aac3c8270a9d561605e80bb2205560e03c80a69f43032405f8fa0ab0300a4016802b20393ace1bb8eb2901720dc405557f8ede20dc2d24c77aafe31dc3618d34aaff1ad435b8c4caafb51c439354ab8d7a52aaabdc69f0d56129a4f5c37d13d555e642388a4aaef0d0c1ea542182965082abad2a728f227aaab9c2f10c261ca2ab8c13d021955be0a084d900d605f20b8c09302e155b625881012ad71164239556981aa027aab3c133022d559606780b2aac7190c2ff556180fa053aaafc0cd013d557631a8740aab7040413b55598d621c9aaabc2f128a31aeca28552b8c1a54aaaaac3950769553e9bf954eaaa74da43c655518da61d0aaa7c829098555363628710aa97325420b8c8484f70b740c8827aa96f12bca5b554983220cc42b35547820205baaa2c067020d550e32186f106b615faaa0c38f0b9554fe0ca86c10aa154f6171928aaa7718d43a255398d761c9aa9bc6c50e2954d636a8878aa67036c0be55318d9a0bcc944552f8ba60b62a7dd4fb05b154b622d84e6aa570cd42aa552989321032a93d3630bfd549640888a2a9d30ba40a594e8a14f429c8f8531988b64c62a91c4cb2a155486216951f8732531e32194c6aa3b187ca8dc6cf254d52ce36394b2aa33176c272551782a2)))) (q (q (ReplayFast.packedGroup 6 0x1d42bc3c3952ee13cae04982eb1e555e1617681e1047e4a64af4d3d50f562272a56d4ad0e81341e2238d06aa7b57a49c9953caf0716246f255ff84b60b7caff4e358b2a38d2badc1db2eb55b5629e96d4abcb16f4af255638a8a558aa66c605299956b601a95aca91b1a7ca4653e3808e4f8a982c3952609393636f8e4caf03019cad0563f8da658fab65c0792d950abe37182aeaaeb187caba55978baa565aa01c6bf28051eb631587acaef70974bbd57798c825de2bbfc6272c8d0d061c28340ad9b02fcb6656bd81865af2b5fc1232d7d5b1e05f96c688230db420855d582465752a4bc6e9292d519e36a9466aefb0e1c26e43c5871a0f12ba1c3832e855b960a096e4ab47075cad1559f83ba567ab83c1d12e0d5b4e1c396d2adaf14acb6b51bf8c0646fa43ec62f10f9585630b9614ad03074c0ce5585817e56127d0c0cb1f4120b608e882c8f6f02f412296810f6d5d660669758851300e4144455d86fa1572b49c0cd2d2557161c38836a94f1bb4ae245e786fa529a196c37f065902862f380a085330df414c52f780664bdabbdc1e305f60b4abbcc6ed29215336a669646aeef4e7444e8726aeeb1b9c9b957738b6a51e2bb8c14b09d15dbe9a584e8aedb4ea416c576b89d25da622887408b9b17342e99594aecf0f2c3395765871e13829d9c1d927655d8e0ed85ca8f9b21dc3e682aaae370cfcb8d8342aec3036404f575f8716137239dc6210e755d761bf83f506c55d6e9d785c8aeb301ecacc864b01595d5e01d81230d3106660cd951b033905fe0de854d02fe0662baac6c70ac108b60f5822d27dd5d4e26584a4aea3192c20655ad88821124ad6833eae9f5c24083574d81ae4fcaba5c0d907965672ba4c01706850d0601a80d9078e01cc00b834081171ef43cc4089811602242ff574781be076c3358254ae8b037422a57438aea0fdc1af55a583065692ba0c63d07325cfe30d85feae7b59fc13b573b8dde2532b9cc26104c64d8ab9bc21d2e6b0344440573387260eb2b98c6c529455cbe34a869d0e295cb61bf835ea5a71c7c324874f0d3617fa11bc06b25a508be11b85f3045d5cae32386490c822fc2b94c4fd09fe2baa502c61d14095c9e2d58718ae4b22646cd8554abdf180caf7572385c20b52b90c0d527e558fe358963eae3f02641eb571d8c7215fa414c34d0b12207a194d37f1052131207cc33f2dee0ca420440f781f203dab8dc61f0ac15c66016837126fd5c5e1c08072ad9b01e4b664d4d9a9a2cbab8ac7070e1a03b2113c2270bfd5a8e06c96a2ae270ff406980aeae23149cb87c14109c15c361338102ae170504b62570980320262acfc1432b3d5c1e2bc81aeae0b0dfc1fa835c982330440bb570387120d0ab80c3cf01355bfe0a1870f2dfb0e3c26e56fb81aa026ab7cc0d501315bde193837d067d5bd61c384d8ade719249d3965704611d5e37785010ead5bc60ee8072addf17a420956ed80ea02e405356eb8b66185c33756e9a54a560a480c905120201cab73c6470ea95b961c5852b09bd5b8e07596baadc3002c0098072adbf061c13256dd8012004403952fba5f6041ab6dc0ed020d5b66033806b09c15b5e1c580dd08995b5643b88510ae54bee97d80ecada70f3c19f56d183ba171ab67c6430b01594e03f80810bfd56a61c495a88397072cb2956cd87c6029ab65c20f01495b260368116ad8f01d41d48094ad8b00bc06a80728fe70da4192834f066e1fac3f947578c8e1d5ab61c6b10e49506e280941aad830cac1a242258c2e25fa10ec21d044a17fab5fc47f02215af60fa8094840b01b403785790b9107ee0fd85d30409568e1c495a2822b14740be40f5893603d408a56bb827a041a95fc06b257d5ae600d80acab9f031cae74edf80f20292439c8731dbe056c77456adad5a059c0ad8d7cad6f2114428558f8176563ab19cdf90a2237da720c45b2c65377e7398e41054a377ab5acdb31c4e39c41388db8ad6702ec6d356a19b6204a470c4e358b1e346a679c58919e531862a1854518ba31842c78c5e93075a844c18e34ad6304b40928dc4ad5f033403d80acad5b37cc0ac8d86ad574dfc37b87d9057956462a185492b215aa609e84e0ad4f032c05e8da69b770e1c1a14c6f826203a40834c6998de31a26d9d6a71b7609ac6d956a784da09bc71456a581a601ecb51c3cb01355a860e181bd1c4938c6016802b1c615a7eb4f816502b636bab4fcdbb02ae37cab4ec0c101923632b4dc3cf068939ae0b28e6aad33004402b809a850f0a1c7f356978d264a22b4ad67d020d5a4e03d80b09cd7059c6bc4e3b9c7639ac0dc8e4e9c77071c0de8e3aacd30e04b3456919b8a14446e1568f9c2e055c6fb568d8cd651a2b45c14b19495a2609c810c9a4f1e443f14d1f9a3e1624693568782222d84260568581d6042a637c58918dd5a0e05c937ead031ddc0524fe78a8615247f34d4d8b16163c6a6567fa5761f02b3ec0190135384e2a68e12acf7047c0884de1807e00ec6f0567980320422b3bc69b0d4e15142a384a9094e0fd41af4ec19d9e3b0437b8e80aceb0b64b39c5df09d559c62a1854903ae067ab37d40108e550d63068335286959b6750846d1d8159ae0a58ecc906f150c2a383428edf20dc3b756698a8a151c2478360accf3b0475b85111c4159961e183850681598e1528dd2acc304ec086565f870a) (ReplayFast.packedGroup 6 0x6396b309689063521260ca953f109209e2c71cb7325a23202c70c63d085e61542ae83d4b1bf096c0f1819505b259fc13c58dd81260cd43078d9b0ffa1e9c9e583b72fea161cbcec4152f39636e0ca82eb20314dde12693769a4f349c0b753c58dae4f12c6cc15720bd565617e863503ca5652c6bc08902994f1635a8459096621049e2498d847e2632134c55104d21beac6ac47328021392c69c5fd0469634630c8738b19f4aec42158cd902660eac65d73508195fae98797eab193169c33758c78c6e0e4c42f53ad85ce4eb4a2858c5906261061cb9840b1871d443a986470a09630622d81010d6a096c0a582e1316213ac2ef85db18c60b62c5fc24d045d62f630b92a6ac7f184cb1f58bb8c661cfaa57d543295e128ac5cc62d0ae5557617e955cb16f1814c3c58b5912262ce9b4935a9a9716546a558b184b61ad441788352696204c3e2939d08e609dc16c86f50bba21d2c57c2e90e4d52d636b84b308b220744238481296a223abd9c2e728a15dde1719776af5f066cbd797b2b15b033c05758ab8d26150c97b8290b153484c90d86f723c9629e36585608f53205c3d458a581263d2ac51d7612fb619cac50c6ef0d594eb69c993acb13f09fc356589d806600c414b589b8d160b4ac4cc35b0de2190ca4847af8a7a18c40d387aea6834d049b54a0589e22812c4bc0a9045d585e3068335072a18ec30c936b1062366c3fe93cb0b0e585ac4ad06324ce11b4920589388a24d6ac48c87926865462c2ac42f30aa5fe2c47c4512809622e3ef988ab11b565c3468879273a622e452961aab2f1774acb58898c4e58fac43c4f324495ddebbb928ab10b484c901846d2095620e1c384e0b1030e0c252587f894e1294230835eb0fb1b2c2b3587ba27a418c0b18f82b0f3508c9ad57f98c3610bcbfc587795da14045855875a75254b2c39c42f30e30e641ec586f870a0d1aa26d44d02213c1e04497ba976305a47834bab9756162c5d8586d90624d6ac07d765071e603ac35c6410afd61a636b9589111d619ea188472b0cb0e1c1a352bda57a5ccac31c415081520f642e883cb0c31b2cc2fc61d0acd20ae20b882b26d5605e01a80330acd50ce35a83352866605aa01c45b280561761a696d4afff1164bff585b902611bac2cc53d0c5e0e5c43855358a7a54d2c2bc88f308b61142375855abb61032c29d653013960fe12e86bb307d5fdebfb82d8b0a31aec22c9802b07f1164c1f584f80de113ac26c08d04010ce62a68338b0971b1cbd3584982022652c23c64b081d61162c38331254d610e374857ea8df184431b946eb08318dc438583f8dca4b2ac1ec14b2fd560ee0ab8472b07301140238584afcf1894bf349ab8db226aa234c6d904b211a2c1bc1a710c960d6312858f0daa15bac19c029005a11dac18c58f0daa1beac17c61f0ac5600e29e9802b05b03b40854e398042008c71c582b902e1f22327c3350d7e14ec1ca86071b361ff443893cb0c9e0eb2c14c0fd08e5609e9cc887cb04b183c2a758238ffe5552bd5c53b2f556086237981f902e21d2c0ec53d0c5e21c2c0dc14b302a4ea416b433b80460cecbd3488f8d6a223abe3c6b52f8d60662ef82d8b02f0cd48df581582965f92b3ad369257659d2c09c64b0811223e36b888eb02301bcc07c06d0b95554ebf2955302dd60368df95f7abee195ac05d76d2fc960261988476b00f5ff4c02c7df09d6176c43c58038dc221e298bc215262e15bac00c6410dda1602bffc4b308e535a63238d68affb20bc41a8879273a177416d44698d6a11a2bfdc387067d40be1ca902e9ad30e646b457f987320f6abefc3352fbd5fde3448870afeb024c30a8200a1870e4c1da502fa61e5f927a0d02f218605747a057f3a08a3d740b19112afe3185443857ef82d2444abf6c13b2b415fae22d97e9872e13aa9b7c62926dd5f9e2c786589ad310b42074d5f9ae6357c2c58d68a18f16546b64f479666069c55243d1a066431c0ae8f46877f0efc1e885feafcb116cbf1510da19e44340ac8f52afc70e5427557e1aca6026abefc6030b2a46fcafb8658afbb210442157db81ae027abecc5e32faf17c41ea53878c424e1abeac6bf0c06165422d8335072a153cb0684eaafa718ac32c57d18dd21602be7d7a72f5e0cfa99fc01d267d5f36010810aaf97594c9fb57c980a6203421257c78dae12cc37e5105a20a40cc0ab90c6a07b40f4867815d1ea55f1609e810886b3011c1ac8024af8701c426e57c181b24fca925c34d24955efe2c48d708feb1fd4435547f8be617dc2fe947eaf7b163c6ae57bb81ee053abdcc45b09d55ede0808c72af6b072c2b357b38b921582bd8d64f0b924a9abd7d7a700e20e240cd8560af5b182410057ab910a5ea622d8876a50b15849428566af4f159cb27819aaf4b186c31e839922b21024aed855d07b117861ca85e110e24e74418887ea68b4ce422e9344af475e4c17b94f305ad5e8603e809c8e7713b439d579f83ca09743e8c1a70556085497f87d0abf71a3cafd543b89fa50ea66fccdf01262e5abcec23b0ce95e6e30586b90aa10cbe011832f2ef15e6635986b91a654f460d393d12f055e5e30c894d0d1e4a22af6c1dd0b9526363138603131a1654af657958c1a14ec0ca81e105d6217c3d0928caf271b9c3a857918b163792bc7c01b003e053abc6c7390e6e5e2e2f197898d1e)) (q (ReplayFast.packedGroup 6 0x974cbc8b0b097260140a597b90f860be4cc184f302a22ce46fd9844b3071bbcb9e92d5151d65e641584fd0dde1b6412e875332d30bdcc0247c38d6a1b6415b992f0f861bf2c94c629083a195a415c6b50db20974bdc882aaa37097436c86b52f7120ae415995b2a362c2c5a086190d6a656c36c825d2a6260140a598c105f264a45e9888532d21f72a8dc6d90d6a20accad825d2a3665e2b00c2f917a5546ecad86d904ba64f430d951b33023062a8dc45b0d6a656c36c825d09da4cdca988ec505ba21e43ef8e3331822f4a415c45b0d6a656c36c825d32fa2c2ca8d84f11056520467d98151d8a51d2a8dd97d161612e4b0084f31d8a546ab00cb0b0db2656c12e86212c01660617c9804ac0312e422d86b50296342459d95891659342622d8d09105e13ac36585db2c0165fe9ad8d0cb2fb65d436c86b532b60974cbc597b8c3a54c2cbcc45b02a22b9c0a598151c0251d2cbbd8c118c965d6cad8b410db21ad422d995b04ba188427695311d8a21043e0992f15795ee60a5845b315e225c44897b910f165ce3ef82d8a70b12e444b889b108e1d849fe93850a2565c6a3893fcb2df4ca4b1397909a13187436584b90d6a204c4238d08b08b116c35a97a910f2221441793fd26b6161c2c78af72a862ccab00c4b908b61ad4bd49600aafb1b6415b82e32afa1bf2bd5c6fd056e31e2a8dd95b0db20974bd5861f2a3538ce12e8e32aa37116c35a995b0db20974bd48841110a203c37c86fd08de161c15b83312a3631e2bd5c6b51aea359cbd59620ac032104442880f1a1361149fe4cf798ca548461b482b8d6a20ac9fe888b110a2174bd4853b0b9e17546b0960119dd20ae22d84b90b0e33dc6b08cef0b1e20ac6ae95431a1133de35a85952a4233daac4c53b2b125882b09c4fd2c2565b60f282d2a6df181c9b7594b8de2652ab39d293268659cacb5c63d081965a62c393fcb2cf1084303865cb2cb189c32b59638c665fc2b11c4172c45549e31e9526a99b0beca66568782465a1acb0c41f07cd5c8e0a59722b2bf17c41ee592d8d66097415b81952bfe0b7cc9687deb2bb552494644e38d0e138c0f1860910e1656e36c82fb2ed709740a592b12ed54cce9399332b2b3228c949991eb00b052cc025957b28e1f7ab10c6b32c41601635a845b30095f5e30d8441071e0e1cbeb9638a8af515c3a0588fb11e650abb5c2db0bb2177cbb55955872e5dc2ca9c4fb0a592d9617282e116c965469ce88ab0fc64d2c22e87410bae13aac9ec44132794ace049861525651dfe3bf8102b29f186478e594d82965f8aca5c35b0959645631e9914b29318643ee594183c66502ca3c45b10f1651617d8832b28718cc3a0592f8d6a0974c9745cd84ba0bec2e659418c4e39325e8c2e117a164fe0348067059564f630d9376b27714c4baf8532b273058479440ef864203bc18d5937888219d2ad5c53d2b563792c10c4410a65548629d83353041150627d952084bf150412f8840b207116c23b58e183ca0b94049823f05a61d94bd6588ba5764e5a3d6c58f034e1eb25e5c39931c12c2e58586b505ee1b64c459903060264dcb9e8bcb158d5cf617999389797097436c8b0b05ee1ad454d8bcb056e0404170973d251564e6366953125561cdac9bcb0b05ee2b1c12e9935a9d22c82c81ccbb04ba116c0a59805affa6014c81593381fa087ac98c1e51cf5601e3058e7a979709745e5845b0296601c42758e385ba4b3aa56d8e3196917362e694acb25f0adcb5bc10105c209daa56d4ad0bb239eaa2cd7912d6e5162c62d8c526b5632631c98c8a9ef3afca7b580d8b2a60325a6c1e5169964b63e28274afff1ad4bff57b98bb64da4bdc592b80ce0952c94d34308b613ac2ed97a8b24f14eca7b9328b24b04fc0be592389c212a2585cb0b32461874a988ac70db26304559488389661ad444154a9a54e5bdca5459239632116c563825d0db21ad429d8879105e64860a584e688d30b84234588b8d6a2b1c36993a588b609749d2559782022122234c2b705f60974369988b2b2e11a2c8fc2e52ef5647641798eab1fb1a3c4a6588783c63932be3c1a70fbe1f3c15554a782022104c7e4b0b9642621c5638b0b323a097435a8b1d08b618143918897112253f49b494a716352c2e17c825d323a1ad498d93a72e76116c585850515362c6c12694fd0f6620bca098ada89071b6425997c70546120ac8ec6b50db20bec6ab991bb15e116c12e8897112221e49b485db3233052cbdc59178c2e169c3ee59119132225c9cc884732216456217937ab227589c6f25911b0620a84c1a590f909e390e7218de4b21b0ba4c1f590b8fba642611781d103d1632630b98c8b20f0e3422654cd8c4e5332c82c1e5318d640e0a59673ace60b6a9d2d3a5312222942ea8878b2031814c7fc7232a33225c448887926d25462a5ac1e305ce5ecc9c982d2a94f116ca5386410dda52d4a029876b1fb1f0413b57f187265fc2c49c63331261d02a2cc6b528b163ee0e881b0b1f3069cc1a58f78b1e15b2c7ac6d326f163ce40b8472b1e33b342289338b1df189c99c47718c1e1dc2c76c24d0f6563ae0a5952cb163052c22d81013161624639f88a53122228abd2c42f2f495fde17281e30c125fdac34c6b508b261a2c74c5450b823b3ac73c603047e54fc3d2c7a527a9615e03e96fa91072104407888330ad) (q (ReplayFast.packedGroup 6 0x14ec35786950d1e1f4c44c889727322b3c12e978310f22cc43728b130a0258b2cd1c6c93352669434799a325aa2a8acd1c6c93306182ccd181e1151166b6ccd99a4b357162443e59a98d921b3459e59a781be113acd2c6c9167d227e44f928cb34714ecc2099a191324ca2ccfd98308b6182c3579634b33b095418f59838d921b3c59486cf33062bfaccdc68f25a96666180894ca95f1abc34a94aeb32f18143e959958c8658b2cc9c03f007a5262cc1c6cf330566469b4847302ae54b2cc7d471290d66363248750b307001c5644b838c362e0acc0c6d50c0a163c9f6597d800e32f2c1ac605306a589eb138722aed35da47665979954a08fc545558d8da65634c7a5977800e330a71acd1d1a5a162c6924d1f9c6a347a6b1c58f0b12358acbac06f00da171438c546d870651b29d0c6c7274165a62d9867483e307c41da53a18c761b9c9d0476f8ede168a94dc421253564be9b5960d29ed6476204991b87020d82c8bc7bf038a071c37d54238c221a0c33c942328214e8630b85b32dd64f642af866d27421c4ab78c38d2de163ce1ca9344a60b18540499304b0c7144c1a49862b1d3007c99d58b98da61cfac58d8b30ff159be9ad810108b659ba43bc2590d8621dac57c4f307a962ae1c69468b14f141c20458778c861a3c348858125de61ce0e68189043206aa9f5c6b50c0a4fac4475339911e55e499c586b822e044c37595dcb0d31b14399477fa25244dc236901681cb04a4072877eb00b1e0408157ef803a006cbe757c7a51a0cd4c1152c58126185496257c3b1e61f22450c8a11bc95ecea09845d28e95eae1758e2a9e7b162c0d38f3caf3312dca0a5789853a54d2bc3d34b2f0d220e30d8882ae674c740e58580ae53150cc7456cb8d5262aaad8c6bb315d0ce61ba8338aafb5ca4c3b553f82c65fba19dc61f067554ae05e96caaa371b74ca154f78d7e54aaa4cc6db31714f2e30d9872a51b1afc9e552778d7e5e62762c60f2a7d3afe30c95309d2b4b9c0398041081539fe2c3858b0afe35aa728c0690b9538ae307953f032a38aa70fc61b0cdd379e95280a49a93162c6b04d45866a4ddc3ee84150b0e5ccc3ff93ca9a871834cbc4cfb85c20b945b44cf784ba5f1c7194c6b89fa4dc262ec301049a0c6262bc68f26e531461c5844c989f1d4c3aa868f0bc64a225d4c45b2a321c942e785d110f220bc93b4b9d8c3618ec2209337294619cc183978894971bb4c3549ab88820f6c1eb95bb07365c0cb1c49978f661412441c4410ce520ae17c983e8f87576c4f598728f5320bc41a8879273a177416c459f885e10222b0c1432f860b2a29fc2df178114e6bd982e7112e3a5443c4483831206ca003c45b000e1b6412e84830b9e176c35a9499000d120e35a887929ed001e41586f30906158429f84830a7a001c41586d91d8a14e42cf84b31d7e1464a6187c318d5167ec608c568a73120c0038ec50a7e14f429d882b0db21bcc29c84b31d7e1464a1c94c30b3e1ea40368143026e06c473f8de7054a39423d4d77d09ba0e3ca25459fb182317229cc483000e3b1429f85390a7a14ec38f882b0db2167c36587a90dda530cc16851d02a2373470f81571c011ea6c608c508b3f6304627453f890620ac379853f0ac32c2c25584b91d7d14fe241853d000e20ac36c825d1d8a14fc2598ebf0a32530c599853d0a760bcc9678e9505ca2ea229fc53d0a7e350ccb493a68a7f14ec17992cf1d2a0b945ce44838d6a1b6412e95b084bf074c190414984765fd207fc6cd2945001e22d84830c9a1ad4cad86d904ba26ac2b099272afa62bc44b88911026211c43c94fd2576097cc19847308de1bf437c85dd0a7e0cc41ba82b90b0e167c42c80ff0c2e4a9c3678997000d03fe525800785d203fc16c8149000d15864d5951b09061ad4cad86d904ba351467b8cfb11061f0ca9085dd0a7a31e46b38d710d9e185c2d38561254e2f040c8833105ca4a343d4846e99ef26aca8d84831056656c36c86f30c3254c467b853b0a7a3afc76284ab0a4a65dc967961505ba31b467a98b1302933de24186192a6226aca8d86b532b61b6412e884130d21f042c3992f3306629c67b4d459056656c6a487c30c3266324d5c48310561ad4cad86d904ba12ccbd58d49324e62bc1748d3f112e26aca7e82f91a8a645c60357ab8906656c41584b30db21864a9898c118b1220e241995b0d6a1b64259825d2a3633eca908d670c2e21dc44188850d9e5eaaa8dc6b52a361b64c8d551baa3620ac36c86f304ba65d42558ebf0d6a56c643c991caa37120c415995b0db2097425c84b3161664f4cc08c068907116c2414d098c4256c2241cd09090553de44b98ae9a13546c58584b90de620ac2558ebe90374d0c9c0448384ba1ad436c88771a12221440d86d904ba120cc024d09aa362c2c25c86f3105612ac35a995b0db209746a38d091a9253dcc574d098d6a12e4ac48d3f0c3a052c68456038d9a580aa8dd51b32f96636a988c58b2e365c4994598b85f22a82c0bc61d302d65e619a9978b3134e4c93c59878b4e158ac53c6192a622da40f192cf05ba1f74c538bd3032238cc3b2c76525196616033844cb3071864a988c36b2e3162ccb855b185e656c295ec393257965e620b9732b08b180c2ca96212c3264a2bdcd3931c6520ae41586ef0db20974bdc996912995ee641586b50db2) (ReplayFast.packedGroup 6 0x93e0f88897108e1abc04686f9237a0a6c447889126d2093c3a18d471ad634b4cbf47d383e2001c357808d0df246f444787430fa62b2c69699a08fa718a464d429b8ae2660c305808d0d5e22646cd854f03e2225c423888f2732093c3a186d50e02519c37c8b0b08ce649c3e986230c4a18bc6a38d0d073213ec216829b08111f4e357998303e2225c423808d1132366c30586d50a9e1be4233992728ce4e6414e856e8e031b54cb8424fad86093c2b8c08d33064ca444c8d9b251a63f214dc349053a15c2146c18503d9093e14685fd0c360234cc186cd0d5e0a6c3808441049e1f4c19883d51cfe0f62127c7430d9a093c68847d38c16561c99447018a121a46279926c85370a342fe85f3053610bc30d86cf0d261a446aa86730aba632a14dc61b0d9e1b345e5993d09e5093e3a186cd33060a6c30d84410be619cc2fe81df30da110430d808d0e86660c29d86cd0d5e366cc20854f18320cc4127948e851b1d0c34986912e822be4cc1828d316a4ca2146c6cd0e861a4c34897411a224d6c41883970d5e660c0f8808d051a1c0429d993d183220fc5e04701968246f4585860b0fa6226444b8d9b1026211cbcd93fd0e02064434182b1326611ca146c6cd0e860a345a0429b8c1e2f02146c6af330607c4046860b05ba4f2444c8d9b0a9e4d3ca5d8897108e1be423399270df611b4146829b327a0c0c82a54bb8db207c29a7c08d03e2660c16e93c9112e211cc578b0a9cff17cc30d807f27ee5d9a6aac6930d225d049e587b300fe4fda6a9c3970c6e4d3a405d56b251902363a196c3011a63f4a688b088ce317f41ea408db3065b0c30581f10b1616542c387430a761a3c405808d165e34c46a985391132225c448881d26d24d6ca5d8d0d1cfe550c1a4958b1a8d023640599832d8607c42c585870e861a3c0468d2b1a3218e42bf83492652225c448881d26d2562c68a95431a066554654408d83e2660cb61860b0b16161c3a186af237a116c00387d31132225c44887a710264da4237935b0662153464d861b0d261a4431e842f2e824f2c33881df011a08ecc3b81ff176d202e2c3880b1aaa66a2bf5c3972fd566a63a181f133061654cd1d9a31a6152ee32186451a1a30541cb92d9177547368e6854d22ad523e34986912975342eb29809890175b0ccc181f10b161d0c695948f10164d6c685480bb30607c42c587430b2a202c6b559a3800e331aa41c6d7290566860038cb2ad871d0c69bc6cd1a6e07c40038ccca8e351c4b61592f800e322ac7ecad703e2001c55f58af8db24ff2c45c5950c5608fc9974485890a161c1a48a4aac730bf4552547d8b1651f2ac6c60d2af3024cbe3556b904e521aa9dd95b193d05d60ba816c8b3316640e0979aa9ef1654ac654bb8bfe53241ec54afa6d252eaa3fd35b08a262ea960c0931f0546f625c8b0aa377366c946483f8c1e4b623a1c743107e1b345684d558c7258e2696c4fb295d1d0e0f8931903e2656c5b78ac303e234b4cc186d305ce4f24448927305f61d0a696c6cd03e2656c6534d0f8d9a2c1a5fac6d331ea55e4b104ba5a6b62bda41fd95b03e366a4cc181f1174a4ca44489369029620fa5d2c6c9335207c4a7f8ca48a73182c3e941f1b3521b2429c8d353306182c3e98d2d0a721b245d28cf90c3634d40f8850f0d9a22449b48bf506624d6c687842f073262ba66fc4b12ad532e60f1927897eb1b2429c86af1a6a66a444c8d9b3306182c2a7858711224da46968ba519f264549ad8d0e974b1b2429c8d3529a266a22d1c1f5237507c629c86c903e22efccd486c90a7207c42d18cf905e24b022d1c6c90a7207c45df86c903e214e46aa8d2d1016343c69a99833352182c17886af2c5907c6cd486c90d5e63f40f885a3174a1b7c65c85cd85ce17322d1cd2d0b46202c3648d2d19be64f4a9d8bf499bf64f417f8bf4901764f4220861b0d9e1a4c348863d2e821ecc129947f0aba5f2c9e545a3b3065254cd44429a37a3f2c107919883e3660ccd4860b0d921abc0f8842905ba32945cb81e30e4a622c44844298d9266a4366992f19be13dc7ae97a12d16435a0f8d983335207c4cd043ad89ee14b20f8d9a3335a66a46cd998329ee4a340e183350ffa182c696864d0a7607c4cd283ad0bae66ba1d6c7fd10e20eb41da862d06f203142d1880b085166becc199a90c1614ec44a59ad8d922a220f8c7fd072607c4cb159a58bbe07c2cd1c6c915c564be1788b96b1fb228c3ad9983265266a2960d9833352182c36485391a6a1abc39288990ffa34b419a8bbf31ba024c96045398d922c1429c999f3351608e0f298408a731b24582845b31fa1b24cd48d2d0d5e608ca688ae328361ecc5678b13060e09743728539151163f63648af4b04763f4696562da8a64d6a96dc2e925b551de19a860d28ed533622d833508ed3ae675c9162a8ef105c95e476f872a116c30683350a7664bc9b59403106220bc6cd87fd10e2204c94683b5075a18b423b81c306f20314094876ea74b0cd4c1194f6a59709746319396a50716245984d738dbe4e92699c6dd297134b6b1699830d921b343578d2d194a66a422d86af2c5a1b7c9414d2d8a7634b46998d7308b6189c36f82fb04ba51da696d4cd1a5a116c36f82fb04ba0ba496557838db652e2b16d9a3335266943648b3715ea66b43648b0508b62a8c32399830c16))))) (q (q (q (ReplayFast.packedGroup 6 0x65c672b8e2703ea3612ca8c5450a92094412681acb2671a6c3498714b24f07140638246892b15142a3849506c13916712854d1c8963f65df858b176d639e52e858b14d95efe695858b1a69384e7098e069acf5efc6b358cbb18a2f0416f8e28b18b359c0ca8bc0b15f150c2a298aeb1731b842b758af98ca16246364e5f9b6e11b472f58779c6e39b40fa8d98b0db38dc740826f1b9d611e0e89354afd7150c2a297e980d601a42e2424f8a8a151c12757bd8a8a5ef42ca85891add5ef62a185452f7a3592bdbc6551cd95e6e2a185492d015d9e0ca8bbaa773065471b427584b61b040f1819527aa4ee413a572b8e2a0e3ca035723871e17128b3c26d04de459ab8bd6d92ddf0e2c2294d199a322c7ab61d7b71a6159ce0f098e6ac370e343b8554d89965532ac9c4fd0ea534665858d18ab0f1b4ca3f54998a7a18bcbf553b787164eda910d38f267a526290ed04f244211b490e556ba27a499c288925caa5f04040ca9022aa43474c8bd81f51ef5534ea5d8f82a1f700c4017803320463cc40b190faa99f0bac4c740f9871203e2a5fc5bd0b7e01caa5dd13d02c6056483195a121d9529e2f196eea4a71ac4cc04feda4c2494c1f18feca91f016402e977509c14e2631e804700820e649c4547d9ef643940ae905ca8ef18ccc5c54678b122b2aa24c6410dda60e29d8c6c528914e8e1cb9344a70b0e041c584089e9f16acc214f399e723d3c9bec1cf03554dee19a8f5aa6eb3794565534f843a22029a6c0472e2d4c4636c86e5162547fe17f8aa29d871afca904e55856234326c4c25b2e4535561cb938113d212126a9d1ff208a11b49074d378d0e6102696c2593005349e45492969a2318c42a0467985ce078c17e86350cf1343ea9794889a1b116c36194a699ef076412a4cb185f660fa0a9c45d32a259cc16d88a302a5326622e97e8991f0e64c234c1984b604045f9cd2705b12fbe1bf836094b70c049d844858dc21212516d2bb1c6527e63718cf690cf0b942f0483f88b652fa41dc2e10296533a405c53b0c164d349e447a39caa0b621dbd39d113a1ca21d7c3b70ba20eba3b8c5450a86171a33ccec30cf219fcac946798e8219e4761470185f65dfa367c6050e491b3636f961a8d930b9c30981e30fc6226c0a587250cfe0b622cfc53b03c61dc22b8c67f0e49150617c8e33034e362410a453983ae067225dc6830e8112163179310883f1b0c0808278853f02340198031052907c60038ac4811b1abccc181f1011a150436b84590966107c9949927112e207442386fd053e4df220fc1f10a821b340038ad084871b5c37e86f9053e1212100c7a304010236cc181f10a82107c585808d0a7215c444b41ef8a7651da0c0c3990b3d0236cc181f10a8206040f7808d0d9a090a20fc1ef0302150404681f10d9a1a3cb0984fd29861d4c17b84bb083e001c56587ad16f512eecc181f10a8206040f7808d09fa530c003996f159507be405998303de182c0c08541011a07c429d86cf0d921a3c25d80070db218ec58591bd095614e438088971596211c9fe858714964e142ae861b247e0cd463f480b8a8207c441d81ef030215040f899830d5e622c0038b7083df1b340f881ef0a8112ee003940f191e63140f08b708487506c0038c9926b60e5c418819716f506062a081f1030212ec121800717b5090e046868f26e615040f899830d9a090c36c9613237a2c2c31d941b0a721c0444b889b270a211c3b0861b27fa144c2778587082a499c33a848f25e2292c9278fe907c62fc20c0c1810a8207c4405883b800e32b2405c08d0d1e506c96a824310162fca20fc007198906060c082438a8202340f886cd0d1e4b540038be283df001c65841818d5e660c30181f10b2a4ca444c8d9b0aa2217429d8267107618a41cb932f0cae21c40f781bf083e090c0c0483b811a1a3c0f8854110762c2ca0799832652225c22d86af107e1d3c27e92d517dd20fe423972b2a6a60d414e94669077660c2a09329112e07c42b8c6af0ae1202eccf8540901318ec9bd45718972116c40993291076664444845418a8215c458145418a82660c687808d03e21abc347999926e62bf4305853b265222644048afb0a022ba45619823152d202644b8847103a1b6425b845d26fa1bf414f95188fa70ba473d45718fa615c468781f133061654305808d0d5e1a3cb18880b10122bea405cd0f03e21f4ccc185950c164ca444c885d32522ba2404c50129a51f4e2a08afc8e871a2c27345718d5e660c0f88d0f152e622c53e4541811a1a3ca078ae9011a1504b09868f25aa660c687860b03e214ec357839715862a5c57d81e50c6e1b5c22e825d10cd1506347808d281e4b54cc18d0f0c1607c436786c90d5e15c45ff8bed0b2a150427e963d17f115c6347808d281e15c45744599a7264f222b8d9831a1e182c29d86af1aa62b0a2a0d4c3274512eeccd808c86671b5c1a6862f28f90ab60a59278811b1d0c0468b0885371b5c9ba424f87060d7a0cbc53b107d02363a18d3733064ca40f886d9011906060df81ef0302065a046c29b0ae2660c305808d0d5e22646cd854f06665e6c01581f1112e211c447885d1122202c3a186f90df64ff48de84bb0b32093c3e9932f0cae032cc598425055a20245168698855b109415688090a82296c34c42ad884a27e415647d3849e0a6c44b88470fa5) (ReplayFast.packedGroup 6 0x1aa434981051bba03a4637829281d303a455e410581d2015473886a90a8615142a4869300760a940908e3f035e06cc11592e125c606d40e88da31cb20a4474980bd13263194c57858d0f7d03a602a8e710a8a152413382b301d238fc0d781b304564b84971806d03a2368c72c96b51d2604c40828df28263150c03c87b70b122cb2074c0551ce20adc13385430a920a946ee80e9022601b4098819f1b6503a613380551ce21a6c2a185490d2603a46d99671033e3a4c038856b1d12125438b8b3e8a7f2fdc666853f18f1131e34985e5098e0ba417292891781131e34985e516fa4a242634541acc6382213ac54504ea35c402a86a90d262584738899905265b2c6378540933315145db85431aba15240d089dd18d925862a282e9159509d62f29696836f09d42a28549040e06cc0db8e528a8337741528e3e84eb09d412e85450a86150416e996d0fc24e749cc889d1bca35744b085e52a6226622a0c055040e1504181831886831ae41a045418d261794944805504ea07942a28549040e06cc354854304765e6c14889990c62069c2a098c51c4926662a185451aba2edccda8c6c92c34f246b847d38366394a1a0c60b0fa509d62a28549040e06cc729869b0d2601542c38713040e15146b780071b6906de56581a717c901560db8ecf1c6206dc2f685430bca151460a827500aa19bc6a48d6b0586069c7f38bd31c49015613a8c150562151411d896100aa35ac66386e30c620be4bcf405583b20d040a182cb175e08ec34985e5251206dc15885ed0a8619b4129805507164ebc5268a71127666444cc496183b22ebc1a08143036e17b435485430bca151434982c3313a3524336825307164ebcc738a4c84eb30545d78341028606dc2f686a90bca1a4c6ab81d904ea0b0cc4e8d490cda1f74129838b12c201ca13acbaf03b208ec34985e525120d040a182b10a8656444fd82cb1bae35846638c7305c609d45dd4dd78d2617945d79289068206dc2f6866d0fba094c02a838b12c24b326abcc150d2617945d79289036e17b42a185490cde35246eb82c70586067c6398cc705c62f4c7144c15af7a0b0cc5785430d2617945d792891aae151460a82e328ce330a60ace97175f06dc7678e31175e0c1418881b727763054745ce531d163a726ebcd571ae930562a18545182630542c48c0c868306dc34d86930e220d0475e4d6f9ade069c60b4baf8bda17dc188830504610d062a48543036e17942f6866f04a206749dd86930e6a19b434d87111c6e3b3c5d78db51d2e07e46cc8dd7318a0b041a0889e9d7b35247674e879d0e38526a4d7bd0a86151459b8d491ad53ace759837b06f23ab2759ceb31d793a362a185472cc93a1e704856b1c39397e30586b92e4a4ca2718c5450a92595a6ebd9771ac936d62a185452f7e348a6b3d6e1020d355e2a185451acd29761429660913f3b3c750854d1c6d0d9e35f889e849f397c73341b7836e297416182f5036e0b0c2a18545049e51a41c6965b2fd607746d6935306ce1c3c34994a32cc2027cb364a5d836e0b0cb3885e50d264a2452e8e9697a73584bb38c7294bb150c5e94a2fac0230aa4fdc54318f2632c666424f836e1c3c2f28693049e3a344fd82c904a6667c74349fb8d3617b42fa86a70a8a010c020804714ba103425489fb272228ba127c1b70b7a0d9c38785450a9207740d785ed0bca19cc78e824f1aae36d42a2804314ba2584b3b81a7145e392c6eb847f1c8d36d60db82c31aae16f41b385ed0bca19cc22485450a9207740d792f9259a29644af8a1d034e61246da4d5786ce17b42f281b70ce611242a2854903ba06bc2fb869327b608c416483051d0d0d9e1b382f70a8638c46a781b70b0e0b0c62d8cbb336a2e9a1b3c5ed06ce17dc2a2854903ba06bc1188e310a86353c0db85870562179434982c30622316c9448ba704b21b046ab8bf71c553a362a185451d1938c671883669d1b0e34b464e31836e1c3c2a2854903ba06bc2f685f70a86179434982c91c620c2c182830d27b608cc944966701a60e34af294689c6315142a481dd035e17b42fb8543046238c412698aa9d1708347364e87a51257921b3c1b7058659c474381b7058659c42a2854903ba06bc2a18e531c6e069c1b38c0c9d0f150c2a28d5d18da4ee45db499183ba1a6c2a185450d2651a44c88e869c6306dc16196710e1e150c2f286932cce0c4c9448e9717a7631471b436797a606545aa41b78a8a150c2e081dd2c36171c037999f05963afc1c7838306ce1934cc18549035e17b42f286730a720c5cb3381b699f33384c978cf8836f06dc6c3c4c717820ba45be44c785ca0bc466641b79c62383c7468e8b1c5238fc744812d019200f40db8053098e20341f1842b1b46576c6c359b78f56080acdacec5319e57fa4ccc99904ea270acd9c0d733635b7404c59af926e24eca5f59ad871e63f29a8d3513353058c0ac8daea933052ca4c59a183ba586ac7ec1db0ee12ebe2a1854531fa2ebaccfc5ed0bca0c4433953bb8bda17949dd58c597ee631463c4bf797ee664617682e71855660e2a1854503ba660a743c5ed0bca19ca6c3cd871d0e0ea474559838712171ab36c5f50bca0f6475b8d991d42373ccc1489f8c16227a6e7d66d1b9d660e1d48ce09c0f35fc70581f51c0d51c6a3886fab30307440d65351a6a236c2cbfc1cd26a9)) (q (ReplayFast.packedGroup 6 0x1a4c0829681052a125427685270a3a1c54253874f00aa0c54b5a8dcf187e3124a608c4a892b0414110849509e51306cad8c1e892b179434983152511041602795db02090246110804f016e0244b8481390d52150c2a4869300a204240829681062a0a42048c221009e0244028824f862e0416b538da1017e3992048c04f016e5c22028c02f0a92151c4fd404f9b32030c02784c100a233344b081051cc237640618e6708fe15ac70580b717a6030c05c8da1016e10941988db7049e05740488def0fe60f84a23410580a2130466689611b3202e42b580b7084a0cc42a18545144e04140db83171ba6367c70c8e1d1c123a1c70a82a908fe384469c82231c26020c1439350820b15ac0db8105092a37a41528e528e2f1a6c34987171a7a208a24ac1b7061e125269ec4250662150c1528e471c9e391423f86f71a79333634d86a7199a12a2411ce77054a392a028c0511b31130602780b7182a08862b58e20809f36642b5804f00a214ac2928e1a80a3031475b404f9b32031434d86a7009e12a425384fb17ee3ada027cd990ad6355c6b680510442013c6e985291bc5088670c85291d75014621283310bea17941ee85291c41013e28780c3017215ac0278051084a150c2a28d6f1b3e382c70a8a2704420c9423f8e8706a2338c69c87f1066a208c2604d6f8a523b1a6b6cd99018a15ac70b8eaf0a3a3ac26abcd99017203142a2854712c20d946d384051d6133361bf967697a704e40be485b827204522b5c85b2f362f4c060885b017635dc1108d831b021094b4e8a271b2e15346348d8b0ad6150c2a28b2497a702ec5e98daa98d30fe45fbc5450a8e5cb25e9c58d10b5289e1c68da293070c941a7485b818e39b2212cea12b8a3a842a185472e0610923b6c69b0d2633322d0c5430a9238ecb408982884b10940da85a10a8615240ce8e31130510962d08ea11d8e2fdc2a18547084a1db4b4d813b10b636423b6c4251d423b1c2a185471b8a0d141e78e851b2110962128ea10a86151c3b683451d423b1c7468bf70a220f3c0b18d8c8edb2fdc21285110b423a847638e8d0a86151cb48969b027637dc0ac8d8c884b3a842a185471bb63a847638e8d17ee289c7638ea11d1a3acc2d0876d1aae10945e98bf7025a0ac46b68d6f18d23664029880d02b235ec6e097ed1be935ee7468d7b027656847014d7b87c2370c6d7842b07c619546ce8db701a2511a6b7cd6f1d4135b67638ea10a86151c742969b1b3110965e98bf7025a0ac47508e8d0a86151c41b834500de0f3cb4e8c6900a620342128d8d02b2058c6fb4c69805200ac0138e591af12f4e7188e06944f02dc634969d00f65c023b6c76d17a6365a3b6cea11ade3b1a2d0cea11d8e150c2a38d6d0eda1684b4d8d968b433a847638d6d0eda1a6c349871717ee37cc7468eb30a86151c1a2855d074a0f3c6c58d911b1a361401f86f70a22032458f84ed144e31bc6bc80291cd61682513cd8b007e364434d86a7095235ec23f8a27065135b62a18549036a35b40e481c3033a389a6b6c1b50a8a152473e81bb035e393a3b6c76d17a72fdc750816302b2372c5e98dfe8edb2fdc750876d02c605646dc8bd31be11db67388bf70d361a4c38b8df31d423b1c7468eb31d0a1db46e2883700de216ead081591bf11db65fb80c1004e3a842a186f702b2059c2ae8b1f1d1a150c2a38837068a01bc1d284ed1bee168401f8de118de37022d0c5430a8a014c3b6880d10b610ac21286531d7a16846b6927730f13af66b18e898d7658b26fbcdc32b4237da742c16317ed39c65fb8ea11d8e3a3473881632d21355e6ab8ea09ce32fdc7508ec71d1a20dc03795a102b258ca72ccd81050e361271fcdfd02ae372271ecdfd02b63a3a424c6c11091381e01f803d1c8d37ce096812b1ced31a606496b2892b38f424a8e7298c315146308c69033e16546334ddd81ce5a1a6edc3a50689375e28e8eca98d315146348c609b6b3b0458f4db38c0660326d1c5430a8a19aca034d7188b211da6b7c5430a8e5a6a6b2cec1166e357676797b71d6d352634d85ed1a91355e2a1855c9a930c243a84ccd8e2a31e62f685430bca15142e098fd0ce52fde5fb8eca982b05040be4bf79d42388441b806b00de04547634bef81aa05f25e9c0eb106e2f060378106975f010c02384a893f70104a8947b784221eda4eec13d0716137a4ccc5e50d261cca4c9c0d90796027a4b0c5450a8e2fba110c1cd04424d523e9c5430a9214e22c6c07b27ed150611c81b7046904c62f685e532a204c4c23866e826304c42f287dd26ee0744b0d41318d361a4c7188130833f162c2c48b36826304c438940e98082011411c405580aa3a0407482a10a8a15243e980e905ee01540cf8ecf098f17b42fb85430a8a04c4118824d04ea170224ac2a91bb509d634d85430a8a1a4cb958712836f15142a481cd035d04162a08e0c81d3041407482dd0a862b4c5968a8d04ba182c35c8ea2820b04145a0419f80aa1a6c2f286930b0e1f743898d48820b03a4179810500aa3a02082ce9d01d22af412c82b705ba0c1c18485490a8606842f685f7060604142c381310466576c54685431c0e067c66186c10c1e065442481631b01067e2a199b5165904c62a2854903a206ba082c0550d36150c2f286930e261f746658d65177e3524cda40e9836e09d42638e8500aa) (q (ReplayFast.packedGroup 6 0x263c4b88033032a0e448ab831521f50e46019916a842b1c0431a897103c239840bf8def072225ec4b082fd2bfe096c3f0959525fe1b4c36d8215147e34e451a43918e0218d44b881e11cc200bc01980350c1e0e447328685032a1dd479883a722f11a1638081e10c6a259434297f48723168c006800912e21c0431a81e11cc218640f6871d07224abc4b243918c1e00bc0198035032a1dd48ab8e37072259341ec4e658e02078431a896d133a4f54342c2fd0d0a1e82730cebf1cb71c044b881e11c9b18d46f78e4d137525c64b8892d0da637bc6f9853b12623afc4858e471146247c22d887692e3396c6f7963712611d1638082fd0c6a1d14451934325264a2c4ba935b12e1396e16e87010c6a39664888e5383ca3932380c7011bde168c4ac894132b6365c4aa47018b4625242d1893d0b46241c2d18def12b205fc380894e9c9700cc01a982e9c8f168c9b289069c770404bff4e158c723d3a709c6b10d7a262a704c6171c1126be018803305ba1cac4d74e09806600d4cc34dff806a063c4298a349beb09646c64df18d761844a29936a91eb1d7caf545a391ea168c6f7d4ff11ad209e19a88269ba71b1c6f14701806200cca9745a391ae168c47a870112c226ec29d86bf1b2e24444b281950dbe0964175810104f258743e049fb8d7e374a48dc6c30c1e565a380c5a30e02246c4fd89312c6e24a24fdc8d713f61afc29d8df511ea1b7c018803303c637c44c782df032a4b2c6f7846b203137c66fa88d70b4600cc01a86c525121cd4310898713ae0b7c0ca833522c927ee2d18bf502fe1b1439a8a3892371c0447a82fb0b460b7448d977b273a22ac6f88bf502fe28e44fd935d146937c616e88f52ef61f7c12e86df11ae14ec35f99469ae70234a5e491b8e0223d417d86df11ae00bc01a89311be624a4ca485871be2210c94689172796624c48d47019ae6235c018800b001237d4380890b02aa0404170814b1ff937de210923a8e0323d4380995911e937d62d1803100661caa6b9c2dd11ea189c6b998871be724c40bf89229ae7235c47a86bf1ae537c646b86bf0a76097447a86df2c3937be498898f2ef6633c94345cd8dbe17326f1c033006a187c2b34ddb8c4e19626ecc61930d1371612e8e7a904f4a6441392869b8318549c5459fa696167a6cbc0310066365a69cc1a510a52fd601a8a43031e297a50cc15902ae3bda4fdc5ab3291249649488531249168e47a89fb1b8227ec2d1931911e9280e5018007135127ee2d18a1529fe23d22d1c9fb125a28640bf89fb0b4623d4369891f122e248c35a845b17ea242c04682f3313a34e439d8257237a56225fac91f11ea1b4cc60891093f728642d18bf502fe28fc0bf89fb14052fd647a8dd91bb637146f886b3006200cc5fa933712da087c6f18d3897eb23d4030803300ca13848de8bf51a7237bc8be4d399d7e34e26f8c6b3006200cc4ba8ebf043e283c6f1c2b129ed37166ed8dd9006200ccc6d81011b89376e6ed82f31bb223d40ca8de29bdf06544ba88f500c200bc03284e1237a2fd44c3824d1efe07d48ea4ddb85e6376447a8ddb1bc7656c4b24ddb806200cc6ed952f1341376e0058009006605540a590bc9bb328544ed86bf2bfa262c4db8dd38202360a2d1c8f5006200cc50c8dd31bb60cd46ec892d1bc60bcc4db821f05f60b940178033006a45948f98f5b0616168a6f1d2d1131537666e98dd9000e24426eccdd3066a05fc47a802f006a018c03280071bb23afc17989b30b96189c2ca8de29bb3374c003833500c2018c1658dd912c9378ebef8f6f03ee48026ecc033006a0adc6ec4ddb9432374c0bf89fb147d37660ca915c9ba723d46e08a149b8b23d46e0d95b134136de04981011de1312e19a819522ed286650c8c4b14cd36be31398f29b5700bc01a8f8724860ea49314da79f264a1a6d1c35b0b8d36862c78a349b3f1ac4138826f28e1367630b85669adf35bc1ee4d9785e61caa6c6c53b1cb5362e0ca8f2a9af74044791815d21611d3e28c874e91eb23d496e8d7a948329042734d858d7662da4caca1d309205fc52489950d8627046c1c2eb0296637a6c0c031005e00cc77881f5204135ee49b8d7b143a23d44ca810100c2017c018802f001a00cc01a806300ca54bc77b8a4d0126612c30f89e09af7287447a803100660b0c10f89c105ba0bcc53789372aae078c44892bb055935de19a80931e8535be1cc84529adb3ba480681591ff9355e095903a91eb235c47a8d3d800e232269cc0071365312e00389ba93f7001c4b0c9a902fe26ea447c60b0c26248a411c6b12c611fce4c782b714cd1e9618087568f3f184c751479d83c64f523bac53b10be1e849ea47178d7e50d22a3cec505be1e9224ad98f111d0ce6302936082ff1b2cc0b4095818607d40bf879f0f3a1f9c3ba8339000a0252127c02700725a0a110c06900da59e404c4105817e5c6207dd571011a5b6a048c6e32b55014691b83e3245d013e6f4822100a235bc028804f2bb65d841e58091009e0144bb083cb016e03ec11085430a925a0451381b7182a33344b087171cf103ee02780512ec20f2caed8221062e024673480bd1b510146110804f01221254082824f0d4e1aa4028815101f5125621283310bea17941ea955f1d5e02fc6d441058442013cab4809104421094198869b0bda1a9c35485430a92) (ReplayFast.packedGroup 6 0x58dc2d1806304aa258449e890b0e8a2392007c961001e018401880650fa202544bb898b09c21a144ba40958fa2025452181df02fe1c84018806300ca3afc2e5892d1be622dc4c390668fa31f44007973c8fa302544b0800f00c200bc0328977131613844ba84b902d23dfa04ac96102aa00c40198095043e262c3e88964812b055401a9203005e3d84019916b001e05fc2d1805f001a018c032897b1d7e57f42e581ab04aa115490d919b238248341d4809492f7018403182ca92c30554030803300c6099c4b0897b12fe45ac13782cb23c925fe4b0826717e925ee4b0826702aa0184018806314aa412a4b0c1550d8a4a2439b8621001e13c24a4c48f09b11fce51a87f291cb0554017803311af47047a581f922ad05561798154916f168c006806303566002433c1e51a2120a64c38da082ab077c0aa86c50dce20a417b83050e26161c46188c902fe2394cda88b69053077c37386c5001e05fc38e8061001600340318065278654549d387510b8a17b43888265225a13620aac00f00c201942708721006200cc0aa8961134a26844db8965203e24423e8c00712e91d962ca96728d0b12e482f4155806200bc00580090066052c0aa8685217a402478b826f02c6434c18990b68d0b003c030806509c2262c4bb89750972439a1d3c5a303ca078c48343a38dae5eca0efc3a3042a077a1d1c215074629ac007817f1492017c03180651d7e57f42e5845514c627842ca8daa874708546cb81df932a24da028d8b11a85003e38e82150b46002400783a70d8a5cc4342853b0fa21864c3488d7105201544af89e10eca1834433897f13ee0e8c31b8051082a4af40ef81e12c9a25ea028d64300a1219e34283a72e62085441489e10c1a1f4446b806100be161cbe38093335d014610a8a590b46257c02f8009001e00d403280b113ee0d7c028886726d61bac4188a2b2732247e0d3848480a301447ed48678a324dac38888310b0e46ea414c3a70fa21864c3486c50dce4f0cbba863b0a361464339830b0e291f4634283a72e6205fc10a805f001e018c0328829143a272c50786e7281e1f444f3844f14120d7c2e284190b125534922834d13fd20a634283a72e6208542d1805f00c620a44af89e114c624dc12a823f10cd20a634283a72e621b140bf85a300c60194373940f0fa2171438884af123e20a4a018942923f500c4e34829874e1b9c3e8863710511f46a0785a3001a003c03286410fa120a622d83a70dce1a14b9886c502fe018c03285c50e225534257940313ae273441489d28d0b05fc47243a782fe0e9c51f817f14050e9e0bf85a300be00c403180650d0a25541d385cb123e250c27680ff129224f412a890702023604819491f8b460e9c4a989490b2a180c01880352faa5f1c19a815d20ad0e9e2d1821512be1acc1d389432c2e2522342c2150d0a29ac48f83a713b6285435f9616923f1a1459b8a1500c601940bf85cb0b46017c019803504aa24b411f886713b613b48eb91cb0a9a454a433c02f006a35da342cd3d0d0a219c99b80ff141e0b744ba85952ce6247a433cd3d139634f448f860d0d0a34f429d81e1141e268431588668d0b34f432683a71396268448f81e505f21a124c6c6030b2a55e24c3c5950b16293a4bdc2150cde18ec49b496d8c3218ec33747d1a98613f41ae94908ecb08544f0833514391a161728093005e00d438086851d7e0bcc9bd8a0e8e030b940ca87652bfd1a161728093006200bc01a8975130e1afc19a98dd1dd63d6c7b187e106124a840ab8f1e874f13b49ca42158e0218d44b68e590fa20e9c4c6896d125a1b1438082151a7225ec49486030d0a1d1431a8031005e00d416e827125123bdc82c86210a9a245c72383a9265525b638082151a721a143a283a712f606543e84745930e08fc48546858e0208541d38d3912f6017c2d1806304aa05fc38e802f00120034019803500ca28e448591571e9647340fc91dd0b8a1a144b281ed12da188497787449473017c10a85a300c6095401880331472455c81a826f04e246dc8e0830522ea471a51cc701042a0e9c69c897b00be168c031825500663b424bdc05f0b46018c12a817f006200bc0198a39124625ec11f9157206a3d2c6f7826f238246dc1898163221137be018802f03f209c47724d399a72263610a87011bde0bfccad89b3122226344b04d39874e365c3808635125a26dc1729886874f34e41d382150b46017c019806304aa455a69ccdef042a297c69c8700874f37bc10a8a5f0e020e9c69cc23f126125c60ae90ca874f37bc380802f074e3d2c49881e103f2393438043a780be08542d1806304a9085669c8e5b042a0e9c4b84d39842a25c43808def006200bc75f83a70fa207d47b08ef71a72065413789611eae0bf41828f6a9a731c0431a988712c91f4601780331e6200c4811800b001205740aa90bc874f00bc01981f2842b08543e882dd074e58dc75f8bf580c2018c52aca3505961fca521c031005e00cc81181f91ded28d60188033137709ac13690228fe700c4019916104e241023e8c3a71d7e230a1d3c21505ba37bc0188033074e263c10f82c31376656c53343a79bde08544b8839184ce533a10ac70112e207843268def1cc208541c88bf5148638241d38a548eeb096caca43a79bde299c369898f0c6a1fcc17f82590fa10e466f782151cc2)))) (q (q (ReplayFast.packedGroup 6 0xba43a2403180be003c3a293c911224aec0aa8897108e00c415880630b4600340d586b91c661b640ef86fa82ab00d42d18e3312a9017e02f87452652003a02fc035136e1b642d18941042a270401882b100c600340d58745001e1ae4305853b1132225c6cd9399108e21e4bc88acb3002161c2a786ff08ce2682018c8c9001200cc018821f05ba1d1400783a700be002414f869f006600c410f82dd00c6168c00681ab006a1d1400786b90a96085403282f705f2257c4aa894d12a6172cc0093c93222254202fc59905a500d646480090e8a003c35c860b042a168c01880330586218410f825705ba0e9c01a815512bd00d64648009006600c4161821f074e0b74430869f04ae00d43268745001e1ae4305854b011a018c032871308d6171201ac8c9042a168c02f895f12a60e9c01a405f8066002401882c3043e0b744308257119207943a2800f0d72182c0aa40358066002401882c3043e0b74430825711921d1400786b90c160e449e1400f801202342d1805f005e0034019803500c6003c4a089a92b8e378c2b28617035626744888255136608fc13989b70b522b2c04981a71e6509ce2d1800f128200d400489a9122200ccae38617136608fc315808d0aca161c3a280b18d624cba007c7f30e8a0024046800f1246378c48b80b1125a0ba4719939324f502c6004825d006600d404685650b0e1d142d189af0b522222007c00f0e8a0b9c3f98061876e38ca007c745001200cc01a86012b8e223a005c7a711321ca2004c27300c2230c00785a3006200cc45b83ab274e002c1f580b1001225644a189510c0a0f744aa86d520ce367c8c043eb806600d42b2978b0ac50026005800d00c6168c03083ab274e06b41f58008801701841d593a70016003401a806300ca17142e497930bc6612a1f5d22b042646ca058c06107564e9c45b8273001620a405883dd14a2162451f43dd875601843e8800b07b902c64e9858913a100261d5800900be168c3e880b11fa6003403185a300c20eac9d381ad0012017c3e880b1118600c40198fb91f5e3e44106827104de3f047e683111f8d0eae2d188bd1186096417b88b7001e23ec461860511921af41d543e988b261721eec05f005e00d403295152f26178c2f883df07ba146c22943ab85c664c2139c2730fa22342139c05f00ca002c3e883a5089e168c017803300c609cc4a9841904aa5484483427387d218540f083ab07260184461800b001e09cc20c8a5f25322264c0e94c3149d09ce401861503c2017c00585a300c6095431b839300ca1f441d2844f1186003c018803320624544731827304e249f4bf8886d113219743928a5e8757017c00585a300c6095431b80650fa20e9422788c3006200cc01a889307d61c8c1f481e11006472481891511cc609c4bf8889907550fa6005800f12520fa4498489380c2230c005800f0832105c52f892914621af417684fd2a0e28921d5c03300be019400587d1074a113c8a888c3006240c4139800f07561c9447d4803801608fc47847238b4600c4017800d00663bb47968f4504de083c79c43eb80be002c2d1806304aa18dc1c980650fa20e9422780090162230c0078031005e00cc01a8fd91db63eb47c68fbd07d60eac0fa827104e6200c449893087d3181c46186bd0e46106430386370726017c032800b0fa20e9422780610012168c058800d00c62264448880710ba197432b858711ca0fa46d28349318e292c10481ad1f69239620c86070b460034031820b041e631c0d58e4891bb17f41ec465b8b0e196a030c2151186002c53187d113ee237444c8a1d10ba003c537860500c2017c018803300c60194485892514d623944f08dd3149a612422d94ab0a9a408a472c2150b4623944af4925842a168c4af85870b2a292472589e111cb23949b7490b801e085453786bd0b46257c315890b265d237610a800b14c6003c53795e711851f4610a800b0fa2298c461890b11ba28cc49b800f042a29bc30285a312be18ac94c97851132292442e865d0cb210842c38e4b13c1242e10a85a312be239611f893691bb003c10a87d114de168c4af88c300c2017c017803500c6019446e89e1085a0e641ec89370c3e0bb40f092992bd2293246ec00b0fa208542d1805f005e018c12a98a5126d22de00588f08fa3002c478874511861f443f9860505ee54f435e941b13460964372845d31fd1fce2d188bc8fa3191c3ab87452f26230c35e800b11e22374988825908ba64023a2c00f11f51cae20e834d248d1a16aff819525762232235d3a707230bdc73d41df842a168c4af85870b1660044a8400b8016003c17a415585f239ea005c00b1186003c0aa81df072224c20efc9af27ad055612c80630b4600340d58853006a063c019864d02aa241c4928923034e22248a1854d2329055603185a3001a06ac01a818f005e00cc0aa8dff129e069c4d48f35228607d44334155806642b2005c033001e168c030800b001a018c0aa898b125a299c1768e1303560b2c12c81df147e0654089907c83bf168c4aa8031006600d430b8e090ac6285452885870dc6069cad5919508d6409a0aac06100c60554165890b001e263c17880630b4600340d58061001647948cd82a50226425a0bfc19520f90556031806105961fcc03180610596025615b91e4801f05540188033001e1cac02f8155001e) (q (ReplayFast.packedGroup 6 0x63c30b863b11e219b20ffc027005600b452388b314c216cc30b804b0fba0edc49a89f512ba277c30981e10726631c3d087f903fe5e741d8400191d211ac2a9800111c60a9c36d88af0c5a0b444e283b713da4de4451875b332e27921dbc6c70b6664dcbb989c109aa283a168c0270056184499389ed0b66185c3ee8919128a0bfc0f08741114e1e9c1788202854f154c23588e311aa1aec02588e90c5a1b6c29e82a708b62874407936924e62104a96874105a226c2153c8e90db64de445288130d762872025c5b30449000623580010aaa2802024c45b28ea4d6a000c8e90aa624541a6862d0db64fd445393990ada161c45288072442243c36380270052248400088ef076e01244e488b10c3e51e4aba92a71eee416c1e38943248e19548e7824b128d012640e8459054e6142000c55311d20d3431686db27ea229c9cc856d0b0e0f8423580010092013402580270c9a063c30b87dd0b4a27ac42c8f770eee5a4c0528fe2854f0a9c243492185fe26a248ac90f2f0627f23acc23b0eb1243e26586eb2a464f64477938f11ea1aec35e89728aab1aec50e940126b5154e4748a13076a299435d8a1d1026225ca88892a88d723a41da88f9005600b472f43b5804e00ac016846b076a28f42a989d909da342499b898905ba24ac94389b50c1e21340f199b68aa711ac1da8a3d004e00ac4b08a12876b1b2ccbd94a3131227641da8a1288d7154c2aa853d121e245475f997b124228dc50089a70c4a11aa48ac027005225e44b992cf05ba554c0a58962921f0ed4013802d123a185417595550ff2267c9b492bb03c621fa1dac395004e00b43618a1d102a203c3fe9369076a1854c0a890e8aab5cc40158029139e4b3ccbd82dd12d627244cd825b1455154eb9885530c1a183c48a4553804e00ac4d0855312c224722a9c9a10aa60b74179802b005a4b143f78a290aaa28944b14553934258dc013802b005a55544b087fb141a1fbc2a949a1ae6224544d0963713aa27242a986bf286228724d0c02905e625ac4d0899a8aa700ac01685890aa528ae22d86c3306660ac13c4a29805600b436085548f1f1e3c22d88133065289633f867d004e00a40a5816f2cea1e3250ec45b30652856013802d2185283e16487188017002c101400980124eda4c8c0091321282600494be940700249a649ff80124e8233bc0090ced27e60048e9493ef0024a93435980120d624f3c0091a0d2786004973893b70024bad49d7801259224e9c0092c7527460049562939b00249f0424b8012092a4e5c00928d5271e0048a28938300249d749b780124d8a3cdc0090f3526ce00492e6804b00240124073801201ca4d4c1a7135126be7b081f522d526ae38f98a09353121499e951a934b00241c5939e9347052c96d434f82820d3a4d0c6c11b051c060f1870082a71b740a9499d8d62622a4cac5d333490cce3598332931f2c2ca9d498b8c4e4ce24c3c6dd2ed1260e36097aa92ff1aecc3c48498c1e2122498c63d126125ee35180fa876f10641db4105807204122a3c1e30a8d25de099817c822b04cc08a49758d7e53324b2c60d2f8d258630693a492bf1ac4c1a495985f227e2485c6c31215241616f890492ab0da44c149538dde564a4a8c4ed270d253e30b8b82852302341484297811a0a5a149c08d0525250e09d813d0e31250635f8d44927b1afcc6e49378c3626aa498c39930a924b630d8bca925318949e84925906e4bb2491c6f13329245e314996092231b04715490b84b65ada483c6c32ab5241636098de91f71af4bbb48f1888e56b2472c08d2c3d2346004838f03b62eb2464c1c52b9d230e0e98318917b0bac61248938bbe177422d883f29392226361956c8fe7010402387f30816141c4828041008e1fcc4308893119a222447e94231179222602c8047111122f6992938f0e7e23b431186f1307122dec7a8dbf237d224e3f9804700820e6443083db111f015c00880989113010c02e98690e661a3c34a992290c3178c2f4840c90530cd491a48038d1e1a5425446fd825a04ac37e47f38a12011c0208fed11a51f46216944308165d64add4747a6d658349464745827a5aa43a286eb09b11d1609e95b28e47101c20085fe852b023414a46ff8926539a2d6c5ad237a2c7c2588b128b5b2bf457d84b7160904d609a8113022e1284aee45a3a5e2101cb9a400f8c363854429854501423c2cb21800f30e64bd4b26459980124b3223cc3ef016602bc229844d010a18fcb9f447180125bc21a7d36709bd00163bd87ed014e00141a7446b8c2a052c0f1902e88cf01ac03485c8887f1b5c314834d0b1e15b43a383e687d71884362871906224a2207dc13d01f50f7636b84b72c410ede1c9862907cd0eae108820f233d0e9e7df8fb7041a3f421c8c60903c208fc0fe429f86e60cda139cb2305f62b1a10ac1230221077e21084191921055636285870b121c44032c6e91595018e8ec97db1f05017e23c867d08e100d63f1939d269622749b684ea8067002403993b303b61c4a018c6170b665d52017c08d0616087c14981d3030e0672007c61b0c7210fc2d6866c801b55a4bed831c80130854018800904ba2702004c0090062095c14f808d313a0c4418280630b4600340d58035001e152c017803300ca4e9c2e3825d128226dc4888acb0b16069c79e914903ea461a018c03100be) (ReplayFast.packedGroup 6 0x1f7c3e282dd28960cc401881910fc215540a582b3056a288c66742b58b6600c41128a12856760f420f84f1044a30b210bc0910566079448d963705ba052c10b82d6856709e430c85b30fba024448d8ebf1686362410bc09104f216cc50686190fba246c9ce88ab042e17640f2964716a9085e3f0939925fe09e42d98a0d0c321f74048891b2c6e22cc00582dd1d7e19343f28b69176e24e45aa86e30c62069c4ac88671bca085c2b982b3056a259a3f2d39d1156186413c85b30fba246c45987e526ba2d3a3f2c7e50121259e05e836f27f51f9636f939d1156557213cca830122246cb1b814b11de1f8c9a5827927860c1ca9684e9072a0e5c66d87b319f909e65418091123623bc3f1934b04f2052ca968d2284f322cc48d8091150609e468d87e511dd17860f186150bc109e6048891b08b6052c48c409184f216cc564809113ad1dbea51958d1835024656186bf04f216cc2c388b3159614f448d8ebf0dc609643b7845b311e210404888431d8a4a344ec8b4531da2daa3b7c2790b0e2b0c4598acb04b21b8c35f853d08b6210404888431d8a2d1496e8b7c84f32b0cb1b88b3159614f416e8ebf141a1dbc4f68b7d1856272422d86e30d8604046618841032a1f0413c476f958658dc4598acb0a7a246c75f86db0c5a1dbc515896705ba2d5c3ae845b1836623cc8a8c1c94571b6c6ec8a2b184a116cc478c1d322a08942784a2b8c5a1b6c29e896784b220fc990476f9586246c75f8191263a1dbc43b8c248edf2b0cb1b88b315961b6c30c87dd0a7a246c379800b1d7e28aca0486eb0ede096441f8fb08edf1afc326896717862d5c61081e112421dbc60e9915183528ae16e82b1062219bc31e8a2b31263072515c2591a1928a62a683752afd289633a866f0c7a314250ed14521fe46848ce90291f66070c2a68375024a00e4abf4a1394260c4499d871900465fea509c6750cde0e1431e833f089a008c034819a941f0e54272845d16e232ac610979517b52836b1b896d14030c1c9e149fd84b2306a4fac4e5072a2afa4f6c2591855279612c8c1e93bf069c5e149d996da30747628c929237246c17d89d8898f16f431f824d26ee6424c76844500821664263847893b3246cb1b88b3159618b436d82dd1586273c4ebcebf155127562c38848939f040436182590a7a116c68697a910820ac41508851101e15bca1e847292370bdc9e1963705ba3afc48d8b7d185632a408082590d86272466192d110920654645858704f264543e098b31935272636181012c6e0b7401885b32896064419882790f92205cc8147db8fb61f0248dc2f7278658dc16e8ebf04ba27242c385b3165a2a34584891b1579272617c825d05ee4f0cb1b82dd1d7e186445987dd18062d544a28c1303c614f437189c5829620fccb949bf85f22d524dac2e10ee926c68b191df04de410a4d4c2610339269e0bd8179134e2824269852b0ced269e0bd817913ae2824223964a9343069c6aa499f85f64a424cdc023003e1192426cd4f0b0e32ec5d381e304b60b7c30781951d8a212442187ab909a4aec3d582d902ba080a2b6c5891d8911f636b9315108e54d42b6847d0df1097e0ce82bf04bd262627898d092f306ac0e781d10e2525ce03794d692df075c0ee829492d71844b03941292c7169cc5e49618c5a189ca87495d8506066a4a3c38906560d0a4a2ca2f05f6250e17f8bc2927f0a4413081aa926b048c262892b96c2085240cc14b04b60b84bb892b13031175e314841d103117562eb85d5293d24762a186c70d592466a588d26922b1d1ca5b9402921f20c441a939d2fed21de36f8d272696116c27285d70bb61d0443b88a291f31ba42d488f18d8e1c4a16dc25d02960b6a460c14b118123be0a592a091d3309c5bb8ec51979238e955928891ab0bac61348c191521f8c94748b3ac6e186445942d582960b5245ac2f3184d22ce37485ab1e160c44a0448b1901e1f0436181011216581423947d192a215743e848af8c3219ca42cd2a52dd920f61c68454903f024c3fe87a732ba0eba40cc513107a195a3c7d41302965db22d2cc5904b62e8c0f182df1a2a052cc3a82d88aab18543d387fd01264b0a2a9c23f2fa511d604e809f003255120b7c027005600b401490211dc60f3c80e400b91d205bc16e88f9116a002c2ec81e303c224fc96e89bf0db6135a005c613004e00ac005416f85ba0bcc23a897302de258a23ac027005211d448e899f03c6052c12d8bf288eb00b4015802908b61b0c23b88190f96096413c446b8dd6132c9ec43b78dce1c521dacf051efe11fc7bb43b1870a113a0b7c0270052052c512878f02dd0b4630a955483ff1afcaf7418f81ae0952000c8e9076a23e42a9846b0002063c47f88e9005a109438f960f25ba1b9c47186c70e221c4c25784d309960b0ca6e8363054e236c01481ff13ca251c1a681a7205507fe370853d005a00a435d845908ea203c42081ff04b225ba0ffc029069a416a0c7c18f11c623fc2dc86c70b0e23a4312802d084a583c96e81ff05a225144f286bb143a20549cc8de485a34b74168950911b622ec46086e1069a069c22e86bd04b25b52168c587095e236c46a834d08b2207a153c0ed2f8907fe373960f0e3e0a9a0c7c8e90a7a07fc0c788e30b6623ba153c4cb09fa61fc998986a831f238c37386c70e221c4c26a82c711de))) (q (ReplayFast.packedGroup 6 0x3372098c00b14f21b1455f825b05be078caff87e125761e9c0988cd50c12052466b92dd0dce2f9ca2f823f072233440c8931d0b52344466941498016650466a413194f22afcaff81058fc64d2ccaa40918b525cca01bcb8925ba2d1a005cdd90262002c0fe8091123658dc16e8ebf0c3222cc01b810502920e54113cd89029653ca0a4cb5d16c61afc22d98150296097437197fc820b078c10b81050fc24c2a082c7a707d624f461c81491e3900de005803703fa14ec048891b2c6e0b7475f88b3020a078c10b8c33185e0acc35f825d0dc6655a10bc25b336a57fc2c387e10fbe1c646cd87c50562369a082c53b16b22e145bf825b0d821b8c22d8c631b11002e00581fd1d7e161c459891b020a024410b8227048e0ef21f5c60f0a760e4ccb1981d032e31b496e8bcc877b07f4113860f0122078c08280371d7e22cc6168c33056661643f042b3ac6e024448d82dd2615091e0f184af2c6e0b741238c39127a1c5c3f0989a848f0e4c1238c45251a1ffc6e042478726183c0f1981d0fc220c4169868b3299089e00585870c323afc0fe8037020a14ec0488b5916b618345ae928d1282210cc828b42842f089c005858703fa246c04880372c6e0b7430c8216844f091c3f0822710a222cc48d809103fa00dc082800b0b0e66d41598b851bca2d1a159cd9b0c1a4a345c58b4917260e4c13cc1e53039091e48d8d890121089e005858703fa246c04899b5006e58dc16e8619252621149458217168e4a345a44217b36a4ddc20a8a79042e29f2005d6371d7e376448d81fd006e152cc32822704a20c1c0d1800b0a3209e2005c6191bb200dc082822703fa152c75f8251034622ccb1b83071236002ca0486eb141a61942858278844f22ccb1b86191d7e376448d81fd006e002c50687dd020a19d4b6b8303063d002e2a598652ae21bcc005864d058e567c18983050622068c3ee867529ba5d842928a25016e034c50e82270566091c88f854d22310ace829854d2099091e123854d02c63d8a123c1631ed1089e01e917321ee406c8a7916d1f520dd40e38125041e1efa10bc6c104b6183494683351086582c95d85df05a504166ec81050a4a04c601b84f0820b3afc30c9637006e18f4c519571123619cc18a83070f6900de0fe854b123658dc459800b1d7e1864326871d074a00dc1f0843527121ecc21799152f4a63b41888315060e2704b04811b020a10947398e2d1c2265fc3b68e9b0ad659a470381c106e2109a082c63d2e825f2c9e59703003a008c0f64037ae62246cb1b8037060a4f0c284922880ef00840118264806f07f42a58ebf042e58242de85bf1bb25cc4b1b88b30016186432686c50e3a01dc11382b3021a04c41de8105060e091c28485050dce18ec38a88af091e0ee41e5844500e65b7400a803703da17fc2128e0d1b72395c73a804f1c4e65c409281bf06d24fea098c3090779041603b81050d8a5cc415982170b7a16fcb1b8ebf077a0c1c098826f0a1218ec4578445118a01ca1ded3c30a1104c638e96372e62376410b8ebf0d8a0acc08688b30c320c1c1238131056b40b41528ff6848f010c5048509088a18ec33941059d7e37643629731056607f42a582172c1216f42df88b30c321c7408283cb336619cc31d85030dd61c54249813122960a9483f4105844e07f42a58ebf042e58246ec97312c6e186445986c50e3a0ad412381051402142215ac253088a0412123c2b30b7a16fc03980150cbe0ee412342b38a12141437384d10e29091e2de85bf3302142428286e70e2a134437f96dd03da17fc6ea82a51c49089eb9892dd0a11041610b973103fa152c75f86190d8a1c7433985ed0c760f7c2819703128e1bac71c407783fa152c75f82172c1216f46ec83a512361bccb1b88b300161864326871d020a5c0c2ae83c3079e0ef441b801d0042008c99f937703da042c2ff82b30cc2089c03b91711e5e42ec184815921f101de03b91c51e9243241848159220d01de0e080771de63de47ba826f019600fc1b592fc80ef07040fa80c3048e1eec3dc87d70ee60af4b5e826f00ee4012113d03f1eaa05748684105a3e258dc48d8ebf0d8a089c37587152ae20acc26881fd0a96085cb0485bd0b7e193437982b5020a0c2418a9171238a070413782bd0fb21ef426381f51ece5b1400896f8820b085c36282270dd61c54b1b891b1bb23afcab882b3056a13440fe854b2c1216f42df864d0de60fac893898121f244740e08307057a441c3ec87bd098e07d479383cb2bb644cc0828fa4898f243412380b700e50fae0ab9516856b3afcab8906485670acc093812b20a20c2480a42b3a3ce40fc1848125221d04c62df81310361089e75f963705ba246c04881fd042e161cbba822682634ddc26383b90261089e11399b5151a21dc53e4227957a20cc55841318c7e04c41134217ae6207f448d96371d7e18643ee8a0d042e0acca0487190dd6140c15a82d780e201b426c42b58a96068c18182788567152c16383050346142413cd21f244e15348b84217941a3764b98891b2c6e3afc1e183cf0cea0c4418a830707d65024ab886eb0a06414488e81631ecd07f6048891b2c6e376416e8279006216cca258191042e078c0a588ef0fc21f8c3d3934b05660f0ccb4823b03fa174427442b38122097410b891b1d7e58dc6ec82790c3216cc47787e32696) (q (ReplayFast.packedGroup 6 0x4b3c3b7921b2c1245aa3b7c6c52512178c967941d0b0e05542c495711596246437492f70b01193e0748149111a0e54327876f02960b84bb788c08edf193c44686df00162ddc31380e928ae2dba327d2cf15062234362822716fa1b9c48a8b6e844f22341ca814901d2089a0a4c5e114ea22342f080e9001605246238c2703c62d94c0d4149911a178407492cf02921dbc0f1864f188621dcc0d464f83c60e5436292890bc614ec327814b05ca1764bd186271611193e0f1864f10624daa3b7c3950bc21b149678c23184a307c22d86bf066a1dbc6e081550ff612bcc2d488d8bc21b14a0e8aab0e3a1b1400592cf251217942f0888d127a22cc0a8941d127229e249ed82d2cc20434374997492732b7448cc2eb032a636c85c95f502ae55a487a48b3834658241638718911b05442f086c5283a1cdc44688b30a3255c40a58b6b183631f4175948a91671b14a0e85e101d203cc555488d8bc21b1494485e3259e507439b8919111a1464a1f8c3719de2e246458b0902022412446c8b3111924662f080e90d8a507449c80f31232116c61749398bc21b1439b85270a32135408690b521b20594802491b8d7e4aa4bf248c388ba4c1245ec18703411a1612d82df0d090526362941d0a1e0522459c5e101d21b14a0e80f3185e54b441a939d2542306a446c5e101d21b14a0e80f316b11ffe31586290c4a2fc221cc45d08b62e3a219c439086601ca3f2c6bf0d8631923eed1f920a1085e16f82168fb349a493045e185861b1494485e5259e1cdc005871d0bc21f7414987d92a1a1c6429c81d70b8a007c5e047dd8d3e098429c94088fb31784b5d80fb027a007c375819d04be01c429384d88bc30b0cafd821f01f65412074c6c52512179438e85e101d20b0cafd821f01f61c523e7c2fb184d1eee7af904702c6445238bc2fb16dd0b3619a8831105e1ff4409955502d225d2074c2f70d8a507400687370e2e03a47b098e52096058c88b851d243103a6362941d259e4a2417b800b001a178416680e90fba2a0c1758c5e81d31b140059289283a4b3c16680e9117a2a0a074c6c500164a24a0e92cf0e2e1cdc17b82cd0bc200343ff80e90a4e132c28c831b2dfe49c2074c2f70d8a507400685e10e2e002c94492cf01d20b343ff87e501d21b140058737283a4b3c94485e30bd2180417b800d0bc21c5c3e7871505920ac411d9793098e189c3ec88a7271e2b2c2d79839049625143dd855e8f9f08ec37586e90e0a501c18d8acb071a0e0c28e86250f9e102432c886f0fde4c544ec99ab083231fa3f2d1811f0e1c6438881f9062e1ba48a087e515951ffe3628737259e50740aa98650a4e14648bf8f7102ce44a2166cb6510ee14ec16782cd0bc60bdcbc9860105ca1ffc01b8cfb0c4e40ba43bc2e5150521960fc854d1505211617d8cee906f06bc11c47ff85f62c223f2ca8316ee16240b3921a8fbb2ddc6138d8b19091f666cd885d0cb223a23e7cf7b22f648348f581f904d62d5a3dfc2ff17bd1eee0ca8ec522d61fbc46a886f1bb51ee6035807104a915ce294817c898f331c6158cc316fa27b40aa898283bf077caa58cb683bf077c640841d18f503a60748a770d8a4a2417b8319059203a418e85e1283a00342f197930e6e131c0be80cf12fa0faa263c51d22d20bac55440e985ee0c6418e86c525121cdc005871d0e2e149c294851d02a203a40a590dc81d305442f182f72f260be42f282c930d60b1c2f582cf16ca131c07482311396525c2b981af0046007c0c584650d5a1c143b6d0cb21ca195487947178d8a50740a445e185ee4b3c2f081a3058e230a2f0d2cf05ee0b0c18c831b03a6067400f81872ba20a4a2ecc2e50bc115ce37598810e2103a62f585e301d1157e17f8b448aab0bec4df45038a0632ec17c8c088a070bec17f8bdc87d7131c17c83ea898f2a4421ac2fb154d0fae17f8ad2826304c41c8c2fb01e50aae0a598f0826303cc098800b0d8a0aac16e8c852362229c9398d9b00ca0acc64140658c120654446856d00c90aae362814989e21cda098cb6b006f0bec17c803681e704c445180f3252657fc53c40f384b229e41c88adf0262229c6cd83eb0ada189421a88a50f9e1f149cc92ff19061b8cc1b814901e615bc155858705625022079d2cf05ba150c13386c50e3a31f4c168101083e241c0c882b1054a4c7438a80f31fed10d609888a326861bac63f845d13e90fae0058ae08723002c1de839119090ef637486c50c3a16a4a54439199061ba409888a50f9e229c97f8d9b24e61b140fe8ec505ba161c94494090bc60ac42c081a510ca0524155c6df0555052664592dd17a904c653c813102922afc133864301221ba400586c504b60b7caff92bb03fa33a4aff92bb05be096c362860928be2b720a4c14914f20ef412d8390877b002c6458c8515964b745ea823f03c20acc4948c828723052453c800b0d8a0b7caff92bb072233d467886e70c12517c1598ce68723002c5708a792bfe4aec16f8149026218241c8860905be0fac67286eb07790fae0a5845d14810ef6aff87df0f9e1f1440992bb05be1b14a2f8cef0c3a4b3c2af83bd0e2a12bc6708101083e552402f43bd93c61b8c1588305062216644ac82ab17d60694c4b43918d8a1b9ca2f8add056713c4a404247830e159a0fec60f28bd0246374809082931b7c005932310ee) (ReplayFast.packedGroup 6 0x179407987070d5a099404e807714ba1c3c182831306220b240f784d3031606be88d80e90d8a1ccc31082f30e3a179407987070d5a099404e81ae84cb006c380418b8bc616042bf818b0f360d744bc80a912f906be38e86c50e66179407987070d5a03a418285e32f2618842f5948106220b1c15882f305ba002c0a48231035e0d1417c82fb17d506be07483050d8a1ccc2f19793258215542af4149831606ba079c0f3026303a4182922481e7002c3628733290203cc31081312fd2027c0a44131801603a417981ef058e0b24182831106261b1439985e32f2603cc382871d0bca52043568077026229742d798390b320fac2f286ad0bd6178c4be8231035202a4132850b01ee1fea098c7050bc614dc1c69469307211c421980d306ba25f4a4640f38d8a1c44374813104ee03ca1a2cc1b159632144fe8c83068a2daa1a3cb0905f631f2079c0f30d8a1c4437480e9060a1ccc2f197932902297415882f305ba002cc4a8b09068e0bec60f43478e2e0bec56589e51942328c1a2c589122103ce36280e9060a1ccc3108a5d06260c44179800b01e6487488d955f2ec225f429b8391193d03ce36287330c4203a452e8313060a03cc29b9761223503ce07482f301e630c213bc0e90d8a1ccc3108a5d06260524bd09761227a22cc933414981d20c4c16494d282631b1439985eb0bc603a41888305058e52043108345004606bc1188313068e0e1429b806b013e5e4c52e81310a06446a098c0e90626520436287330c420d1418285eb0bc60c441638023035e08c41a383850a6e5e4c15882f30016052413b84c70e7e04c213bc1ef01d20b74272827693c72acc5638a81336a2c624ecd3e300ee0d824c1c15720c924f60a58acc9187052c569413181d20bcc09882fb18351cfe07482f303de002c56588c30dbe1cfa461c00b198e330c2c489d88e7f258439f88a32686283a272c2f9127909de07482f305f2260c0988bea829307bc07482dd04ee05242728b7d16aa2e8c12e81e50f1d13961ca8d272696504c274814b16e1052613b81ef01d20b7400588c30c2a0e54693934b09ca504c343814917b6650460248c384ee07bc074800b13c6331c65984211185278e16e825d03c60b4cbc387e293b303a417982dd001630ac5be8cc317ca59cc66349d78a2243924e5c14b2eda65324e4cb9f12b22d2a4dfcb4316c625645ab4983986e306c17e8bc4927b15540f182fb04ba1e3c603455f8abe2df213bc0e905e60b740058276856b0ad482049158a0e141432397929167144442fd0e51053055c82e47fba0ca245487847cf82962b1a32dd11123da14448f542d584ba0bec36f874111464a4c16a427781e62d6413b8c1a87232e446208d1717f6096cc7041ef83de2b0c00581ef160603a416e82f3155e096c32d8b0932820e4232dd2dd2836196a1c8c1ef14f904c607482f3072227f4098476f8732190c206418d831a07b4380c01904c9196e57482b3829618a4caa8397106220d49ce97f705b207945a442778e0230d20f7c0e905e622cc32d81ef155507fe16e994083df196c13b88b30ede1bac07482f300161b1430a82b3253a1f3c19a81ef283607fc45a8c73012655543fc92bb323d07fe00580e905e61dbc45982770cb61bac36282b3253a1f3c0f7941b066a1afc16e842101260ebc3fd87ef304a07fc2c3954318da650456541ef866a143c2258df70a1e112c19a84250e3a22d461e809303c6105c0f78f6d1052188c04e87312ca51f3e13b865b11661dbc07482f305ba002c62f8c250f9e506cca08c648f9f078c62f84210c2a143c2258c3b266a18a41c987f91d6a217a32dc65b04ed0ace13b850f11660aca13bc8b301d20bcc3e7827718460acca56427781d20bcc55482590dd61b142658715056203a416e88050b0e1dbc48888b3060a254c13b833f99860cfc1de8aca84ef03a416e86eb0d8a132c38a82b104ed1f3e459876f0dd603a416e86c5127a132c38a830512a61f3c37588948f9f078c07482f305ba002c555898118e61f3cc0d4981812618240f18395302a052c4b3c831106a1ff43d3939d07665fd432897f692831b1444a48b3ae6222cc5639731116624f607482f30d8a0b743758895156524e612c86df3121246602281d100e523260a581e3119124560ab913e919361d493c48b38cb603a4179876f05ba002c55b86091552078c0a8814b1c0265044598abd0fc2506c46498411559232696e8a8e9167052c65c465b8cb603a416e88b30562096413bc45b02021b0c13b87c126d213942ed86df1a1922ce07482dd02021b14375889508b61b0c3b794090e2a161c2578473102a203c6cd93691d8a13942ed825910821b6c56588f91591196e45986c50ede002c32d433f8a7a0cfa460c1010d861b14a048711056212bcbe189068cb71b0c3758ad3159a4b74a0d860915222b04315823f083a59bc9ad84af10621c4442e865a91671b1437588b301d11dbe37580e905ba1b143b7889514ed22ce16e889584b6116c0a59675116122369b498ea867f1b8c72a424780ee5f3c19f82468edf03a41798a748e03650461b464fa40661bc90645e18dd2502225dc12b1191089e22c981f1ae105261ca863503c2225441888a709761392074d2cf01d2089c56440e98c9e052444680e90e02193c0a4888d02a21784005876f25a2328a3b7c2eb032a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7f460d988716b107f607482f303de07fc5af81fd184107fe03280e905ba0bcc03b8daf01e507f6032807701d20b74179994101e5017e03b80e905ba0bcc0f7806501e6017c0fe8c21184612c494d98ee80bf189c36281fd16ae308460d8c230c12116431084b131de229c45288a9268a63c43d388130ec2177c28a815702b260ec02f82030d7e0cc40c88567184907f631382d481e72da44648c2a80cb01dc07482f300ca313407482f3183e07fc5ae406581e61b04584806501d21c5c0f78b8f0dba2dbc12d82dd08726232032c0f3161201dc0fe80e903de327417982dd0d8a279403298ee84ef3b142b685870bc22b2a032c8a724e6366c03241fd81d22c240ff807681e701dc01b81ef01d20b740fe8c9d16de32a465086dd0c12189c47c8acb01e636bc22e8c7d2e620e6464f98ef268a52bcc78876b0bbe1e8441c886b069209dc20a82b30b0e154c5ec864b314d0ace38c931d095e064428a8159040509de289943d0cad07f60f780e905ba096c0fe82b304ee3452159c0e905ba07bc0fe86df02a9054e0a5815283fb2e3cca28b9a82ab078c12d814b05b21f8c9a588188123078c12d860f032a07f442487ab1d8901de01b81ef01d20bcc16e800b0d8a53bc03b8cc7194622d46568b770dbe0404361845901222b2c29e88410f82203c20f8191032a32f430e98090acd024637488f92812275465e407781d20bcc00581ef05ba0acc07482f3001653bc01b81ef05ba01dc0488ba11a8e055417d87df273a1f14455841f032a34ec47c935d1a81024600580e905ba00dc17994ef00ee02445dd96c303c60ab46b586e911f250244ea8d60855b1b940d7c53d1389024607482dd328901de3628b951a625dec9ce92bb115601dc69286e911f207f468e407785f64d7201bc1ef01d20bcc16e800b05620c1403b803701220ab40d782b398e6651462942ad80ee002c07482dd03de00dc12e8d13172a09de0f18200835f1b0c12e890b0f821f2c95d815508b21b9434685dd135905565d0977b1a8d024696e93a72a0602446928c0f18ce242cb3f8e328123097429e895917fe30145e7890b08b21b0ca70403780ee03a401b873114ba0c1415881ef05e60b743628155035e09dc04892dd0dce4e9c4e484590dca0ab45a78a2d11610ab612d86c30a7a2104458409184b602445d182fb0dbe04046de8d0c8123116c12d86c30dca02443e0890a81234aec420853b0bba14f4541939701222eda13bc1af00ee03a418282b103de0bcc16e8b5f04ee65145b44277a5ba4e9c4df41af82aa01dc0748311060a0bcc16e81af25ba5e4c13b864703c60ab43f1934b05664d6c5e342b3847e0be48e342778dce25020d7c1af00ee09740f1815501d20ac417982dd157a1f6c485415580ee03a418282b105ba055413b8b9b25ba4e9c5a48959172509de0aa807703de03a416e81e304ee345412e820084ef01dc0748311060a0ac416e92dd2f264e9c323825d04ee0acc5f6427783c6182411f82f912b238cc72e8cff30821f82132c78f17f1055603b82fb02a908060a582d927523b320aac155035f01dc0c5c1ff01d105560f7807701d20b744198b8e81231b14048407780ee2b0a048c5a9012252cc95386430bcd03ce3138c9d2746323203bc0e914ba0c4c1888305056207bc17982dd001601dc96e86e72f264e9ca6e86230c8e2b2c07986c31596055465694ef17c2540c64a81a707d105560808acb02aa2dc45ed81a7047e40920aac1010d862b2c22c86e102aa062c11f825916da069cc2e418b9596069c812415588b22f5c12c890711821f1c2c3982681e72d5c6108c27178630744ef860903c208fc24290fd204a21440b1820080ef03a40f782f30016055403b8c2b184236bc613407781e605541d2807701d20bcc16e89ed067d03ce0aa83a500ee0ac40f780e905ba03cc65586df04b20ef4565853d1a19055600580e905e607bc55482b105ba06bc0aa8cad29de321448397310f92062c65b41af996627b464589072e621f2465d818b902e22220aac6c30263189c22d893881e703a452e82b105ba096436e845902021b0c48387c11b9a210203bc1ef01d20bcc16e800b0d7e01dc0798c2b1836308461386270dbe5cc422c8c23096252bcc78880f107260ec28a40f381d20b7417981ef05620b1c2a581a314ba14eca978b7d16e2096436e8d0c80ef03cc5be8b7116ee2d5c22c86dd04b201da079c09325a21d746108c2708b203cc9b4941081e70cd442187a10ff24a341d789950caa5eb203bc6bf0a763b0c42084af108605549464037826203a418286c50e66178cbc982c705e652040d1862114ba01dc1a3818b006e211407982fb186d062e60d8c8316d603ce0808195204101de09894810d8a1ccc31080772d821a7422b80e9060a178cbc982c705e6068c3008a5d062207bc16e826504ee06bc0c580f30e2d06bea278a830f7e06bc612427796122df46158c4b19850996a4086c50e66188403b96c10d3a115c07483050bc65e4c1798a5d03de0994584944f0fca09746328d3f020222c43728dc71081099617d8130835f36dcaaf897c83172c2417d8ca081e714ec4f28c1f193a517c36086dd108101de07483050d8a1ccc2f182f30c42179452e8313059207bc38e80f30e0e1c3c3568265013a01dc26c83810afe06ba03bc0e90d8a1ccc31082f30e3a) (ReplayFast.packedGroup 6 0x589436748199ac6431c6ad46cf8d7a1b3a407d44b071e0e7a3dfc19b2b4e1efa39fc73f101d176e01f85da8ebb1d747f88121201520563b58ada8e7f031c39f480f8e7e032c0618f20805700a401580271dc50d86205838106c11f2e3e58b290b1e2c92400c381282d1fe624785848fcb165c2cd85911ab11f6e15182a92319151e57a8ac115de2ab453d85950a8d1f2e2ca92828ce317ac338439f8b9217040eb985e86c3191c207840b073e0d82366c0c70d991f2632481e88c5318a43664701824a1c02314c0cb0c511f0645e81a10f7f152435647ab838207248aa479b808a073403940c5818a02e47f245a5839216923c7c18d1aad1b063608b1e8ebb049c092811d20e50dbe3ae926306de491a3aec37906d6495239fc73f018203247a2473f9e32031488147178e2e1d7439f476b8842107456a475d818a02fc76a473f9e4202e47d147178182032405d8eda8e0b41bc8508f992d9a427a380c12b023e3fca066c041019a01ca366d5851f423ef2360c58f1a951a366b7845482530494094467983d64fbc1194629817a3e8a2f0c5c9289201ca1bec04706fa01ca2c4c5950b122eca2eec1f51505176e01c8f96825304a408e9076825b047c0968ff48bab15242f286a903320a522d2c37b2d55160610682111f1115fe06c84548233127c08c45718d8e4a9a2b6c02d2909157e0a096f48aab1c7c28345538bca17d41ec45159e46058485845138c960c0a0dec513037a071c0dc918e837b144c8c181bd2369144e0dd81c9038a461a272c26d04e2456a263d7db0132187cb29448585fe2a4a23bc093151111c61f4816710e5116637884a88873024caaa441f82be058477043e99d5635b21deccd526b633721d7d25d1f060ea492043919f860f8c8e74383838207148ab41f391ae07cc4d7434792e23d2a1a2c5d531210cfe30981e1072e18dc19f887110622264a02867d2a210cfe343867b2c690cee20e8629072e0f9c40095ea865f17041c182992f610b56173896a85671174a319382855b035c67b427789fe5b9a132c2e703c6184c2b882d2848f132c4f84227827e03742384203aa5a4c0ca284201a57649cc12e82fb0d9907fe046989e83df184c33c41afaa024d92004c041001106160c2819a831b04a4096812f201503ce2fa85ed081902462ad92f680ef050426c4065ab4a074449f405f856e2cda01bc06d3255002e005805f00ee03a417b80650d8a0bcc16e86e7006e225453a4037829661d4477400b80be03a403280370dce50242c382f30d8a0b7400585bb14fa2abc0488afe801706bc02f80370dce51cca0486c50e2a4b740f780e905e6002c079818d287d06be02f807701d20c241838065006e1b9ca04858705e61b1438a957125ba07bc16e800b0e6652043108151220a2c0c0d7825b03fe2dfc0488cda83ff07fc5a481e50872272a0ffc1e3047e09920d7cb5d047e2f220c6c6e70d8a1c74398874f257e13646d688810a0a13c41cc85ff031a1ab40d7832f08ca07f600f801903d906be1cc89d90b8a103419d83c308ca007cc254131831a17fa079c03700be1b9c07480652812161c96e82dd0c822a5c71987e1273237945804077806e017c37394730d8a1c5496e81ef00165e4c3a985e330d2146495f84d900da0504cce4065958603a41798aa9006e017c37394090b0e03a417992dd03de0b74005806500ee116408086c30dce50242c386c50e2a12bc53b80f330ce23a2079c45902021b0c37394090b0e1b1438a84af01e62f7cc33827681e759cc5644077995a2dc45ed96731955019636180370d8a017c3738715095e51cca0492dd03de002c47c85bb15960194b9892bf09b209540a0831f05ee0404562845908e6205497f8acd14ee60dc54840658c3a150c01b805f0dce51cc0f780e905e61b1438e82470d5a53144cd984a80bf04c403b806508b203cc4fa882f00ca04c422c80f300be040436180370d8a204c23984af0e2a1ba46968aca80ef0194098845901e6017c08086c301d20bccb9880771976337c4079369270227b42ed962e80ef5cc409880f300be019408086c300ee00dc07482dd0c4e07f45b9810104b206bc56586e911f250244ea8cb4835f1b7422c86c33006273c990413181e6017c03286c300ee07bc0988cb28317106498240f38d8a03a416e81ef00ee019402f818b294603cc0f1825b112a260410086d10dd206bc67140f38d8a062ca51805f04b6019436181ef01d20b740798b8108b62254c0a89cb0da253b2079c0f300be019407482dd0dba096c449820081e71b140c594a300be096c03281010d8601dc01b81ef01e62e8c5c484590c0e07fc541853b066a089c23b86d1102a50246cd93f083ff116436294a3171223e45db9803105e6052079c6c50316528c02f825b00ca01dc01b80e905ba078c0ff80f3040623e44c082ad19e9080e36294a3130233ba079c45904b6040436192d1109203cc2c385e119e907fe0f780e905e616920c5c1ef01d20bcc0c585a50316017c032803701d20b7410181ff05aa354437082b285ab1ba447c884d28110ace0f1825b035d07fe032805f02021b0c0ff420380ca062c02f81010d862e9c0ffccdf111a203a0c5c0e905ba65140c541fdb1de549466f418b83de29fc0c5807681e714ec12d86e12fba15b202fc6c500be528c03b80e905ba0bcc03280f30c4e)) (q (ReplayFast.packedGroup 6 0x193498485c5287e17c429395150dce0c342f183d529861bcc00083a506c650e4b578596939355a40ff45978bb6134c2878a1d0e260dbc52492610d8e165c1a181b514a122267f697c9019202fc7d345c5871614acadf45979fda5f241d0c0bf01963f0a11bc23701b214ca0ffc3a103fe03a4a619439095625042cb80b3015a191c4fe94428b2f165c1d081ff095613b429280e9298612bc6b483630b89165e1d081ff30f60504b728a58874319340ff888901d2165c2ad94c328720e8446bc1511051222607494c303fe50e42cb93070d36191c38f8361128227221d0c6472dca0d8406780ad003a0e84c8e459783fe165c32680e90f7750e4488894104a91716a61855f9fda157a2cbc0e9298607fc32684ab128224742cb85c50ab629822e2d93b309e14ca2cbc0e903fe12ac32694c3123a5b9453545898b122a0a2afcaf715ea494c578455b871614945114465a5022864518900883ff119416180e9287e119404681ff0dce4c24a61864d043e1c4c0eb838f0b8a156c2cb855f0642669c3dd920b11ae44ca3ddc7bb0d9a106453d82e515811b3653c82e5157d157e3738465011a1c4c1c780770a4e0cae0a8899a83ff1b9c074943f0bda1194046888929864c24a20871f0c9a299c2af8597058607fc14a815104c206cc15a41ff83fe0cac3664a6782a203a4a8a8309001629ba232c0e926121194a8a83070c9a50fc533855f15b705441f444658c9a03a4984943f14ce165c1c3855f11e20c840a184d90e1e1b9c38f84650886298653089ce88cb0e1c0a1846491e3002c17a46cd9b7656a447845978be2178c36683d90a4a4afcb77455f8be2178c56d92bf0abe165a56dc5270a5656ea559c5250895299e0a88a669563049408f8ff694df13dc2384a6b8a4e284a533c00b14cd23a6474815902ae3b9a533c4f7133743b4831815d1f0521ce4398fff133642ba439c87313360564776487390e6403a532d0a123520a948f54a63830a17fa530c65502c62872074c15101d1297e38497ba949b0b5c12a47c982c63d2a2ead74d063d03a607485d50a3e146452687c90e961c7c4d680fa94a3005c4e347c98baa293428c80e90f92294252cd77d07ad294632693a7123a04f426e810d070e547451547c98e3e1b9cbc985ed01f51f069d387c888cb5bfc38682c70b325b8400b84650f825c6a526ca0d0ba90e6e1eb862129020f6c1cd83428bab03a438f864d09560b5c95f8a4d07165bbc26c80770c8e050c09e8a510796597c1e6986925ba0954190809905ea594c6d685d494ab06240d54a51949a0e2c26c813d095601dc00584f308e1293e0ab816521b9293625592dd257e0b5c32682552ade12ac16b800b0dce1c7c4f680fb149713cc4144a49823a049c8464a479576290e53a82e7155129061cc975093bf13cc50945b1939e1db42d8815713bd28fe3718a3d8d762ea251cc2f506410ad615a8a3323f528de0ae815f1ec128d680381691e2928ce15a81571463058c78b46cd8bc6657a314c6cd0c5128be84c908505424232516c26d23d10a2e180825481d303a428c8a2c81d30a2c2558a2f01d213e2517c505051612ac373864d257e27c4517871f109a557c44a80fb105128be290956e945b14841458a248447088c9784a25a27a280690b815b21d900ce06b803293fb0074c8d456582b6055c824428b93fa280409e8a2509561374290851929420e3c1c397db021a023414585650f9644ec87581591f0128ae3e5926e944b280409e864d13fa289451585192dfa284a32acf4b1f0e19547bd4a2b93fa12aa500ca0113fa14642554a1d943a40d2200c401269d28064fe8a01095528961c5851f144725cc26f4a1da0ce195482e4a0fa0f64444152910093fb27f43738a0f027a146452e84d928e613e2507c9fd0dce1c7c5074a13a4ba476432a926e941f3b1c07d49fd93fa283628c8a018a4220a24fec4f12ade20a24f8c38b08a927b632685450a865c8c6ae49e581a200ca4efd0350caa419a4ecd68f1b85217e42f913492e32754884447188e244f2414d063227a055c87645b18eda20a44e743ab8b6201ca1d3c3ab074e25c48e149d5a06a055c86549cfa5ca44224e5d4c92ba5272644080ad0bd20074c8e49c5abb6191c2078e2f074202724dfcf8102c2485246ec5eb11b926be57b8ae915d660fc56049adab8a2652459c69b2ca522c60b290da909b22c44268f5d02b2435a426c15b116505269718149052902be42680ae935300ec84e499b82ae058c78649958bca17d41ea4979852626a410f45418bee15024b8c213230920563b5881508322bb22edc03b0bb52446038891092d7098414a494180d6019c26e491d871e1724488c06d09b923be35582948b2f5bbc1ec45918b22165c5924471a6be400c0ac8ef0883f050c16543e988e20fa420f8bb11ff123a678481631ff5235e0b281671dd923269a88d7f335235e40ab8d7c91835d8cc0048b585020a9a459c1671e2122c68898f2502c242ca455d6ad1c350eae1d583a6912b59a40794893839204ac97e488d912622348094893afe6059c0b28ef0911b54fc792475d8b2a163c67347018e021d72444c71f026e577a1b1c38106c521ce0ae8f2090d7180c35995f32c41213600d80852ca11f063e096df1239212684491df0552462a422ca7705c62a2a420cab9159e0b7c54446cf8c0a) (q (ReplayFast.packedGroup 6 0x1ca444c885d0cba189c3128b34865710d417f8a90805700ac34c864d06c235741c5832b2b82150c2a2854900160bcc0d08ecf30ee16221b0c64d065600acae286930bca15144e7836088473f5410682111f7500ae2b2802b02822bb4bb24347a0aa3dac0ae90e0856b0d1c81a402b82a200aa102c35b0edd00ae0158aed2db2027c3268565065600ac576980f2db20f3c1e986990e5e0bcc04c801b2f4d04462e0861f06c100ae2b2838f06562bb4b54864d056a568c015980f0aae1ddcbb28143063e01b42e481372db211ec9408111146613cc2bb822b0e3a2202088c73f02361934144878f278e23a45198873038a081421181110ecd0ad62b28aed2eca050c326838f026e603c19596a909e2187c38282b48eef159457697650c9a0e3c03685c9301e5b64195971713e24d6430f83c30e0b13cc39782f32f69044655887770f0a1c14088882d01ce40224c1c98321e11f263e490348fe326dcc0945658c9a15941c5832b2b822bb4b8896a92db25c5c22a83c32a8613cca2583518f960d448a045658aca2bf457696d914d627223b4c15d0ed9159632a8aed2db230540a885648d3313cc1954325905a00143c541bd807e1da402987eb0fee0c92053c1c3039206f4147914c80070a2434c80030ece1de43f880a712aa3f721a8cf8702c6419a192c3252b6a0d42576c32b139f002c27945658aca273a475cb4115a2650454546a59206664c47541318d4a04c2195cec7065529be2478ea886570cac5768a6f071e5c3a585c13d105129be576832b14de5d9257ec0d5182929361fe8a4c95db284c195838b09c20504537c13d11ad27f6078956093bf5204c07479593fa0f5a1e6d58f1fdd0cae3758795079a1c3c18f84d102fa0354764832a879b0f3400589de92f7418c41690a48f2b0c24182800b079a1344375847b13be1c2489e8ec923de29bc92e91d901f6597455881c520c64294014803b105a1e2c3c2937f0f2a108c0bb478f963e2c2c57e402f860e00ba380d4dd0e010496092878e886b0be421a48958c0a64a2446c0851119164606a8590881f225420745418bda15023d5c1c50f55257609c8bee825b049409641818c7a06023f6c1d512b9090e345824281cb00a4072457f8d6656221e6cec7079a0fe6249926c879b2bb437584d128320f341fe83f9095a25ec1fbd5db30f50f3657686eb099e11ec1f0864d1d92429407d906310b220b406c965f0afe0f343c592411a161fb41fb8955249d2bb632684cf2b7e1bac576871f065703ec1954aed8a1249b2559c1591b2529e6389808d05e929be06380c923a129ae09e974e935300fc4d448b58e1222d2533c5ef0bf2104a45ac8b52bc52986a6296f70959297e06e8452931f2c7c4c78d1890b33e0c8318fe910b2429252cd1ef214a0a948d7485990b220b2528d1c7210e0a8c8db4a4d81a65bba207c5f50bda103a524c2a30542420a518cc03310e2f62515c20f1e6d288e1c7870309b928668f790a5054648924fed481070e0e6cc32491d8c96634cba848b1abee1542446c22925e51d768ff875d05f2332a3aed1ff182d0d8e3ae83628117022c0bb42318bc617ac1184889a1d241840ab91388f771814c444701ab4a06cc13082908bb70e6443083d48b77074c0744597ae9a22322bec6030c122a0a2b8cabd14ea2aec55481ef151d157e1728a8a81d325e40d1407d9f1e3b740ae8f9e801b01f407486472612003409e84dd270a17a4255857d28865d7c32694c3123a250448893070d365b9c38f855f2dc6149cbf0828b0eda19540ac89ce8abf03a403e9309001a04f426e83870c9a530c48e93070d1e191c9c285e9254e28aa1d8d13d1f060564876436399e633aa03ec0e906c6193403e87ba86c701f407494c306c6003409e84af09565d7c2cb8571076264ec27695990abd165e03e8941001a04f4b4a85708b2359f4ae8457180fa003409e975f0c9a03a4a61891d0caa0ec44e796e30acb05643b643b180fa003409e864d01d2530c48e975f0b750d861c797b10b8108de1e383b0843729e45498adf157e2b94173886683ff0b0c190407d801a03a4a1f85ed0dce1c7c07d400da9ce08dc2cb800d0c9a03a40ff807d07a60f0410d80d712220952006c1ff00fa5d340ff8597046e0f4c326807d01d20f0410d9515060e1bccb5794c307960d841b185db079e0e9406b800d0aca143c000830b0e0209540da81db0ae2156c2c8888910bd15960ff8597046e0f4c326807d01d20f0410d80d71499156e8a085651162402211bc1ff2fb601f210dd43704364b4a03ec07d03fe03a4a61864d046e27f4aed83610796156a4fec23700fa00340ff80e9298619344fe891d128227269f985b0846f03a40ff807d001a08dc9f9800d105126be362928880fb03a498481ff0dce5664a618363287e17b4a8a82f7001a1c7c326859713fa272403e89cf143a002c0b289ae80fb01f452f49fd87962aca4e4c0e92a2a002ca61930903fe5664006836305ee16c4387832105ba26be7f689ae8b8b2b040a590f08b2f235c006c59701d20c3c3aa85f10bc65454b7281ff02820d3c293800d2efa0f52006c315061e00322cbc64d0b2e03a4a61891d2dca16ee535834e8b2f2724074943f0be2178c32681ff2612171406a814102fa149c26983d50b2e0264cd8801d0b7636ea2cbc9c9028207fc06a817d01d2) (ReplayFast.packedGroup 6 0x17b42f28c790cd911e6aff92952aa10d1622d834481a7034c23c45658c7e642a2abc36b06e248b22a7c13d310512b61c7838b0ce90fde15b89588467186c119400386d20f8c0014051801601442798ec687cb5cdc206432b8082011c20542d388b663520f7d96d05a6078c539405183de1bac195894d060e0142195c32b03df002c1f2805109a2133c1fb89c1049a232c47e88b903de22fa1fbc3e500a21344267825304a224021f2c00b00a21344267802b07ca0b7401584cf09a20fdc02843f9959a0bf455043f787ee23cc12543f796722ceca9c889124e62b3455082fd252d0f966988d2f194628441258bff03de2e521dec61b0ce508ce1ef8672835f4d1c951872680a31bac26782dd001606bc38f941b04660ef431d9373129a5bac244848f05ee0c2470a80fb02a201441fb86730c020f945618ad7072a268a1fbc4ef24ea11c2028cb0705ba0bd404686ad04ae01421f2cdf115aa2b743058e8880a32c843488ae500a22caa1ded41b001600ac16e8b39077a2c0a195c00b00562ce41958b02846706bc38f800b09a21bac26782330c764dcc4a6861b1c3e122418486730e1216fc45a84451e0e5b74279809908e108ce0158b03046606bc195c02b25ba2b345438aa105f2052c9d64233835e002c268802b167218ec30d8e1f0ce6111447e8a08837b555c9e48a82835f1bac25680a101f6002c0d784f911e20b0c13386f308f6476483191ef038a049c15e87d50f0a0fe44bd41af846612b426886eb099e186c785832b11e2023416187130b7e16cc0de81af26ee11140048a09123208bc505938d140d06be37584ad04660cac478808d05861c4c2c3861b1e16028407d84d1099e0b742a786730c4606bc7298a31169106be56581af17b106f625686eb04660cac478808d05861c4c2d9861b1e161ecc00582dd1732329c6808d291a4206f40f186db0c1e11149bb8c0105f60f92195c4ad0f66186c11984d10dd6133c16e832b11e2023416187130b7e155c9bb84450012282448c822f05ee0fda2abc32b095a1bac478808d05861c4c2d985870d76186c7858233014203ec26884cf05ba153c33986230aae140c2b2825d0f3e2d343cf85c51cf515965658b7317ba644caab4557895e54e4448889b24e61d84a0696468a9f16fc30d80a1088a197c50499b12dba00540f685ff07723c1c4cd446f84ba601a1fbd53911224ccc469432b895a186c78582330016134437582dd05ea0234161871306562dec5da89330db628242229377255a2d4a195c4ad0dd6002c17a808d05861c4c2d985870c363c2c3d9823305ba06f42229377065633046ad8c0b1c865dea195c61b088a19cc31185f126ee1bac3898587095e183c35f8303063e5394198854f1086212c939881708de1a0c1958740837b13440de43e5834e0f94bbd423380161bac25680a101f6134416e855711e2023416187130b66167c27c82331952338469193c92f0e226a119c6eb011a0b0c38985b30b5616fc2c380a105ba1cfc3428565029218fc3bb85eb046208cc18483f68eef18fcc299377283261ea39fcc8b06ce330a2cfc2dd09a212b4375855711e2023416187130b6616ac2c3861b0b3e28846958d2314124f24222889926ee4e646f28c028b3f12b426886eb11e2023416187130b7e133c2cf84451201167e16e84d1095a155c478859f0c364ddc55386858d760be43428a8c8b3f1bac04682c30b3e1c4a342c25d0f3d17163058a828b3f186c2d5858713862df45658a092aae111444c9377273237945f2456597d60d9c606455780162d022a0d5691f0512b601584ad0a8253fc581454784b2241a2a0c00b00562ce2256c00b005635d469882dd198e052c5dd81e3331251420b6c25b02da1e343c992bb113a343a20bc60f0d091006570841715e50ef6a9c889126d237c41de427595ce209c596421d8b665d2450441bd8b6628244f98a451266286c465935b0c660e5c2cf41118f965ca2015c02b02225e6c2a185450c9a0c4418a830704ea5ca43f2821d084a00b42a185450c9a11ec71b8e811c425ca475b81c3025615ac3608421037a29bc765421d8c9a09d41c5869b0d4e138409b85650a8231a452684ac8223151c2ab81110056193418a800b05e61594b6c95710c9608740a884012fb611c2200c71d0c42342c3ca421d8c96002cb6c871d0e6208742478401148213c210ec4f10732087464745478aae151c24885c50056193400592d50ac9171628485478a8e49b21b0c361227d151e27885570e621cbc17995710056002c18a8111047619340a8873f0a8e203c1e785c48a8f49843c7841d0a8d1cfe2ab82f32ae21934015800b0aca0c5438e86452f960f322e2c78f0b8a10744394705808227921abc4f5076100961ab80248d331b0421083628d232bdc5748a3f15e1197615190408aef1f2c1a845658f7200dc270455780560c441838691092613cc50c43cd93064a021b0d06502c63e121a8d0a922820f34879411182a21934015838b142e0c54ae180df02220d8438e94812762277c68486212a861384ab880370c96342c1a84361822200ac18a8b0b00560e2c06f879b00560b741b041118c9a00ac1c58a17062a570c1cc95c107920f0c279871d0e5e002c179874509c201b401b864b0bfe08640c293590ace04441a843618c9a0e2c50b941b082a08ec9ac88eb0c0a)))) (q (q (ReplayFast.packedGroup 6 0x1e6151807880fb01f481e407980f2023c0fa87b71f2901e676980791df1197e33986750c7263ea096c72f025a0f0c278412d871a333430c871d025a1f9422688bd021201a4378801f2f4e171a096c38d0cbe1c741dc810d305a225403686f102592d9e1b6837324612d7687381591efd292606b8a4896af2d5c0b081691ff52d5e773815f1e1128d651a815f02c23bd2424c84905460a848404a4993965f823edc57933011606086810b00ce5c221e8c7db1492422a03ec58107a201f40e280790f6e01d47884a45a3c6433c0b08f52917b1f94666945c825b36742e34129825a04a2214d04523c6459c21440258656009420544a78d1e1a54253457b9eba2e1486b4379963e0adc45e437586ee0dac9244129825229140918ff0824f049c5ca925706ea48ca01cc03f00722e3c7ef8fab1fae15ec7f0416382c63bbc0ac900082c7058c0ab8f0e831b06348988373224506361bb83712249049e1bb8378824b04940c681268d232d5c5ae800716cd140e348850308422cea093d10b024e04ac808437986e20de491e4b9586e60dec91c45af89a2133c03943ab8b5e0eaa45ecb1f18b6656c61144e5ad5a383a135c4e5203609ac81c4187917a061c3424b9397c2001c5ff4b91a33247dc1098fca971f00fc01c8fc4898b0ddc26244299aa610a45e44b8ba42211fc84a4b89a1b2411c0ae8f5e9397035c4e54b8582ba4112531d04121a605747ab48239046437244ad60903ae187c5314823946e412a40dc58f2bd64cb444a45d18536208c44285d110352e0e35897989703161c14d475f85c21d7a5bdc45d2a312dd6369815496e7052c3138395121e13a23afc25b0ebd0556175815487471acc1d14b71800e313226bc63509ad205e40b82ef05d22f0a458c60311611a1e04e809f2ec25f6cc51801d003601ac03486750c725f3c2e3468380d60262340c2ff03c20e5c34086830d0e49fcca14681872e5014c4788310d024b625b6c6b12bd52d9622d8d1496bf18d417f825929fa4c822e7c89b0d7a52242e7887487b7110430d83da96b35d1c38c499f8c8a08d243fc13d14451e860f197f50f424da495d887e92cf18240f1814b0f860e5404989668bb30e542ec82e5083526069a588a928ed09ee36592cf04f63672435c59510d5245e23988198dea242a3d4c2e104b61b0c3d4475f82962d7a33dc2e51301106e33d841a8df3445c7b0815921b91b8663784648d133e0c90b816920c5194e40c8d5e8b271ac437c44eb856e23a2243d3a93299106e34386810d1213aa1f6c14b133d0f9ecad8c7483cf51dc3af9558814b0d3431786e10a7a11741cb8b59106220bc4039399103a0fb41f3891710fa120424386530836164cbab982330b21de40f380a48feb0bdc59a4269908e1adc301859504d23632345c7f52fcd11f6345895e853b60c414e847c8d175e24c1845df8e4a22449b4814b09d2139c2ef868b0f4513ae3d484ea96c70e5c987938296c316cc018876b0e312d7e22e87a91d992d6e12d86b70f512d660a58c988f871174ca641818c3645643e18180968f18fc12696ea91eb1ac447a98f491d323a45a34b55813e02641dd95d3077e186c04083d496a7024c78b4801827a20025a7ce3f1c352ace70d8ab31bf92d36b4f8e0e9697412c88b815721b92d269e391088e5b0ba4302872c968f402c78d815d2155277e4ef921696872244939977e966b0974a744b2d8c7a0cac2f893850ced17c62f485f10cd92c961c78076930f0bfc4c34b0b811a0a4c34f87128bbb17748dc4aeda13247a4570c2a523451eae8ef908f054a464a0dfcf4d206e057486640a78f56029c8af81bf23691b0658f86c11a991da64e5809e8cab28743b486549563273c2554a6f854647ba106c20d1e810ace1a682b2949b4df40774a47a146488c15191ec948b04b40949010947f06ec0e29188946757e4a9c8b02814f071c0534553884a0cc42a9476b83aa066a229c06f00ce114a25cc76b097212c462a476b987e12dc62444018ed61002518c78d1545275e4eb90b694573ca42888f7a8fb31f6489f45dd9d72458c2ee8f588b6f16dc2da807287df0fbc33486632e6d01e603c87b685bf0b7c5234845880e5cda41ec0df0cd620f20fbcf0f21aa07dc86242df908a0b7c1768ad094530b9c5404a1b8016263a1ddc0d92ec253241dd4a11a4ce429423f924e940f141c93649f388fe0c924f8c06f0595279690b913d02ce3e0a4efd13d02ca418a46acb6511aa2dda4e4d9a3166d270e4d18b3a936f01ac72849a385f62b324c1c42109090fe61fc8b3a92f73d4477f82a51e7524668f09197054a42420f8cafb03e22c4a2d2c12f0b4923c606c959c91d71aec35c86bd188522d63dc95c29097067c5974843aa0a1a7c94f45c58c261712146c5ff2ca60a32413d63916e9205e5e88be28e7f1cfc59e4265a5261d6c13247d58faa44e23f2c06f3309070e0e18a288fab496c2889264843b16f410e4795967e2b4c0038b088f1b2a5c0038a908eef17a42f886728e7f656c56843e58c7a10bc1f287b281c3111407042238446507c33946bfa1e23e140ae90648117649c063808a8b03413c86f815d1ec9083e31e88ae841b083c2c0820d04223b5a2c0ca2b1db1083e2c0815d041e08341088f9a841f3e7410790be8b031604814820f1f151a465f582f919151a1630f97a68b3f) (ReplayFast.packedGroup 6 0x23c55182b7151d068e2788688830b0614098936729b6055438f812d0006054453180e905ea35241848621274e172402f865514be0fec1fe83990f8217fc241808f146103a641182df11aa4b3c07485cb03e6195451a92e9293616220c2c13126ce536c0aa871f025a000c0a8863b1c3e186c0d687710ce60c240df868910460ee444a81f313761a420aac12d000604c44bb8c15030a05540a884f113350556001850903fa1c749b394db0a0e05443108399041e0c240aa83fb07fa0fd466681a310061ccc15a8a63068e188439783c30ace172caa181f503d228c20aac1fd0c421c742a985070a1205441a381550e4622349ac89c30b9219520aac151040a172432a8b2f166e2cec5438ab7159a1b540aa420f8c424a24967868f0d2a12a41fa855d30e10616001812d0a1204c460a81fd0e3a25dca6d85070c3218f410787b30cde0ff41f88ccd2b9a06141cd830907421a54a1743a183fa1864326815117ae15940d882b514c60d1c51f808f0f6e0adc4a2439b89e21ce20fec15105ea1f92098c12d0006029a096c00302a22f4c1d8815100062f4c19082f5063e04c43a5812d09e21c745e992c70c42042c0869571004201bc0fe982d0d961cbc1a1868d073507f62a98ccd0b5a0e82096cbd3063e04c4180874d06420bd438e800302a225b4457812d320e0fc427889992b9a07f408543a19c3237e40ac8d90825b0c8496387b32ae2141409683b082632f4c00181510762000c5e98321026213c428392c70d3a142417a957117ae11ec1f081510c420e64085810d0042007c037806d0b92066c98e834307b20ff40c3c577179d04c628392c70d3a14245e9832105ea55c430c820f0f660fd4254868f285d046e53b8a8d32b62a2207ad59b0a09029e0a88464812f19544e14003800664fc1df8003060a0bd42c081870e3e0264a64809f00361884b79809711661d4204bd3a7003606b418981510c8e20a417a815113261cbc1e786850b8216c45508a87159a2cbc5938b0315e6183c0f0949880070efc17a95db0b02061c38f809729b64d9c06a8d49061230544bb817d2ad25be43e093a7035a046c310801d003606c42e4965303364c7405387490c8e0d0cc618a5f06be560423d812701ea287453283a1000503d659b8b930846294204bc3bf05ea16040c3871f02a20c7c17b874d012e027c04e9761115e03d4b298731105103d62a197eb0b622a1c55b8acd164e64b459b40978b02054441483bf05ea061c310831f0e960c043a685810e3e264c39783c1115e15c404b96d901ea5fac5d940f5adb2019c2ff813103da062435680f50cb515c604c87690036150c0d08bb0877f16040c38151077e109c38f831d144a1d34c9f94c9013e574c3498b4d283a0b7a1dfc71f06420c64a6d95692df21d34180801b03560efc310941d08531a4cb2943bfa9b65be400d819b01aa5324ab48c152bb60b7c2798e8f077e10a224dcacd16722a845798b2703ca0e5c405442781aa64920d6d73b132d061e0a88509030e536c4ae80d5324a25dcaed95692df253243d983990036066c110871d0c424bbc2138309176229442ff864b035a108c51844278c421c741cc8319283a1a4c28985fe84430bd416f8b991d323a5c9da83d32ca6192c2b841878a0e14240a8822105ea576c2c089f1030e109cb4c809f013a5d8400d801900fe1fb4034871d08f60f84414872f0e622f544e88467250a16c44258350884f141c284815105ea1c742c095db08f60f84414872f13262f54314820510be1e3c24d8427171d126e85b8fa72dd220b20c3c50904420bd44f8858102a2061c2788828830f1604283850902a220a417a85812bb61cbc4c983cf040a0bd40c38427891e00ac5208b37165e1b545e6418792e22ed40e2885f051208143148621074a1c741f08125030e05bcc3e85c1084d061e0e581870cb6126c250849f01e61ab232dc65b0f1d27c610787b32ec1109e2d88127084d15de2e085768443141c2848151064208849678581144a264c1078bdd13e2550a5eec5c10b6223545a542218642054416f8b4b0276088416541a3830a4c7c0d14bdb89e62d3a5abc4f3074e28c20dfcb57037d2816aa18a050b9517761fc88d50bb915ee27a82df0af52f5e1ad84589097212c5934bd5893e03cc09a4bd187f60eea17fca3105fe1e525e7cb371676260ecad8acc8a0709cc4c18502979b2cec5508ab7136a2b3202fc05f156d13161bb93bf09890c9689590171f4e41eca498325225d27c60ee89f10b952f2e175955297931ce49449711094d2f1e37584cb2a6d2f1637586c5135e014438a4bc3855246425e0cbc1327242da5e0c15b02ce3c5a5dbd111176e434a5ddcccd2ccd2ede0ac8f56976b4ef48884849ae962b6a3d5c8490f552eceb338db497635ca4c368c6097532ea4a2d8b36949f293c0af90b6975b0b7c5a54ba98efe347c8a04ba789e6277a515ca2b02b2275a5d1c15b20112e864148581076120b683d882d202d2e7eab486be9733418c876815f242d000e144937f00061e2c4164b9588464f920b1c1631af52e3e28898d921cd2e166e88e0502ae388a32dc65b141e299428890a3054a46b234ec6950d461a74353982c96a31bacb9784a88007427c84d8f990006428245ec4cb0e351f9616f88228cbf4ddc32f47b780f22d420fac21105463e62047c4230569)) (q (ReplayFast.packedGroup 6 0x57b42d884a081cb235c0a880892992000cb6c818d0be617ec2f5985307765f2c17995db079e18a416e82671cfe0bf44b8828902ae03944e182410235063604495db0be617ec1dd94c90bd6614c0a888d72db20f3cbe586290006099c1828971176a0a240e2898f01cb217c1568b8f202e1dfc0c680e5226d0a362f985eb0bf6594c2fe830506020a3424144a1b3162b32241c96b03d90226001808908ef0bcc27940d387fa034a044c3b10be617ac2fd8089029a03acc3d4467884a0cc4bd097c113291156909905f02be439a21dc63b0c360eecbe58672885355a404f97db327e0c7a211c58110510d4e1a98b1c8843366471081591c050a8621082a305423bec834815920e1108621082a51e6e43fc0ac90be884341d477e815920d50fc636c86df167d0f065518b3f1512135c59e43bf8a121ecc27a43bdacb2386a1dcc0db04a90ed606e92e88743198433398d686f3284c59b91ef24ce1bdc9374353963e2a6c5908a81133a2c621a8ca9515ee2bcc57a8a7b133a2bba192d4df08190bf658f8b1d16421eec59142ad93ae439a111cb8f28f60c92110c4ab28365c5a107cb4b149e2e8c80b420580de01c416541fd954a29cc553963f1545055e890905502ae4382047c53f011e205a0f9c3cb0895061e086846482df0f2c93a41278cea572c33941258caa2cdc37b8f8721e60574833409785de290a047c2fd104e0bbc4a1407b8942597201cc8151639000e0a8800300720c5c18880e1000600e41858311062e035c03d809f011e5e5ca0e999b0559023e0a884f3144901ee00180d700720c4418b81510a120264a64809f0036004400c9461144a0f4c03d871d283a1a4c52489f70c960ab203dc1511759017e1a984a88073000c0a88097011e07cc01c94db26ce0c5406d807b024a4e9c989825525aa1a3c3f292cf283a5d14411805f28fa1a6451a412580f600e400180db182a25dc18a936729b607cc04b81510a12141c3f292cf041e172cba28a050fca4b3c411947d11aa28d41b184210d8101ee001803901b6536c047809700f64e9caed80992992095400d8649106d01fe0a58ace80f700e400180db062a536c0f9809702a2142404c94c9013e095400d80810c964cec110871d283a188434985fe807307cc0a88465011e0c6c0f9809700064fdcbed801d01020bd438e8621007201eca4089992f96192432387b9142e55da03dc003012e023c18d81f30072054406b831b00fe01ec3c7407fa9ea12aca15825480f74e9c17a872f27ee006cbed8621079e5e9c4c985c110be2e3c5d4403982a2142428388292fb60bd438e862127ee01fc97783e100364cec1d2807b01ae1cbc4c983cf02de5e9c2e081870926127c520803904aa06d42e08127024a217c5d480c9171e5f220c3c47b030d07ce00181f303eb036c5e941f3811e55c496381f50006025c52381f3285616b20fac58102a20ec42838509011e0c6c17a8003012e0544397873103ea0924278869d258e55c45eb847b07c21c741cc810b003e5ebc4c78bbb108a061a0fac003012e07ce01b810c83473e1c8a0815921e5023e04b800302a20c3c183808f02aa289406b809f2bb6264c1e981f30e3e1d34524869303462d320f9c1510a12141c1028bad259e17045a5855b0f962352047c003060e0c3c04741a3a5120b7a053c51502ce056c78740978006054412980a7012e05540f9831512ee30540d1861b03ea5fe4217855303fa141c2aa93a7035907f610784f283eb1414b9d850883e70544053809708c90556187830707d1025e05380970006094c0a88099013e186c0aa81f3062a07d438e84290e6907d618a82df1d320c541298099013e186c74b965283e7094c04f861b2bb6026404b831b05ea1c74b29869b133225344c985091436103cb33415584a6532404b830f060e28940aa8b55030b1c7427941558d261cd45ed40a78006029c17a86190e3a0c1c129858117a64b1c1268185274e2534b9d92df0d3614142d183e12ae206b40aa883d07ea05445db8a4703ea1bdc0f987cf21e507d609883b5162507ce37b84b706a106b69e5839913d60f920aac151148e05543e78ac715360be487041858006029c17a86190e3a0c1c129858117a64b1c12681510a12141c1f0847b2ae2286c5dd85a3030a19ac2178bb706a2291c37b875d02623daa0c2d2c70a0e55c4284869d17ae4b7c0a88bb706f2291c0aaca2b141d029e001825317a6023e2c081548007029c047800302a25364232415582a203865e086f8814f598404740978c7618f4284408f80060544047815501c2061404b846501ba0c249d3846702a206b204bc003011e05540708185014e037406783090a0e14240a8947d068e025c233835b040a247428183f8814f000c0aa80a6830b054419080dd030a26dc96787e4830b195446a882281c30554047800302a2061417a861908761414284942b2e7618ec111830908e20384278418582aa023c00183210632068c06e80e90e9a0ef20aac08f00ce0432098c47715c504b659b8b95154103a606e86750eee033c034806b0a12141c21d996b0c2e368a047c00302a204b40aa813129b64d9c0c2808f08aa03a418493a70b9206b632a805f80be298a074c15101d1068e4c481510af5023e0aa863b030a04c4a6d812d0006054453181a305ea0c244b688af274e641c1fe99090362) (q (ReplayFast.packedGroup 6 0x1a4c763869b0a321c5406986931d8e1a6c28c871502a20224092831102a20224092869b0d263b1c28c87110a3603a42f685e50ce60444bf5811a824b2d34b4f8ded02be36c208dd731013d0446763869b0a32541417a40e981120544559851901d103ceb5684e51afe05846f640e991921a4c34d871501a75414b3040b38d361a4cb7197ed0e29022621283310d361a4c28e85210a464f7c38a899503ba04fc04480d50b22615caaf89b301e637f47578ebb1b923a946d4846d07c6052c64640898a421a4c34d87150a3a054404482c32d1102266fe8d9302ba3722042c2e50f41020e0098059020d01f606b89cb013d01e60278003011a1cd4279807880f70a3457a4079809e0544512405f85ca0bc4568405582760afc6b3404f80f215242a285430bda013c02a897702664d9ca6d941901aa036c093819d0a8615142e0842506620c5444f98771505015603c804f06120c4c03e404f80f21aa4001804f00aa0c44bcd807a80ab013c03c85430a8a017c2e0869b0bda01543a883050dfe3b04041405580be000c179807905ba0154763899302a21082027c079009e0c44183807d9bd23a041518e9c80ab150c2a285c100aa3574b948b37165e194c5d586d310c5013e02780790a86151402f85c11aba150c2a28b2f2e52067c593404f80f201f45fb8de10a92000c2a1805f2b6e0674179869b0bda0b7402787510a8615142e083050106088476040838a8615140888b36809f013c2a185450b821094016833100aa37a471097291c6e227c08f86530f96070c0f38d0480fb0ff402f800305e601e434d85ed0bee15142a482dd00fa08d40d987510bda17dc11a854500aa258474581fc80fb017c03c85450a920c1403e83010366054452c8993084101f62a185452e521f2c5e7407b98de0a5202fc0790d3601ec4a6850900060bcc03c815100be31bc5ed405f8006020c0a880790d360bcc2f686a70bca01f4042866d0b3e66b402f40858bda179421798a306ad020e03c8089000602140414089b33e66849dd4085acaa109419886a90bca152414a87d32d920662041c0790d3601ec4a68055000617b435485e500fa0c44bcd824d052a020c33699ad2cce09cc74e4083836e289c4ee8ec123fe377a03ec07900f617b42f2866f063e6684339407b800601e435485e50bda0c1c33786732c3625bc1c6806d00f631bc2708ccc80f7141403c85e50bda0c1c3d981513146108203cc08900f217bc2fc871f06120c4c74f8e83054637ac4bb85550a12033c06e849f081901e6044800306120c54189812d00f2033caed936729b625dc60a8bd301a601ec03e85012856559203ec151019e2f4c60a897729b64d9c03e80b3010602142e440b3824a291a042d3592bb20214c564083810602cc15693590b9101f60678bd3182a25dca6d8041000603a40a481a90a122f5c05589cc80f701ec03e956504624dda03ec40726b2049a03dc67501d2197c0a485790352185c22c819d11dd01e60018089061204b418a82f300f24e9ca1594db03622d5a03cc003011204b4046807b0112536c0018309025a0c5403e8079023607a43258508823708bc022808d0de2267c0d481eb139a1164356826306b101f6044807d00060bcc1848313062a0b741f8811b179e29441e0823f0f1903a6ad2896b035501e6001808906120c4c0968315011a3054896802b092203ec06a827f02a201e203ec12d01120c24b9d807c80f704cc03d407d800602241798309062a0c4c284864d0f6605441df80e92ad22f4c03e412d81120c4c18a830900060bcc28393a7025a4d9ca6d834f01a60bf42e484f306f10a064be8564825b02241848507274e0c4c18a800305e64d9ca6d834f0f82559c1408139283204b417ec63b024d04b60d885c915da04b45178a5105524f9a156c65509420d1a140d4db0f824e9c001814916ad01e65318347056a046c1c18078824b0494531427dacaa119209ad5d52b72104201cc40100710226044800305e64f32044c00308ee000c09a8285011209066378a18831b1ac440d408980060bcc2798223011206340a88003026a0bcc16e82410e961d3407d83bb2ad61f3c8764241abb614245e882fd2ad6153c40085da844705441d84089831a05440449741076210ec284418d82a2000c09a82f309ea11d41d84135831a000c179808d026a1c7c46b899302a2088c18397db01ae272c21d83d3079e192432382552c9e0d4c1a8815710be107425042238006235c0a8818d132604d438f808905e60b7411182410876574c1e983cf0c4619043248647063e0a0cae385c10b62126a120c00311ae0bcc27a42238006235c0c681350e3e0224179874d2ba613d209ac18d00060bcc09a974d149504d60c695db00060bcc046828105060c1415f827d0582235c4c981510c5213d41e983cf2b8e0efc0ab8b8504e6270c09a82230b620904285422390be1264896822285030a0418f428d9582656c57c4281831a022400182f311ae054427a8b852ba6144c28442418b8226dc2e589b3071a1dba0c6d87b08ee000a072cb5d226d02262f985fb0bd6000c04680892f96576c1dd94c900ce039414282810bf60634b6d874b063d06362fe85f30bf61424a94850681cb000c04481510be617ec2f5985311ae0f3c072828d08765324034806b0776576cbe5808d063e0a0c2b387c102ae) (ReplayFast.packedGroup 6 0x2e945834247845e091ca9181bd051a2c1c55d8af708b61b0c3198938837b08bc14681bd07b214d427d840111464c349d582f114f910069c784010da651dca5c8ae888032bd459894952c2a2ca21ecc22f051a06f41ec853487fb2b0457a800715d10f6627d83d911461d6c9d58b0316da2c121ecc3d90c0a63d49a48af487b32cdca3b8af2837b0a3411784f7048e548c1ec861b08d664f4b21809711d60fc422d81bd11224da49ad8aad152a2bc436f8b5e87e32ba453e8a970c66184c34043d987b22bcc5818ab726b61b7c22d82592696173a1ecc60526920f4ea7f8ae8877f1bd4169428d851a2d021c1c61b2c850aae17485de851b08bc29a84fb051a0e0c5848af926b64d2c44d951115190a361179523048e2c2455e8af9316a53e2117c4f705560a340ce83bf167264f411783c182962b42117caa50c6a08ba1dfc627167a2c1c58a86b531ea12cc22d98f1114a633489b419d833a52e457d94c116090a365a0850f0a6a14341468b3f16762c5c58487b3327a08ec5468d87154e555c30981e10406226444b81470f4e204cc26829c851b0e0c1f083a511fe240c1468b3f162e2c2492c91370dae4fac9d580c90b36167444286fd2f910e0e35886bb1a690aae01c84f70a6a1434155861b01421ecc31e9643139606b2155c38316820aac3138b3885572b441558b14877b18143139379114e228c42e875b0cb21d64afc438387060e2e4e181b287070e0c1ac837187062d941b8438388ba0dc431383799a660aac56143719186139c9a5889b06e21cb458443719952555c5be43598dbe52e457d4357aa321c921a9caf115ea097c57542cd859a2a4a1a8c14b0bb10b4604982d0869f268c0d94347957e538c549429585e20a52182c1e503c229da166caa3284e2a6214ec4b32ffe03f40b1428d851a2cfa14ac2e914ed0a3658484b3162d0a1e66482e5177906660cc8b4084ff0bc41748b7884bf1ac4af58897108e18942c7829d12bd090ec9089f484732cd4566422f962a261c5524221a80a504456a41fd8c4a63da0fad95b158504c655c8b050262551a0f3cb432bf107562d897db08c9070e23a80e0836f41b4781815920f106ce5888b391606643456641b1b21a2b4a0d0cce11a064cd45cd419f99361064645419d8da61b74589419995ee2c5455289211665063e57f93c9160d015602a966082cb0b944b3413b86561fc2096d48d3085049e5e38bc4824b03f41f441118cfe090a079c4ed0fa1012635d804881d3097c0d040b38b2e2892044c6cb101d01be30682cc807300e4763403d8e6a170201ccecb00de00f42f2869300724a22037c03d09e500e601c804e807b00f428d8eca807b04442f28693007a02240379288811300f404485e501661084a989684816700f4093808989da5f6c04485e50d264a2401c82f3060a10a201ecdd7007901be1898315011100f603780b3007a1aa42a1854901d25a0407982910b0103ce01e80b301d2035c09d974e81d300e42f685430bca151433980890b820a1c6ae80390a8a150c2e08a87164e017c09640b3807a02ccba68039084a0cc42f685430bca151433985c11aba03a46e780390a86151471a40e9807215142a185ed0bca19cc2e08e931c3a05946e540b3824a00f601e806f8aa613da01ec0390bda17dc01e8a5d0112163406b974f036e01bc036859f031e0c1c11c4089807217b42a185e50a8a19cc2e08d64807b13dc354803d2f360c4414a82f4807b0e9404480b30a1e00e421283310bda150c2f285450ce617046ae8b371d8203cc71885a101d200f451d8e451c9d03a601c85450a8617b42f286730b8235740748425005a014c406842b1d6d0526173879e825b1094714854d1d25014626580508237256c4338a568223146476540f38d361a9c35085430d26075414187be81d315ac70b80cb1c1502ce212837106e63ab2044d6b12d4100e6044811100720504a0c8039011203cc0fa85e50bda19cc07482c30166044434d86a90a86151434981490e2503a607980390112257407440f3822200e40a080892a661aa40448111007202cc57e8425066217942a480e905260a5c38782c5033103a605985ed0bca19cc01c811101121094198869b0a8615142a486930342536c60a972313da033c389830d03d25e4c2ee40b38072044404480510d361a4c1898b250e2500e608880e901e602cc07980e9007204444c996e3023503ce0748111027a00e41c5808901a7014426c40b3adc603ca01cc0b30d361a4c01c8713058604b2059cecb022202242f280b300a226bc5d340b3824e1a6c34980390e2604440448151024a576c207869b0bda034c28540399d9600e4088870f0112109419885f50bca06741ec819f178a014427c80b31155067e0888039027a0e3c04484d8833b044409e838f0e1e022434d85ed0d52150c2f285450d2604b404184d90066014433981498522075cb91412daae2044201cc039024f05444644039822259a438780890d4e17940938493178a21a401c84f31359049e08880890a0a576c207403982220e3c044869b0bda179434996992abe00cc20786732fd6567401c89d882230444c99411b9c7a386a088c11105865982088c69b0d261c54074811100d6015c06e899127bd0446044869b0d26649438a40e981d20ef42338b4e81d3002c04484f281a70c143a840899d96))))) (q (q (q (ReplayFast.packedGroup 6 0x89630b85b70cd906a630b82250b4e3c742da89da8277118c0d4813a848707946e241fb86b6531c9fc840b0bd2019c14e41a3a7f20dfcb9693ff30fd06865ac832082170e543d74087810e06ba072c05501ca13b40b840e580aa039408581fb0216090cc0a88310ffa052c2768ebf0016059c0d181a08487052cb098afb1d7e002c22e87c3155e2c1417086e516b507ee56186190c76584c276871d158a3afc0058aa914ee11d4567810104b2024c2598d8f2789068e170809303c63062085c4ed021605c655f816595ae002c0fd410b82ce13b40a8810b0126002c0b8814b06a20b940f181650cf6306455b4165960605943158afb28562a5a0b8caa9159a2b0c56782eb04b21b6415b89071a1a1f1c29e87fd15964cd4b088ac08217042c0d181710016088655f81fb800e2b8a0b8c17118f9068e5b58b7f0016001c5c3410b82ce024c0d1800b32f6042c0a582e503c60974c05410b959a2b3c0858ac88347059c561817182960b9417990dc82cf29dc53e80070263002c54440e580aa039427681671d7e002c0fd845b02622afc55586cd15c6052ca9686d316b504c675f800b03f6116c0b8814b302a20c441a87fd0f26068417087a90da604c20d0c39514ea024c1688dc103422ad20b8c50f118e29dc55492d115921b0c08082eb01260e5422d9411260a0b4c418882f106a0ddc3fe87a727321f143c982d102e20cc40d141fb95862abc53e8b751609059e58488c315ce5f94417881308b63afc0058c7703f604042398167105e1f145be8bbf10321ea20fdc00b1d7e5f9441887fd072a2da404986151b8210e40d08c6483471b2cc30896304f6064435284bb03f5068630c92cf0d96062c16e86871e1e11b4aa9418ba67e5e3cbe7416781262f2a085c59512c9039602a84ed0316146c0a8800b021603945714125801633e2085c10b1676002c59b86d3082a04941798b0308b6059cc608ab682cf4c145bb412582a2059a085c1510342189c09280e58016059c39882f30e5e264c23280e5093604340858bb70042007c37b97cf3022068a0b3d76101c10496005807f2ec2049416e82f302ce5f9441a87930261059e6528351172d0496967807f02a204940b397e5105e204c4ba8b2882cf0544b4590b521b2059c78941a18c0e054420a800b11860e540d0976101c20bcc63b822108b65f94418882f0ffa204c3e283b301262df45b498c10202245a110cb53173506860058242833f2124107418b8a6a13b40cf818b0016068459b995b190906860058ae331ea1144110418b833e14d4005818b13062cda0c5c00b0c4e06840c583511511068631386d331ea11441d0418b8016329422d8b790316325c27d8daf195d067e0058cf90016272429a83cb11860e542748831105e1ff440987c503421ad4bea819f0cf62a0ccbd8b693182242c08083be833f116c1668cb316fa13ec0cf9304834332a40d08b9b09f6059468a43cb80162cdc121cd35199619ec5df42218486088422e845b09f633621d0c395268213a41a3c14b15850b36a528e3b198665ec615422195ae116c110427d9716481a0dbcad1167a001c58340a79596097c567405580aa06f428d83a080ab12840de851b00aa1054a1c844307961124b09931b0882027c17b8151080e1ac413e84a9014e0e5c56c8ac515320ba40a5841b28dd029e20386b109520e5c9c18831068e0b34a8381b7100e18dc95b80a689532b545608a950c225082203cb35159d0f2e28d84f7087a0f2ca1c94c302a2101c37786e130fd110e0de851b00aa530ca84977509ee110c21e8599076e1c643639407147112860de842d09ed126e2328a5d01c1126629e81e5114101560de851b00aa0e860a883c121e100e601c83a080fb00e403e44838072225223bc03916a90fbe01c83ee87cb00e41f243bb80720eea23ac03930a5119e01c84c688b300e433c42a780720a9a21dc039135510be01c874481f700e407d442b80725f2a212c03930d5108601c8f06845b00e411640f7807203da20cc0392db5103e01c9714881b00e497d4401807257721ecc03911c90ef601c95e0869f00e4af1429d80722202076c03901d90a3601c98d6835f00e42ff4055837a146c20a84f7085a110c21e844107960a340a8846500aa0a745e080e5176e28cc0d7889915ea2bcc42e86f70c0a659214ec15108ca31bc45e87190b0e054414e834f0c0a189c9a48bc10d9e2ab214ec7190b0e541436883bd069d0a360de851b1186545a0d6c0390c3614340d683992e8218f43d983e52c2a272c2ae88dc835b00e430d850d035a18f44e587b2848f052c56041bd837a14d427f84fd048e2bdc5838b1526b620c44178835273220749ce828d16661bb49d392d505ee2a9456881e505b50a361a6891f29062a9496e8b3c848f00e40de853509fa13fc38f84f702a20a340f88401048e18ecc9e888307b20a5403e935b1d1220bc3098813053a2a22123c1f10802101c18093a7048e4d6c4bf934b0c0a226cad88acc880f07c420086bb08ba0d4c302963507b32b0417483d8880311745748b0515860e5ca0286b10dae0ba40a5825d083651d2146d50925ba025c14683d91d121814309860b06a627fc54143d995d62b044158a9486a712840d9428d9586538c54b424786a62bca117c25f160106f612381bd051a08bc29a84fb167a0f644c08af687b3) (ReplayFast.packedGroup 6 0x5c9c0d093dd03bd05fe518817f15d22c1453e8197259e3afc57f992d155d065e19f81b682ff28c412e800708b62bd45449405072e20c441a8197273a2ca40f792cf05ce06da02ad41b001e106c180830f04760bdc02a817f09fa530c1ee8353099628c4096886705ce29f40038a88825b2cc40038b0080ab0c043dc80372836003c183830f142e015400581670f1e138417293dc80ab506c18087b9142e00dc007825d060e0c3c38f823b05ee01543a68355025a64d49ee82df05da54240db412d89c212242479843025a0d3a1aac25d06a60bb40f7939d113a28ca1a9cb3915162a9457b8b3303c618241cb87ae85db0b9c5438a7b1b0a29f20efc2ed03bd015618087b9006e0c2c183830f0e3e530c9b892e100aa486416f808d084a429a176ca29164101563c784e100a9043ea6184df021e1f6458e8a9b15021eb458d42af852a157a0efca9b10ce2c6a02ad41b0dde1d34320863b00a905fe377841b061e1c7c27e83dd02a203ec0ef405580aa1f620adc00321e1043e59b8b1f001a1f6205acb93166d02562008be880ab114c0d1402f8c7600ba01cc9ff0dce0152017c73531a21a3c05a400f88360c2c1838301061e00e4005800f005e043c04a80f7023203a45664119834214da04ac7b9012a285c5668ac705be483420e8ac0812b506c04a8b77195a309ca7782ed0c261b9435e845d06ad0256373823b0129043e01c800b15a103a6265800c812b003438a87190d5e161c5688a910c564cba017c03906161b9c0468713001e0c0401b8587060e0c3c11d80e9005e23e4565800b012a37945f18be117b21aec1aa409590a2215c3ad8763012a2f8c5f0999717b102560d3809481d31b9c38f840c8137530c32087f8812b18c41e7400f80721b9c20d830b060e094c12889ff001e0156046950912f21c4c09e8a08801f106c01c89ff28160c3c183830b001e4b8412882530016025404d8c6f00a9026e129803908360c2c38c8a090dce1c54187870b00720c2c38c8587061e0c04183841b001e2b2c00582f7021e2aa412c82af080e2f8a04ac00b0b5e539c02aca7715922aa416f817e801f0944129863b0b565f4470a972701de280c2d7813d0036003c04d978f07d100e6567843915961bb4a61835304a2094c31d815b0e42106c185830706020c3c38f8095039a60042c285a7136603a44bc8119027a283c01c807900aa280204acaa905be025221cc15b060e0c042b492e11522069c14a919a87bb039429843558c4a4cba1a9c301060e0c2c0ad8acf159a1ac4302835527d221b20e6c1cd06a50d5611d8a910c0a0d54565862b0cb2161cc0081cd2b4a24fc55482b7012e47921aac68b31f1056e183830104760bdc0ad868f0dda2b2c5688a91259e1cd45648acd060a24a20efc307266e5f6c0aa415b959e0c3c180830708722b2ca618a91083608ec36c844315a24b3c5648acd0c56056c562845108ea2b1c55f83dd2c32659a0adcacd259e2b24a61941b09fa0d545608475158e5e3cc2281df0896275c89a815b241911d6afe800286ab5de45268355118111463209611016a4cdc3dc803709ba669c29b4443861e0c1c21c8acb08362b4432094c331a202d403c443986022a445678631034e0c2c183830f15a24b3c564979110ae1d8c1e7c305079d106e465830b060e0c04187841b289210e422182e71171110e228844308e7255c003894a88a3294c0038a0a888707940d38631079e1ec498a88fd11ee4b3cbc888e68873002c17488fc88370c0411d88bf2892219c4764407968a096437182ed147a2f621ecc51d0a3201521e7c31b06420bdc95c43cb80864f4a1dfc00d2a110ece9678a8287430394297438b85d24b5c0f186c905b24d2c3a140b58e9e0392043d4cb010e02d21c4d4a309da110444186cb126e5f6433a86392e060e2400e85c700d20262143c41d1c8109fe13f828686a7569449f431d829643b2175c08d0dd60b0ca82871309a22822002c0bf07c60012169c4c9099a2702166c6b127d90a0e0728525033a133426489c10cee03dc39084f7327a220c31c815106060c7c18e8a5d2b3e5b441418465011a0f3c6ce42398a320392101c1510ff506760f380e50a3203dc0ce87210f2a0034a1c835283cf03dc07285190a4a079c48887210f2a18ec9b994c30eaa06c4183863b0e3e13dc0a8807d101221fc1f441e781ca146407b873d03ce0bfc181922883cf1c84c9e84f683671804358858727d906c625682fc82af32b464a82b3159503de072851903ce530c39080f705ee0fac26a84d304960e8207bc1b301ca132c28c81e7298603dc58b81b1161103de37482031d3e03ec0ab87b50baa558438680f68407530c26a84d30606092cbbf88a30eb60bacafc41b38e420b4c072851903ce530c4e184cb0365079e16980e50996146439081e72a2a003417b81b283cf039426a84d30406092c1f5872105a60394265838b052a079c4618a8d16124eb4569420385a60394265851904060034a8a82f70e4206ca101c2cd05a6039426585250a32054439082eb07420bdc18182030732323c32595db0812646c01096bb08c9080e11c860503ce230c58482031d122e321d0c31d27820c7a175c2dd03fe025a169c0e50a32149426984d5138219dc387831f2eea0b34c9e8302859b1c8427b429d85ce2a32074c01f01d20f6213dc1a72359)) (q (ReplayFast.packedGroup 6 0x4d640e886f10c8660e42659443099a550421980730812102c07c85e90152248cad286950acd066e25b9413105e4da440e883930c6562a0ccd7b90e4d065e1ad94b280c30ba4030417f8a3a08e204ac095092e539a0a3c78f00162c8456381471669058e96e9999049a3174a1c800300f21bb415f82c126ce506417e415f8202409a0a3cac704e60be496e8a9a82530e0428c8948823304cc637811304c60a4a08bc1292212046408b81472381045e08b81292212057c81a895d1e962f4c0b097812195057e0b191c102be05a47a5415f825244240b191c101aa4fcc0af90ca82c704a48848119028f0c4c1848a50825304a40a890ca825304a48ea8173022e39bc0a38b4913aa5aec00c8683085d04a60b9812902a22d22094d1d902a2432c4c9812923a505162ba84032b7904a608b85110f9d048606984e08233045c4bb8c6f01e2035415a4117a3b2051408b9087008612bc08c80e481e303c4a6a4117a3b2045c8e9851b23b5045e0948121022e476404180e4825304a48ec4121822e44243e491d9024205168ea81298a32476a090d035022e442406491d9095e0ddcaed80e51f86011c8e7839113e5046e03881b506ba0c8c2b641198a3a476a08bd1db0a3a4762087c08d0831042e07195af04de6012077cc570e69037e3219359035e4d5c52a40d78dbe5daa024c66b0a6d00c626586eb0062201434a8baf0e32012433a844708921662024c0d7099600c438c81d90dd6201434a8baf059203944f3804881af132c0188719062e132c01886750a4603ba018c00b006102860a58aca8063005c27b84cb01ae16f401885ab0b7e269ca91805302a25d8422489e70b320284637847081af10dcca940a196a20514be6835e8063005c2358587006100ce371810a8063233446c874711cd005e06f80170062110405080330dd61c0c06680d70a1a14d2066c61b0c7a10ac3d94033802e00cc2209731019a223c02940cd819a005c01884410706028406a810f0a3a13ec08b97d90ce211da08bc5b3053208744a3813310d1043e066803301df0f2c4d340cd8066110406680df014206b429a80d7802e00c40bc80d50b7a16fccd840cd8c3611041c180330a5a21ec4988441006614b406f850c8067005c01885bf0b7a135438484cb01be11041c19731019a5c2c01988830f6618fc2869821033a0662066c0df002e00c42df85bd09aa033426584412712143446980471fd90156373800f1299005eb9886f301ae037c02a89a7006216cc49b86f32e62110406b80df00aa147400b80832e0608cc42a831510860b7c5c440558882014c29a80830882010438b804302524e241d2864d0a1e143442a847b00a9037e373863b129a003c44140d7806216cc49b80a10e06149c07d851906c101560b184c510e5014e0de85368063014c4d39937088217c401883db00b2016c02e99b280a764dc22085f100620f6c29b84d509a6014c02d99b280a764dc22080310a6e134c2f883db0c360f5406b89c703a65d541a1801d27ed00c6018871908820b2402940318882186c336863f326e08ecc8a880907065cc426584d509a6094c33b825100aa005c00a808333660f7c1a1803103362c2c16e88cb023623844808cb107e1015626984d5326e186c33681d90e1a66cc1ef86770586005c00a876b2e35014ec9b861b0cda014cb988719037a076402e8017002a66cc16183df16c20d0a029c3172889012638c83170a6d00e6246848b08c2118c24486a3099e1bac268870500a2132c23d83e1081217a42fe839925122494277925d23b2493c92090a51352155c0658955005a1fdc01c81b500a60474090906323de0b14be2403989a2133c02080cd0b5e3e0c06794ba805f13f41ee400f801e0c2c1838301061e015401c8a31005e16b42558049021e5d1c06f92df01de530c376971d00465c12087c03900aa00bc18780490f1e12ac03c87d8821718c40d39316809300e4017878f00aa12ac2d683011462003c1858307061e0bdc01b87b90092043c9ee810b01be076c2e592cf055d042e0e6800281bf600413d812c809301541808037022e1ee40248039005e12ac2d68a31001e0c2c18380df2e8e570445a828b0f3625ec1e183c903a6600448c8563025a069c8a391ab10ca4692024c039005e1e3c02a84ab0b5a0c04007830f24da55ac3a580df2e8e012401b87b905164ba43cd858324d604b2024c07924d900be0078301007228c40f2805508360c1c187823b05ee0124488894104aa18ec01781b703ce046409e975f09ba0894a5097d70b8a04b4085821a8233106c180803900aa01244a0891104aa0c3c183802f036e079c059404980aa00e40f886e5001e097420d830706020c3c17b83dd01ca13fc29b8049005e53a40db4049ae8e037c518825d047600dc3dc844f0f364cdcc0081b7025a14f443382e714f6012453e403980aa003c20d830b060e0c0418782f7007205fc072811882ff002c26a800d09a627045888a8716062ce4173983e80730154007841b06160c1c180830f05ee05fc16b92bf00720a2a0bfc00b0dce068438a87192a121b1c2c382df27ba278a01cc00b04ba08ec129825113fe00e416f81ef0fc24e743d3889d031e05fc59594b5150505fe9e48a8b0f3a2aea02ac00f08360c2c1838301061e08ec17b941b00aa094c128961302fe002c01c85af05be) (q (ReplayFast.packedGroup 6 0x45484b803b1d3204f408681072dc603ec90b82670042006407084911446146409496d32d4612ac90d836f24061bcc20780c1005a224c8f240c9a4323a6424880fa818303040648f60822b045490c41c18a4e485a08ac11501e20a9a08ac2a718de412c86e8b99146e035408a4091a3ca0704048916a854f31bc10789fd15b50a2e96784f88193032405d9217241a5a947e74091a3ca06ec0e4919b0122486a131c263052107ce2ac853883130c9cba183c52e0e15e40c4832d035d050603e83fb03e504860a08521024106562ca819511610a1e29480e48507000ca8b427baf4a0044496425baae25a24029423995a62c240a58abd04b60b8411c8891279209ce5a0826f80161e52125c4ed21d908e69b492bb30326462119d94d275220ea114c4fb03da128a113c0ef00226342112d5712d120392053c0a7159907ee37793731d7e000a06fc6410e3e1bc4280835b0012248c9fc80df03f50876cad8aa884370404804420d92e61f52100c19b0a6d07f605486750a6e094c128804083db13ec004c35b001107a635885d083cf003c339417f801e4e9a008c01102fd077e008823883b300441ee40538022014a0dec011074106b600883d8805f004401741a980220a0a0d0c01105d5067e00881a8833b0044169419b80220672072c01101c903de00880f6829f0044113413780220eaa084c0110b5d03e600885b681a3004421940a98022269a041c011134901ce00888d080bb004433b405b802227fa02cc01113cd015e00889e0808f00444e9404580224d4a021c0110495010600889c6805700444e04025802201ca00ac0110b31004e312858f03fa58a432b40118082011c08480110816234c00881090151004600980110a0e004c0a3944911da005401588d2802b00440098109002a011c02088610c8e04dc1cd800b009d00560098147004a5124476802b11a6191c00a402b8022238402288f30212011c39540258022004c2834015802a004c0088109026e13d200ac0110026011447988e102121fcc00681de80270044084804500b2015c02d805d002623cc45688e1120251240d088ed11a6029446540138026234c46c804511e6189c00888e1002a63cc46640158022238402288f3021234cc47e804700825cc43b788f711da163c4c5401380221cf41f0850c8023011402c8057008e010c02d805d002223cc0098901002a234c01284a5029e23649ad934b115263d400588f6804b21540088083002a234c0848047008228347f64015802204240ec4013808a23cc008810900b2015c02d805d289213f40d685e1034223b447b88d30b1e0342008c02b021200444e787f28023512402288f3028e23b446588d90c4a052c22d8011037a50141cb890f1171004608480130022005402080250796234c25782868057042402280470026004400a804101f2013c01283cb00563fb44f740f980b2004c08380f900b2015c02d805d33622b6a0a7c8fd0c0a016402b805b00ba13f427d89012692234a093c19f13bd042642a810900b2015c0be8109008e010c291852b0a5212940a7410980b2015c009801103360424093419b83360bcc46588b902aa23f20cdc05700220264070415582960e2a0a7c1df11c103e602c805702f902a602380411fd90116054805900ae016c02e8901008a22e417895731122080446540a98152053c07c805900ae05f403c40a98c7601149e182f70152106c45f88cb2dd6079412e834111cd053e07c9449008e004c00884fd09fe053c47688e111a6232c1a6814b21c503e607c9613008e0104964931b0c7602a420d888303cd03e6a4783cb2eea51243268047008223840a388ed11ee12dc92588d3033603e20a6c63b035d049e04c8464808b086c47e8ebf024e011448481e9122624bc486944905c20adc4ac8926808b3afc02b80110132232c172805b00b20b2c009814d02120114020804302aa1eac0f68315043a0834239421d85f222fa0f6c04500860a8447441559d7e015c0088099002a016c0f68013029a016408486190e3a01740aa8303289218ec4b685c705fa06bca4092cf07e60c241e6412780b2015c009801100b602a4126863f013205340f48127137a22bc0058ebf137204241658969056e11942b9903c83d324ec499800b03d1049e054812714e2002c53680071441049e093821b801623f2093c12705ee086c75f88f708f2231210dc9bd32b629a20f4c91332b624ba0f3d44911a623b445f88b9119a2384317853d03c218545b141df808e010c50841d989f60caa0dec50111a506b6023804309fa5d4a0d0c4ff0655065e11f8116826f011c02083250a09049e0228041317d03e6479938911990346023804124a23fac1f1925e815318eca24804100b6093418081e8807365e459c40098de2190c9ac9543307207441c78009099a02a42198073259210240688776801300e4ca581372a865d94321954326b2074401c994b026e1c2407c800914ce025207cc4090bf2109201cd543071e4d640e886f10c8660e407c976500e6065c3878051091a1aac351869507c211ec01c843100120364a53812725ee13bc14882a710b103e624686950c860684204951f0bd203e20d0cced0d2a550c06f96450cca03e6a1784da81bf1a8c34a954326b2190cc0889730732187c20981af0452037a01cc6950072102a054d543071e) (ReplayFast.packedGroup 6 0x313c008978c81573dac0b490548043008418780ab00c60fac91440b185fe2bb2010c30f01560c5c18a811900c607340bc827712a61d4c9d395152636313c978869f0526041c01080a786ca02c429381b703e2029c13e40b1946206dc0f88b91014f0ba405340ab862e0c5403181cd011a0c3c00885210e6e02ac05880c901820edc0db829517210326008802c81830fac91240b1862a023400887370a420c5c08c8063039a02c451880a92a1a2a5c5538a9f154a2a8435d83d1067102c61db8a3081570c5400881792b425d3434440918eba2bb2031c315004a05e402180c104920c5c18a80ab0122032411d80cf01620b941788c890126018a067c43d0c3e0cf41ea83d701025be2058c295151502460608249062e0c540bc80ab01920c3c1268043047600442939437016e0244067827f1b0e3a9c31380b100bf017c54540cf8b721c62064c0c1049205e418a8317259e02aa060c179062a02e499b9569018200440a8810d0d7d03060bc80bd862a02e408693372ad21a2205cc2df016f0c5401240ab92f2041c00f968104c5024604882e905ca2ee2048cb7705e23312034c721008b0b7c17a802480770cfc53b402dabb643b41d8899b005a62b400c95d0805b033c016830d133604e41848a4518de00ec5e98091017201a4060852309f613fc20280b708fe5a2414880bd0606075c05580452e3e0ebc56c40c1805a033c4cd813906120c345228bd30a5a034405e81d705225a2205ec0690e3226fc37b807e817302440678139061e0c245e9830d0a4214acb44829101722cb4509893c81730e3c0eb89f881230c2404886970d3e0ef205bd20502c23dca048cd9502c23a42016c02d244901d60a58a76805b266c1d88f8302c200b403a8285048101d60b0802d258e42941898a6e80d33df40b0920e80773c040b09092804b009401480c1222d00a60128e99029e3f3c05f80b9017a48347b091c12432148c90b807d0cc60502012c12900d200949ee802923ca143c18b811724260324258814f1f9e045484b802d2096038c213830d1ec247f403a82111bce0852014c02d00d20324c428129242612c4012920d06ee045484b904b01c60474014803b0562024405b8766819301a490981292432143c08a9097005a412c071811d01f611ec23f92090216040c1338003023647940648718823704a4034802527ba143c08a9097005a412c071811d0216040c1339219000603ec23d830d1229042e0349213022a425c07d847f241211ec012920d24320ddc016904b023a00a401d8e990f024dfc08d91e5021606ec0e281c922d6466c8e0921b030615e43ed814503e6170c10c81ae8237045484b803b005a412c014811d00d2484c012920d06ee1e049bf80fb08fe482423d812927ba0c5c08b81c703720b0207dc0692426045484b802d2096038c07d80b70ef903ee08a9097005a412c08e80e300d2484c094850f004a48341bb92190206099c00186f31256130a05bc7850429009690c802d024e04a42878189038204d4904837f00d2484c08a9097005a412c071811d00763a6406e83b5089a0e9405b847b096a179c1ae975d07fe480c1918639023615b419b80250fce04fc3c191e50206072413393b50906486a05bc1290a1e04d490483b501ba07040349213022a425c016904b01c6047401d80fb016e64948f281c503924704335921a826b0624094850f00d2484c08a9097005a412c071811d00760db423f9219038202dc0ef80dd02ba480c11e83a5082204d43f58267104a000c37984c2847b03749b3844c83bf00b409341c1882a01a4909802d20966214236921707860a2c3274189829e3f3c0349213022a425c016904b07c207040c489f3241102de014954f0de602da0e0c06924260db4904818987ea48620aec38502b9053e0a890dd2bb6053c7b0415d836a024409f8024829f00b40ae904a825300b490c8129028e00445cc97210d1104a601689df03be051a07dc069242600b41bb837306f60db4906920324364824093814f23ca045484b8e99054a06248cd406980d203ec01689df0022486207dc1c100d1032615282be816f00a49bf80030f025c32034c069242d00161b5800480d3486409484f3011a1b14001402d805a01a490680dd054d01a6064802d022a425c0a890dd055e02dc06d80cf01aa045c7e78f61004e0ad4909812306ee0b141f083e32412179c90180690f0e1e2c3b9877b049e5b1c11e8ede80d303240a890dd055e02dc01680db022e033c7e780d51ec2009c15a921306ee0b141f0806b07c648241ae8023022a425c03480e7042a03ec76f952b040e06ac8cd40fb805a0abc06a8f610192054486e80b701b6045c0678fcf004e0ad49098377058a0f841f192090bce480c1d4806b06ba0c8c90c87790fd20a7c07d84b1028d0b1608a909701ce560c3bc87892eae5afc0e381b924120b0690d82bfa5d6466a15ac0c9005a485c2938ab0854f0a9c90b42afa42e00b4153c85b2431043e29494188193486401680fb0192482424e802d02723a64087810c81930454064834910060a9a07dc51d242d03861d284f0805b03ec9099219222e045484b803b01c25fb48f282af0a1e077c29b89e511e20f1c901802d06e65d3425d8116855f0384b42808d054f485c094c8e309e5038607d80e1242e264c90b80e527ba051a07dd219222e)))) (q (q (ReplayFast.packedGroup 6 0x1f64334866301d60a32068c01100f10336020831e81030544005800300225a24a4085210a46007c08b8b9924ba0c4c065899b2bb655a4b7c82890c420e2400e808107aa5c0c509893d130a439c87985a521a50326936822509da05445cf40bd817a00441128202817b05445d04059815200c416482c7017a0164b7f80b8817b0b2402c81fc8173039429b40b7873213c2029c0cd2ff1012e595853b00962bdc31b8b6280972cac5838b3d04f65294572403380822cf400f8053033a2c5436b84af2c2a2ccc1598af7009604f405b801100660c1c05940b78a66060427b4033803e014c0ce8033168209345528041167a2c5436b850d0096050c04782dd255a2b42019c01f00a658545998617033a09345528a8b03c208ec31d800f0cda4b7ca73931b0b0e5bfc019801107a102c60bc817b003e03e433a40ad95ee3afc5748aad31822b02039c151068e43b2034c3a52c06016c0b9806900b605cc1114069af42108a02dc05b02a2024c03a90ec80b70e942a0913c80ab2d9c91f83692499012613a8a8c808f22449b4966a802b01542d5858725ba002c00a8047154a2ccc1e0990e808f00543fa93c2802b005402a805b25ba002c5488ad11592184402386b92c4d005600a80a90c761b9c020800b00922b4455f861b0ce6037460a950500d1015631d80411c3e005405493c3061a010433a8719095a5b5ca0d8076809301240f293c305ee016c005825d00aa2b941a08adc80ab005405493c306120bdc373863b25ba0104005861b1c3e19cc78598fb01ba30545e99505166a2c1c5998abb034e0b840af4049a7860bdc96e800b166a2a92023c5870b564dd200ac00b0dce4dcc00a80b701624f0c17b805b25ba0104056858700920c840238719095a034a024c00b25ba016c9e182f7016e0ac4161807304ba07bc3ef939d0f8a22740c780550d5e1aec02440558a8e015205bc04100160b740ff82de816300549e182f700b64b74020800b05920c8416e80ad00820b24190800b0dce161c53c40ad815a2a5c57f8ac3160e079435c846e815b02b45958ae515a22a9494698cf1c6502b635d80ad15ba2a745648611048502b635d83670c162a4c1218abe802b010431d861b0ce6111470f85bd002a0c84373801726e61ecc005850503420bd2039c00b00d22b4202acaa914ea2aec12e814880931b9c5958abb15a2105c545404180aa007c129825100e601044e78048807b002c01e40abac2607ea04dc6ef0135012e025819e814f002425140918a4a0a1a033d54326b207441ad80090c86104c11581ab0de24fe403396b8811f0c6400f831a81171fbc134407d85c205b2031c12b0115012600f807304a609440208063140d010602080e500921c62039c2c3062200a2031c253001606840318311019d018e00f825104a6042438c866b0062002c279956b028d00a600580ce8043186c1ea401f803e04e401095328047311c0038c26803f008c126801f00420c5406d830f02fa4d9c031807d00e61bccc0893130c8a00a474f8467015501f618a92cf00165d8a039c31500fa01cc067406381b6008460a80230492007c18a8317061e1c640818063259e01f613f80b680c716ec4bc80fa8047007c0118021062a036c18b830f011e4b3c005817d26ce536c60a8133022a02343c7807d3022040c0318ab9145a1eaa03ec00b062a4b3c0108317061e63442dd80d11572040c34886190e3a198403e800317923dac25c91f503f245ba047c01f062e0c3c8f48315004a0b7c00f8315062e0c3c0e68119021501ce18a8317161601cc421401f862a036c18b830f011e007c0488025014e03c4a6a8019015a46448698fc9059e084c54840a7861e0c5c047801f01222f0c8464091a5be4e9c1f5401f862a00941248315062e0c3c00f829312f21a7ccbd998d017a02c200fc08f00460c5c048827122c2072c99d9191003e0aa4a6a908c8123029c39e8090814f008455e943925ba000a047c317062a023c01080a728724b7496a869f0526000a053c08f016e008c1368317062a029c15180b92e4205a478240bd85f60a745a040b9862e0c5401180b704da0244047824912f2029c15180b9059e41ba05cd97b01630a5456840a7aace0464a15809195520bec55e408f8046023c13680b6811f0a8c18a8317061e024417c8435274e2a3c96f808e81230c5418b830f15520734047c119145d008e011802101b625da011c30f00464152031d2cf00160a3c07d40239fee0c5c32e4021804600440bc80210179008e011800b004202e2011d26d061e149c0488023011e4c6c0bc8021021a018c18a8317061e0bfc06881031571023e2938179004204340318315062e033c99b97db0191008e0108023011e63a4a6a408f861e254c0e980632b4a149c2538115011d008e03195a5062e0c3cab380232aca09dc058402382f200840868315062e008c96785ba8047046c011956700c6569418a830f011e09dc9d3931b014d023e04885270042018c18a8317061e023a08dc0212675045618a8735077100f6967803c81230c54012809102f200840868063062a0c3c17f82df266e5f6c3ee410b95c24262048c06301b6076c187931b04a9023e014808f0122040e8f492230dee48aa07dc0d11571038e0a88b9881a309ac4d840cf85be0092064c151037e0ee40ed8025108228d437b84548183) (q (ReplayFast.packedGroup 6 0xccb89406da59e0bcca408225002213b4365861d03165fbc04e86be807b2b340038b02806f01bc59e8a892ae6224495d8b3d15120bc4567807f197100d639387290cfa19fc2e9803505b100aeb9e806f0006087435b86d304b20d140fa4003800609ba011c01100d1000e01180790005008e001806f0016008c04682f31d7e65eca9896030122178c00880c118d6530ca1c800f02a200f4015876d0296020c1a380a128b22a42015c39529d624f405a97e3106220d43fe939d109e32f46518dc116ed008e001806f0016021401b800f060205440348011298601b4048802b00060e9401b8069002201b401193710c461bbc04894c302a2003c042800b0e3a1cbc18480e5099202545308089073e020c541876d06a232f2036c00f0c3218ec11395c906120392015d2cf01061704036876d32f9008e00183a5006e01a400894c3044a0544037800b0056039400689411222008c04f841f09d500ae0018069074a01bc00581790a4e00a41849569259e00ac2e098a8806f000c005895300d20044a1c931b006e03240728561063d0216042895300060e94005806902a20044112842928724c6c04c8037803e1ee401b84dd01c902662a593a700224c6c2e08091055902162a5800300de002c007815100d2004411294c301320214ca780910b82271432a80d11599026600183a500d20044a61822502a2152c037800b01564dc404885c1013203940ea84af127a034448d8ca28133178c00585c1000601a400883a500de05e42938029061262a494484a729aa0064b7d802a810b000c034801129860544005800f0a9601bc04280e500520c2411385c128a90216a6186d90a9612bc292800d122206c4b9180d102ad01e6070806880db32846218d1b01662ff2001c06d010a01e40b8809900de1b64001933709da0b74a40807302a2020c61282b704b237ec68640038132002c00194c315962aa429e806f0db20adc12c8ac31592638c686409980de002c003807309da0262059c2e107ed01e6179997b2bfa0ecc03c8c82810b002c67c8ad301ba01b4569808532f6002c04cc14b0505021603780071a4501b6042806d1916033c04c80b3198d033e07f8238813301bc65d823905e632a48de845b0db20262036cabf0a9601bc00595fd00da033c00194c328522b2a067d5fd0a9601b40379337294613b416e868f02a24b5454890ed127a29dc3b28aa8810b0214067816501a6037627680db82a20c72069d5fd0a9601bc0058003298617040a880d10b2a052c87940d1a98624f40038d250b1643ba067c54b02ca01b600e863b115e1864337838d1d7e002c38e8b9d0006530c077931b0b8e0544184806d0776061a042c08501673afc11c4085824a002c4e4800b04720234179873b0f1e01bc00380848133165435993fd0afe21ac442825703222044c148296810b052c11c86030b2a1acc29d8a1f1736078c172825d0db249e43f087df0fc6366c42388790f2246fc2a886fb2c42117c1b9819103260ac415d821f0ada03f40ba406f80de002cafe807f02a20214276815a810b01bcafe800b00fe2ae4a408073020204c45678905165101be042806f0016321c0058395194a01fcbf288310ffa0264cbd8b791b8232fa04cc00b194a01a403f815100222ae41128098810b01bc00584f100d2321a037c00b00de65ec30e86cb290213c455c8011044a033c04280b315ad0216005997b15724b3c16e81e30d961874005883b06a202143f086230476207c20a8651115e2cda067c06f32f6520427882250022002c55c86cb0c3a2e5c059c14b03160266080900480df059c0f180b308b6002c0378ab913f608cc675406f80de0262059c00b16090266179802480df002c43b806f05ca2e5a037c2e500162e1c0379814806718fc019408382962b2203cc2e50049017627d835b03da626425295d70379014e63788288097017436984ed266e520416e805b00e6012c0a8947f048e092a025c15109da00b4a40871d0e7a10b41cc895100a6012c198855d2ea222dc1fc8acd10662c4202ec05d02a201fc55c90ed044a086c582405d8006054403f90f080b72b2455a8b2908d22bfa014c13f0051012e27d80f2806707ac22c822d046900a6189802905960544a6d804b062600cc99b956880970c4c06740338626007c0058205059664fca6d81cf03ba4cdc08680250066012c32a88d480974b3c087844f0e6e00ac34796ce80676344087805c8057007c0b988d50b82195451a810f00b60d8a010c12d1595007612682510082007c01980d300420c1c188801d009601e40ce802b027a5954ad08107221a58ac150402b803a00cc068401d84a600cc0698a6b2e9a007c444825329925f6c04c839d0c3600ac019801f01a6007402080790a3e06741ea8dbb2c2a21ec498850c80571c7c0a6402181a600cc128801f016604f40158083070e0e3c2f880db00425f6a06dc0d3003e00cc05996e31099034e00f8041009601e4019853708825d8411140d1803e61ea025d26d0067012c019801f008203441b0404b803e0104068974d0ff600ce019801f2ae203940a3804101a21f6400f804101a2034c4c98f8521e2056489f40339d7e13cc1268041003e03940ce852503362c545528a8b00660784595860f0095034e00f96e301ca061400f96e301ca034c020878e81a7007c02080d12dc6) (ReplayFast.packedGroup 6 0x584c044845d002218ec03d80950602007c0418883109e121c03740539582021457486bb07fa014c57c92dd002a1b9c54a8af30332665c16e82e311322ab49cc82c3077e54246b9858700ca379404d8af080a70f4c04240398602192400d403595d21b7cc5d88a30eb655cc53e4033a60600d2017c85d2732193432387a50a02037c56580138daa004a010c04f02c5007e00780108037004407a8754802300440179437274e09dc38f824d00aa0a04029852300665c4c52d82310036595a008c02f286e00443249793274e254c13b803900420ff41cb8029003e01a401ec03d166d01a600680370a6e105421f4055805e19249d3827700d601c405787c080a700bc3249793274e19cc17e867503a208c2021c043063d00be01793c30052014c518402f805e4e9c4a9827715422cbc57989a11621014e9d392df2636004413b92f1013900be4a9800d02a200bc0ec80e50762254c0068053017200be00f802e80a7254c006815112a64e9cbae80d904ee08dc02a85230022143c029926721da429450880691bb900e60348afa805f4e9c4a98277007200bc0cb8a7e805f09dc4a993a700721ffc0178277274e027c29e83050c0a045c11f8b6314f5027e5658a8502aa01e201cca9115322a7c45d80a5152900be01c8116800f001c017409d803a0e9a02ec4b7006d012e025805c81330004936405f852a017a022c63b03cd000e0018044812b000c1e0405f8006017a01cc0030071024e00182de8117000c39f408980062c52042c00315ed020e0018aa48103000c59e407f80062c1a03dc00315a101e60018b3280eb000c59c407380062aea037c00315c901b60018a8a80b7000c595404d8dbe5652024c00316122af40248b40804f000c27b4007809a31ac2f184fd2986506cb0986ef0e3e007c0bc8309061a4fe40d1802700b601bc253957b065e0a4c003806d004901be00184fd2836530c02686ef02f24fe414c8c6b03460eb41ef817b2e125352036c00302a231c417783c10ed9016e38d871928da5352026c3090a4e14ac377871f004e038a003c0071572016c026806d28363072036c003000e30a403686130d2101b6001800700da25fc614406d800e307a02dcab90982000c55c805b263230a202dc00315721b4ca5c83e6809b2dc46154029806e000c014804d160e2c0c302805b18d6506ca1d86230c822ba454b8b010b1e2b0c1cb849880b7000c0268afb00522c0c58386050d62016c27f963d15d1016e0018afb160e530c117404d822e00a402681f1007a01a4a1d941b29861ad402d802107fa28c430295eb12be2264104985880d3000c28784fd2afa2c446c28b14809b12cc08b8029009a530c02d803d24a6008202dc003287200e2026c029002212cc23d803d001a499a014c003036e18ec4419613009a00a457d942715ad00a602680290c76220cb09801100b6534456c405b89661b5c933851f0cea06cc3394029809a18ec4419613298600840f88029092a521c2c388990cea4e64a1c84371462247c1fe404d8c76220cb09802d96262c1457186bb284900a61108ad68033000c7a3400182a20002002d57315190006001800109fa13ec0d6847b0a1e43b40168fe9214a0a240738019005214840029267009a23fc4678ddd2b0e24d2014c00308f606b400090a521da039c0168fe90a1e44f405d967b023e3042002d0ed01ce3b2423d850f0a46148406a925d24ce02fc1bb821502465a1c3c5944d000a06d4927849d004e62540bc837c804f000c12d95d1011a03b200cc003035a43b4073802d05120ec44cd8f830a4614840138161018a4974933801f004a0ddc0918117289a071452e91ee8003000c0d680530266007c08b8523093e124c23d850f02f60064a9186f30052497438c80cb026e499c8f7802d06ea00040e2812f05120ca200cc003035a014c27e85230266127c27d811324ba0064c56924f1fd20f8c03d404b84524d641ad84fb027500aeaf5889910ba201c302841d2c6a221c69b40238c26078c3d1862509c654d2001c0030055002e29d83a2800f2ae40038aae8007002c025807500de000c036802300b602f404080c880b7116c36998c113ea20bc9a58813115263d402d8cbc8047012c0a88ad7068e008c878405b820263044ba8c848017012c03a800300de1b4c034800b00da1c8430c9377003a19d478e8587015a016c039845b0e8e1214c474073955e2b0c4da8a96809701d4001800b009501a6001806f00e601fc034842d08823254ac38ca280d301bc039807f00d22b5c64284372b0e31ea034c09100d101ce03f841500ea01b42be862700de020c0398a8316de36cc03c8335085a2daa041c627082a307c61280791b6610b419a8c1a80e701b403a800b082a01cc357862700de065402d407f8122036a03cc6d308b61654cb2886f10da022c9a1935b183901ce048807500e65a142c09689076101ce039852b0122528cbb0987a80e701b4a51986f01226254039407581fe580c03c80e52ad205cc0368003003e3afc179815101120214044806f00fe024c03a8083131a24f2049d7e5106220d43fe8793012a024c168846d02d5025654197d5150d01fe04a807f01110256541808303ed02263668024810b2c0c5618b7314f901fe22d891b286624f203cd6030a4e03fc17980790386083a03cd7a12dc62b6a019c3ef283e))) (q (ReplayFast.packedGroup 6 0x2c00b800306e2000c002800b002e189c1bc83590015000e00295230005001600280028013025c0124005801a0014569800d000a01440054005800a0024a618015009e0102004c005002a002c004941b00a6004c0198ace80270024a0d80530016004c0198aca80270014004942b2836014c033800b0d62051c00e81170db2004c00d86ef32de00ec0d382f7003a013438f808d04ba05240cc805b05ba011402184210e020e3486091af02c205bc79f401b801600cc54840138c5e14f4358861129e20e4ca0a8899112e21c425e84bf0ffa201c4238a15256a588c9e780c3007e082cc8b4009800a051c005800900a600e4009801b0c2253c41c98b8311322b1458782791531006e0298039009a006c17b80130db2007408b871f0016008c56288db11be2c3c56c8a9904ba18bc0258065034e021c2c395bd31f615bc7dd939b234e214405182b905760d2c13293fa8047002c358804d003a12dc0118adf15260ccc48f8add273201244458b810085008e00586b105ee013400e80650b0e0a6c4458885273221f456582651509004e00a800b159e2c4c5988aa3123e214494982e91c6500260028015003a002c02a802d000a007402a800b0d621b640048b0f15962b7c12e8b7b285900260058005003a015402681470012161c2c5804300922b245418add05aa2c32004c01d00aa002c00481e915b1002636c800b0d62007408b8611285a0b3444c8897113612f425b84bf2732211c3b088db11be3794c8b80c70196145a002c009000a00dc00986d90016051c011805d16da002c01b86b1112e211c2c9858f159609745bd4023806e002c3588605158a2c3c12e82e92be2226444b802314fd004e00480310016001401b86b1028e1814af5801305562b12009c0370db2225c423881d00161ac402e811116f50026018800b000a00dc35881472bd6225c448884726d2004ca0280530eae1e94004847d0016181454f80611595004e01886ef0016001401b86b1011a051c22b843b04c2004c320959b06020024a48805306920cea009c08d0062115c21d800b000a00dc35895eb1132051c009800b0d62014c01c818d00562a7a009c85d273200dc00586050c8e14043d28057005e004c0308a9e80630014006800b006e1ac430282ab15a5001601883bf001a2b4c58b800b008e0012018c00b0c0a018c034941b006101a6031800d15a5018e3758147001618140319509283635cc25780530b0e175a031c00b001a014612e814b000a0ba44489369257653ea006c00d001653fc561400d80be0fb4005c00d0015008600e805100c500263268008800300840004017802e0002033d73b000101160228000807b00f40004015802a000200ec01d0001019670f800080c7220c000405b929e000202cd613000101563d9800080a318f4000404d8c760002025c61b0001012630b8000808719bc000400b8116002a003c007002100f631d888280670e5c174814b00665dc2000cb0300022ceca7f8074800300f402480530c8e01d400086bb25ba5e4c550941b05ee010c5668b110332519447d82dd02e607fc55b404980ea1aec1f0803915422b3417481988003051c01e804b156e040403a8acd05d2012458884cb0002076449e817300f9012ea918b1100ea2b341748049950e01d435d85cd307e2cec17b8010801314040044043860e010602f80248063014c4bf8ac28017002c13940218062005c01480208063005c00c802915ce49b4a138001162d006635886d32c8249b4a5c800115f5005e00b86f30a1e193400a801d0152045c07b913d018e01648f781c500c604acab98177113222443cb87990ffa49cc3eb87bd057a0914133936500922b9c00c996880432cfc0108b131a662c12010c031167e026404881a901622ca4305932926922244029927300964e3c5984019882a10dc9598052801f014cb088aca801b002c139807b001a0bdc06b400d801a020c00782c300e601ec005827301261b7c3ba400d801e0b0c039800d0e0e1c3403d806d0126002c13982fb3282105c03a8b4700b5003e03d800b04e6003404782dd00a2003c036994100ea010406684ad00ed003e03d808f05ba00340078083001609cc17d84d509a6010c0909228801f0974005804d04e50036006800b04e60bec03d400d801609cc006808900f609740a9400d801609cc00680790c5a1b6ca85807300fe09643a0800b04e61b6c29e883f11490036005827300fe01ec17d845b0dd2003438886c700b614eca86807304b2002c13986df0e320ac43578df50f9a22940d2932310a601d2006d50d00e601ec2d4805b001609cc17d821700d9002e005807b0106025442787e326966554b35805328360222004c50f014e0d6c004806708c6129408980b707325354106400b80160c04008400b801650ac044400b80f6002c03992dd01021b5c35b875e8017051c005807508f6003404a81512a120174873400b802a0154005808300420192005c06901121b9403d825d08ba01540328505028e1c7c00a8081096e003c02d853b0d66002c43a806f1042186ca6f848106920f92007c617001e05fcc64400f80f60be4103805500ca01a4282808900f20064318806b001e4b7c8d1406b8f664c040378587282627a4c5c406980f6019428080530dde253417b99990106079408282da80cb054404a90f080ab) (q (ReplayFast.packedGroup 2 0x140018011001a001c0058201061200043028037004a1ac41748ac52c7a097c007400d80020014001801f01d200a2000c0050006007c01e800b0002001400180590022002c0cd83090081000e0058003006e003447a8005002a008400940158016014cac38034802700140058027003100363ca8003800a) (ReplayFast.packedGroup 1 0xa000c38f8011001a0004048805f004a0c240a881d907621d341dd4001800a000c008800d000e002c00082010612003c1df8008801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36637 : (runProg 6 (evenMask 217) (s36637,get4 s36637 0) p36637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h45 h46 h47 h64 h78 h79 h86 h91 h93 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s36637 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,Z7063,(R u1 Z4 1)⟩,⟨Z1100,(R Z4565 u106 106),Z7746,Z1100⟩,⟨Z2018,(R Z5275 u106 106),Z2018,Z2018⟩,⟨Z2753,(R (R Z6289 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z208 65),Z3854,Z7217,(R u65 Z208 65)⟩,⟨Z1320,(R (R (R Z4914 u15 15) u79 79) u86 86),Z1320,Z1320⟩,⟨(R Z2210 u47 47),(R Z5525 u93 93),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2920 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4118 u15 15) u79 79),(R (R Z7422 u64 64) u128 128),(R u14 Z459 14)⟩,⟨(R u96 Z1588 96),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2444,(R Z5715 u106 106),Z2444,Z2444⟩,⟨(R Z3078 u64 64),(R Z6760 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4294,(R (R Z7566 u64 64) u128 128),(R u1 Z817 1)⟩,⟨(R u68 Z1853 68),(R Z5129 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2661,Z5974,Z2661,Z2661⟩,⟨Z3417,(R Z6879 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R Z7091 u46 46),(R u65 Z32 65)⟩,⟨Z1161,(R Z4588 u106 106),(R Z7787 u46 46),Z1161⟩,⟨Z2044,(R Z5331 u93 93),Z2044,Z2044⟩,⟨(R u117 Z2787 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z281,Z3881,(R (R Z7282 u64 64) u128 128),Z281⟩,⟨(R u27 Z1346 27),(R (R Z4933 u15 15) u79 79),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2234,(R (R Z5545 u93 93) u106 106),Z2234,Z2234⟩,⟨(R u121 Z2939 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4165 u86 86),(R (R Z7460 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5040 u15 15) u79 79),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2487,(R Z5777 u106 106),Z2487,Z2487⟩,⟨Z3158,Z6787,Z3158,Z3158⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4382 u93 93) u106 106),Z7603,(R Z915 u86 86)⟩,⟨(R u117 Z1913 117),(R Z5161 u86 86),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2690,Z6054,Z2690,Z2690⟩,⟨Z3527,Z6934,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R (R Z7127 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1195,Z4683,(R (R (R Z7814 u46 46) u64 64) u128 128),Z1195⟩,⟨Z2070,(R Z5375 u106 106),Z2070,Z2070⟩,⟨(R u117 Z2843 117),Z6414,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4057 u15 15) u79 79),(R (R Z7331 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u96 Z1432 96),(R (R (R Z4968 u15 15) u79 79) u93 93),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2264,(R Z5575 u93 93),Z2264,Z2264⟩,⟨(R u57 Z2955 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4198 u93 93),(R (R Z7488 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1761,(R (R Z5056 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5807,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6820,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4418 u93 93),(R (R Z7651 u64 64) u128 128),(R u4 Z984 4)⟩,⟨Z1959,(R Z5192 u86 86),Z1959,Z1959⟩,⟨Z2713,Z6142,Z2713,Z2713⟩,⟨Z3563,Z6980,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3803,(R (R Z7167 u46 46) u47 47),(R u68 Z165 68)⟩,⟨(R u121 Z1270 121),Z4717,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z5405,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2892,Z6466,Z2892,Z2892⟩⟩,⟨⟨Z384,(R (R Z4088 u15 15) u79 79),(R (R Z7369 u64 64) u128 128),Z384⟩,⟨(R u14 Z1506 14),(R (R Z4998 u15 15) u79 79),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2294 u106 106),(R Z5671 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3013 57),Z6733,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z660 14),Z4252,(R (R Z7521 u64 64) u128 128),(R u14 Z660 14)⟩,⟨Z1815,(R Z5082 u86 86),Z1815,Z1815⟩,⟨Z2608,Z5859,Z2608,Z2608⟩,⟨Z3337,(R (R Z6847 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u53 Z1027 53),Z4510,Z7692,(R u53 Z1027 53)⟩,⟨Z1977,(R Z5231 u93 93),Z1977,Z1977⟩,⟨(R (R u53 Z2736 53) u61 61),Z6206,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3594,Z7020,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R (R Z7067 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1130,(R Z4570 u106 106),(R (R Z7753 u64 64) u128 128),Z1130⟩,⟨Z2024,Z5297,Z2024,Z2024⟩,⟨(R u53 Z2757 53),Z6298,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3861,Z7238,(R u65 Z218 65)⟩,⟨Z1329,(R (R (R Z4918 u15 15) u79 79) u86 86),Z1329,Z1329⟩,⟨Z2216,(R Z5530 u93 93),Z2216,Z2216⟩,⟨(R u57 Z2927 57),Z6542,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4124 u86 86),(R (R Z7433 u64 64) u128 128),(R Z490 u106 106)⟩,⟨(R u96 Z1635 96),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2451 u79 79) u109 109),Z5742,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3092,Z6768,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z849 65),Z4301,(R (R Z7577 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),(R Z5137 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2667,Z6000,Z2667,Z2667⟩,⟨Z3425,Z6888,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3729,Z7098,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1167,Z4616,(R (R (R Z7795 u47 47) u64 64) u128 128),Z1167⟩,⟨Z2055,(R Z5338 u93 93),Z2055,Z2055⟩,⟨(R u53 Z2809 53),Z6362,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z317,Z3885,(R (R Z7292 u64 64) u128 128),Z317⟩,⟨(R u27 Z1358 27),(R (R (R Z4938 u15 15) u79 79) u93 93),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2239,(R (R Z5550 u93 93) u106 106),Z2239,Z2239⟩,⟨(R u121 Z2943 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4174 u86 86),(R (R Z7467 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),(R (R Z5044 u15 15) u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,(R Z5781 u106 106),Z2495,Z2495⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z6792 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z956,(R Z4398 u93 93),(R (R Z7622 u64 64) u128 128),Z956⟩,⟨Z1937,(R Z5178 u86 86),Z1937,Z1937⟩,⟨Z2694,(R Z6086 u46 46),Z2694,Z2694⟩,⟨Z3533,Z6950,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3780,Z7135,(R u4 Z148 4)⟩,⟨(R u96 Z1213 96),Z4690,(R Z7823 u46 46),(R u96 Z1213 96)⟩,⟨Z2076,(R Z5379 u106 106),Z2076,Z2076⟩,⟨(R u117 Z2847 117),Z6425,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4066 u15 15) u79 79) u93 93),(R Z7340 u47 47),(R u4 Z352 4)⟩,⟨(R u96 Z1439 96),(R (R (R Z4973 u15 15) u79 79) u93 93),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2273,(R Z5584 u93 93),Z2273,Z2273⟩,⟨(R u121 Z2976 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 Z607 14),(R Z4214 u106 106),Z7499,(R u14 Z607 14)⟩,⟨Z1765,(R (R Z5063 u86 86) u106 106),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5816,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3254,(R Z6826 u47 47),Z3254,Z3254⟩⟩,⟨⟨(R u4 Z990 4),(R Z4473 u106 106),Z7661,(R u4 Z990 4)⟩,⟨Z1964,(R Z5198 u106 106),Z1964,Z1964⟩,⟨Z2717,(R Z6154 u46 46),Z2717,Z2717⟩,⟨Z3569,(R (R Z6991 u64 64) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3823,Z7175,(R u68 Z169 68)⟩,⟨Z1290,Z4724,(R (R (R Z7847 u47 47) u64 64) u128 128),Z1290⟩,⟨Z2140,Z5409,Z2140,Z2140⟩,⟨Z2901,(R Z6478 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4101 u15 15) u79 79),(R (R Z7392 u46 46) u47 47),(R u65 Z415 65)⟩,⟨(R u14 Z1510 14),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z5694,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3027 121),Z6738,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4260 u93 93),(R Z7528 u47 47),(R u14 Z669 14)⟩,⟨(R u4 Z1822 4),(R Z5087 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,Z5864,Z2613,Z2613⟩,⟨Z3352,Z6854,Z3352,Z3352⟩⟩,⟨⟨(R u117 Z1062 117),Z4520,(R (R Z7704 u64 64) u128 128),(R u117 Z1062 117)⟩,⟨Z2000,Z5256,Z2000,Z2000⟩,⟨(R u117 Z2740 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3620,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,Z7077,(R u65 Z24 65)⟩,⟨Z1137,(R Z4576 u106 106),(R Z7760 u47 47),Z1137⟩,⟨Z2028,Z5305,Z2028,Z2028⟩,⟨(R u53 Z2761 53),Z6314,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u14 Z243 14),Z3873,Z7252,(R u14 Z243 14)⟩,⟨Z1336,(R (R (R Z4923 u15 15) u79 79) u93 93),Z1336,Z1336⟩,⟨Z2221,(R Z5535 u93 93),Z2221,Z2221⟩,⟨(R u121 Z2931 121),(R Z6556 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4134 u86 86) u93 93),(R (R Z7443 u64 64) u128 128),(R Z515 u15 15)⟩,⟨(R u96 Z1643 96),(R (R Z5025 u15 15) u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2472,Z5752,Z2472,Z2472⟩,⟨(R Z3099 u128 128),(R Z6775 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z864,Z4308,(R (R Z7587 u64 64) u128 128),Z864⟩,⟨Z1871,(R (R Z5150 u86 86) u106 106),Z1871,Z1871⟩,⟨Z2672,Z6010,Z2672,Z2672⟩,⟨Z3456,Z6899,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3738,Z7112,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1177,Z4658,(R (R Z7802 u64 64) u128 128),Z1177⟩,⟨Z2060,Z5356,Z2060,Z2060⟩,⟨(R u53 Z2819 53),Z6370,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z330,(R Z3934 u106 106),Z7302,Z330⟩,⟨Z1394,(R (R Z4943 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2243,(R Z5557 u93 93),Z2243,Z2243⟩,⟨(R u57 Z2947 57),(R Z6662 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4182 u86 86),Z7474,(R u68 Z574 68)⟩,⟨Z1712,(R (R Z5048 u15 15) u79 79),Z1712,Z1712⟩,⟨(R Z2503 u128 128),(R Z5785 u106 106),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3204,(R (R Z6805 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R Z968 u91 91),(R Z4405 u93 93),(R (R (R Z7631 u47 47) u64 64) u128 128),(R Z968 u91 91)⟩,⟨Z1947,(R Z5183 u86 86),Z1947,Z1947⟩,⟨Z2701,Z6110,Z2701,Z2701⟩,⟨Z3539,(R (R Z6958 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,(R Z7142 u47 47),(R u4 Z154 4)⟩,⟨(R u96 Z1226 96),Z4698,(R Z7830 u47 47),(R u96 Z1226 96)⟩,⟨Z2080,Z5385,Z2080,Z2080⟩,⟨Z2869,(R (R Z6445 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4078 u15 15) u79 79),(R Z7350 u47 47),(R u68 Z366 68)⟩,⟨Z1459,(R (R (R Z4977 u15 15) u79 79) u93 93),Z1459,Z1459⟩,⟨Z2278,Z5657,Z2278,Z2278⟩,⟨Z2999,(R (R Z6712 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),Z4234,Z7506,(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1789,(R Z5070 u86 86),Z1789,Z1789⟩,⟨Z2582,Z5846,Z2582,Z2582⟩,⟨(R Z3259 u128 128),Z6834,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z1006 68),Z4490,(R Z7674 u46 46),(R u68 Z1006 68)⟩,⟨Z1969,Z5206,Z1969,Z1969⟩,⟨(R u53 Z2724 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3577,(R Z7005 u46 46),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3829,Z7189,(R u68 Z173 68)⟩,⟨Z1305,Z4732,(R (R (R Z7852 u47 47) u64 64) u128 128),Z1305⟩,⟨(R Z2158 u46 46),Z5413,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2908,Z6494,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4106 u15 15) u79 79),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u14 Z1520 14),(R (R Z5007 u15 15) u79 79),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5698,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u121 Z3039 121),(R Z6744 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4270,(R Z7536 u47 47),(R (R u14 Z678 14) u46 46)⟩,⟨(R u4 Z1831 4),(R (R Z5106 u86 86) u93 93),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2637,Z5868,Z2637,Z2637⟩,⟨Z3359,(R (R Z6862 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z1082,Z4546,(R (R (R Z7731 u47 47) u64 64) u128 128),Z1082⟩,⟨Z2005,Z5263,Z2005,Z2005⟩,⟨(R u117 Z2744 117),Z6250,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3642,Z7038,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,Z7085,(R u65 Z28 65)⟩,⟨Z1156,(R Z4582 u106 106),(R (R (R Z7767 u47 47) u64 64) u128 128),Z1156⟩,⟨Z2033,Z5312,Z2033,Z2033⟩,⟨(R u117 Z2781 117),Z6330,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3877,(R (R Z7264 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1340,(R (R Z4928 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2226,(R Z5540 u93 93),Z2226,Z2226⟩,⟨(R u121 Z2935 121),(R (R Z6568 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4145 u86 86),Z7453,(R (R Z545 u79 79) u91 91)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5036 u15 15) u79 79),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2481,(R Z5773 u106 106),Z2481,Z2481⟩,⟨(R Z3103 u128 128),Z6781,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z887,Z4312,(R Z7593 u46 46),Z887⟩,⟨(R u117 Z1900 117),(R (R Z5155 u86 86) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2681,(R (R Z6026 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3472,(R (R Z6916 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3758,Z7119,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1181,Z4678,Z7806,Z1181⟩,⟨Z2065,(R Z5363 u106 106),Z2065,Z2065⟩,⟨(R u117 Z2833 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4052 u15 15) u79 79) u86 86),Z7310,(R u4 Z335 4)⟩,⟨(R u27 Z1403 27),(R (R Z4949 u15 15) u79 79),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2254,(R Z5569 u93 93),Z2254,Z2254⟩,⟨(R u57 Z2951 57),(R (R Z6672 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4187 u86 86),(R (R Z7483 u46 46) u47 47),(R u68 Z583 68)⟩,⟨Z1735,(R (R Z5052 u15 15) u79 79),Z1735,Z1735⟩,⟨Z2507,Z5802,Z2507,Z2507⟩,⟨(R Z3208 u128 128),Z6812,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4412 u93 93),Z7643,(R u4 Z976 4)⟩,⟨Z1952,(R Z5188 u86 86),Z1952,Z1952⟩,⟨Z2706,Z6126,Z2706,Z2706⟩,⟨Z3546,Z6969,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3793,(R (R Z7151 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z4706,(R (R Z7836 u64 64) u128 128),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u57 Z2086 57),Z5389,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2881 u64 64),Z6454,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z7359 u47 47),(R u68 Z373 68)⟩,⟨(R Z1472 u61 61),(R (R Z4993 u15 15) u79 79),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2290 u106 106),(R Z5663 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6722,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4246,Z7512,(R u14 Z654 14)⟩,⟨Z1805,(R Z5076 u86 86),Z1805,Z1805⟩,⟨Z2599,Z5854,Z2599,Z2599⟩,⟨Z3317,Z6839,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z1013 68),Z4501,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z1013 68)⟩,⟨Z1973,(R (R Z5225 u93 93) u106 106),Z1973,Z1973⟩,⟨(R u53 Z2729 53),Z6186,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3585,Z7010,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3837,(R Z7199 u47 47),(R u1 Z186 1)⟩,⟨Z1313,(R (R (R Z4909 u15 15) u79 79) u86 86),Z1313,Z1313⟩,⟨(R Z2162 u46 46),Z5417,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2914 57),(R Z6518 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4113 u15 15) u79 79),(R Z7408 u47 47),(R u65 Z431 65)⟩,⟨(R u27 Z1564 27),(R (R Z5011 u15 15) u79 79),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5706,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3073 u64 64),Z6748,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4289,(R (R Z7545 u64 64) u128 128),(R u96 Z803 96)⟩,⟨(R u4 Z1837 4),(R (R Z5112 u86 86) u93 93),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2649,Z5958,Z2649,Z2649⟩,⟨Z3385,(R Z6871 u47 47),Z3385,Z3385⟩⟩,⟨⟨Z1093,Z4551,(R Z7738 u47 47),Z1093⟩,⟨Z2010,(R Z5268 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2749 117),Z6274,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3671,Z7053,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,(R Z7064 u46 46),(R u1 Z8 1)⟩,⟨Z1101,(R Z4566 u106 106),(R (R Z7747 u64 64) u128 128),Z1101⟩,⟨Z2020,(R Z5276 u106 106),Z2020,Z2020⟩,⟨(R u53 Z2754 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3858,(R Z7223 u46 46),(R u65 Z212 65)⟩,⟨Z1325,(R (R (R Z4915 u15 15) u79 79) u86 86),Z1325,Z1325⟩,⟨(R Z2212 u47 47),(R Z5526 u93 93),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2921 57),(R (R Z6532 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z464,(R (R Z4119 u15 15) u79 79),Z7428,Z464⟩,⟨(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R (R Z5017 u15 15) u79 79) u106 106),(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R (R Z1605 u79 79) u91 91) u93 93)⟩,⟨(R Z2448 u109 109),(R Z5716 u106 106),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3086,(R Z6761 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z840 65),Z4296,Z7567,(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),(R Z5132 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2663,Z5978,Z2663,Z2663⟩,⟨Z3420,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R (R Z7094 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z1163,Z4599,(R (R Z7790 u64 64) u128 128),Z1163⟩,⟨Z2047,(R Z5333 u93 93),Z2047,Z2047⟩,⟨Z2806,(R (R Z6348 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z291,Z3882,(R (R Z7286 u64 64) u128 128),Z291⟩,⟨(R u27 Z1347 27),(R (R Z4934 u15 15) u79 79),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2236,(R (R Z5547 u93 93) u106 106),Z2236,Z2236⟩,⟨(R u121 Z2940 121),(R (R Z6628 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4166 u86 86),Z7462,(R u4 Z555 4)⟩,⟨Z1659,(R (R Z5041 u15 15) u79 79),Z1659,Z1659⟩,⟨Z2489,(R Z5778 u106 106),Z2489,Z2489⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6788,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z916 u86 86),(R Z4386 u93 93),(R (R Z7604 u64 64) u128 128),(R Z916 u86 86)⟩,⟨(R Z1919 u109 109),(R Z5164 u86 86),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2691,Z6062,Z2691,Z2691⟩,⟨Z3528,Z6940,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,Z7128,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1203 u32 32),Z4686,(R (R Z7817 u64 64) u128 128),(R Z1203 u32 32)⟩,⟨Z2071,(R Z5376 u106 106),Z2071,Z2071⟩,⟨(R u117 Z2844 117),Z6416,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4058 u15 15) u79 79),Z7334,(R u4 Z346 4)⟩,⟨(R u96 Z1433 96),(R (R (R (R Z4969 u15 15) u79 79) u93 93) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2266,(R Z5576 u93 93),Z2266,Z2266⟩,⟨(R u57 Z2956 57),(R (R Z6688 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4206,Z7491,(R u68 Z592 68)⟩,⟨(R Z1762 u106 106),(R Z5057 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5809,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6821,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4420 u93 93),(R Z7656 u46 46),(R u4 Z986 4)⟩,⟨Z1961,(R Z5194 u93 93),Z1961,Z1961⟩,⟨Z2714,Z6146,Z2714,Z2714⟩,⟨Z3564,(R (R Z6981 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u121 Z1271 121),Z4718,(R (R Z7842 u64 64) u128 128),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z5406,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2895,Z6469,Z2895,Z2895⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4097 u15 15) u79 79),(R (R Z7382 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1507,(R (R Z4999 u15 15) u79 79),Z1507,Z1507⟩,⟨(R u45 Z2313 45),Z5675,(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6734,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4257 u93 93),Z7522,(R u14 Z663 14)⟩,⟨Z1816,(R Z5083 u86 86),Z1816,Z1816⟩,⟨Z2609,Z5860,Z2609,Z2609⟩,⟨Z3339,Z6848,Z3339,Z3339⟩⟩,⟨⟨(R u53 Z1032 53),Z4512,(R Z7693 u46 46),(R u53 Z1032 53)⟩,⟨Z1984,(R Z5233 u93 93),Z1984,Z1984⟩,⟨(R u117 Z2737 117),(R Z6218 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3595,(R (R Z7021 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,Z7071,(R u65 Z21 65)⟩,⟨Z1132,(R Z4572 u106 106),(R Z7756 u47 47),Z1132⟩,⟨Z2025,Z5301,Z2025,Z2025⟩,⟨(R u53 Z2758 53),Z6302,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3862,(R Z7244 u46 46),(R u65 Z219 65)⟩,⟨Z1331,(R (R (R Z4919 u15 15) u79 79) u86 86),Z1331,Z1331⟩,⟨Z2217,(R Z5531 u93 93),Z2217,Z2217⟩,⟨(R u57 Z2928 57),Z6546,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4126 u86 86),Z7439,(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1637 96),(R (R Z5022 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2452 u79 79),Z5746,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3093,Z6769,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z851 65),Z4302,Z7578,(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),(R (R Z5138 u86 86) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2668,Z6002,Z2668,Z2668⟩,⟨Z3427,Z6892,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3733,Z7100,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1172,Z4618,(R (R Z7796 u64 64) u128 128),Z1172⟩,⟨Z2056,(R Z5339 u93 93),Z2056,Z2056⟩,⟨(R u53 Z2810 53),Z6364,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z323,Z3886,Z7296,Z323⟩,⟨(R u27 Z1363 27),(R (R Z4940 u15 15) u79 79),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2240,(R Z5553 u93 93),Z2240,Z2240⟩,⟨(R u121 Z2944 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4177 u86 86),Z7468,(R u4 Z563 4)⟩,⟨(R u65 Z1694 65),(R (R Z5045 u15 15) u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,(R Z5782 u106 106),Z2498,Z2498⟩,⟨(R (R Z3183 u46 46) u61 61),Z6796,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4400 u93 93),Z7625,(R Z964 u91 91)⟩,⟨Z1943,(R Z5179 u86 86),Z1943,Z1943⟩,⟨Z2697,(R (R Z6098 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3534,Z6952,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3782,(R (R Z7136 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u96 Z1216 96),Z4691,(R Z7824 u47 47),(R u96 Z1216 96)⟩,⟨Z2077,(R Z5380 u106 106),Z2077,Z2077⟩,⟨(R u117 Z2848 117),Z6430,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4068 u15 15) u79 79) u93 93),(R (R Z7342 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R Z1444 u91 91),(R (R (R Z4974 u15 15) u79 79) u93 93),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2274,(R Z5585 u93 93),Z2274,Z2274⟩,⟨(R u121 Z2977 121),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u45 (R u14 Z609 14) 45),(R Z4216 u106 106),(R (R Z7500 u64 64) u128 128),(R u45 (R u14 Z609 14) 45)⟩,⟨Z1771,(R Z5064 u86 86),Z1771,Z1771⟩,⟨Z2560,Z5838,Z2560,Z2560⟩,⟨Z3256,(R (R Z6828 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z999 68),(R Z4474 u106 106),(R Z7663 u46 46),(R u68 Z999 68)⟩,⟨Z1965,Z5201,Z1965,Z1965⟩,⟨Z2718,Z6162,Z2718,Z2718⟩,⟨Z3570,(R Z6997 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3826,Z7179,(R u68 Z170 68)⟩,⟨Z1299,Z4726,(R (R Z7848 u64 64) u128 128),Z1299⟩,⟨Z2145,Z5410,Z2145,Z2145⟩,⟨Z2904,Z6486,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4103 u15 15) u79 79),(R Z7393 u46 46),(R u65 Z418 65)⟩,⟨(R u14 Z1517 14),(R (R Z5003 u15 15) u79 79),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z5695,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨(R u121 Z3028 121),Z6740,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),Z4265,(R (R Z7530 u64 64) u128 128),(R (R u14 Z674 14) u46 46)⟩,⟨(R u4 Z1825 4),(R (R Z5103 u86 86) u93 93),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,Z5865,Z2623,Z2623⟩,⟨Z3353,(R (R Z6855 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u117 Z1065 117),Z4530,(R (R Z7722 u64 64) u128 128),(R u117 Z1065 117)⟩,⟨(R Z2001 u47 47),Z5257,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2741 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3633,(R Z7034 u47 47),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7078 u46 46),(R u65 Z25 65)⟩,⟨Z1146,(R Z4577 u106 106),(R (R Z7762 u64 64) u128 128),Z1146⟩,⟨Z2029,Z5306,Z2029,Z2029⟩,⟨(R u53 Z2762 53),Z6318,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u14 Z248 14),Z3874,(R Z7253 u46 46),(R u14 Z248 14)⟩,⟨Z1337,(R (R Z4925 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2222,(R Z5536 u93 93),Z2222,Z2222⟩,⟨(R u121 Z2932 121),Z6562,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4136 u86 86) u93 93),(R Z7449 u46 46),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1644 96),(R (R Z5026 u15 15) u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5757 u106 106),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3100 u128 128),(R Z6776 u47 47),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z877,Z4309,Z7588,Z877⟩,⟨(R u53 Z1874 53),(R (R Z5152 u86 86) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2673,(R Z6014 u46 46),Z2673,Z2673⟩,⟨Z3458,(R (R Z6900 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3739,(R Z7114 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1178,Z4670,Z7803,Z1178⟩,⟨Z2061,Z5358,Z2061,Z2061⟩,⟨(R u53 Z2820 53),Z6372,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3970,(R Z7303 u46 46),(R Z332 u79 79)⟩,⟨(R u27 Z1396 27),(R (R Z4945 u15 15) u79 79),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2245,(R Z5558 u93 93),Z2245,Z2245⟩,⟨(R u57 Z2948 57),Z6666,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4184 u86 86),(R Z7476 u47 47),(R u68 Z577 68)⟩,⟨Z1726,(R (R Z5049 u15 15) u79 79),Z1726,Z1726⟩,⟨(R Z2504 u128 128),(R Z5786 u106 106),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R Z3205 u128 128),Z6806,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z969 u91 91),(R Z4406 u93 93),(R (R Z7632 u64 64) u128 128),(R Z969 u91 91)⟩,⟨(R Z1948 u46 46),(R Z5184 u86 86),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2703,Z6114,Z2703,Z2703⟩,⟨Z3540,Z6962,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3787,Z7143,(R u4 Z158 4)⟩,⟨(R u96 Z1228 96),Z4700,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u96 Z1228 96)⟩,⟨Z2081,Z5386,Z2081,Z2081⟩,⟨Z2871,(R (R Z6446 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4080 u15 15) u79 79),(R (R Z7352 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R Z1469 u61 61),(R (R (R Z4978 u15 15) u79 79) u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2285,Z5658,Z2285,Z2285⟩,⟨(R u57 Z3000 57),Z6714,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),Z4238,(R Z7508 u46 46),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1796,(R Z5071 u86 86),Z1796,Z1796⟩,⟨Z2583,Z5849,Z2583,Z2583⟩,⟨(R Z3260 u128 128),(R Z6835 u46 46),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u68 Z1008 68),Z4494,(R (R Z7677 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨Z1970,Z5207,Z1970,Z1970⟩,⟨(R u53 Z2725 53),Z6174,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3579,Z7007,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3830,Z7191,(R u68 Z174 68)⟩,⟨Z1308,(R (R (R Z4904 u15 15) u79 79) u86 86),Z1308,Z1308⟩,⟨(R Z2159 u46 46),Z5414,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2909 u128 128),Z6498,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4108 u15 15) u79 79),(R (R Z7397 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u96 Z1539 96),(R (R Z5008 u15 15) u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5699,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3052,(R Z6745 u47 47),Z3052,Z3052⟩⟩,⟨⟨Z758,(R Z4273 u106 106),Z7537,Z758⟩,⟨(R u4 Z1833 4),(R (R Z5108 u86 86) u93 93),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,Z5869,Z2639,Z2639⟩,⟨Z3373,(R Z6865 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z1087,Z4548,Z7733,Z1087⟩,⟨Z2007,Z5264,Z2007,Z2007⟩,⟨(R u117 Z2745 117),Z6254,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3644,Z7042,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3718,Z7086,(R u65 Z29 65)⟩,⟨Z1157,(R Z4584 u106 106),(R (R Z7768 u64 64) u128 128),Z1157⟩,⟨Z2036,(R Z5328 u93 93),Z2036,Z2036⟩,⟨(R u117 Z2782 117),(R Z6334 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3878,(R (R Z7271 u64 64) u128 128),(R Z277 u86 86)⟩,⟨(R u27 Z1342 27),(R (R Z4930 u15 15) u79 79),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2228,(R Z5541 u93 93),Z2228,Z2228⟩,⟨(R u121 Z2936 121),Z6578,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z546,(R Z4146 u86 86),(R Z7457 u46 46),Z546⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5037 u15 15) u79 79),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2482,(R Z5774 u106 106),Z2482,Z2482⟩,⟨(R Z3104 u128 128),Z6782,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z911 u86 86),(R Z4373 u93 93),(R (R Z7596 u64 64) u128 128),(R Z911 u86 86)⟩,⟨(R u117 Z1903 117),(R (R Z5156 u86 86) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2683,(R (R Z6028 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3489,Z6919,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3759,Z7123,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1182,Z4679,(R (R Z7807 u64 64) u128 128),Z1182⟩,⟨Z2066,Z5367,Z2066,Z2066⟩,⟨(R u117 Z2834 117),Z6402,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4053 u15 15) u79 79),(R Z7317 u47 47),(R u4 Z339 4)⟩,⟨(R u27 Z1404 27),(R (R Z4950 u15 15) u79 79),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2258,(R Z5571 u93 93),Z2258,Z2258⟩,⟨(R u57 Z2952 57),(R Z6674 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4188 u86 86),(R Z7484 u46 46),(R u68 Z586 68)⟩,⟨Z1744,(R (R Z5053 u15 15) u79 79),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5803,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3209,Z6813,Z3209,Z3209⟩⟩,⟨⟨(R u4 Z978 4),(R Z4414 u93 93),Z7644,(R u4 Z978 4)⟩,⟨Z1954,(R Z5189 u86 86),Z1954,Z1954⟩,⟨Z2707,Z6130,Z2707,Z2707⟩,⟨Z3547,(R (R Z6970 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3799,(R (R Z7157 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u57 Z1242 57),Z4707,(R (R Z7837 u46 46) u47 47),(R u57 Z1242 57)⟩,⟨(R u57 (R u45 Z2089 45) 57),Z5402,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨Z2882,Z6456,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4085 u15 15) u79 79),Z7360,(R u68 Z377 68)⟩,⟨(R Z1473 u61 61),(R (R Z4995 u15 15) u79 79),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2291 u106 106),(R Z5666 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3010 57),Z6725,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4248,Z7513,(R u14 Z655 14)⟩,⟨Z1808,(R Z5077 u86 86),Z1808,Z1808⟩,⟨Z2602,Z5855,Z2602,Z2602⟩,⟨Z3331,Z6840,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z1015 68),Z4502,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 Z1015 68)⟩,⟨Z1974,(R Z5226 u93 93),Z1974,Z1974⟩,⟨(R u53 Z2731 53),Z6190,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3589,(R Z7013 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3839,(R (R Z7201 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1314,(R (R (R Z4910 u15 15) u79 79) u86 86),Z1314,Z1314⟩,⟨Z2189,(R Z5521 u93 93),Z2189,Z2189⟩,⟨(R u57 Z2916 57),(R Z6524 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z436,(R (R Z4114 u15 15) u79 79),(R (R Z7410 u64 64) u128 128),Z436⟩,⟨(R u27 Z1566 27),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2432,Z5707,Z2432,Z2432⟩,⟨(R Z3074 u64 64),Z6751,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4290,(R (R Z7556 u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R u4 Z1838 4),(R (R Z5113 u86 86) u93 93),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2658,Z5962,Z2658,Z2658⟩,⟨Z3386,(R (R Z6873 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z1097,Z4552,Z7739,Z1097⟩,⟨Z2011,(R Z5270 u106 106),Z2011,Z2011⟩,⟨(R u117 Z2750 117),(R Z6277 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3674,Z7057,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3683,(R Z7065 u47 47),(R u1 Z14 1)⟩,⟨Z1102,(R Z4567 u106 106),(R Z7750 u46 46),Z1102⟩,⟨Z2021,Z5281,Z2021,Z2021⟩,⟨(R u53 Z2755 53),(R (R Z6292 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3859,(R (R Z7226 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1326,(R (R (R Z4916 u15 15) u79 79) u86 86),Z1326,Z1326⟩,⟨Z2213,(R Z5528 u93 93),Z2213,Z2213⟩,⟨(R u57 Z2922 57),Z6534,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4120 u15 15) u79 79),(R Z7430 u46 46),(R Z487 u78 78)⟩,⟨(R u96 Z1633 96),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2449 u79 79) u109 109),Z5739,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3087,(R (R Z6763 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z843 65),Z4297,(R Z7574 u46 46),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),(R Z5133 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2665,Z5986,Z2665,Z2665⟩,⟨Z3422,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,Z7095,(R u65 Z34 65)⟩,⟨Z1165,Z4606,(R (R (R Z7793 u46 46) u64 64) u128 128),Z1165⟩,⟨Z2052,(R Z5334 u93 93),Z2052,Z2052⟩,⟨(R u53 Z2807 53),Z6350,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3883,(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z302 u15 15)⟩,⟨(R u27 Z1349 27),(R (R Z4935 u15 15) u79 79),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2237,(R (R Z5548 u93 93) u106 106),Z2237,Z2237⟩,⟨(R u121 Z2941 121),(R Z6638 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4170 u86 86),Z7463,(R u4 Z557 4)⟩,⟨(R u1 Z1663 1),(R (R Z5042 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,(R Z5779 u106 106),Z2491,Z2491⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6789 u46 46),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z917,(R Z4394 u93 93),Z7607,Z917⟩,⟨Z1924,(R Z5175 u86 86),Z1924,Z1924⟩,⟨Z2692,Z6077,Z2692,Z2692⟩,⟨Z3530,(R Z6943 u47 47),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R Z7133 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1207 u32 32),Z4688,Z7821,(R Z1207 u32 32)⟩,⟨Z2072,(R Z5377 u106 106),Z2072,Z2072⟩,⟨(R u117 Z2845 117),Z6418,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4060 u15 15) u79 79),Z7338,(R u4 Z347 4)⟩,⟨Z1435,(R (R (R Z4970 u15 15) u79 79) u93 93),Z1435,Z1435⟩,⟨Z2267,(R Z5582 u93 93),Z2267,Z2267⟩,⟨(R u121 Z2973 121),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z595,Z4209,Z7492,Z595⟩,⟨(R Z1763 u106 106),(R (R Z5059 u86 86) u93 93),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5810,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6823,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z987 4),Z4469,(R Z7657 u47 47),(R u4 Z987 4)⟩,⟨Z1962,Z5196,Z1962,Z1962⟩,⟨Z2715,Z6150,Z2715,Z2715⟩,⟨Z3566,Z6985,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3808,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R (R Z1282 u91 91) u93 93),Z4721,(R (R Z7843 u46 46) u47 47),(R (R Z1282 u91 91) u93 93)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5407,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z2897,Z6470,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4098 u15 15) u79 79),(R (R Z7387 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u14 Z1508 14),(R (R Z5000 u15 15) u79 79),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z5679,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6736,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4258 u93 93),Z7523,(R u14 Z664 14)⟩,⟨Z1817,(R Z5084 u86 86),Z1817,Z1817⟩,⟨Z2610,Z5861,Z2610,Z2610⟩,⟨Z3341,(R Z6852 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4513 u106 106),(R (R Z7696 u64 64) u128 128),(R u53 Z1038 53)⟩,⟨Z1990,(R Z5234 u93 93),Z1990,Z1990⟩,⟨(R u117 Z2738 117),(R Z6224 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3596,(R (R Z7026 u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,Z7072,(R u65 Z22 65)⟩,⟨Z1134,(R Z4573 u106 106),(R (R Z7758 u64 64) u128 128),Z1134⟩,⟨Z2026,Z5302,Z2026,Z2026⟩,⟨(R u53 Z2759 53),Z6306,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,Z3866,(R (R Z7247 u64 64) u128 128),Z228⟩,⟨Z1333,(R (R (R Z4920 u15 15) u79 79) u86 86),Z1333,Z1333⟩,⟨Z2219,(R (R Z5532 u93 93) u106 106),Z2219,Z2219⟩,⟨(R (R u57 Z2929 57) u61 61),Z6550,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4128 u86 86),(R Z7440 u46 46),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1638 96),(R (R Z5023 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2453 u79 79) u109 109),Z5749,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3094,Z6773,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z854 65),Z4303,(R Z7584 u46 46),(R u65 Z854 65)⟩,⟨(R u68 Z1863 68),(R Z5147 u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2669,Z6006,Z2669,Z2669⟩,⟨Z3451,Z6895,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3735,(R (R Z7106 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1174,Z4619,(R Z7799 u46 46),Z1174⟩,⟨Z2058,Z5352,Z2058,Z2058⟩,⟨(R u53 Z2817 53),Z6366,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z3898 u15 15) u79 79),Z7297,(R Z328 u79 79)⟩,⟨(R u27 Z1364 27),(R (R Z4941 u15 15) u79 79),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2241,(R Z5555 u93 93),Z2241,Z2241⟩,⟨(R u121 Z2945 121),Z6654,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4178 u86 86),Z7469,(R u4 Z564 4)⟩,⟨(R u65 Z1698 65),(R (R Z5046 u15 15) u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u128 128),(R Z5783 u106 106),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6800,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z966,(R Z4402 u93 93),(R (R Z7626 u64 64) u128 128),Z966⟩,⟨(R Z1945 u46 46),(R Z5181 u86 86),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2698,(R (R Z6100 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3536,Z6953,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3783,Z7137,(R u4 Z151 4)⟩,⟨(R u96 Z1217 96),Z4692,(R (R Z7826 u64 64) u128 128),(R u96 Z1217 96)⟩,⟨Z2078,(R Z5381 u106 106),Z2078,Z2078⟩,⟨Z2859,(R Z6440 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4076 u15 15) u79 79),Z7343,(R u68 Z361 68)⟩,⟨Z1449,(R (R (R Z4975 u15 15) u79 79) u93 93),Z1449,Z1449⟩,⟨Z2275,(R Z5586 u93 93),Z2275,Z2275⟩,⟨(R u121 Z2979 121),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z4220,Z7501,(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1782,(R Z5066 u86 86),Z1782,Z1782⟩,⟨Z2576,Z5839,Z2576,Z2576⟩,⟨Z3257,Z6829,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z1002 68),Z4478,(R (R Z7666 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨Z1966,Z5203,Z1966,Z1966⟩,⟨(R u53 Z2721 53),(R (R Z6165 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3574,Z6999,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3827,(R Z7185 u47 47),(R u68 Z171 68)⟩,⟨Z1300,Z4728,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z1300⟩,⟨Z2151,Z5411,Z2151,Z2151⟩,⟨(R Z2906 u128 128),(R (R Z6490 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4104 u15 15) u79 79),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1518,(R (R Z5005 u15 15) u79 79),Z1518,Z1518⟩,⟨Z2388,Z5696,Z2388,Z2388⟩,⟨(R u121 Z3036 121),Z6742,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4266,Z7531,(R (R u14 Z675 14) u46 46)⟩,⟨(R u4 Z1827 4),(R (R Z5104 u86 86) u93 93),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2634,Z5866,Z2634,Z2634⟩,⟨Z3355,Z6857,Z3355,Z3355⟩⟩,⟨⟨(R (R Z1070 u86 86) u93 93),Z4537,(R (R Z7726 u64 64) u128 128),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2003 u47 47),(R Z5258 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2742 117),Z6234,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3635,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R Z7079 u47 47),(R u65 Z26 65)⟩,⟨Z1151,(R Z4578 u106 106),(R Z7764 u46 46),Z1151⟩,⟨Z2030,Z5309,Z2030,Z2030⟩,⟨(R u53 Z2763 53),Z6322,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z251,Z3875,(R Z7254 u47 47),Z251⟩,⟨Z1338,(R (R Z4926 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2224,(R Z5538 u93 93),Z2224,Z2224⟩,⟨(R u121 Z2933 121),(R (R Z6565 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4141 u86 86),(R Z7450 u47 47),(R Z543 u91 91)⟩,⟨(R u96 Z1646 96),(R (R Z5027 u15 15) u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5760 u106 106),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3101 u128 128),Z6777,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z882,Z4310,Z7589,Z882⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z5153 u86 86) u106 106),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2677,(R Z6016 u46 46),Z2677,Z2677⟩,⟨Z3469,Z6903,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3741,(R (R Z7117 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1179,Z4674,(R Z7804 u46 46),Z1179⟩,⟨Z2062,Z5359,Z2062,Z2062⟩,⟨(R u53 Z2821 53),Z6394,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R (R Z4049 u15 15) u79 79) u86 86),(R Z7304 u47 47),(R Z333 u79 79)⟩,⟨(R u27 Z1397 27),(R (R Z4946 u15 15) u79 79),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2247,(R Z5566 u93 93),Z2247,Z2247⟩,⟨(R u57 Z2949 57),(R (R Z6669 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4185 u86 86),(R (R Z7478 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1729,(R (R Z5050 u15 15) u79 79),Z1729,Z1729⟩,⟨(R Z2505 u128 128),(R Z5787 u106 106),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R Z3206 u128 128),Z6808,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z970,(R Z4409 u93 93),Z7641,Z970⟩,⟨(R Z1949 u46 46),(R Z5185 u86 86),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2704,Z6118,Z2704,Z2704⟩,⟨Z3543,Z6965,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3789,(R (R Z7144 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R Z1231 u86 86),Z4702,(R (R Z7832 u64 64) u128 128),(R Z1231 u86 86)⟩,⟨Z2082,Z5387,Z2082,Z2082⟩,⟨Z2878,(R (R Z6448 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4081 u15 15) u79 79) u106 106),Z7357,(R u68 Z371 68)⟩,⟨(R Z1470 u61 61),(R (R Z4991 u15 15) u79 79),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2287,Z5659,Z2287,Z2287⟩,⟨(R u57 Z3001 57),Z6716,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z4242,Z7510,(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1799,(R Z5072 u86 86),Z1799,Z1799⟩,⟨Z2585,Z5851,Z2585,Z2585⟩,⟨(R Z3261 u128 128),(R Z6836 u47 47),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u68 Z1010 68),Z4497,(R (R Z7681 u64 64) u128 128),(R u68 Z1010 68)⟩,⟨Z1971,(R Z5223 u93 93),Z1971,Z1971⟩,⟨(R u53 Z2726 53),Z6178,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3581,(R (R Z7008 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3833,Z7193,(R u1 Z176 1)⟩,⟨Z1310,(R (R (R Z4905 u15 15) u79 79) u86 86),Z1310,Z1310⟩,⟨Z2160,Z5415,Z2160,Z2160⟩,⟨(R Z2910 u128 128),Z6506,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4110 u15 15) u79 79),Z7401,(R u65 Z428 65)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u93 93),(R (R Z5009 u15 15) u79 79),(R (R (R Z1551 u78 78) u86 86) u93 93),(R (R (R Z1551 u78 78) u86 86) u93 93)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5701,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3062,Z6746,Z3062,Z3062⟩⟩,⟨⟨(R u14 Z773 14),(R Z4274 u106 106),(R (R Z7538 u64 64) u128 128),(R u14 Z773 14)⟩,⟨(R u4 Z1834 4),(R (R Z5109 u86 86) u93 93),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2645,Z5871,Z2645,Z2645⟩,⟨Z3375,(R Z6866 u47 47),Z3375,Z3375⟩⟩,⟨⟨Z1088,Z4549,Z7736,Z1088⟩,⟨Z2008,Z5265,Z2008,Z2008⟩,⟨(R u117 Z2747 117),Z6266,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3647,Z7048,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3719,Z7087,(R u65 Z30 65)⟩,⟨Z1158,(R Z4586 u106 106),(R Z7772 u46 46),Z1158⟩,⟨Z2038,(R Z5329 u93 93),Z2038,Z2038⟩,⟨(R u117 Z2784 117),Z6342,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3879,(R Z7274 u46 46),(R (R Z279 u78 78) u86 86)⟩,⟨(R u27 Z1343 27),(R (R Z4931 u15 15) u79 79),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2232,(R (R Z5542 u93 93) u106 106),Z2232,Z2232⟩,⟨(R u121 Z2937 121),(R (R Z6598 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4149 u86 86) u106 106),(R Z7458 u47 47),(R u4 Z548 4)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5038 u15 15) u79 79),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2484,(R Z5775 u106 106),Z2484,Z2484⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6783,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4374 u93 93),Z7597,(R Z913 u86 86)⟩,⟨(R u117 Z1907 117),(R Z5159 u86 86),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2684,Z6030,Z2684,Z2684⟩,⟨Z3491,Z6923,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3761,(R Z7124 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1183,Z4681,Z7810,Z1183⟩,⟨Z2067,Z5369,Z2067,Z2067⟩,⟨(R u117 Z2835 117),Z6406,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4054 u15 15) u79 79),(R (R Z7319 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R Z1420 u32 32),(R (R Z4951 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2259,(R Z5573 u93 93),Z2259,Z2259⟩,⟨(R u57 Z2953 57),Z6682,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4190,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1750,(R (R Z5054 u15 15) u79 79),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5804,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3211,Z6816,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z980 4),(R Z4416 u93 93),(R Z7648 u46 46),(R u4 Z980 4)⟩,⟨Z1955,(R Z5190 u86 86),Z1955,Z1955⟩,⟨Z2709,Z6133,Z2709,Z2709⟩,⟨Z3548,Z6976,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3800,(R (R Z7162 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z4708,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5403,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R Z2883 u64 64),Z6457,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4086 u15 15) u79 79),(R (R Z7361 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1500,(R (R Z4996 u15 15) u79 79),Z1500,Z1500⟩,⟨(R Z2292 u106 106),(R Z5668 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3011 57),(R Z6727 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4249,Z7514,(R u14 Z657 14)⟩,⟨Z1813,(R (R Z5078 u86 86) u106 106),Z1813,Z1813⟩,⟨Z2606,Z5856,Z2606,Z2606⟩,⟨Z3333,(R Z6844 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z1016 68),Z4506,(R (R Z7687 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z1975,(R Z5228 u93 93),Z1975,Z1975⟩,⟨(R u53 Z2732 53),Z6194,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3591,(R (R Z7015 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3840,Z7205,(R u65 Z206 65)⟩,⟨Z1315,(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),Z1315,Z1315⟩,⟨Z2191,(R (R Z5522 u93 93) u106 106),Z2191,Z2191⟩,⟨(R u57 Z2917 57),Z6526,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z440,(R (R Z4116 u15 15) u79 79),Z7411,Z440⟩,⟨Z1568,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1568,Z1568⟩,⟨Z2433,(R Z5711 u106 106),Z2433,Z2433⟩,⟨(R Z3075 u64 64),Z6755,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4291,(R (R Z7560 u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1848 68),(R (R Z5114 u86 86) u93 93),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2659,Z5966,Z2659,Z2659⟩,⟨Z3412,(R Z6874 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z1098,(R Z4553 u106 106),(R (R Z7740 u64 64) u128 128),Z1098⟩,⟨Z2012,(R Z5271 u106 106),Z2012,Z2012⟩,⟨(R u117 Z2751 117),(R Z6278 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3675,Z7058,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,Z7066,(R u1 Z18 1)⟩,⟨Z1129,(R Z4568 u106 106),(R Z7751 u47 47),Z1129⟩,⟨Z2023,Z5284,Z2023,Z2023⟩,⟨(R u53 Z2756 53),Z6294,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3860,(R (R Z7237 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1328,(R (R (R Z4917 u15 15) u79 79) u86 86),Z1328,Z1328⟩,⟨(R Z2215 u47 47),(R Z5529 u93 93),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2926 57),Z6538,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4122 u86 86),(R Z7431 u47 47),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1634 96),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2450 u79 79) u109 109),Z5741,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3088,Z6764,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z845 65),Z4298,Z7576,(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),(R Z5135 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2666,Z5990,Z2666,Z2666⟩,⟨Z3424,(R (R Z6883 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,Z7097,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1166,Z4609,(R Z7794 u47 47),Z1166⟩,⟨Z2053,(R Z5336 u93 93),Z2053,Z2053⟩,⟨(R u53 Z2808 53),Z6358,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3884,(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z303 u15 15)⟩,⟨(R u27 Z1355 27),(R (R Z4936 u15 15) u79 79),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2238,(R (R Z5549 u93 93) u106 106),Z2238,Z2238⟩,⟨(R u121 Z2942 121),(R Z6644 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4172 u86 86),(R Z7465 u47 47),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),(R (R Z5043 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,(R Z5780 u106 106),Z2493,Z2493⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z6790 u47 47),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u27 Z935 27),(R Z4397 u93 93),(R (R Z7617 u64 64) u128 128),(R u27 Z935 27)⟩,⟨Z1931,(R Z5177 u86 86),Z1931,Z1931⟩,⟨Z2693,Z6078,Z2693,Z2693⟩,⟨Z3531,(R (R Z6945 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R Z7134 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1208 u32 32),Z4689,(R (R Z7822 u64 64) u128 128),(R Z1208 u32 32)⟩,⟨Z2073,(R Z5378 u106 106),Z2073,Z2073⟩,⟨(R u117 Z2846 117),Z6422,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4065 u15 15) u79 79) u93 93),(R Z7339 u46 46),(R u4 Z351 4)⟩,⟨(R u96 Z1438 96),(R (R (R Z4972 u15 15) u79 79) u93 93),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2268,(R Z5583 u93 93),Z2268,Z2268⟩,⟨(R u121 Z2974 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z599,(R Z4213 u106 106),Z7496,Z599⟩,⟨(R Z1764 u106 106),(R Z5061 u86 86),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5813,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6825 u46 46),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u4 Z989 4),Z4470,(R (R Z7659 u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z1963,Z5197,Z1963,Z1963⟩,⟨Z2716,(R Z6153 u46 46),Z2716,Z2716⟩,⟨Z3568,Z6990,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3809,(R (R Z7172 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1288,Z4722,(R (R (R Z7845 u46 46) u64 64) u128 128),Z1288⟩,⟨Z2138,Z5408,Z2138,Z2138⟩,⟨Z2898,Z6474,Z2898,Z2898⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4100 u15 15) u79 79),(R (R Z7391 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1509,(R (R Z5001 u15 15) u79 79),Z1509,Z1509⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z5693,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3026 121),Z6737,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4259 u93 93),(R Z7527 u46 46),(R u14 Z666 14)⟩,⟨Z1818,(R Z5085 u86 86),Z1818,Z1818⟩,⟨Z2611,Z5862,Z2611,Z2611⟩,⟨Z3351,(R Z6853 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u53 Z1043 53),(R Z4514 u106 106),(R Z7702 u47 47),(R u53 Z1043 53)⟩,⟨(R Z1998 u47 47),Z5247,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2739 117),(R (R Z6229 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3613,(R (R Z7030 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,Z7076,(R u65 Z23 65)⟩,⟨Z1135,(R Z4574 u106 106),(R Z7759 u46 46),Z1135⟩,⟨Z2027,Z5303,Z2027,Z2027⟩,⟨(R u53 Z2760 53),Z6310,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 Z236 14),Z3868,Z7248,(R u14 Z236 14)⟩,⟨Z1335,(R (R Z4921 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2220,(R Z5533 u93 93),Z2220,Z2220⟩,⟨(R u121 Z2930 121),(R Z6554 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z493,(R (R Z4133 u86 86) u93 93),(R Z7441 u47 47),Z493⟩,⟨(R u96 Z1640 96),(R (R Z5024 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2454,Z5751,Z2454,Z2454⟩,⟨Z3098,Z6774,Z3098,Z3098⟩⟩,⟨⟨Z859,Z4306,Z7586,Z859⟩,⟨(R u68 Z1864 68),(R (R Z5148 u86 86) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2671,Z6009,Z2671,Z2671⟩,⟨Z3454,(R Z6897 u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3737,Z7109,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1176,Z4620,(R Z7800 u47 47),Z1176⟩,⟨Z2059,(R Z5353 u106 106),Z2059,Z2059⟩,⟨(R u53 Z2818 53),Z6368,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3930,Z7301,(R Z329 u79 79)⟩,⟨(R u27 Z1367 27),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2242,(R Z5556 u93 93),Z2242,Z2242⟩,⟨Z2946,(R Z6658 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z566 4),(R Z4180 u86 86),(R (R Z7473 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),(R (R Z5047 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2502,(R Z5784 u106 106),Z2502,Z2502⟩,⟨Z3203,(R Z6803 u47 47),Z3203,Z3203⟩⟩,⟨⟨(R Z967 u91 91),(R Z4404 u93 93),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z967 u91 91)⟩,⟨(R Z1946 u46 46),(R Z5182 u86 86),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2700,Z6106,Z2700,Z2700⟩,⟨Z3538,Z6957,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3784,(R Z7141 u46 46),(R u4 Z152 4)⟩,⟨Z1218,Z4694,(R (R (R Z7829 u46 46) u64 64) u128 128),Z1218⟩,⟨Z2079,Z5384,Z2079,Z2079⟩,⟨Z2865,Z6442,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4077 u15 15) u79 79),(R Z7349 u46 46),(R u68 Z365 68)⟩,⟨Z1450,(R (R (R Z4976 u15 15) u79 79) u93 93),Z1450,Z1450⟩,⟨Z2276,(R Z5653 u106 106),Z2276,Z2276⟩,⟨(R u121 Z2981 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4230,Z7503,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1787,(R Z5068 u86 86),Z1787,Z1787⟩,⟨Z2581,Z5842,Z2581,Z2581⟩,⟨(R Z3258 u128 128),Z6833,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z1004 68),Z4489,(R (R Z7672 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨Z1968,Z5204,Z1968,Z1968⟩,⟨(R u53 Z2722 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3575,(R (R Z7000 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3828,(R (R Z7187 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1302,Z4730,(R (R (R Z7851 u46 46) u64 64) u128 128),Z1302⟩,⟨(R Z2157 u46 46),Z5412,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2907 u128 128),(R (R Z6492 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4105 u15 15) u79 79),(R Z7395 u47 47),(R u65 Z422 65)⟩,⟨(R u14 Z1519 14),(R (R Z5006 u15 15) u79 79),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R Z2395 u106 106) u109 109),Z5697,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R u121 Z3037 121),Z6743,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4269,Z7534,(R (R u14 Z677 14) u46 46)⟩,⟨(R u4 Z1828 4),(R (R (R Z5105 u86 86) u93 93) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2635,Z5867,Z2635,Z2635⟩,⟨Z3357,Z6861,Z3357,Z3357⟩⟩,⟨⟨Z1077,Z4540,(R (R (R Z7729 u46 46) u64 64) u128 128),Z1077⟩,⟨Z2004,Z5259,Z2004,Z2004⟩,⟨(R u117 Z2743 117),Z6246,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3641,(R (R Z7036 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R (R Z7081 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1155,(R Z4579 u106 106),(R (R (R Z7765 u46 46) u64 64) u128 128),Z1155⟩,⟨Z2032,Z5311,Z2032,Z2032⟩,⟨(R u117 Z2780 117),Z6326,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z258,Z3876,(R (R Z7256 u64 64) u128 128),Z258⟩,⟨Z1339,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1339,Z1339⟩,⟨Z2225,(R Z5539 u93 93),Z2225,Z2225⟩,⟨(R u121 Z2934 121),(R (R Z6566 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4142 u86 86),(R (R Z7452 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1649 96),(R (R Z5028 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5770 u106 106),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3102,(R (R Z6778 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z885,Z4311,Z7592,Z885⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z5154 u86 86) u106 106),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2678,Z6022,Z2678,Z2678⟩,⟨Z3471,Z6910,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z7118,Z88⟩,⟨Z1180,Z4677,(R Z7805 u47 47),Z1180⟩,⟨Z2064,Z5362,Z2064,Z2064⟩,⟨(R u53 Z2822 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,(R (R (R Z4050 u15 15) u79 79) u86 86),(R (R Z7306 u64 64) u128 128),Z334⟩,⟨(R u27 Z1398 27),(R (R Z4948 u15 15) u79 79),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2248,(R Z5568 u93 93),Z2248,Z2248⟩,⟨(R u57 Z2950 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4186 u86 86),(R (R Z7482 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1734,(R (R Z5051 u15 15) u79 79),Z1734,Z1734⟩,⟨(R Z2506 u128 128),(R Z5788 u106 106),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R Z3207 u128 128),Z6809,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4410 u93 93),(R (R Z7642 u64 64) u128 128),(R u4 Z973 4)⟩,⟨(R Z1950 u46 46),(R Z5186 u86 86),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2705,Z6122,Z2705,Z2705⟩,⟨Z3545,(R Z6967 u46 46),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3792,Z7150,(R u68 Z160 68)⟩,⟨Z1235,Z4704,Z7835,Z1235⟩,⟨Z2083,Z5388,Z2083,Z2083⟩,⟨(R Z2880 u64 64),Z6450,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z7358 u46 46),(R u68 Z372 68)⟩,⟨(R Z1471 u61 61),(R (R (R Z4992 u15 15) u79 79) u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2289 u106 106),Z5662,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3002 57),Z6718,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4244,(R (R Z7511 u64 64) u128 128),(R u14 Z653 14)⟩,⟨Z1802,(R (R Z5074 u86 86) u93 93),Z1802,Z1802⟩,⟨Z2598,Z5852,Z2598,Z2598⟩,⟨Z3263,(R (R Z6838 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z1012 68),Z4498,(R Z7683 u46 46),(R u68 Z1012 68)⟩,⟨Z1972,(R Z5224 u93 93),Z1972,Z1972⟩,⟨(R u53 Z2728 53),Z6182,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3583,Z7009,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3835,Z7197,(R u1 Z180 1)⟩,⟨Z1311,(R (R (R (R Z4907 u15 15) u79 79) u86 86) u93 93),Z1311,Z1311⟩,⟨(R Z2161 u46 46),Z5416,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2911 u128 128),Z6514,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4112 u15 15) u79 79),Z7402,(R u65 Z430 65)⟩,⟨Z1553,(R (R Z5010 u15 15) u79 79),Z1553,Z1553⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5704,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3072,(R (R Z6747 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4286,(R Z7542 u46 46),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1836 4),(R (R Z5111 u86 86) u93 93),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2646,Z5954,Z2646,Z2646⟩,⟨Z3382,(R (R Z6868 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z1090,Z4550,(R Z7737 u46 46),Z1090⟩,⟨Z2009,Z5266,Z2009,Z2009⟩,⟨(R u117 Z2748 117),Z6270,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3651,(R (R Z7052 u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3721,Z7090,(R u65 Z31 65)⟩,⟨Z1160,(R Z4587 u106 106),(R Z7773 u47 47),Z1160⟩,⟨Z2040,(R (R Z5330 u93 93) u106 106),Z2040,Z2040⟩,⟨(R u117 Z2785 117),(R (R Z6345 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3880,(R (R Z7277 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨(R u27 Z1344 27),(R (R Z4932 u15 15) u79 79),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2233,(R (R Z5544 u93 93) u106 106),Z2233,Z2233⟩,⟨(R u121 Z2938 121),(R (R Z6600 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4150 u86 86) u106 106),Z7459,(R u4 Z551 4)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5039 u15 15) u79 79),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2485,(R Z5776 u106 106),Z2485,Z2485⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6785,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z914,(R (R Z4381 u93 93) u106 106),(R Z7601 u46 46),Z914⟩,⟨(R u117 Z1909 117),(R Z5160 u86 86),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2689,Z6042,Z2689,Z2689⟩,⟨Z3496,(R Z6928 u46 46),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3762,(R Z7125 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1186,Z4682,(R (R Z7811 u64 64) u128 128),Z1186⟩,⟨Z2068,(R Z5373 u106 106),Z2068,Z2068⟩,⟨(R u117 Z2836 117),Z6410,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4056 u15 15) u79 79),Z7323,(R u4 Z341 4)⟩,⟨(R u96 Z1431 96),(R (R (R Z4967 u15 15) u79 79) u93 93),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2261,(R Z5574 u93 93),Z2261,Z2261⟩,⟨(R u57 Z2954 57),(R (R Z6685 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4197 u93 93),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R Z1760 u106 106),(R (R Z5055 u15 15) u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5806,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z6817 u64 64) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4417 u93 93),(R Z7649 u47 47),(R u4 Z982 4)⟩,⟨Z1957,(R Z5191 u86 86),Z1957,Z1957⟩,⟨Z2710,Z6140,Z2710,Z2710⟩,⟨Z3550,(R Z6978 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3801,(R (R Z7166 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z4714,(R Z7840 u47 47),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u57 (R u45 Z2100 45) 57),Z5404,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨Z2891,Z6462,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4087 u15 15) u79 79),(R Z7366 u46 46),(R u68 Z379 68)⟩,⟨Z1505,(R (R Z4997 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2293,(R Z5669 u106 106),Z2293,Z2293⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6732,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u14 Z658 14),Z4250,Z7520,(R u14 Z658 14)⟩,⟨Z1814,(R Z5079 u86 86),Z1814,Z1814⟩,⟨Z2607,Z5858,Z2607,Z2607⟩,⟨Z3335,(R Z6845 u47 47),Z3335,Z3335⟩⟩,⟨⟨Z1023,Z4509,Z7688,Z1023⟩,⟨Z1976,(R Z5229 u93 93),Z1976,Z1976⟩,⟨(R u53 Z2735 53),Z6198,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3593,Z7017,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3841,(R (R Z7214 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1319,(R (R (R Z4912 u15 15) u79 79) u86 86),Z1319,Z1319⟩,⟨Z2198,(R Z5523 u93 93),Z2198,Z2198⟩,⟨(R u57 Z2918 57),(R (R Z6529 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4117 u15 15) u79 79),Z7414,(R u14 Z447 14)⟩,⟨(R u27 Z1571 27),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,(R Z5712 u106 106),Z2435,Z2435⟩,⟨Z3076,Z6759,Z3076,Z3076⟩⟩,⟨⟨(R u1 Z814 1),Z4292,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),(R (R Z5128 u86 86) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2660,Z5970,Z2660,Z2660⟩,⟨Z3413,(R (R Z6877 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z1099,(R Z4554 u106 106),(R Z7744 u46 46),Z1099⟩,⟨Z2014,(R Z5273 u106 106),Z2014,Z2014⟩,⟨(R u117 Z2752 117),Z6286,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3677,Z7062,Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36637 ok36637)
