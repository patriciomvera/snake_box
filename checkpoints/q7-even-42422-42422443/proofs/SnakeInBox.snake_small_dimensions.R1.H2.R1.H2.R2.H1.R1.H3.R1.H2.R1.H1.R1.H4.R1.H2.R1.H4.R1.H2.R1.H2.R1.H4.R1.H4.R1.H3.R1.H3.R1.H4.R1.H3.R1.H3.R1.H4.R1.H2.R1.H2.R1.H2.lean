import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s28143 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (node (lf 368683) (lf 1035922479140995116) (lf 368683) (lf 368683)) (node (lf 100344827885064449117683724) (lf 1130511269615927332) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114734831) (lf 7674593214670058078230) (lf 17114734831) (lf 17114734831))) (node (node (lf 7379454317793767374980) (lf 1035922481355735084) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170899) (lf 8412634131997808754742) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 1022431477910601798) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023607) (lf 990882084149493796) (lf 2023607) (lf 2023607))) (node (node (lf 1237015) (lf 963872583899070522) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 9372026965513663807564) (lf 12416639145) (lf 12416639145)) (node (lf 14832853197) (lf 792716007319142422) (lf 14832853197) (lf 14832853197)) (lf 3162391)) (node (node (lf 2885984291) (lf 1026940568519524357) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 1022413882368851988) (lf 55531042086981) (lf 55531042086981)) (node (lf 8781695141208057757862) (lf 990899679691243588) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342661))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 7527091336166825705524) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 1044959919260631078) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085498367650955440) (lf 8191210135125922136086) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9887652990688889487364) (lf 963869285364187188) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568025196665124454420) (lf 9371972910223507357750) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 828740406157443084) (lf 119311441649815) (lf 119311441649815)) (node (lf 135256306548920) (lf 8560280138883256778800) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 2214797333) (lf 112159246417996) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276699) (lf 9372026971011221946454) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612375) (lf 891797398144729114) (lf 140202699612375) (lf 140202699612375)) (lf 3162407)) (node (node (lf 125905424130211) (lf 1080989263820882020) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023060679) (lf 1022408384944848918) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145189) (lf 738671705165398036) (lf 16175145189) (lf 16175145189)) (lf 3260753))) (node (node (node (lf 319495) (lf 100064618266629) (lf 319495) (lf 319495)) (node (lf 1062946280693907596) (lf 8412634130898297126964) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174948557) (lf 124807320944700) (lf 16174948557) (lf 16174948557)) (node (lf 2007219) (lf 90163980304416) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 837769595174993974) (lf 3288473613) (lf 3288473613)) (node (lf 65424767508519) (lf 1144016568389894202) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549287205854838808) (lf 7969669056758351577100) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 140203773386943) (lf 8117459212916736180292) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10404369013426299748362) (lf 1144026464598868044) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 516155) (lf 1022413881831981068) (lf 516155) (lf 516155)) (node (lf 1876195) (lf 747687707626749988) (lf 1876195) (lf 1876195)) (lf 3211569)) (node (node (lf 6912663591) (lf 7527082324569524437036) (lf 6912663591) (lf 6912663591)) (node (lf 7047094345) (lf 137999044313114) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 7305658332095684329492) (lf 2056429) (lf 2056429)) (lf 3342681))) (node (node (node (lf 79791760605869320014184452) (lf 918828890909671468) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686381) (lf 8855464075059188760628) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 124809468690492) (lf 14698569923) (lf 14698569923)) (node (lf 7852564565) (lf 936856480001851424) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403094675) (lf 1035927978913873974) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 981896874993287244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350227) (lf 8191246158425383026700) (lf 122610379350227) (lf 122610379350227)) (lf 3383707)) (node (node (lf 2214813719) (lf 139646903238740) (lf 2214813719) (lf 2214813719)) (node (lf 12752191664) (lf 16845488188) (lf 12752191664) (lf 12752191664)) (node (lf 9003074085041039229092) (lf 999900281876234296) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326265)) (node (node (lf 3825541157) (lf 837764094328520748) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 124807857881120) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 693636810013884438) (lf 7584194637) (lf 7584194637)) (lf 3424615)))) (node (node (node (node (lf 548883) (lf 3506545) (lf 548883) (lf 548883)) (node (lf 352267) (lf 8412679162496524402732) (lf 352267) (lf 352267)) (node (lf 112713566560397) (lf 1044959919126413348) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161873) (lf 8191147084731138834454) (lf 7584161873) (lf 7584161873))) (node (node (lf 5033271307) (lf 1144008872412823596) (lf 5033271307) (lf 5033271307)) (node (lf 12550824099) (lf 981884780365381686) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470487) (lf 1044959921408114758) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577781975) (lf 8117504231320823922724) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782161559) (lf 1026922978682372154) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515701) (lf 1026940568519524436) (lf 1515701) (lf 1515701)) (node (lf 69825364451415) (lf 882787999866716182) (lf 69825364451415) (lf 69825364451415)) (lf 3490079)) (node (node (lf 12013887651) (lf 1035947769988956250) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 137998641889300) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 999907978457628742) (lf 62129454243941) (lf 62129454243941)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 9371765743541136310324) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1504253957957566534) (lf 1022431476434206768) (lf 1504253957957566534) (lf 1504253957957566534)) (node (lf 958515) (lf 8560226081394077073430) (lf 958515) (lf 958515))) (node (node (lf 13758472331) (lf 1026919680013271092) (lf 13758472331) (lf 13758472331)) (node (lf 101716973625493) (lf 918836584202731578) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 891790800940744716) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 1044936275599523896) (lf 2089211) (lf 2089211))) (node (node (lf 5972959257) (lf 981896877879017548) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998013082) (lf 8855473103149164445786) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14967054545) (lf 91268994875424) (lf 14967054545) (lf 14967054545)) (lf 3326247)) (node (node (lf 99517413531813) (lf 1144039658738401380) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 124804636573718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145161) (lf 882786895388737556) (lf 16175145161) (lf 16175145161)) (lf 3424597))) (node (node (node (lf 1368199) (lf 117656804573189) (lf 1368199) (lf 1368199)) (node (lf 166029477363750) (lf 963869282075836468) (lf 166029477363750) (lf 166029477363750)) (node (lf 1080978823225868432) (lf 138001863180348) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023603) (lf 999890383049900064) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 100061195714565) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855654) (lf 9371909862027747311674) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384921) (lf 990868890009731084) (lf 14564384921) (lf 14564384921)) (node (lf 1148555359906676926) (lf 8560226106682844512324) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14698111115) (lf 119855693643860) (lf 14698111115) (lf 14698111115)) (node (lf 8523341879) (lf 1022431474018287628) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 1044925283033743396) (lf 1876069) (lf 1876069)) (lf 3391797)) (node (node (lf 127005875298467) (lf 8855247897879028072492) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 1130507970409906202) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 882786895388966932) (lf 2056431) (lf 2056431)) (lf 3473755))) (node (node (node (lf 1384583) (lf 94567060373548) (lf 1384583) (lf 1384583)) (node (lf 1080961228892078224) (lf 9372026952319524274228) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 46734814781461) (lf 138004279394364) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007221) (lf 1044943972181000224) (lf 2007221) (lf 2007221))) (node (node (lf 12013723795) (lf 1080963975187660854) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1144026463994544204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 675621317495668756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260681)) (node (node (lf 6375612439) (lf 981902375571374166) (lf 6375612439) (lf 6375612439)) (node (lf 13356277955) (lf 124807724253252) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 114358739402812) (lf 1892455) (lf 1892455)) (lf 3473723)) (node (node (lf 7046897705) (lf 8486340038001930223660) (lf 7046897705) (lf 7046897705)) (node (lf 14698504331) (lf 124809334456352) (lf 14698504331) (lf 14698504331)) (node (lf 7315693613) (lf 8559982887014198624278) (lf 7315693613) (lf 7315693613)) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 8486484153190006341676) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 137999849848870) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312604388730732592) (lf 8191183113528157863958) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13624254603) (lf 837768495797583924) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834773) (lf 8855401025763917086774) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215052822) (lf 1130531063778312272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577798329) (lf 7231979452087373643814) (lf 16577798329) (lf 16577798329))) (node (node (lf 7896026202252887867526) (lf 1080966174076698682) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515673) (lf 1144039658134208596) (lf 1515673) (lf 1515673)) (node (lf 8523604059) (lf 990874390923804694) (lf 8523604059) (lf 8523604059)) (lf 3244321)) (node (node (lf 55528894275619) (lf 1080983764853276679) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026930679425286276) (lf 1022425976996937748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960348811304) (lf 999917874062278744) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3457357))) (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (node (lf 97318390292645) (lf 8043618184630142189620) (lf 97318390292645) (lf 97318390292645)) (node (lf 183624750678086) (lf 1044959919931719728) (lf 183624750678086) (lf 183624750678086)) (node (lf 811091) (lf 855768595756744730) (lf 811091) (lf 811091))) (node (node (lf 13758734477) (lf 1035926879402246196) (lf 13758734477) (lf 13758734477)) (node (lf 1098979476296319140) (lf 8486421110491804434490) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076770979996205891734) (lf 999877191997833228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 892989) (lf 990896377800671292) (lf 892989) (lf 892989))) (node (node (lf 14563877015) (lf 1035940071326973957) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 9372026978707803340900) (lf 4094124085) (lf 4094124085)) (node (lf 14899970264) (lf 104463134605344) (lf 14899970264) (lf 14899970264)) (lf 3457325)) (node (node (lf 6641602578041397330052) (lf 1144040757645852677) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 1022431474689376278) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 738671706776043540) (lf 893003) (lf 893003)) (lf 3424599))) (node (node (node (lf 335877) (lf 139647037456389) (lf 335877) (lf 335877)) (node (lf 1450033) (lf 1144013269855010868) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 114355853721660) (lf 5704933443) (lf 5704933443)) (node (lf 1859795) (lf 101159096746016) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 963870384875814966) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 9371927876426256826426) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52233044189267) (lf 7010510422517748121612) (lf 52233044189267) (lf 52233044189267)) (node (lf 3162371) (lf 8117504250012521594950) (lf 3162371) (lf 3162371))) (node (node (lf 14832328853) (lf 125353386082388) (lf 14832328853) (lf 14832328853)) (node (lf 17114325179) (lf 137998776778774) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 990883187016826918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408183)) (node (node (lf 1035927981128999046) (lf 819749695819005996) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15638012101) (lf 124805575901216) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 1044916484390223892) (lf 1859755) (lf 1859755)) (lf 3514795))) (node (node (node (lf 1384581) (lf 981879285692973100) (lf 1384581) (lf 1384581)) (node (lf 3557187619) (lf 8043618185729653817398) (lf 3557187619) (lf 3557187619)) (node (lf 51132995510293) (lf 1130525565012131902) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800663) (lf 7010510435711887654948) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 918836583665713157) (lf 1220629) (lf 1220629)) (node (lf 1405154423445192728) (lf 8855401037858544992332) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9224371956382669815962) (lf 855765302590816276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244301)) (node (node (lf 6375858203) (lf 1035945568885194757) (lf 6375858203) (lf 6375858203)) (node (lf 14161600707) (lf 122055320952926) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238713586335782) (lf 127552879132732) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3244349)) (node (node (lf 15637749927) (lf 7896125292435443646508) (lf 15637749927) (lf 15637749927)) (node (lf 51132458688581) (lf 127558583386144) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177957) (lf 882787994900365334) (lf 16175177957) (lf 16175177957)) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 8855464070661142249516) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 1022425978204897318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789224625) (lf 936831191234347030) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476885643) (lf 98964972666932) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 8855419040162426601526) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 1130531064717836382) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443449529) (lf 7674728336952530599984) (lf 16443449529) (lf 16443449529))) (node (node (lf 1677910037) (lf 1144016568860000314) (lf 1677910037) (lf 1677910037)) (node (lf 11584834534455803985946) (lf 8855419057754612645974) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1040479) (lf 792718206342397978) (lf 1040479) (lf 1040479)) (lf 3195173)) (node (node (lf 88253503491431971867082756) (lf 1035953265466703877) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6912794691) (lf 1022439171136667668) (lf 6912794691) (lf 6912794691)) (node (lf 16175145191) (lf 6789077440436839301140) (lf 16175145191) (lf 16175145191)) (lf 3440975))) (node (node (node (lf 1351813) (lf 3539327) (lf 1351813) (lf 1351813)) (node (lf 130304007577741) (lf 9371783757939645825076) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965257) (lf 1022425979412856888) (lf 7583965257) (lf 7583965257)) (node (lf 2023669) (lf 8191210137324945391642) (lf 2023669) (lf 2023669))) (node (node (lf 9664848006) (lf 1144013269854748677) (lf 9664848006) (lf 9664848006)) (node (lf 1098979476296204436) (lf 981886979388637242) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106603545) (lf 7305577262904345001996) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800639) (lf 1044942872669356092) (lf 8523800639) (lf 8523800639))) (node (node (lf 1269787) (lf 1080976069815566412) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1022398488668962828) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 118756785979424) (lf 827491) (lf 827491)) (lf 3408175)) (node (node (lf 8412526040113757855876) (lf 1144046255673950320) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416069) (lf 999881587292880918) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 7674584206371291693076) (lf 614443) (lf 614443)) (lf 3211609))) (node (node (node (lf 598033) (lf 819749699107340332) (lf 598033) (lf 598033)) (node (lf 7583703057) (lf 8412697181293080428596) (lf 7583703057) (lf 7583703057)) (node (lf 6107586579) (lf 138003205521468) (lf 6107586579) (lf 6107586579)) (node (lf 2007157) (lf 120952453562400) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 1026920779524898870) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 8855473085556978401338) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287955625000986) (lf 7674638245168773726220) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293443) (lf 8560280156475442823248) (lf 3293443) (lf 3293443))) (node (node (lf 120956615032972) (lf 131948912214021) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819308721) (lf 124805710987302) (lf 12819308721) (lf 12819308721)) (node (lf 134705812644037) (lf 990888684574965808) (lf 134705812644037) (lf 134705812644037)) (lf 3211577)) (node (node (lf 3288670247) (lf 8486322023603420708908) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 6644269088) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 7674737328758622568468) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506533))) (node (node (node (lf 1646737) (lf 1026915279751708679) (lf 1646737) (lf 1646737)) (node (lf 3691405331) (lf 9371783759039157452854) (lf 3691405331) (lf 3691405331)) (node (lf 102762974708232082422267924) (lf 1022431477776384068) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986667575) (lf 8117396144929766834212) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981059645284720644) (lf 102263507550266) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717107974297) (lf 9371927886321861476428) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241869901) (lf 1044916486940721172) (lf 6241869901) (lf 6241869901)) (lf 3195157)) (node (node (lf 1288081174635429910) (lf 1080981567239487574) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 55531042021443) (lf 1022399588717477908) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805324288199) (lf 990896381156360254) (lf 135805324288199) (lf 135805324288199)) (lf 3178821)) (node (node (lf 12416589993) (lf 9371864818334892130348) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 124805576097828) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 738672806287671318) (lf 15906676909) (lf 15906676909)) (lf 3457387))))) (node (node (node (node (node (lf 155659) (lf 3408241) (lf 155659) (lf 155659)) (node (lf 3959791659) (lf 1080958476085788716) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947084) (lf 1022425978070679588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 8191102048734865047574) (lf 17114718439) (lf 17114718439))) (node (node (lf 1138699) (lf 1080958477495304236) (lf 1138699) (lf 1138699)) (node (lf 12550856883) (lf 8486421108292781178934) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 1022435875957178438) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 1044925280483246116) (lf 17114783975) (lf 17114783975))) (node (node (lf 5838675991) (lf 981886982408585274) (lf 5838675991) (lf 5838675991)) (node (lf 12416639129) (lf 981902372551442516) (lf 12416639129) (lf 12416639129)) (node (lf 1810637) (lf 828744804338171926) (lf 1810637) (lf 1810637)) (lf 3211543)) (node (node (lf 11208532131) (lf 1026940570734198874) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 1022418280415428628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076843046387410583718) (lf 999906878946000964) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162439))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 8043600170231632674868) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436432455) (lf 96763667513392) (lf 5436432455) (lf 5436432455)) (node (lf 1085497268139327664) (lf 8117450180428713984022) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 9887797105876965343236) (lf 981883680853491717) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716973740197) (lf 8855473083357955145782) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 78074721304588) (lf 135804250415255) (lf 135804250415255)) (node (lf 1108019664322756792) (lf 8560289146082511536176) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3825410069) (lf 963882479369502796) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 8486529214475047567450) (lf 105015911211163) (lf 105015911211163)) (node (lf 139652943790294) (lf 936833394418515994) (lf 139652943790294) (lf 139652943790294)) (lf 3211559)) (node (node (lf 99517413499043) (lf 1080989263955099748) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 1022413882503069718) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789388489) (lf 747678904554356756) (lf 132506789388489) (lf 132506789388489)) (lf 3342673))) (node (node (node (lf 581639) (lf 112159246352389) (lf 581639) (lf 581639)) (node (lf 1062944631225090188) (lf 8486421107193269551156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432081) (lf 138001460478012) (lf 14027432081) (lf 14027432081)) (node (lf 2056439) (lf 828753594659684384) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 837769595309211702) (lf 5435957261) (lf 5435957261)) (node (lf 30239992635415) (lf 8043744288718243676218) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549287205720621080) (lf 747674506507845644) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 1148555360443678942) (lf 8191246189211708604484) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12550627475) (lf 117653516222469) (lf 12550627475) (lf 12550627475)) (node (lf 8523341883) (lf 76972458213388) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 90169483427876) (lf 1892579) (lf 1892579)) (lf 3260721)) (node (node (lf 88859811120682653817520134) (lf 810742496564248620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047159881) (lf 1022413882771505178) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 7674674278363839266836) (lf 1941707) (lf 1941707)) (lf 3359067))) (node (node (node (lf 1106053) (lf 918828891043889196) (lf 1106053) (lf 1106053)) (node (lf 132503030833297) (lf 9371972909123995729972) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 138003608223804) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 1044942872669356064) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013707411) (lf 1080963973643681797) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1026932871938080844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 8560181039900245147660) (lf 122610245066955) (lf 122610245066955)) (lf 3178761)) (node (node (lf 4228128795) (lf 139646433132551) (lf 4228128795) (lf 4228128795)) (node (lf 1507504) (lf 104463134908478) (lf 1507504) (lf 1507504)) (node (lf 8707908163813707907236) (lf 104463134605372) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359035)) (node (node (lf 7046766629) (lf 7896044227642150830124) (lf 7046766629) (lf 7046766629)) (node (lf 14698520779) (lf 124808529051680) (lf 14698520779) (lf 14698520779)) (node (lf 7584194605) (lf 7010456384819777716246) (lf 7584194605) (lf 7584194605)) (lf 3457383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959775243) (lf 8855401020266358947884) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301381) (lf 1022413883576811558) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584161841) (lf 8560081966206000955414) (lf 7584161841) (lf 7584161841))) (node (node (lf 9597722763) (lf 819754097153851444) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 1080963973643927606) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1022435876628267088) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 8560280132286187012132) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 1035930177802911802) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622761) (lf 1035947767908483156) (lf 12416622761) (lf 12416622761)) (node (lf 6376087639) (lf 891795199121473558) (lf 6376087639) (lf 6376087639)) (lf 3522847)) (node (node (lf 8338730055520019054755) (lf 1035947770123173978) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 1022421578950361108) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227529) (lf 1044943974731415622) (lf 62129454227529) (lf 62129454227529)) (lf 3375437))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 90673421184014633310388236) (lf 7527109350565335220276) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 183623811153990) (lf 1130517867491098672) (lf 183623811153990) (lf 183623811153990)) (node (lf 974947) (lf 8560280124589605617686) (lf 974947) (lf 974947))) (node (node (lf 11611021453) (lf 1026919680147488820) (lf 11611021453) (lf 11611021453)) (node (lf 134702591025301) (lf 7896125300132025040954) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 936826797214531596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056411) (lf 8117450199120411656248) (lf 2056411) (lf 2056411))) (node (node (lf 5973155865) (lf 981896878013235276) (lf 5973155865) (lf 5973155865)) (node (lf 1126002723126591642) (lf 9371981937213971415130) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832836817) (lf 96766553096224) (lf 14832836817) (lf 14832836817)) (lf 3375405)) (node (node (lf 125905692598437) (lf 1080990361923141637) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575462789254) (lf 137998776107030) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175145129) (lf 936830091722489876) (lf 16175145129) (lf 16175145129)) (lf 3473749))) (node (node (node (lf 1630343) (lf 126452897726469) (lf 1630343) (lf 1630343)) (node (lf 166030416937002) (lf 981883680853753908) (lf 166030416937002) (lf 166030416937002)) (node (lf 1728595) (lf 108858295500860) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 1044926379994693664) (lf 2056419) (lf 2056419))) (node (node (lf 9731956877) (lf 100064484294710) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 8412697184591615311930) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777865) (lf 7010501415318493364236) (lf 1777865) (lf 1777865)) (node (lf 9408965512754617893054) (lf 8560262135479863541828) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14698373275) (lf 119855827861588) (lf 14698373275) (lf 14698373275)) (node (lf 8523341879) (lf 1022435872064864268) (lf 8523341879) (lf 8523341879)) (node (lf 59930430971941) (lf 91268995055654) (lf 59930430971941) (lf 59930430971941)) (lf 3424565)) (node (node (lf 819747502366670982) (lf 9371756731943835041836) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15638012103) (lf 1022424877887946778) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 936830091722719252) (lf 1958091) (lf 1958091)) (lf 3490139))) (node (node (node (lf 1646727) (lf 963864884028997637) (lf 1646727) (lf 1646727)) (node (lf 1466419) (lf 7527109351664846848054) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 1022424880303865918) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443547829) (lf 990906273405468704) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 1144014369366392837) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 8043744298613848326220) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 81373390176276) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293449)) (node (node (lf 6375858209) (lf 1026938369496236037) (lf 6375858209) (lf 6375858209)) (node (lf 13624713411) (lf 124807858470982) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 118756785979452) (lf 57731273252903) (lf 57731273252903)) (lf 3506491)) (node (node (lf 11342766245) (lf 8855274919476792344620) (lf 11342766245) (lf 11342766245)) (node (lf 981896882577490058) (lf 122052435230752) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 893005) (lf 828744798566613014) (lf 893005) (lf 893005)) (lf 3228009)))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 8855419034664868462636) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 1022421580158320678) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192074449) (lf 8560117995003019984918) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403045515) (lf 918833285130780677) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286629) (lf 9371909859828724056118) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038389123694614) (lf 999917871176597592) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577667257) (lf 7969930279830390702118) (lf 16577667257) (lf 16577667257))) (node (node (lf 963870386017198214) (lf 1080966172666970119) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1531963) (lf 1080990361923141716) (lf 1531963) (lf 1531963)) (node (lf 8523604055) (lf 999881590178562070) (lf 8523604055) (lf 8523604055)) (lf 3277089)) (node (node (lf 55528357437477) (lf 1080983766396960858) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026932878448541828) (lf 1022431474555158548) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282160193960214593576) (lf 999920073085534300) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3490125))) (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (node (lf 97318390292621) (lf 8412553066105004310580) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 101161714024504) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 999883785980084250) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 1080962874132037637) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098979476296319124) (lf 8855355991966666555450) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061472918) (lf 666609712812425228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 761917) (lf 999903577189630012) (lf 761917) (lf 761917))) (node (node (lf 12416393365) (lf 1035940073407561804) (lf 12416393365) (lf 12416393365)) (node (lf 4094124077) (lf 9372026979807314968678) (lf 4094124077) (lf 4094124077)) (node (lf 14899970256) (lf 107761669537824) (lf 14899970256) (lf 14899970256)) (lf 3506477)) (node (node (lf 8412490009117514285188) (lf 1144040758115811430) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 1022435872735952918) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 7010501419716539875348) (lf 892971) (lf 892971)) (lf 3473751))) (node (node (node (lf 598021) (lf 810742499852582956) (lf 598021) (lf 598021)) (node (lf 3288702993) (lf 8043744285419708792884) (lf 3288702993) (lf 3288702993)) (node (lf 5704933395) (lf 124808529051708) (lf 5704933395) (lf 5704933395)) (node (lf 1859763) (lf 882806686598234144) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 981884780365135877) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 8486529196882861523002) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398278219) (lf 7231871351402665394188) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195139) (lf 8191291226307494019142) (lf 3195139) (lf 3195139))) (node (node (lf 14832328845) (lf 126450682986501) (lf 14832328845) (lf 14832328845)) (node (lf 17114325175) (lf 124804905680922) (lf 17114325175) (lf 17114325175)) (node (lf 107598678076771388835266596) (lf 999890386271584294) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424567)) (node (node (lf 1035927981061849222) (lf 7896026213243641315372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564335817) (lf 124805710135328) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 7305793440084505690132) (lf 2056395) (lf 2056395)) (lf 3375461))) (node (node (node (lf 1646725) (lf 981879285827190828) (lf 1646725) (lf 1646725)) (node (lf 3557187603) (lf 8412553067204515938358) (lf 3557187603) (lf 3557187603)) (node (lf 64327135043605) (lf 1044959920871243838) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 7674593222366639472676) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801155093) (lf 918836587491065914) (lf 46732801155093) (lf 46732801155093)) (node (lf 1405154423310975000) (lf 9371909871923351961676) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1810525) (lf 882786900355088404) (lf 1810525) (lf 1810525)) (lf 3260685)) (node (node (lf 6375858199) (lf 1035945570965700694) (lf 6375858199) (lf 6375858199)) (node (lf 14161633475) (lf 124809469083742) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238163494748198) (lf 882809990099271742) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3350935)) (node (node (lf 11879653541) (lf 8043699245025388494892) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 1022408385884373028) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 936831191234117654) (lf 16175177933) (lf 16175177933)) (lf 3359083)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 9371972904725949218860) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 1022431475763118118) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367919587536) (lf 972859988790181910) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624369291) (lf 98965106884660) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593337380) (lf 9371927874227233570870) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 675618018826567692) (lf 122610110881991) (lf 122610110881991)) (node (lf 15638143161) (lf 8560172052492199690288) (lf 15638143161) (lf 15638143161))) (node (node (lf 2214797335) (lf 1144016568994218042) (lf 2214797335) (lf 2214797335)) (node (lf 11584825526706189451290) (lf 9371927891819419615318) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14967070935) (lf 84671925288986) (lf 14967070935) (lf 14967070935)) (lf 3227941)) (node (node (lf 88255274378863047984037892) (lf 1035953267547095140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687883331) (lf 1044959918052671508) (lf 56630687883331) (lf 56630687883331)) (node (lf 132506789404841) (lf 675621311992741908) (lf 132506789404841) (lf 132506789404841)) (lf 3457359))) (node (node (node (lf 1613957) (lf 3211649) (lf 1613957) (lf 1613957)) (node (lf 792728653582860428) (lf 918833285667848244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965201) (lf 990893079735795768) (lf 7583965201) (lf 7583965201)) (node (lf 2056437) (lf 8191246166121964421146) (lf 2056437) (lf 2056437))) (node (node (lf 9597698182) (lf 1144013270325116980) (lf 9597698182) (lf 9597698182)) (node (lf 1499191) (lf 1026922976333430842) (lf 1499191) (lf 1499191)) (node (lf 1549287205854937160) (lf 7674512144379207122956) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 8523604031) (lf 1044949469739221052) (lf 8523604031) (lf 8523604031))) (node (node (lf 6107389979) (lf 1144026463994478597) (lf 6107389979) (lf 6107389979)) (node (lf 4228341815) (lf 124803965255692) (lf 4228341815) (lf 4228341815)) (node (lf 843875) (lf 120955809267744) (lf 843875) (lf 843875)) (lf 3440943)) (node (node (lf 1368103) (lf 1144046255204073479) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 1022439171270885398) (lf 5973286981) (lf 5973286981)) (node (lf 1630362445313294378) (lf 8117306064141126238228) (lf 1630362445313294378) (lf 1630362445313294378)) (lf 3227993))) (node (node (node (lf 335897) (lf 819749699241558060) (lf 335897) (lf 335897)) (node (lf 11216124826914660876304) (lf 8486484157588052852788) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698602707) (lf 120952923586620) (lf 14698602707) (lf 14698602707)) (node (lf 958565) (lf 122052099407904) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 1026920779659116598) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 9371981919621785370682) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955624935450) (lf 8560081960708442816524) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3416479) (lf 8560289163674697580624) (lf 3416479) (lf 3416479))) (node (node (lf 14765211796) (lf 131950321729620) (lf 14765211796) (lf 14765211796)) (node (lf 12752191664) (lf 124806382075952) (lf 12752191664) (lf 12752191664)) (node (lf 134705812644005) (lf 999895883829723184) (lf 134705812644005) (lf 134705812644005)) (lf 3227961)) (node (node (lf 3825541159) (lf 8855256905078282829868) (lf 3825541159) (lf 3825541159)) (node (lf 630859) (lf 15234203680) (lf 630859) (lf 630859)) (node (lf 1941613) (lf 8560262109091584475156) (lf 1941613) (lf 1941613)) (lf 3539301))) (node (node (node (lf 1384601) (lf 1026915282100977708) (lf 1384601) (lf 1384601)) (node (lf 12282405043) (lf 918834385179476022) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 1022435875822960708) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089207) (lf 855774093315112996) (lf 2089207) (lf 2089207))) (node (node (lf 12147925139) (lf 102263641767994) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 8855464088253328293964) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 693636815516811286) (lf 6241820749) (lf 6241820749)) (lf 3277077)) (node (node (lf 158331889188880) (lf 1080981567373705302) (lf 158331889188880) (lf 158331889188880)) (node (lf 46734412161093) (lf 124804502126612) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 999903580411117630) (lf 128108608413863) (lf 128108608413863)) (lf 3195205)) (node (node (lf 15637815465) (lf 963864884029325356) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140365) (lf 137999715631140) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906480301) (lf 747680005542428694) (lf 15906480301) (lf 15906480301)) (lf 3506539))))) (node (node (node (node (node (lf 548875) (lf 3457393) (lf 548875) (lf 548875)) (node (lf 352291) (lf 1144008871808499756) (lf 352291) (lf 352291)) (node (lf 100344827939107644646129676) (lf 1022431475628900388) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139654084813030) (lf 792716001816215574) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1812045835) (lf 1144008871808172037) (lf 1812045835) (lf 1812045835)) (node (lf 12282388643) (lf 8855355989767643299894) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 1130524466037358662) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783959) (lf 7231979450987862016036) (lf 17114783959) (lf 17114783959))) (node (node (lf 5838921751) (lf 1026922976333217797) (lf 5838921751) (lf 5838921751)) (node (lf 12416622761) (lf 1080981565829988436) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 82472902033430) (lf 1826911) (lf 1826911)) (lf 3277083)) (node (node (lf 12013838499) (lf 1026940570868416602) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 81370504724500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 972886380693356614) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260743))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 8412535051706494795828) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376005703) (lf 124806381404208) (lf 6376005703) (lf 6376005703)) (node (lf 958563) (lf 8191246163922941165590) (lf 958563) (lf 958563))) (node (node (lf 9887797121270329483268) (lf 981883683739484212) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101716973740181) (lf 9371981917422762115126) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976631447) (lf 855762003921715212) (lf 122609976631447) (lf 122609976631447)) (node (lf 135255501242552) (lf 936849882932019256) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 5972893717) (lf 963882479503720524) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998078634) (lf 8855464095949909688410) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14967087321) (lf 990876589947060250) (lf 14967087321) (lf 14967087321)) (lf 3227943)) (node (node (lf 125905692565667) (lf 1144039658134208517) (lf 125905692565667) (lf 125905692565667)) (node (lf 963880284776317062) (lf 1022418280549646358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241481) (lf 828743699054985236) (lf 15638241481) (lf 15638241481)) (lf 3375445))) (node (node (node (lf 1171591) (lf 112159112134663) (lf 1171591) (lf 1171591)) (node (lf 1062946280693858444) (lf 8855355988668131672116) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948553) (lf 107758783856700) (lf 16174948553) (lf 16174948553)) (node (lf 2023651) (lf 882796790993436704) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 918834388467810358) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 8486466146488078221370) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 828739301008474124) (lf 14564384969) (lf 14564384969)) (node (lf 1148555360443678910) (lf 8560181070686570725444) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14698111123) (lf 117656804573268) (lf 14698111123) (lf 14698111123)) (node (lf 8523341883) (lf 1022424876948422668) (lf 8523341883) (lf 8523341883)) (node (lf 1859779) (lf 855774098683838500) (lf 1859779) (lf 1859779)) (lf 3309873)) (node (node (lf 127004935774371) (lf 8043591158634331406380) (lf 127004935774371) (lf 127004935774371)) (node (lf 13490512069) (lf 84669039607834) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 8117396136133673811988) (lf 1941675) (lf 1941675)) (lf 3391835))) (node (node (node (lf 1187975) (lf 94563637493765) (lf 1187975) (lf 1187975)) (node (lf 16174686377) (lf 8855473082258443518004) (lf 16174686377) (lf 16174686377)) (node (lf 981902380672499858) (lf 127550328954940) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852433461) (lf 936857579513495584) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161191059) (lf 1080963975053443126) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 1035940071327039564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 8560226075896518934540) (lf 122610245066907) (lf 122610245066907)) (lf 3211529)) (node (node (lf 6375612443) (lf 139647037456468) (lf 6375612443) (lf 6375612443)) (node (lf 4765294659) (lf 138001461133374) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 107761669537852) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391803)) (node (node (lf 3825606697) (lf 8043618180232095678508) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 124809065988128) (lf 13758980235) (lf 13758980235)) (node (lf 893029) (lf 7305604289999667413014) (lf 893029) (lf 893029)) (lf 3506535)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 9371909854331165917228) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323589) (lf 91266109374502) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454063665) (lf 828744798835245078) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403029131) (lf 819754097288069172) (lf 10403029131) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 1144014369366638646) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151174) (lf 1022439175163199568) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 855775192826740774) (lf 16577650871) (lf 16577650871))) (node (node (lf 819738705199775878) (lf 1035930177937129530) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416622745) (lf 1080983764853276756) (lf 12416622745) (lf 12416622745)) (node (lf 8523604059) (lf 936831195395260438) (lf 8523604059) (lf 8523604059)) (lf 3178785)) (node (node (lf 1351717) (lf 1080983764853276677) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 1022424877485293588) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807456308923179341512744) (lf 990906276761010256) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391821))) (node (node (node (lf 106501) (lf 3359103) (lf 106501) (lf 106501)) (node (lf 90673421238057828838834188) (lf 837768492375031860) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 183624750727242) (lf 1022435874480783408) (lf 183624750727242) (lf 183624750727242)) (node (lf 974931) (lf 8560289131788860375062) (lf 974931) (lf 974931))) (node (node (lf 13758505101) (lf 1035926877187244037) (lf 13758505101) (lf 13758505101)) (node (lf 134702322458773) (lf 8043699252721969889338) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 972855594233561100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 8117504242315940200504) (lf 2056379) (lf 2056379))) (node (node (lf 10268893333) (lf 1026932874152804428) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 9372026973210245202010) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122060556402896) (lf 101164599672864) (lf 122060556402896) (lf 122060556402896)) (lf 3391789)) (node (node (lf 125906229469349) (lf 1080990363332509798) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575395639430) (lf 1022424877619511318) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8855486620552901755048) (lf 972858889278324756) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490133))) (node (node (node (lf 139269) (lf 131950455947269) (lf 139269) (lf 139269)) (node (lf 166030416936998) (lf 1026919677798547508) (lf 166030416936998) (lf 166030416936998)) (node (lf 5839167571) (lf 124807857881148) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 936845484885409824) (lf 2056403) (lf 2056403))) (node (node (lf 11879456911) (lf 963870381587218437) (lf 11879456911) (lf 11879456911)) (node (lf 93696104703966975552176150) (lf 8486484160886587736122) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777817) (lf 7305649320498383061004) (lf 1777817) (lf 1777817)) (node (lf 1040497) (lf 8191345268403510935620) (lf 1040497) (lf 1040497))) (node (node (lf 981886983751221386) (lf 125351037140997) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1040447) (lf 1022439170599796748) (lf 1040447) (lf 1040447)) (node (lf 57731139018789) (lf 855775198195466278) (lf 57731139018789) (lf 57731139018789)) (lf 3473717)) (node (node (lf 1035920284480454790) (lf 6863008545114027376684) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399365) (lf 1022439171539320858) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 972858889278554132) (lf 1958059) (lf 1958059)) (lf 3539291))) (node (node (node (lf 1187973) (lf 963864887183458348) (lf 1187973) (lf 1187973)) (node (lf 3691421747) (lf 837769591886659638) (lf 3691421747) (lf 3691421747)) (node (lf 51133264076821) (lf 1130512370872401982) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023543) (lf 1044949469739221024) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1144014369836744758) (lf 12013756563) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 8412679180088710447180) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029609626) (lf 738671712278970388) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326217)) (node (node (lf 4228079639) (lf 1026938371710943318) (lf 4228079639) (lf 4228079639)) (node (lf 14161584323) (lf 138001998004294) (lf 14161584323) (lf 14161584323)) (node (lf 65427854647335) (lf 120955809267772) (lf 65427854647335) (lf 65427854647335)) (lf 3522875)) (node (node (lf 11879653543) (lf 9371783753541599313964) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 124809468690464) (lf 1679437) (lf 1679437)) (node (lf 892973) (lf 82467398877206) (lf 892973) (lf 892973)) (lf 3260777)))) (node (node (node (node (lf 1138823) (lf 3539315) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 9371927868729675431980) (lf 12550758539) (lf 12550758539)) (node (lf 130305886822541) (lf 1130507971215212582) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057856721) (lf 882787994900594710) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476787339) (lf 918833288956182580) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 8412697182392592056374) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110882003) (lf 1022439175700070488) (lf 122610110882003) (lf 122610110882003)) (node (lf 16443580633) (lf 8191327237512327004198) (lf 16443580633) (lf 16443580633))) (node (node (lf 963870385950048390) (lf 1080966174210916410) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11584834534455804051498) (lf 1144040757645852756) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 778327) (lf 1044917586452348950) (lf 778327) (lf 778327)) (lf 3293473)) (node (node (lf 55528894308389) (lf 1144034161046044762) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878649892996) (lf 1022435872601735188) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404901) (lf 1044957168870948958) (lf 132506789404901) (lf 132506789404901)) (lf 3359055))) (node (node (node (lf 1155205) (lf 3473791) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 8486340042399976734772) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965261) (lf 124806918275128) (lf 7583965261) (lf 7583965261)) (node (lf 679987) (lf 8191102050933888303130) (lf 679987) (lf 679987))) (node (node (lf 79174434898054) (lf 1080962875541815348) (lf 79174434898054) (lf 79174434898054)) (node (lf 9002839869819446395028) (lf 9371864826031473524794) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 6051198665889813790732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711431637323710524) (lf 972885277557686332) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14563877013) (lf 1035940073541779532) (lf 14563877013) (lf 14563877013)) (node (lf 4094074925) (lf 16845135932) (lf 4094074925) (lf 4094074925)) (node (lf 14899937488) (lf 108861181181984) (lf 14899937488) (lf 14899937488)) (lf 3522861)) (node (node (lf 8412526037914533249156) (lf 1144040758250029158) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 990874388038123542) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 7231862348601457147924) (lf 811083) (lf 811083)) (lf 3490135))) (node (node (node (lf 204817) (lf 810742499986800684) (lf 204817) (lf 204817)) (node (lf 7583703085) (lf 8855401024664405458996) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 118753900298300) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 936849882931986464) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 981884783385329718) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 8855464078357723643962) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905947) (lf 7969741114352389636108) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 8191345269503022563398) (lf 3227907) (lf 3227907))) (node (node (lf 14832279693) (lf 126452763508820) (lf 14832279693) (lf 14832279693)) (node (lf 140200551866551) (lf 15234875424) (lf 140200551866551) (lf 140200551866551)) (node (lf 130307766132933) (lf 855780695753605168) (lf 130307766132933) (lf 130307766132933)) (lf 3473719)) (node (node (lf 1384489) (lf 8043600165833586163756) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 124806381305888) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 8117450179329202356244) (lf 2056363) (lf 2056363)) (lf 3424613))) (node (node (node (lf 1253521) (lf 1026915279751708677) (lf 1253521) (lf 1253521)) (node (lf 3959873587) (lf 8486340043499488362550) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 1130531062570352702) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798679) (lf 8560036937906308562980) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836929063844724740) (lf 918836587625283642) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639157) (lf 8486484170782192386124) (lf 12416639157) (lf 12416639157)) (node (lf 51133398294605) (lf 936830095883632660) (lf 51133398294605) (lf 51133398294605)) (lf 3326221)) (node (node (lf 1288081174635479066) (lf 1035945571099918422) (lf 1288081174635479066) (lf 1288081174635479066)) (node (lf 8338874188302428700867) (lf 138003608617054) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 891817189354029118) (lf 131407277777095) (lf 131407277777095)) (lf 3547567)) (node (node (lf 12416524453) (lf 8412634126500250615852) (lf 12416524453) (lf 12416524453)) (node (lf 51132458688525) (lf 1022418281489170468) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177901) (lf 972859988789952534) (lf 16175177901) (lf 16175177901)) (lf 3391851)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 33538124898317) (lf 9371981911925203976236) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132620) (lf 1022435873809694758) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085498367919587504) (lf 999881586957058070) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7453250302387237781643) (lf 963869282075574277) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 8486529194683838267446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881943) (lf 78074721075212) (lf 122610110881943) (lf 122610110881943)) (node (lf 135256306680024) (lf 8117504237917893689392) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 3825410071) (lf 112155823800325) (lf 3825410071) (lf 3825410071)) (node (lf 11584834533905444192282) (lf 9371972927815693402198) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 17114587355) (lf 855768601125699610) (lf 17114587355) (lf 17114587355)) (lf 3260709)) (node (node (lf 88255274414891845003001860) (lf 1035953267681312868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912925767) (lf 124804636344342) (lf 6912925767) (lf 6912925767)) (node (lf 15638257865) (lf 7305586274501646270484) (lf 15638257865) (lf 15638257865)) (lf 3490127))) (node (node (node (lf 1105927) (lf 3244417) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907620) (lf 7896125296833490157620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396716465226405969936) (lf 1044959920468590648) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007267) (lf 8560289133987883630618) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 1144013269854748679) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 1035930175722389562) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691760790363645214744) (lf 6124994649384040972300) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1720444884563509310) (lf 990910671452045372) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 50031738707987) (lf 1144026464464650316) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341815) (lf 1022407284762116108) (lf 4228341815) (lf 4228341815)) (node (lf 811075) (lf 122055320911904) (lf 811075) (lf 811075)) (lf 3457327)) (node (node (lf 3691323431) (lf 1144046255808168048) (lf 3691323431) (lf 3691323431)) (node (lf 7047028805) (lf 1044959918186889238) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 7010510426915794632724) (lf 1958125) (lf 1958125)) (lf 3277145))) (node (node (node (lf 598041) (lf 837764097616855084) (lf 598041) (lf 598041)) (node (lf 11879686313) (lf 8855419039062914973748) (lf 11879686313) (lf 11879686313)) (node (lf 14430134467) (lf 138003473989692) (lf 14430134467) (lf 14430134467)) (node (lf 958549) (lf 999903577189629984) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 1035927976698888197) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 9372026955618059157562) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765561280206010400794) (lf 7969822179145682452492) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3514795) (lf 8560280160873489334360) (lf 3514795) (lf 3514795))) (node (node (lf 14765211788) (lf 131950455947348) (lf 14765211788) (lf 14765211788)) (node (lf 1556664) (lf 124806918946872) (lf 1556664) (lf 1556664)) (node (lf 128108474179749) (lf 1044931880103510064) (lf 128108474179749) (lf 128108474179749)) (lf 3277113)) (node (node (lf 7046766631) (lf 9371765739143089799212) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 138001460477984) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 8560280123490093989908) (lf 7584194661) (lf 7584194661)) (lf 3359079))) (node (node (node (lf 1646745) (lf 1035922479140667397) (lf 1646745) (lf 1646745)) (node (lf 12550840499) (lf 7896125297933001785398) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1022439174357893188) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 882795691481989156) (lf 2023655) (lf 2023655))) (node (node (lf 12147957909) (lf 963872580610506757) (lf 12147957909) (lf 12147957909)) (node (lf 12416639129) (lf 9371972922318135263308) (lf 12416639129) (lf 12416639129)) (node (lf 14832853197) (lf 82472901804054) (lf 14832853197) (lf 14832853197)) (lf 3293461)) (node (node (lf 1335331) (lf 1144031961552699397) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 1022407285298987028) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394310) (lf 891820487888912452) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260741)) (node (node (lf 15637881001) (lf 981879282807242796) (lf 15637881001) (lf 15637881001)) (node (lf 51132458639373) (lf 1130507971080994852) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080994217999302828) (lf 7231871356900223533078) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3539307))))) (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 483371) (lf 8043744281021662281772) (lf 483371) (lf 483371)) (node (lf 114912724082829) (lf 1022435873675477028) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 7674638250666331865110) (lf 1974385) (lf 1974385))) (node (node (lf 2885787659) (lf 1144008872278605868) (lf 2885787659) (lf 2885787659)) (node (lf 12282388627) (lf 9371864823832450269238) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1022439174492110918) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 8117450188125295378468) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517546404981246148614) (lf 1026922978548154426) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 1144031961552699476) (lf 12416622745) (lf 12416622745)) (node (lf 6376087639) (lf 855766402102444054) (lf 6376087639) (lf 6376087639)) (lf 3408159)) (node (node (lf 11476983971) (lf 1035947767908483077) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 124804502355988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 990900779202871366) (lf 1908841) (lf 1908841)) (lf 3293511))) (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (node (lf 90671650296583557193433100) (lf 8855256909476329340980) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6375956551) (lf 1022424879364341808) (lf 6375956551) (lf 6375956551)) (node (lf 958547) (lf 8191291199919214952470) (lf 958547) (lf 958547))) (node (node (lf 95117487743115) (lf 1026919677798285317) (lf 95117487743115) (lf 95117487743115)) (node (lf 99517816152213) (lf 9372026953419035902006) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 882783601685987340) (lf 118211661586583) (lf 118211661586583)) (node (lf 134155989614776) (lf 990893079265771576) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 3825475609) (lf 981896874993221637) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998078618) (lf 9371972930014716657754) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967087313) (lf 999883789201817626) (lf 14967087313) (lf 14967087313)) (lf 3309863)) (node (node (lf 125906229436579) (lf 1144039658604183652) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035937878814244998) (lf 82470016352278) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241449) (lf 81367887249428) (lf 15638241449) (lf 15638241449)) (lf 3391829))) (node (node (node (lf 1237127) (lf 9060384773) (lf 1237127) (lf 1237127)) (node (lf 1360121175547920422) (lf 9371864822732938641460) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 16174948497) (lf 124807723647036) (lf 16174948497) (lf 16174948497)) (node (lf 2023635) (lf 936839987327189024) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 918834388602028086) (lf 5436088337) (lf 5436088337)) (node (lf 65424633159703) (lf 8855401027962940342330) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777879) (lf 76969840738316) (lf 1777879) (lf 1777879)) (node (lf 1148555360443547838) (lf 8117504248913009967172) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12550627467) (lf 119852807913477) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 1130511268005314572) (lf 516151) (lf 516151)) (node (lf 1859747) (lf 936838891976654884) (lf 1859747) (lf 1859747)) (lf 3375413)) (node (node (lf 127005875314855) (lf 8412526040109193527340) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399367) (lf 1022421579353014298) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 8560117993903508357140) (lf 1958115) (lf 1958115)) (lf 3440987))) (node (node (node (lf 1253511) (lf 94566926155820) (lf 1253511) (lf 1253511)) (node (lf 16174686353) (lf 9371981916323250487348) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369477) (lf 127558583386172) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007269) (lf 999907975236206624) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 1080963973643681799) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 1080976068271833164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 8560262104693537964044) (lf 122610245001371) (lf 122610245001371)) (lf 3227913)) (node (node (lf 4228128791) (lf 981902372551442437) (lf 4228128791) (lf 4228128791)) (node (lf 97322144410151951708749891) (lf 107761669791812) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074083391570215076) (lf 108861181182012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440955)) (node (node (lf 7046832169) (lf 8412553061706957799468) (lf 7046832169) (lf 7046832169)) (node (lf 14698504387) (lf 120952923586592) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 8191048005539336503318) (lf 7315693645) (lf 7315693645)) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 8412697176895033917484) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 124805710315558) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583965233) (lf 7674674279463350894614) (lf 7583965233) (lf 7583965233))) (node (node (lf 11476770955) (lf 837768495663366196) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 8412679167994082541622) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1044959922079203408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577798361) (lf 882796790993616934) (lf 16577798361) (lf 16577798361))) (node (node (lf 963853893275631750) (lf 1080966172666970117) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515689) (lf 1144034160575987796) (lf 1515689) (lf 1515689)) (node (lf 778331) (lf 972859992414289942) (lf 778331) (lf 778331)) (lf 3211553)) (node (node (lf 29140078338083) (lf 1080983766262743130) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412634141899923931268) (lf 1130511268542185492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282128667113555558440) (lf 1044949472289554512) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440973))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 90673421238059478307602444) (lf 7896044232040197341236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 183624750727238) (lf 1022439173015715888) (lf 183624750727238) (lf 183624750727238)) (node (lf 974899) (lf 84666422132762) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 1035926879268028468) (lf 112711552868493) (lf 112711552868493)) (node (lf 828761849185206420) (lf 8412634134196832010298) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061571222) (lf 990869992743075852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 893021) (lf 891817184522125372) (lf 893021) (lf 893021))) (node (node (lf 12416393367) (lf 1026932874287022156) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504365) (lf 9371981942711529554020) (lf 33539064504365) (lf 33539064504365)) (node (lf 122060556402896) (lf 9529950240) (lf 122060556402896) (lf 122060556402896)) (lf 3440941)) (node (node (lf 125906229502117) (lf 1080990363466727526) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1022425977131155478) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 1044916484389994516) (lf 893027) (lf 893027)) (lf 3408215))) (node (node (node (lf 204805) (lf 131950321729543) (lf 204805) (lf 204805)) (node (lf 166030416887846) (lf 1080962874132299828) (lf 166030416887846) (lf 166030416887846)) (node (lf 6107603027) (lf 138001997414460) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 1044931877552914464) (lf 2056371) (lf 2056371))) (node (node (lf 14026940559) (lf 963870384741597238) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407757334) (lf 8855419042361449857082) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 747674507984289804) (lf 1794139) (lf 1794139)) (node (lf 25770836080) (lf 8560280149878373056580) (lf 25770836080) (lf 25770836080))) (node (node (lf 10403094669) (lf 125353251864660) (lf 10403094669) (lf 10403094669)) (node (lf 12819325111) (lf 124804637245462) (lf 12819325111) (lf 12819325111)) (node (lf 107598678076773038304280644) (lf 882796795959738406) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522869)) (node (node (lf 8486322021408760414342) (lf 7527091331768779194412) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270277) (lf 1130525562596212762) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 990873288056471572) (lf 1859787) (lf 1859787)) (lf 3318163))) (node (node (node (lf 1253509) (lf 963864887317676076) (lf 1253509) (lf 1253509)) (node (lf 3959857203) (lf 7896044233139708969014) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 1022435875420307518) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 747687702123823140) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 1144014369970962486) (lf 14161240211) (lf 14161240211)) (node (lf 11511025036863824265240) (lf 8486466156383682871372) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224362949183415074970) (lf 747678911533727764) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195149)) (node (node (lf 6375563287) (lf 1026938371845161046) (lf 6375563287) (lf 6375563287)) (node (lf 13624729795) (lf 124808529559632) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238713586335814) (lf 122055320911932) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3195197)) (node (node (lf 12416524455) (lf 918828887621337132) (lf 12416524455) (lf 12416524455)) (node (lf 44535388921925) (lf 138003608223776) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 855766396733489174) (lf 7315497005) (lf 7315497005)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 837764100167843978) (lf 8486529189186280128556) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898132676) (lf 1022424878693253158) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057660081) (lf 891795194289553430) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13624270987) (lf 98961684070405) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 8486484158687564480566) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 1044959923018727518) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443580601) (lf 990888681219260464) (lf 16443580601) (lf 16443580601))) (node (node (lf 1253401) (lf 1144016568389681157) (lf 1253401) (lf 1253401)) (node (lf 11584834534455804051482) (lf 1144046255204073556) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8523604055) (lf 84671925059610) (lf 8523604055) (lf 8523604055)) (lf 3178789)) (node (node (lf 55528894341157) (lf 1144034161180262490) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1022438071625023508) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 675621310113693716) (lf 15638257893) (lf 15638257893)) (lf 3408207))) (node (node (node (lf 1220741) (lf 3506559) (lf 1220741) (lf 1220741)) (node (lf 130304007577765) (lf 8855274923874838855732) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448785) (lf 1022424879901212728) (lf 5436448785) (lf 5436448785)) (node (lf 13651122103079349665842) (lf 999883785980313626) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 79174434898054) (lf 1080962875676033076) (lf 79174434898054) (lf 79174434898054)) (node (lf 1098977826827436180) (lf 963872580610719802) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 7231790286609372577804) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 990899676335603772) (lf 2089087) (lf 2089087))) (node (node (lf 14564139161) (lf 1080976069681348684) (lf 14564139161) (lf 14564139161)) (node (lf 1423171021246464044) (lf 124804100358156) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 14765719760) (lf 114358739402784) (lf 14765719760) (lf 14765719760)) (lf 3359023)) (node (node (lf 8412526040113556504708) (lf 1144046255204073477) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 1022438071759241238) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 7305649324896429572116) (lf 811051) (lf 811051)) (lf 3178841))) (node (node (node (lf 335889) (lf 819749693805658117) (lf 335889) (lf 335889)) (node (lf 7583703081) (lf 9371909858729212428340) (lf 7583703081) (lf 7583703081)) (node (lf 6107586627) (lf 124809065988156) (lf 6107586627) (lf 6107586627)) (node (lf 9224480056518695862450) (lf 1044936275599491104) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 936845489248256140) (lf 1026920777309929477) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101717107859607) (lf 9371972912422530613306) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625001034) (lf 8191102043237306908684) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260675) (lf 8560280150977884684358) (lf 3260675) (lf 3260675))) (node (node (lf 10335977612) (lf 126452897726548) (lf 10335977612) (lf 10335977612)) (node (lf 139650796044470) (lf 124805576769572) (lf 139650796044470) (lf 139650796044470)) (node (lf 130307766132901) (lf 936845489046421552) (lf 130307766132901) (lf 130307766132901)) (lf 3522871)) (node (node (lf 2751782949) (lf 8412535047308448284716) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 124806918242336) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 8560172037099036901396) (lf 1663147) (lf 1663147)) (lf 3457381))) (node (node (node (lf 1384593) (lf 1026915281966759980) (lf 1384593) (lf 1384593)) (node (lf 3691405347) (lf 8855274924974350483510) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726248130400632852) (lf 1022425980218163268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798647) (lf 7674674287159932289060) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981044251920580612) (lf 102260219002885) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107974313) (lf 8855419052257054507084) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241869909) (lf 990873291412176916) (lf 6241869909) (lf 6241869909)) (lf 3178773)) (node (node (lf 1288081174635479062) (lf 1080981565829988357) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 1613893) (lf 127558583697512) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 936853185627815998) (lf 131407277777063) (lf 131407277777063)) (lf 3359043)) (node (node (lf 15637749925) (lf 8486421102795223040044) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140421) (lf 90166597746724) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676941) (lf 999881586956828694) (lf 15906676941) (lf 15906676941)) (lf 3441003)))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 9372026947921477763116) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 1130524463889874982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919390896) (lf 1044917583901851670) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1155085) (lf 963869285229969460) (lf 1155085) (lf 1155085)) (node (lf 93091568007182266614972436) (lf 8855464076158700388406) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804250415303) (lf 747675612864626700) (lf 135804250415303) (lf 135804250415303)) (node (lf 135256306679992) (lf 8191291214212866113584) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 5972893719) (lf 112159112200268) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276715) (lf 8855473100950141190230) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114587351) (lf 882790198889971738) (lf 17114587351) (lf 17114587351)) (lf 3309861)) (node (node (lf 88255274414894044227608580) (lf 1080989262411497477) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821732469624815622) (lf 1022407285433204758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257833) (lf 7969669061156398088212) (lf 15638257833) (lf 15638257833)) (lf 3244369))) (node (node (node (lf 188423) (lf 3309953) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 8043699249423435006004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432137) (lf 104460248924220) (lf 14027432137) (lf 14027432137)) (node (lf 2007251) (lf 828752495148040224) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 1144013270459334708) (lf 2214731789) (lf 2214731789)) (node (lf 31339772698647) (lf 1080966172667183162) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549287205854937112) (lf 675616913946230796) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 140204310257855) (lf 7674737355146901635140) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 50031738707979) (lf 1144026463994478599) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216705591) (lf 1022408384273760268) (lf 69823216705591) (lf 69823216705591)) (node (lf 811043) (lf 127552879132704) (lf 811043) (lf 811043)) (lf 3522863)) (node (node (lf 56628540153895) (lf 6862999537914772619308) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973352521) (lf 124804904779802) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 7231871355800711905300) (lf 1941731) (lf 1941731)) (lf 3293529))) (node (node (node (lf 598057) (lf 837764097751072812) (lf 598057) (lf 598057)) (node (lf 11879686289) (lf 9371927873127721943092) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 122052435230780) (lf 14430134419) (lf 14430134419)) (node (lf 958517) (lf 891820483057057824) (lf 958517) (lf 958517))) (node (node (lf 10134659219) (lf 1035927978779656246) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 963882476215369804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287405265141786) (lf 7969885229540465754124) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3547567)) (node (node (lf 14765162636) (lf 139646433132549) (lf 14765162636) (lf 14765162636)) (node (lf 1556656) (lf 9530269756) (lf 1556656) (lf 1556656)) (node (lf 9003074085041039229124) (lf 101164599705656) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309881)) (node (node (lf 3288670245) (lf 7527109346167288709164) (lf 3288670245) (lf 3288670245)) (node (lf 745547) (lf 124807723647008) (lf 745547) (lf 745547)) (node (lf 925805) (lf 693636808134836246) (lf 925805) (lf 925805)) (lf 3408231))) (node (node (node (lf 1646761) (lf 1035922481221517356) (lf 1646761) (lf 1646761)) (node (lf 12148170915) (lf 8043699250522946633782) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587207) (lf 1044959921273897028) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023639) (lf 936838887815741476) (lf 2023639) (lf 2023639))) (node (node (lf 810731505810817156) (lf 963872583764852794) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515703) (lf 9371981929517390020684) (lf 1515703) (lf 1515703)) (node (lf 1810651) (lf 747680011045355542) (lf 1810651) (lf 1810651)) (lf 3326229)) (node (node (lf 2617548835) (lf 1144031962157006934) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 1022408384810631188) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394278) (lf 936856484162699332) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3293509)) (node (node (lf 1400875) (lf 1026915279752036396) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 1022424878559035428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194343) (lf 7305658333195195957270) (lf 16175194343) (lf 16175194343)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p28143 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aee4558a330b92187430d863b0c861a7c35686bb00720c2417f826106b22fec60a896d111e21740cb8bfc97f700e401d8c6917f61534624496d8d5a25b460a834911813056199833110a525b635486ad110e0ccc48c46bb81aa18ec321869f03f23fe434e86a90c96172435680811e560064025857f06120bfc1308359171231744b68c150d7623bc19d891a8d771acc35d8c630a56307a631c04b18c615ac2958c8498c714a464c4c1598ea30542b58c6c98bb24344da88b111c222040cb8331067e39ea608c1c1182922ae519864b0c86172431d8ff51156168430e861b0abe1a7c2b081f901aa00ec0408019171307e41848261036125b66348c110ad6313a455ca330b9225b445581f90b561872519c6430b9218ec2d4861b11b70f4c34e48ab92da3fd446d86a90d5a22ac7f6826706b23f9c1a18c429157099c45548db92da3fd42ea85c90d5a187c30e85990d36236c45580d304820c245c48ff714652e261988ffa91570c244558f19120e0cc445448ab92120cc445548db85fe111c7908c11171226740e088da9713316478c8f3300762e24624846f129d25b68008ff50c76190c34f85ab0b521a841b186ab0d52099c7f88fe7098e3fbc27b8c5d0a4a318c284896f12da0202800cff50c76190c34f85ab0b52400c1989000a0071ab47f68362a003193c2ea863b1ff60acc19980371ffa21ec7ffcfdf06c53ff613083629ff722ac454833301023f7c4e380ab04813fe6321863b0d3a04dc34f4ff7866a279a7fac3110c8618ec7f9c4cd0d41260e4c2898301013fc64c289831fbd3fbe4a8894f1fbd3fb648489071fbd3fae77c87508dd3018437487bc9fd3098c040471b902e1c6a7f3c9a7135202027f2c44701013f8e09b80809fc3131c2574fdf84ce09940404fdd84060ccc18c4fdb86323f3c26f4fd988b60dc41d24fd79f5e13bc2ec846308c208447eac20d00513f4e14582891eed3f4613a813b1dfe13647e7c76d0eea1f327e6c6a90d06180c3624fad8cf23eb27cecf9d0d893f2e40c87b08feb10d42dd87f508513f263e8879c9f8f04dc0fc8fc581aa02027e1c7750ed93f063e488070f3610b27dfc7551f7b201c3f14fbb8a3a13a27adc5bb1eb61da27dcc5190d793d5e19f8f569f6f09d47dac33d06293ece786881e8f2b20bc3ca4f638a763d8a7d8c0cd016d3ebe2e7865109dd3eb608282d09f570e742b74fa987a20202771c6ad1dc60cac772828905163dea7d3c6e900c13b8e35685d7042608547714fa58e221d6e40b875a8feb1fd441187969f471efc3afc7cf0ebd3e8622a848e9f3f17cc30d4f9d8c920c927cdc26106bd3e663fc85ba9f2f18043614f798d5a1954144828b1ef213c2410c6ad09fe052c27684eb0bae195419646db8db620827cac3dd1dd93e367c687b09f2317ec7c84f93841e3e4605882408f8720bc3e14f8f820a3882259c0e7022912b6259864709593e3640c88329f1714ec2b94f898d0a1b0a7c3c1f103d615827c2c5430a8e07323f9c7c30fe6135c31885ba8dc31b843f985ba9f0716ec12387f510461ce27c0c6b50f9716ec40f882f0fe51b7636e87ca9eff02c41214f7d90461f127bdc3e91ef30f9c0144f7787ca0f840144f0b9e161f127bacf6b10653dce2a2854700511e4640387909ee315042fc8f2c8ecb1d9436d873f8e72093a36fc6df0e7d3d661418f589edf15c47b6c73b1ed720643f04f69840209541234f678b9a16f411e4f658b9a17241924eef9dde16ea7b1c39d0ae53d863f188070f653d7e35e8f49048d3d762dd87c91eb7201c3fc4f598b9a17241a783249eaf09d418a4f55840e09d418e4f53826204327a8c44d09193d3e26b84030f8620bc3c54ea38c1e18247514f4d8f8620bc40f4f4b900e1cf27a4c73d100e20d27a3c0bb0172007403a810e9e8b037c07f4f438092072a7a0c9c90d9a272a79fc2f100c21d74374c7ff0dd115de024857703990ae601c81eb030606d2157c2af0c820ae279ec04903da072a072c45b09d5038e07280e30cad3cee13e83249e730434346810e9e6f09ec1714f3581de13942324f33806e04cc0404f31830606cc0d8866b05653cbe0c181b29cdb012c7984e699e5a1764355814c9cc73cbc73183b91cd9397e72f8e690762398a72fc3b7077a397a798c36f07493cbe1e083bd1cc13b7e76f83ab078a0f1c20b4f2d8d5a083c2ec4f2b809207bc0404f2983ca0bb26d3c14f1b4d3c9e27385d88e8320743a04f2580960f2c0404f238c16183c7364719903a1c62790c049039e00440404f1f809207b40e8478390361e0a78ec43f01011c1e18e81790eca208c38346298c4e136c18b87c30c523c6e370881f0d69189e3b1876b0dc21b7440f87cb09b2136c31385b10d693c66187831101013c5e3398f1586961af2789c3d501013c4678886b5103e1b843b1880b062a16dc31b4f118b5e16cc31b83151e1f203c40c87669e1b20bc3b14f0b8db620c2770cee109e13bd629c86630bd23bd2784c27d056d3c1e2a0855e9e0b1aac1f184ee9e070c241594f01879e1a7277fc13b06393bf61c480289df720c477cc8230ec93bde13783149deb065c2a94ef38276081c26c863506393bc62dd88311ddf208c3fa4eed889e13dc26b4eeb82760c62774c82f10593b9e36e88369dcb13bc32a832a9dc713bc770c46108c600a276fc36f0759) (q (ReplayFast.packedGroup 6 0x20bc3eb87310ff21d8c2a88553045208b42dd8ef70b0e0fcc479844104a2188a416c201032e14e432f85ed09e64014416826f1dee1d8c41787d30e56405c2a9822d07fa247a416c8f309f623e23f1c03500721f8c7c088528fc70ce43a9c573006a00e47c0803b0ba6217443b8ef70ec620bc40f87528e7b18fc24c86a08ae73c240318071002201cc009901103963fec01c8035202600ec2e98573201e1cf43f1882d066a22ec4578349038239c41128cd0905b00dc01c888710a621fc1a481c11ce20a646de47e380c601c400881cb006a00e401d882d115619cc3f188a9115e08041a4853903823a447388cd10a9a08842b88f6d048d1f8e03180710022072c67787e3133533be0cb834b007239ea455c0391176269c4d98197115520b6443887f0fc70d240e08e8c8e7b00e401a901300c601b400688d9111623b442c8197016a0d346a2457380c601c40088073002640440e58ffb007200d4809803b0ba601b400680b5202a15cc39e8335115e07046a08225193d1cf6006806d00c602d401b803910a621fc0e08d41053233ba2b9c03b0ba601cc03880130022018c8088039006a404c0e58ffb067215cc4548877133608040e0873d0d771aec4a7473d904e201c39e824e8d7717b432f86b509e613ec802892c8ae700ec2e9807300e2004c008806300de404401c80352026072c7fd83510d7619cc007810d001a01b405a83390bca196c2b9882d115e07046a087e3100e209c669cfe111311f8e1008539006a00ec39e87e3048e15c4110854d19a53f8635a84f309f6401444a482d8ce600340368063016a0ce401c826d032e35040e0882d0cfe25cc0828df8905b196c2f2853920364064417880b105a18dc35e844b0a0a145c7f0501b8cb614e431f8955202e20bc405882d0c6e1af422685051fc33f844b950198a721f4c3a385510536161c175869ea02f196c2f285390fa61d1c40f8553054211c435a48ab838239ba2b9c673001a01b403180b506723fec01c885310fe07046a085730ea7405c433457384da14e44138825100e20643f187530ae615c416483970b0e153414b88aaa02f196c2f286b509e613ec8028860a02b00e401a901300c6003403680b511b2222c42c8335032e350a35dc063001a01b405a80710022072c01c88bb134e23b444386bb13653fee2a18ffaa0270984107823ea0231a0417f8283069e2e241718f85039a16642ff86a50afa12841d2500f8cf62522806c5390fa61cac2a882290b0e094430e500b853608a4804c74d200f201c3985005806a00ec2208420a0070f7c7764f09806e00e43348f08a00322bc447800f001a018c00980730a3a147c452814d0752227c09d839d1a413bde1038ef69bff04141ce8dfe9ff7166433e880e9ff309441234ff78b323fd62ff861c9fe70d544a44fef88aa142426c4fed900e1e6a146c28d0cad2d863348b609f6b081c7da4f8184c209127b7c0370072317278ac29b1e1f1f5c403874c9b7f1f5440c872e98bb0c241574bfd8ae22ff418a4c598b9a187a627cf4b0ed1310e787863696c300dc01c827b16c1304633b81c11ede093239bc82f0e6d30060eb8c2096eb2dd40304b8f80c22dd40524b8985fe0d3c1704b478882186a4a4c6010d8922ae01b803b1b7e374c2b58dd68d77065c35d480f8bfe15fa3f9c67f098e1a723f0c637101e20644198f148d7707046a0464385fe1a0434f45d38a82174a2eac7e110321e622e9c6670b42157a2e4c643006a00e435d88ab0baa172430c823f08821aac35486ad0ba6179c2c385390d561ab432d8b471291193e40387d68ba714e449e88f310c224a410185e50cb60ccc4a4850d07be13dc78d87f28b93190c01a803b0d7616642c388ab0a721aac2e985c90d5a187c20d85e50cb60984327894991f2219c48f89490666080c1ee84f91f01193e32d803700721aac354864f0d5a18ec5a3893d126623cc43089290cde0ccc27b844f06863c4413a826f118a22545b0c2ff05692d1e32d85e5006e00d401c803b0a72193c31d838109f6153c5a38b8f18021f5440c88250d6a089414c82b710a52d46389817a8dcf205c373806094671f5440c88248c9b04bc040464391561aec5a8864d0b92187c51986430c76099c7ef8f191fe51c0640d870090bf133404048558a4614d2326c5c90c9a187a161c6771f561f7c161880d9046203431b464d808a16ac2a4864d16c2006432786ad0c7609840d982b11fe919362cc869b0c9a011c02586430962006435486ad06120bfc130835917123174608885f10aa316462784871755217e35486ad1236217c461889106920cd46214b5191561aec2d585491466190c2ea86ad0c7618645a886a1088e3fb400c8309036a08f47f78ff590aa217c19a889090ab0cc419988549fe3243419888b09823012435486ad12fe240460888d09fdf01145b04fed8c8618ec78c86a09e5703140bd4f21806611bc63a80f719331ee437cc81d0df11eee1ed84008e831eec40b8b6c8ddf1bbc3a0825a990b272c19889ec98eb0eec2614b7592da1b925b6c71102f52d4622385ab099a14a42638c6d1e4a011c0228b51008a2db45ba848b0d561aa44bf850d12d131b62668fe498d320643a94c638cc6312640c880f0c6d1d264118748983f205c3dd4c11868630425fecfbd0ed12fee33a848d1ec215ba4b6c81d0ddd) (ReplayFast.packedGroup 6 0x3ef45488ee18a76206276fc2010fe13a361b483a899a73bbc3ef47b18a4a1b0a129c6cd0f6105661298158858714ec1614b8f805a2e3a636c6ab1fad1fd61ed87f498230d047794bfb84063a3204bc045012d2e2629d8bfa90bf1114636483f867a3f42417c6ab1dc1208e01c8f30903b0d1c669455f8a82157a40dc53b1821206633a8faa902f1aa47ce481580963b7a409c6ad1dc9204633f885e8e7b191c39e480b8d523fca403c5f51f0120161418b888ec719fc3b147ff808e3d1a3f6c5fb1efd1fae19d8f54892b125479a454f8a72153a07ac02f01e915be29d856e833700c40cd419d806206720ccc03103310e160198384870700cc1c1438780660e1a050c02d0141028e01680a2814b00b40524107807e041a0e1c041038503e601780f8833f00c40cf40f7805e03da1cfc043073d15c629d85708e5b208c396478d90461e323d3c8230f4d1dde417877686cf20bc1b347dd905e1f72005c7ff00151df63ff877c8e3b1ffc38e46f38ffe1bca3e8c7ff0fd91d0e3ff87428f431ffc3d047858ffe1e1236ac8170da91dd640b87ea8e4b205c39247578eea1d5a3a7c7750e9d1cd63ba87348e171dd438547b58fa21ed23d6c7d10f591e4e3e887928e131f4438447f1900e3e623eac80710091d2e40c874a8f5320643d4478190321f523b9c7730f011fbe3b987f08f831dcc3e047a38ee61e8a3c4c7730f111f3e3e787ee8e8b1f3c3a247278f9e1c9a38fc7cf0e3d1ff63e7883e8da72074369477b903a1dea3b7c81d0edd1b4640d86d08e43206c3904637902a18da3fdc8130c6d1fde40886368eef202c31b45bb8ffa16ea376c7fb0b751bae3fb85ba86cf1ddc1b340618dda0182372c6eb00c11b8e37280608daf1b8c030400b8dae002a36cc6d900151b5636a800a8da71b4c005476d8eda1dd47d7c8390d791f16288834502760c5c31a83190b7218bc35e883110461f1426f45518a7215422a9c5390aa535060258d409ea7011c7a94f978d52403a4a4c6a912913e4e0228fb0901f150c4074f898bf63e4a7c3c04b1fb13e163548f969e931aa47c44f39808e3ce22bbc1ed0aed3d160f58f429e7715047c34f2f806e3d12259c0470965039635580e49e431ab479d4f1b83d63cba0e6c0490399073e02481ce83a701240e943a980960ea21d6c04b07590e9e02583a6874b012c1d243ab80960eaa363c6a90d8d1b1635486c48d931aa436446c38d521b0a365c6a90d95074602481d0836700e40d944ed8d5613b2275c6ab09d50cb6356832c89e31aac27844e98d5613a2277c6ab09dd062e2a3818a86eb15141ba40bb808a02ea2c2c5430b09043e023810e8223011c0884115808e0452089c047022502e602280b8816f011405b40b3806a02ca07fc03701fd0436023810c8ac315042b045658a8215922c1c5430b0516062a185808aff150c2bf457d8a8615f20d8c039036106e601c81b8836b00e40da41b7807206da1c7c03b071d0e3601d838c872700ec1c9439180760e421cac03b07290c963568324864f1ab419343298d5a0ca2195c6ad0655158e2a085628acf15042b3473180721cc22e9c5f10ba53b9e3558fae9d2301247c24e8d866604ec3138eea9d0b14ec33386a1096e2fec2268a8a8f3719ec54886a50d3e12dc31f8a8b089a12343d988070f3610c41ed83df150a2a6427e8fba9cf70d3428b886c8da31b440054d5d954e1ec61a684b70cea145c436883310321ec47a88a8a816b02d46ae86091aad02d6305860f1b1d025e05a8095012e1762738c3a90a8a0dc432b4dff8ba20854109865708ba117c0144db3824a3c826a2c15f02b60234059479d885a1af4773879c9a830dbc1d34cef8c7a191434e4cd38a323c5c7a4824e99a3199c2d0869c99970c8c2ec4bfd8bd2065c11446a78d4e22ae02584ac90db19bc35e430186060c0242fc30302120b922afc6671e02157a422c67f095e18fc35046a78cfe12b42578371074d1a9635286390d4d20b629b87e38996217a3ebc131025e1a823b1c4c909610c0618080808ea71a042d583010d3d1cc6034801903691aee023804905d115ce263886c80c700dc01c8c5d00c5094e42c833b10b9072e29d86771155056643f885910ba14ec33b81c1040e2ff2031c5c90ae61f8c3eb900f00c6223c45d82070686072c40f882f0ec605620e5c03b0ba622a432d85e519a5018e2e487d7201e15cc3f1803b0ba61d4c0318907134e0d0c35d40638b9215cc3f187d70ea6403c031801100e2094c15d81cb19de08047fd81970bda197c01c8e71038226cc4858f570ec620b478d42538b9215cc3f187d70ea61724807825306823342129c201032e14e42f6865f0fc600dc01a802b007200ec6658db31d0a1cc41378ef70ec620bc3e9872b0e8e207c806855104520a6c35a85cb03ce0ef4129812309e60ff479f841f10891cc60cb82010bda197c46082ff105a1ad41b0882704a2201c398822899df0cec1a489188ea715cc3a98341201e33461a689188faf17242b987e30fad22ae0e085708ff307046ff47e3806a00e47c08c15111e0cd442e47d7867215cc01d85d30fc617b43eb88a9111e080432d81590ec620bc40f8cd282b300dc01a83191dd604e445284ff02b11f5e19c803b0ba61f5c48386bb9dee1d8c417881f0d751f5e0cb85390672197c2f68201105a1ad4413881f100e))) (q (q (ReplayFast.packedGroup 6 0x19c45488431098e0e5c25542918206029c8218aa70a32040c33e83a1014e23a44728a8b052213cc27d8a850a6614c422187e31e32167c34f429185222a6405384c51e6b13fc29844c59516197408180a720862a9c2a1867d05222a642628a910ce212dc79a8a851f0e20cc81c4f87889a1ea47e58475206e0e0454f4f35814e0f8c27e84ed2062364a473c67d1f0d1316355845b098e195c25784c50d410a4608180a71516410c553844f0cba13dc7e887c90f8e1b7432787a910523cd425b84c7152219c44738a9f0a7217941488c489e6b19f41d088e911ca1a743508f351e322a1422185349e6b165c79a85e7153d411e2cb869ca08b0db41c650438d06180c361503f8bf602c420e4f998cca31227c6cf8d091d3cd62c385971e6a2a7a7c3c5970389239e27b865d0cfa11542cb81c5206e1a741cb87af096e239c3d386db0b6216d4148880c9d0b080412541c58afa160c2de8f3b1f31029e7428aa7014e141447488e50a362a4433881c50cb219a43338a8b144e2a7c2268539207629dc711c4ff09c7052c77144e187c613f40a584ee838b3a1455380a70a362a4433885052072029c28d8a911516113432e81030cfa0e847428aa70ce21aac282854311d2239441987a91f9640dc54f8539189209ac32b84e108c2118c2718f87072204540e28a85070213ec23a8e23090e3b020e2c67d07420714350853708863c620e2c67d099a14a420c8417015202b42de8029010207142c2429184d6197423b86b501e20a447818a26a06f19f42cb869d0d3e12dc187848d072e15f42c185bd1f333d0c0c185609d0b14740534e7b872e16125b2c36907491ae623a83ff0f221eaa053c103014e148c7e68a991522115428286b89547180c34183c907ae15f235cc33907be0d4453b820702763f6c26f86b10f921f343f88fc30c663bfa1d0c4cb0b3a1a7218fc3a5004e3d0a053c1030d12131c053807d00fe0e842ce869d0b0618fc7a184b100460432053c51f154e040c3448a9907be141426380a70c7e190432c86690cce2a2c5138a9f1dda13dc2f285390f921f3436e87f11d0a3fb4385882903fe1ae435a833114ee0cac09c843102f20e5c08084b0814f040c26386890d3a165c54f86a10a3e2a642828543014e147c553834d0a72131c1ef85050bca0c4418f8aa3072e10c43cb8f7d1f322a2a551c6a709622d94086801d01750c7e32a8a8b1dda1f243f881ff040e0c9453b40a78206131c344869d0b2e167c35088e911ca0d5c78c830906b22a7c356853902061a241ef854311d223942f28aa30cae1a9c18f828b05120e5c1d181b5005210c43cb8eef0402276c053823a95471ab4081868911d2239432a8dff15160cac7e09031086614dc0a980d6907b07c47a146a78cae12c4262c0e90d4d040e73d883d020601f455185150a322a44553845b098a3d2434285cb206d2a8e551903f15220e7408184cb1cf620f403c80b91b120f1c27f852c9cf72a64551903f1522143c73d503f8206132c41e807d0cfe117c1e38534a06f12bc7bf84f09ccf0f241e5869c8abf16942af438b8bee0e2c783483d9cce40dc54885230206132c41e503b868a09bc35e880d106120f67338aa70a0a20f45514e858a0a40ec7cc4e679546147c81f8a909c4b1b743fd425387023eaa081c10304a63a123ffc0e70d4f04bc086410384a62a440818aa307560e746c487ff2062389473381611c75094e0818253098e19fc353812f021a117c820c025074d40fe282851d1cf62a6281ec1fd0b594016107832a9cf739ec5454fc987be1f947e484309cf70e741ef8eed1abb40ac3e448e788aa12dc2468a8b0f5e3df477648199f961f1a081caa304a640dc54888e511d23c6405e81030a462a8c81b8a91073a23944748f19017a040c5538505103220f61ce90051cf610cc41a85371fda13f421883db1509206647288e91e3202f46ae81038cea141429d88e311ce1adc28e86cf153220f422a83df073a10c43cc8fcb1ed6123424988191f160f0c08181dd0dcd40de282851f0a362a9c81b8a98a0771b7441b9039869a1af281bcaa307be0d3443688311efa3bb45455035a04e136a819c3450eda1f12818c09301753cc62f38f309f5713d47d58f94a05f20c4816cf7d1f2940ae7f68430a0530ce41ae50279e9a1ad2812c5ed0d69408e28185369e8f19a415944c98cfe01ec26486a51e8e1a82810c0931f25407e04980b6a03b19ec361501b896e1a9280cc26f063940562a784750f5a1f62809c0cf01713f061ef8fc11dd940467f687c8a01f115427c900d87ba135a802c34d10da20d47f6866f0f3a10bc1ec83df07b60e7454c8a851522146c22d8ff389fa13a27f0c5cb0d853f660f981b89faf07ec2d64fd1889e3eee1ef84d69f63097c12e80809f5711d47cec7a90f8d3dfe073810c84a73dfc1294f998a36400c54c47458e8a096a22fc4ad0956117c0864f818a36116c2744f7f8cfe0d8c26386a50d423d560fd8f478cce16b279ac6611e630e042a74ef38bca1ad2742c51515211e6e103831c84a72a4428a836304a61aa45518a910cea0e7474285870d4a1e6c25b83d9151610c422687991f961232742caa315220e7433d86a90cea14ec40c87e51f9210c41ec879b03f63a142d64ee5819a02e2129caa71dca161c3528aa315220e741294ee5954e0d34551886d106a) (ReplayFast.packedGroup 6 0x2c836c34f206d0a1614281cca0cb0d041038efea0bb0bec350505b8b661ad282cc27b05f60ac2826c26f208f04ec18d503b86a640de17f835c9f1f0d54141868720753d9622784d894cb0e042a94277835e0ada0bac3df0861002e005817504ee29940538acf067a0d5c759835d06620c2452e4a65801605d413b80a714ca2b3a784c1c11f59299619e9043165214ec0e082070a062bdc2f584528c6f1d5c31b445387b6093c166c6df0b7509de0ba800b161a197428180a704ee2cb41a5867309e6114c52e826d1e2e20cc4188fcb0db620fc5098a6516320414166844d096e123a532cc69014e19fc2638a650a6a112c25584af078e040416582eb06c6097c2244453961a19cc4c9898f1bfe2c6408282cd089a3c5c25b8f8c84ef029c1a8834704ee1b2c3428b1920ca3e3a13bc5cd065240c46bd417582ea09dc05384f30a061adc7848453098e4132784c6b70e8b0c241ab835c8d4f04143a2417584ee1adc27980a71e12140c0ba86a720ad3c26279827d0cd20c2478482b3056205441b1832b03e6083c13480651bfe415c78b8b5190623df47dd47a7898e423213bc4f3014e09dc3d38add20b22c5a489c66b1e0d1e9e13b87a714d2197c053826d09e62c5c227850316023e543e38fcb208e1a9c59081050cf2124c62483970a722cc4473c66711cd1a9e26386a6921f16d426b483f8cbe17b483647a784fa19a418482b301e209dc27980a7162e197422787a71f2a140c58047a786121f243e38fbd0f5211dc25b81410d4a2ccc2c381ca8e8b070470144518f4e1eba13bc00b16a21d1427980a70732410c19c845104ee04ec10387eb107e189c2278331149d09de56c8abf0cee113c13b474580161b661a886c98d8e1b243248f64873319ec3634277a0b6244c4878ad9157e07041ef8fd10f921f1c7e08f4b1fda3ef4835824f049a10c40e5827704f2082410080c90732079c3a286d896a3002c27980a70cf63c8482186c7096e0d44263907b20ae3eec3e387cd1f963f0c82e90848e2b19f42c242cd961a19742268b5114ba09b438a82cc96a305041848b290d4a161c8388f1693233ef40e547158ce61c54532867d16511c5683582cd90663c5a005c2cd0016148a382c667206d114e82b867308a2416c83a8ac7201e2aca228c65f0cba293a21bd0751f2905d683a84d707ba2b9c3f08a44828319f4840400b859a149427980a70e2a2cb44c8898d069619cc78b8835106620c441b86db0e12140c5868af70cba17ac1ed86b50cfe423452e826d06622994318845108a61fc4102820902ea002c382814082eb0f6c10282090f3a05d40bc800b086e046c5a84a65a0d63124594853914ca2c92846c67f21011c561668525014e1c54826c4f30a060f7c8268f1710623df47e884db02762afa826cadd162e2c0419e813b0cba113c2f5905b0c5219b419887fda10229a238ac2cd0a4a13cc28186a787be19fc35680a70e2a112c318844f162e2b9c78b85eb106a20c47778fed1efa07fc26d81390656190432986a108620e5c35347158cfe420435680a709ae1f243e387cd0dba3fb43858829106e3c5c4dc89bd14d2411c580865f0a8617ac35a86cf066a1ff450f8715041e42248268139065610c43208655072e1a9c3505089841e0d741af832506223ec432083a0a09b0ce4826905302f2046c831c0c702f5411e5348b3304da197c8354a658cce411a166c5250a3e13cc0538a65163219e41668acf067a09d4586865d089a3c441988a5d1e4319ec84042cd8cf204141a88fcd16520e747908f8b0fca1f9c3da8757092618d416682eb06b93c861a88fcd03822ca2532c4f320ae0f7c26b87c90f8e1f347a58fc31f9631a482b84f3014e3c8433d908114ca4214082867909260e5c82f8fcd0c06161419c9062a0bf09d482f5085958e04ec3f54a65a10a197c5324f219f96029c1a8835f1f9a094483d908914ca3c840ff9086a11704140bc508984da197c62485b7210f0d1c1255085a0f6416c563907d15b1420e2f59026a10319a418486a0a0ff17347904a65a0f62954532907d820a0e74249507b8cee19e458f5079825a04323f0c44f0ce609b433290750fc2135a83bc1af0ac11f862da87e0a0eb1b7441b8f16a0e721b4838cf75039541be344857e9f7f19dc0e081cb1f7e0b22836c3350d6941ae29d8677189137fe356867f0cd20c2413e8dff056605441955069867a2b72833c215065141361a3904c9f6f080c1998fb6a0b704ec13a905aa0cb045425980e9064d418e0dd8faca0c31fac7e784daa0bf09b451b505d820a3e8282dc83f09b216dc7125059840e113c41f4f038cd23c0a82bc455089e2c1282ac1050cf23e82829c3df0859414613a8316a09f04c4089504d87be136c0ba870b0f99412e0f781d0a09318e4320903b9eca1b127f9c1af0fd93e1e13e82b29e6b06bc766c5f90acd2a462fb83909517083c1924a2787c6140427744c584fa195a148c0b1083d040e04a80ba814f040c0539043154e146405382910206131454c8a271e692a161f18ff2944f199c54f85390cd2289c54586590c7e040c0539043154e131c2658a910ce2113481d8a7709c22a141ca84fb070213fc76644c5a0862a9c54584f70cce2a7c2f285390cd2289c32c86410c7e18e41ef8fd10f921b747f687f1105220dc0ff86b5066229dc19283390d7a)) (q (ReplayFast.packedGroup 6 0x150c32886450956477e1e383a6a3bb14542878b1aa3b714ec37051d984fa3c0a8ebc5990d494756141834f15152a46548841c8833106420e85f72289474e141834f23a53cde17a8f36a3a70bfc17142d5825e0b5408651d19f4e473e3de84c0a39b103c05950d581de43528e5c5f70ac147261de8fa6a38f00cc1dc8fa6a38b0f2404051c38d261a6407151c18f1201828dfc0e702ad091604280a2847708ec2e28244a287450c25e51bd8af6073a8ddc3cb074d46e61e88390a36f06c48a381b4a36b0f2c1d251b3825e11f408951b186d20f141c640a381860fe405151af810a028a8d6c1fd010146ae2d085f10c3946a6879810ea34f0f241d251a58e1e05ea8d1c0df021d468600780170101467e00680150101433e4b690cea33b002400183fd0dea028a1c7d0f323250dae1b5838ea33720343ef8f8a8557104c1c642a3854606d2152c0ff054a0aac32b409182424332047c08f012217628ccc49d21bd465e017817b0e1e1c4437c86e7000203da8cac55d071d435e1e890d68c2b00bc30a42638bea098a86fc13121393e8e23890de80ab015402b82f11f4631d2117c0dd052e03d2113c2270b6608ba2adc55b0571464e098849d021d4646372875f05d9463e02083b70ad61b9439381c2a31b01ec03f8391004a03fa8c5c02700460e4403e80fea3130374092846d193303dc64c84bca30f039c7a9518583ae05fc0ce518383fa07d42b05181878a2d92789c0d51e2545fe01983bb1f4d45f60498f7297eb0bec64a4b87808e01248604b83970e2fd461a8299170545c65bd812517c945b614a812301e9323e8b68c7f0772323a600d17118023022856c299215945ee0948121172945e601c8035048545de05f9175810a02828b9c5410a8e42fa5c3d173170e0a4c5be5173852a0a5c5fc517183c607745f9516f806600c45ff516d87820ef463c4b49817e031c5a450cf8df2433a8b5c2a91929302e6058c3103b23082605c1e703ba302a8b4c0dd1b6532562a085471929459e021803f175d459632286510a8615141d384b0a2c715042a381f7036945867ce8476a02b179c1c09014a2bf2f7c2378be484c7098c30f515d8a8215141c8515b90623be418b51598a82150c03580690b59455e647860f186145562d4861a91b7191431e83d511b5399e322863d1ccd32560fa81b4990f321c64a84871775454e0f681cca2a315042a1914f80fa01ec2d6514d8f9a3f0c18b514b8292051401450778cd641da374c6e909794526372875f1e51451e2fc8f06a28b0da41c851438efa1ef2254c4a70952195a8a0c1ef039d3cbe0968f2ea27f0a241098324a27b161441e857ca277159c0fb8f06a27317dc1c48566a26f17ec12151218cf6448289ac0d506bd44ce06880d508353b8e0a585011dc53de61f184fd09d920be32a8f78842b175c1098215105d44c622a84dea25f0e042a7512d898e19fc29a8447088a3c6435086a50c7e16646a084aaa2570434256512983ea06e2893c0230369420e80784f92105449689286a509961334311cfdf0c43188c2de8620a24b111c29484451e321a925a3c5f3168d448e3048428a2430d44362511f84da19e43bb511d825e044a88dc51d07313de627883e91ef1446622d84aa96db1b9c5b651178b32190a072c51b01c9445628d8a84a22718047a451118a3e410a887c7f10fed443626386a0a217193c3e4454f8a9e0ffc3c987d89e030e541e88f00a2131474361510783ee06e2351c5970d4544167f68428a20709ec32b48098f262022880c203062943fe0fb85aca1fb192415850fb850203ec15950f984fe0ac283bc5f920ed1d5e3f3875705a143de2d58063010143d634a868f0cad43ce07580e90cad43c62de85cb083543be38a85ac884310842e18418a1db0a24109832aa1d703d4874c2ed0ebe1bf286fc3b106ca03dc86f8382a19700b406186d6881b1554206838e8af315d41d3449f8af2127c1d44615a1961b8a309c6150c261762873c05f00b6015c3a084bca1cb0aa407f46cb8c061b2a37ac3830ee61bd2871c3cb075543862de85cb0839437e3b986fea17709ec85d44118d0e1b1a203c5c30bae08f2173c4070822176216fc2e70c920b7a86ec01b0101436e1ca838d0036169c3f150d99f7a1fda85bc0cb216d435e2ae8390a1ab03b432b50d3819e02da868c1850369433e07a800301411c6e38d86f10141433606e80f6a1971be407b50c9833a1c5e0e187210e2d431e38f86fca18b0afc0bf81c28ab315641c850c38116032c05b50c18ca6191417250bf83e606d285ec1f5036542ee34082e09f5300ec7d450b98aba0e5285bc08b016540fe281903ea16b116c25750b398863bda858c0c71a5536d60178033006236d2679c02f006633ca857c2d502253a361e28e8ca15b05fc0cc50ab846a06ca854cb9b05323022005c4ff001509c60e0881c831f09c40c782a0a14f2cc43828b32853b1d2c14e50a584da41aa851c7950f153d8e33a8f62864f0a0c1a78326a12f0d4419450258cba4092196c28306aa0cb484b4329864e0ca432485cd0d8929962f38a64a1431bcc37d509f87ba101282ec68120b94276073810ea1370bec8425099820a0b2a84bc68706aa1b12196c5cd065942561038eeaa0bb19a482e509385060d3c1925091832e198c2a8508f86623bda842c27b1e8d41c617a835c8017) (ReplayFast.packedGroup 6 0x1f346248fc30b6e0c72918c3cf0719481627a92049f930e747e48ee0a45f03f4907522d87be137290bc4f507ba485a915c5fb0b9a438489b91790352110a8c7c20d231d48a62e185d70485489e861815ca3e747cc0a65225807200d411d5223829a03840af4f798a3a3de290fc36d243d488621f83909e273c4c83b921f87a20e3290ec025029919ae86a814c84ef19ac13b52098a76482290dc3db0809486606880b2a42f3d7490252159efa1ce2909c5ef0fe148460d182429ac334140b48d6e9a0734b46b08d02a41f140c058815ea41b113c28783df09bd20be2878f94842b0854417832a8ac319ac2b0520b8a7619dc904c1c1097548162279204a40f09b4712520587ba1372901c3cf07213bf60af80d11a8915862fb8f071dfa1582900c6670b2e239c1e2c5610aca0f141b485f7071947fe09a80fe83df07bc0e651fd9eba13728fdc131021d47e622784dc86e70dcc23251f78842107401d8f76a3eb0e747e48f8aa3e700842324efd834e3bf289dc567227606c28f8cfbd1f1547be13085f50c3d47361038275237b07041648247234b3d2c3aa50fd8c7243f28d1c33d1519466e12886209ef7179432d855088c719541408f7b09e1118627f8461229613ac276846307d200a2230c46107ce13a28cbc3e3016217ec20f5195804e0dc470c518f8346062a78ec27d2009110e2218f1ca30b17d4107823ca30708045fe51458cf61b1288ac45b222942fe2fd9137217e090281ac3dd09f240d28a1c5bd0c721b1289ec20706861fc43b487c9063a18d426e51398e6a20aa7f2c4451fc944062c481ca9cf73fb47a5824b049e183c0dd8e7b085d43e6137832f220143de29d919aa1d704848cb50e58b5243da86dc3cf21b5067e01d819ea1bb0eec8a150bb83ba463a152c133054942e609190ea9f93143c7e44e71809639c23fac5e10fe93d3e1ee8f4ea06714448194fab889e3eaa129c66104a5132603e84c8904707ac4114e198c063862117c123045d42b60eb90ac8017141400543a18cfa0e82858c51120e90d9e29e8366894704c425142ad83ee0ab2206c3d5081915e61e58578854707d415150af825a468a855c3d12329414e0f891bc85570f3c1554fe3826643927eac2fb21753f4e0f990aa9e8b03248584f3b825e42ba79ac5191e2d20163408804892b0db424a480b8d0e202a78dc3cf22b91b2e34186ca9e2719ac79a4d41878e35022e4c5c10b913a360c18f449c3f00e478d4e198d0644f26b0c1691ac132667bb8fd302860caa636c12519310526058854107c631b420f85d9028a05241c48fd49c2f143c8294e158cf63e121c5c5a30715084633581af0fda44e4108820d00520a0407d82b6902f0d4440b4e0d9f9e0c6a702cf0b0d7937ee2d086670c8537e634585849b370d3428c86bd106a3d2c7f6824f0b7210c265fc1f91fc512fe0f981b08947128c08844bb901a1d44164405d8976017425f4bab877e032436b4913878e0eaa0cdc1b1122606ca0bfc17f03352ea63338560892f033c80f4415898e12b2205c3d121710ab62ae81b4833f110422390dd071902560cf8de1082a025470a83b9092e38620cfc0951c2a0eec70d83b9055902560cf8de1012a385c1da8e1b07660ab670c85291bda059470e425b80360e420cfc0951c2e0edc70f83b31c320ed470d803b00be0ebc5d58ba91bda096c6cd80e1026a03fc0a7828f197e0ab46fc840b0a9238343878719033e46141108dfb1c0a01240f88fc49c1b01745b2c05902f5102e5d48bab075e025470b83b51c360ecc70c83b71c3e096c6cd80e1026a03fc1568df9029e32fc6f6805d00b20e541f6840b0e8725b48d242ada1ae0a9c156868f06da195a12dc0951c2e0ecc70c8ded00ba016402f83af16ca0234069840f0ab208647068e0502f61c4c3a1825b0c0e1122706c0951c2e0ecc70c8b65081e034c1db8e1f075e18642244b65812a385c1d98e19076a386c29580f102bd102e5b280a4812b0ebc1b48095071a102c6f084430829102e1d780950272102a5b2c21904421024702440b86d20e34205840f02b9156606991cc893f07ec7894497819e341220cc09b0132176220ad01f1a09102606a81fb0c3209a20c4c40f236102568d88419082a0da41d78e19077e386c1e08e1f0ab2127c8f7804b00762eac5d49145012a366c09a80e301fe02b40548fa90052460c87c40959bda0ebc8a28e19077e386c1b48419082a10241e08e1f0ab2127c8f78df900762eac5d48b65092e195c04a82970d36383204ac5491c320f0470f805d00be062404a9185033a37ec0be871d9e76073204ac05d075e2eac5d4871d0df603d406c80951a0906260258bab175215ec2ba8dfb011e17648c281890e3a00a437d80d901e92d961d791450a920f0470f83bf1c3647bc6fc805d00b21a6c7468e0d0af60a5c6fd91850e32469220cc5030831025602585790bb2062404a802888330da41d78e19077e386c1e08e1f0ab2127c025803b17562ea420c8b6507ca125c32b815f026a038c07f827f005147be1b491ef1c320f0486b8e1ea3df404c68251ed81a6057a8f5c5eb07ba13e41ff4feb84ea0b447f58314a287450c1c144c58d5a13128f4c5b91fda3ef421486090add3cb68028f2d23cf051c0a18f72812f033404b51e587b60ffa8f1c63f0c8e1a8239ec4ad0cfe1cf425551e18a8a)))) (q (q (q (ReplayFast.packedGroup 6 0x3b7c4f453358c024cce33d9108a63f180435c84f3157a4bec8848ac5159a11347dd4fc78cce3f1a35cc6b9158a131c298931f0a6d1ae635c8505157a113498f8537096e4ccc56c86cd15b6147456684f71f761f1c7e59055207629d2999c4cd0996242c48686231fbe4cb634d8362a63f2af4485890d08664c7c56c932d0882111c2228ab11e3213ec89291e50b0e16843c78ad326631e04798531f8a0a2af43668adb0a3a3f0456646b9957a11342998531099a1ae456c86cd15b6145499846b9957a197499692db156213ec98f83db0d714cc623e839920260d4c53a8113265f041468951e5957a10cc2208ab1263e4792996c5eb0bda179455889e915a64cae220932984c24c9e2d086208437086c2024fc78c0219ec7e353259f2a442c532532387920ea294bc2611f2146ae13092969f8f17c42d091ab19a2157c30d8fc70d3d19ae20c866aa643007408751ad87aa46b298fc3770702174c56946b98a6614c421984b70d714c7617f86810d414c6e7fe89e8a63309b4332880c895b131c256531783da061c7a150f38226043433f90f299a7334c0e552c9907e0cd40cb92c910494c5622a85071f752dd65ba9176a61b17cc986531387ba1fc2936c3bd24d948f62fb923ca5df19c49774a658cc2299285ac51b21693cc63308f30a12317a484842a3830a0a8a78ac5e92122065c78a4f5b840e3d6c7da4f498a3e3d2292ec4fb24b90c1e1b1861f060a0c1a988c4f709f62bda937c45b0a4249bc987c4ff0b9613a25a3c515171116be22784f7121e1ad42d785b118921f1c776457d8d0615f21f0c441083a108487083e123722d1a986c4410c3d4c2e10392351f694c2610385ed06664b327dbc5ed1f6d4c1e28e8a84931301f44c443c59d1a0f12982c441260718048f7530183e60d8a97fc33d06394896227844d1635052691286ab0a0205224c4c0750891084659189891316296c1088a10a5fb10cc29a4fb584ea3ed297dc51f22250c561038314a56f113c95b44ad8a6a1a1425683c708b94be6020803f05a149862f59260a5ef172c20f52f5840e1fc2817d02f0d792d46978850d16a14bb69768362a16342c426d4307860e3f92979cf7d09b54bc628686bca5df144c35e52ed8c421a6c29a52eb846208dc2ec52e986ae0d7a973c35706b54b9607091fea5c7110431052e186ae3e6a96fc1bd16d94b7629d90d903954b6e28184410a651fee29c83810ff53a1612a8e84a5b302a41f2841ca5ab17dc7bb92d500514b5e0968110a5ab0e2420b502d8a1640b43d752d3840e4b32968c20104aa08aa963c017258d4b3e2fa861ca59b3ecc18a4fb786663edc7d9cfb30d694a7e2ff929ea56f4adc92345b58a1616d294ac0ff00f606d20a4d29502914b2e10682aca5931d2c14d44bb8a7607041a384baa58f019c07f4453868e14ec22950878402095484352c58296425a961c1f91e654b0603a8268a57f144483a84d8853b0a7441241c59e0e46c40e252bd844a427a487c825103e31243e1890ea3e347c43d952bb9df21b6c82d8314a5730804138529f8be24a7a229c1c108a5493e290924ea4270f6c90945b5867a09d4227813b256e137c2dc85b518863bfa95bc33d04ea04ec91952b59c3e0b92959c5dd04aa42446dfcdbf17f94ac613782a09e1f065c8488f0f05414abe1a290f8a33710cc8cd52ad8a224aae8179038a5531f1c26b52a788ee3e7426b52a59e1a1f4a951c27b05ea0b82950cf5d24594a7e2ca861ca53b0f6c370529b832e405a276c33309da4092415d2770f911dae09d84f71dd61dac7e186dd10561ad42d891f8a533173412052978bea090294ac5cd1f214a4e0a58326a52309bc103831aa29307948a451978a02465a947c13b0c4e0fa2946c0dd2171411e7869046a12b056c0af808d02993f86343835312910fa61a0909487cf175c1f383e922f200a2276cfb31fb913ae27584ed0c8e3f82945c45b0a4213c27c1c53b03823e0a944c50d1fa1485677c9214a50f1a2c407445d895e12b422e83a6a50b02c40ae52838d0a1484363526f8a423d2290ad26f10193cb690a824a834709f41078f2d0fda068c64c528182764812914d229083d0be613d80fd05f20aca2bec6030af949fe1e78394a4fb00ec01c856684a7113c12950f7873a43da93dc381159549e609980fea07f0f8c81f527787be1fc293ac4fb09ee2be2939c41d2443488420f446388c6173c32b525d84ea197492e446384fe118a938c65d089a48ea937c5b70c660c5292ec44d24b942d6263867f216949b62a68384a4d713dc7b251f989ee47e2934c10f05c544ee333913a8dcf0f0437352678702479284cc6792131499650d85891439498e33e857ca4870e04921526187b61fc292fc39d1ae91c9639281c2a4bb19e4788525b8092012c2c2525989ee495e2878fd0a45b113c916525587ba100a929c1c11ed149460c181cca49f1a1488c524d89fe052c072524b81ba03d2924c02f006611ea923c13b241948ee29d923a851b0094013828ca48b10d48f2524388f6427c078809f02ad416633490588ff711d43d687faa483116c32b523f8a36446284fc4f5213d48f60138389227548ee33a8c489edb091c7b68570a457140c058922f2455463e13f918ea42f113c10385e1240a485c3158633246548e630186830afd48de07080fea46b313c12552338f8e) (ReplayFast.packedGroup 6 0x3fec9ae891a9c07123402585031da91a9e353848d121213f429946a78d4e131c28a89008d4f24242208915091a012402386cd1236496c1cc8353098e043c46186a712012426484891511ea1234032804b00d61b3448d925b098e043c4808449073a10d428a8ed2921323d4246804b0092006c0358e031236131c7fd88fb071a240408785d30a260e7448483811d85380e02480471f0a496c8898687021e240446181c10a2a041470150718d0a116c93742cd88460b32246c5050a5246e49ac89030a3a146c48d89010096012425b88fb089a13ec47a903f266217dc246810f0cfa165c2c1448d8ce20064034839d091a2e247e5858710662ea478b92ef0362230c19c9070a663006c035839126624d763668914a6b716240875359a50646e292dc6030d06496a941c4f711f546e629485252506012c00b8015008a361c69d81611a4a053428d8901073a043c8dc88faa50701140238d10a37324040258049003612dc226867d0b0616142c385970b7a24248dc85010cc2405447a52638b32498a7ffc5ed1ffd49be023804b09692086410926f0a324a0a9abc1af1fad443633f910ca50714549268b20a4df208428c8adc878b199c2cb83c49043208428a926f158d20861a892830a0a2082941c51525062b1a9aac2bf038541e606f9078a38b012c8e251a59f5a4694127470784ea1c1a75ec12f21393ade75b8dcf08de3af27c5c5ed1dbd1d5e3ab8f8aa6a707e413453518a2a3622363c51f0d8d4d3e28e84609abb0f7c6ae9314a0cf02dc80f9066a69b490c41a534b878e0ea29a4c26f0cbe4b32231c6690d56116c290868508c64a2a9a3d0f91df64bba7ccc44f1f313bae28784da989f081c1258c4f1dd549562f584f924a94d167d2817aa687209c3279090a36b072c0e0860b048d15fe2c2857f06de46d29a0c33b1f6a07046278246a48307dc0d944d98f863ba426c862d0d79205e3008816a2471aac920476d86861db43cd4fb9868a3ee2375c39d0a761bac7778f6b0f2e448c77043c58d06180c2be83c50afd3cde1a984109d6b0d4c79b4dcd9b9a11c475a533f8bca4cf629c93389f3f18047cf533ba62a2ada914c5fb24514cde99b84dea673143c09d83df1eba1da43e490650c6a137a99bc7cd0e1605e235cd2570a1e1ae2919c539246514061f18500959b14e456652a187be4a82998c3e30be61104280531f89fe3e02987c3531f994bb61a88fcca593144428b8b02a4ef08b40608228a487193c79852338bd23b7a903c3590c41366e0dd8d9aa3e3049c0bd8fa505d9408e1b1902306bd47ae130905b85ea0d8a6cdc3971b3541062878f56a0470bd41ab421b8b72086a7ffc2011ddd3fbe1a283189ebb081c93b43078bea09841834f57a00613dc8134f2da466137a713c3511291384622090228b6b19e42da4e09889e0e0427a847a8a03140420b4e0587ba179c29c8f5d1f29310e1ed85190f392b6e8f8849295b309d46218f5695a713fc2994acd90564962562c5891dc11c1e0828706957b0b544174ab181aa112253ac50b201d28d627d8f3114661ad24f4c44f248524361c08f310c1247aa485cef90db6416c18c4845869619cc5a841a38bf6068a39ecf2d24b11ae63e48fed02e9068e91581a284f309e436a435b83da0d6a256c6012211123e31f86390a3a4c3c88442d5a022385a15ec5091c0a3fba087c6b912162b643668adb0cf60af416a8a7505fe0d4c24783990c82147c29282e105c60d8435281f1039a3f5c011807d021d0b5615e8ad30a72242c56c86cd15b61ae42798abd0cba0aec16a84ad158a113428a8679020a1cf442285250a3a3c845668a35240e3eea422cd1320263b94713860f1c111cf6089813100fa01ec2d686a4895b0b5415d890b15b21b3456d84c70a3e2114264873d0d4a04341e5904085ab0af4569890b15b21b3456d867b0d7213cc55e865d05d60c3c184890d146a2b14136851f25921b1c36189e906b23d9c25681b500460b5215ec90b15b21b3456d86a90d721504333848f14ea0af4188890d21e62b14406c51f09590af635c890b15b21b3456d8667091e29d433d86a10d3e131c2d382bd1589123e33d82ff06a61a842928398857b242c56c86cd15b619ec28a8abd089a11f435c865d057619e408281d1121a1a8425b8525099a123c08987af1c222ee470182bd101924364858ad90d9a2b6c1a381050cf20aec28a8abd089a11f417583110612044c51a826d05961d447be931924b22ee428e8acc92172ac4569890b121a3ffc7e38ada9fff2af49768ac5089a2ac456986b909e619c46fd8a7506962d447ff52ed95622b4c8f2c4c70cfe3342558d31f15b6146498f8ab125da47944f48261263e0d7c98dc36305fe0d5a976d31f15b62ac453a8673266d479635c84f3107e1d1451a4fff89fe2b32558c6b909e6242c48682ff0d023ffc8f28525224a42042c38a3515621e04412883f26352ac635c84f3157a3cc455884fd1fa22b328f2c2ff0bca1ae42798abd25da14d4352844123ca161c55893310f1d4bb635c890b121a14ac26584cd1fbe4bb299bc81f1dd240e27ffc2ff0bca1ae4279890b121a1f243c891e5266e14d426584cd1ffd4cde35c87c90c9e1a0417f890b121a149489283632102161c1308a35212227a298fd335159a19ec1ef8e150a0a4c7c3e486b90a4e18042f2853923de)) (q (ReplayFast.packedGroup 6 0x194c32585430c7a26ec63d40b9982e02e45d68119182601040178c0f0e0526ee1da91651375303e05e86e3181e2d6e5ad8c788e0702e46188bac817304bc05c8c17008200bc3818c2703b22da4086801d016e02f40678bdf18f204843718b5b877e323c34d8c7a8e071c0c1ac8c6a8e070ce4381834d03291c0e32285c70d8902e660b8703017204845ef40b9805e2d6c05c8b689827015c6094b5b825e011c2a0854300f22d6c0eb81d903ba2ffc6138c7f1fd240f25adc0bd00821b8c5ad8c7f0d3631ec1df8c79181f033c5b447038576305c0208703005e2eb408c80db020e11f46108c2703b230c46078b68986330c45b44c0f8c8a194c32585430c7a01e405e80cf1ce2303c3714c3197be058480f8bca984b010401f8c1705ae2eb2610cee516d1304e387817b17bd303e63c83b318ed2fe604580bd016d2d6e1d78c57076e2a968e88c768567194c31e82b322e526ee7388c7691db03145ad475385fe31320dfcb5502c22d3a0cac1bf068e1d4c0ca41bf837e06560ca8362837f06fc3a9c75311da23bc0ca86450ca615042a3863d0d3e1a844d981fb0b5209841338081036604d41588b83145126ce32285410a8618f4889869e839f150c2a381ed039d024e01b85470a8a024c0708028858b177c2f28b30843f150c2a381f1039d06fe0ca8363043e1d4c2a182c517f207044d981be858b150c2a3875303a61744329832b20422d6210fc2c50a86151c3a981d3043e304c3a98356858b0654189875325ce18f432281950d3e1a841eb82c5040e0c4c2a186530a8209447eb826123e20ac44dd8c85268126ee2a08543165e28749508a66858b0654322863d0b0e1a7a10fc1c1021d06563a98c4d032a17443298c0f1842319c10f8359064a31cc184917313760b145de8aa51e5e42a210fc309032a303c6188c670ea6313461085bf0ba2150c64a8c09047a087c50e81c113b9303e3a98c4d032a171c2e885410b7e150c6078c250c3a2ccc5538309038232545f9823d1869309660782eb0ea61744329854304a20d641928309184a2ccc5538add18a719dc19d91cc984b07e487281370ca617441ac832504a216fc0ca82eb0b8e150430d826104ce018c1e98fdf1fce22248f39008981f0c2479f85470a820c3c0da85bf0ba2194c2a18c2506b20c94629917904be303c198935b15ad303e18790e50ea631342a18c0f17f21f8a629c6530ba20c943038269190a44d43048c52984b17442df823d24ca452c19a8c24a297095493250e5832a33ba733ce6717c1417e1108b8e9ccf2f4c2b58bf098af0ef41e18c7a989b150c2a391409883150c2a283a696970e9c63b4b39968a2d2c2378b3897f323bc0e089b4946b457c5bd44818cc228d2161cb8122d22f0a0cac1950612458c2a08543058640f41ea91590ba216fc11e8481190a30946298bf90c1e30d6598928314d1120603981bf8ba2194c61a41958586456495981fd22a23ea4184916322de15042a1903d1cce0f541d7869b0ea6151c0e785d10ca60d6419281bf0902307460d8c1917e6304c5e98c0f008604a406389bb032a2a9619d8a38832b0cc456b819516d926ee514833114f1120632985d1064a1d4c2a08543008212045508aa5145229e42ee865b04de0cc45fc8c4d03ae315a240c1c10ca61744192854314ce043c198833b188106fe3a985410a862ccc4dd8b31154e29a482f8add0cc60cc42f28c0f189a06fc62b42c38d36150c3a9854703fa073c2c385bf22960b0c188826721c90b0e3a986450ca215042a18047009623bc4d489b5096225fc1ce8c1919062ebc240865b0585452e2d4869b0a861d4c2a381fd039e452c99887530a86011c47789b522ca07044bf8c1d1742121c60c53318622171c2df861f088e4392952c73504594a8684892a521f1402645f9009123547c62a0854725411d4e17f8752990b32148f3c335066628e28bec1550a6d28d62f28a3486070c0c872515383e20732775c1ed1d2130d68f3832a8ea71d4c8be86530c7a0ac41b190c104c230d477589ca986b194c1b190c10ba2424c31e8753056230d4775cf2f170530d631e87530ca60ac48a9917d057628e41998c6717f22f6c61a861903c2314c06391f0970f0f7c77547538ea645f4322863d0d3e00e45c386450b8e15042df85470c7a16a42d5924104c6187c04087d721811d4e3a986450c7a1a823a9d17d00722e1c31e875310bd3fa62a08547007207cc7f481b2a3a3150c2a284a10751454e2c391d0a183150c2a3915321813cfe2a085431e7d48ee01881e116d9474631e86429dcf151c2a28ee69e7f298c2c48a6680ab04ac1dd80551e7d315e6298c570a6e2f6c27980c702521ad48e8882508fe48ea14dc26f06620a6a959c5410a8646ee03c80770b59452e2a1854523753b9e8a58ee6a4cb15042a19264a54307cc0d95283832e287a804c26f0cc6080c0cb8bfd20120a6a5bacbdf168a2f2c05f812116e949be2859082a2fb45f48dcc2ff06c545f68be86450c7a46e41ac869ea373150c32286530a8e0bfc8a982e0a2fb0bfc2a185410c8a18f41b191138d420f5c7eb4ed581ce45f2769c3d70b593b0e14a82971d01380e10092b2921314ec950472d8e5a1ce20e4c02703920e9a14ec29d0d691a9e2d485ab0101123626386a712064a0c24689090d4e240c48085070092380c1ce810f2086) (ReplayFast.packedGroup 6 0x18c2fa8c17182a21c2139c06f001e0d3c934418f91b2216460b888a81e72114015808900c617d401d85d301e621dc45483350a223062079c4cf108a00ac04480630bea03cc5ae885304023812079c2ff00c617d42e280f30c2e0d8a079cc1701e63064198909310b903ce28285090ae614d2044c0630be6176c2e188c510c2225419a808912524a4c98f88f312460d0c9a340898cba14347ab402b87b2207c78688250e96209c803864f108a2394427865d005600440388b61116a309c48891d5110617b41008335134214e40cb90911dea2ff43f8822d24ee079c1bf8379011220140e685690b221fa43f7806101e60a840c782730da1268642288e516c222d460783d9103e3c3442288e5184e24448ea8883182e26840088039007601c440281cd0cce165c2b24c278686423a1ecc84511ca19745b088b507b213ec2f5883f0d6a220c19891d512210f6642288e505fe2d8445a806d00e2303c49b85390bca0f644418269066a409427b898f06c24454949833912f24d1c48843d9806a00ec8ea85fb1222081c1a1908f06624d243b484f30fe20f6420f4845908a305601b803509fe057a4c1c0370072317460a48618be617d443048459ede01bc036803b00e201cc422898f114a174c03189830be617d44948c1710e1211627b844f1089309601d85d31ff6266a610c26d175d306627b865d0bd6409c7ca4c17870213ec5ef4c0f93422ffe5ab893697f30c2434f4b75807200ec5ba4bdf907e28cc77a4bcb8cfa166434e487f91063fec43f4ad98ce62b625d9c5f10acd2ebe29c8c62975b17ac81a4b8d9a7a05bc67e4b779c7e0a647284b758cce3b3211fc5fb047d2dce1ce8f5096df14e4370872b17f92dae330901496bb14344524b578bee2d5a5acd091065e36fa5abc66724f90c5e137866509f617ac18b4b558d1a19a413d9122969f13ec276431786623ecc18b4b4983e20f2c2bd85ac845f431c1174b37852e3742476c67725b915ae1a986c6896b179c89740b98172073c8618b54891711bc63640b991da030406181cf00020ddc2e785bf0a8615ac25a8b37017214ac2948b9d17aa2f845f48bed07063bac24583fd1cce107c57744b597c619143288529090a12d22b5c8ed0182073c5a4856b17a92d264768b378186073c5f149bb87fa11ac56f48ed9676073e0e780bf166e404c5a441cf839e2fe44dd41cf839e23b42b5c38319dd073e5fc848516d60004476838316ee151c2a08fd316ae153401a80bd0a860f4c5b78b4f039e2d642b5899d197e43045ae82bf15392dbe1e9800117f212145b5836511da0e0c5bb85470a823f4c5ab854d006a016405e8645008e04c404081ed16b215ac5a5877f24da0fb422485291f0a1e1c5b981950a260e7a5a5c05900ae1f3c2c741cf8092073c65f90c0890b150c2a291de87070f542424005800a0e0a476c8ed21862d2a552c0bf012242848d7439387663e9a000c0011e360e4a241caa50906459a37bc0dd0c290e4e37b80010a821514281839296d3079c0ef81e5181245ac61e4b5b83fa3ea210fc047043d1d0e3a180a48def000437b85369697031405f8b40968b04a408d8bb2954b010c0208c189377031c5b7409381262fa2381c1fd1e651c063049156890b15042a184848def0f348ae44858c323f5a241c2d718990ea619986b4820f113423d40938d662f6a003cc87000e120c2428bae800f320c2458bb280032da40038bad008a00045c680930751001e5a58c7900022e34003810718fa109463b83c923a10ea65e5816117bd001e5a5853700022e340a88bcb17be001c0948c7b0a4a2d6a003c001171a2f7c0aa8b4502a22f2c623800722ee25b438780bf02f50ace023804b0961087e06f8f72820f037c8c940b98a8615149a54007843208941118bff23e2309a000c001017230dc07881e503c2309c1598bfe80032d2c05c8c37024600045d680db000e03d44dd8106800f02e40038c36820f036c01f8c79017230dc091802f0a86151437b86fb0e023e9c1d78c8f076631dc1d4847d020e0aec15f821f182d00065b48b750df6011c05c8c37024600045ff80391daa2f2c06e80f5000f0a54623400196ea1bec6078c27169631e43818aa5008e02e461b8123005e0a5c11780f5179600040038ed50dc600d438c8b4504420662607c0b9186e03c41598bff045e40845e54b75969626ec5a58c79154a02e461b8123005e3e9c0208c1716ea01fc7484b75805e2d2c63c8aa5017230dc0918fa70086310463b4aa5875e0efc1d98aa518f52d2e8098b688c97021406080a0817300bc5ba80b91696309c5ef8121018a0bfc18887531efe305c32581d916d9153e2f3854e96972d2c06a80b9203e2da205ccbdf1796048405c8c4696eb01046128c4d182d02e606e80b90df203d41478299192a2ffa5adc16518f92d2e5b490c318421d4c60b8b4b184e07640208b5b005e2d146078b74984340c45b44c1387f60292607c5410a8e086411090bd17fd2d2e5b480b913761be40228c0f17fe2f7c0908b4b006a022c7b980d9188e0a6407a4b4b8ea6305c05c87191376303c5ff8b451696311a607c04503f202e44b685410a8e00e464a81b31fa60a3c10c8b45219e45d408c8bcb1daa2eb25a5c225215926ee63c8703818e2f7a05cc7530171192e2a18545075e192c34d8c7f076e2d2a325c3af0c8a))) (q (q (ReplayFast.packedGroup 6 0x15ec738455b8cd2156a1c9c0c7072505661fc815882eb115424981751fda1eca2dbc5b90b6e113c7cc92a88c2b052c40945e98c7218fc25845e38096011c22d867f0961175602280470acb059c6894563808a34f227ecf9522163cc215ac66905690fc624e904e87b310c421785b9065f183c12542ed8b363fd2158c2230c950a8600691ac8537048c14b82ec850b07d415491271fc509ce2b785d5085108a616f828505c5056605f91ae81ef0ee41e08ec480e700bc0168cb280e3178c1008255045101be58881970cc617a4147821912c609bc101832f00de42445ac8f0f1e2a1f4c3ed812303ca3c3439a831b24ee08b406e90cd0c2a1bec1d786f3235e0fb41be83951cfa441c75c406f865e080c1378b11032e198c2f4896300de20fc039829b054201c40f4812306361da432790071dea49dc11683bd02b101ce2f4896300de20fc2c3832f0406065c3a6864f200e3bd4114822d04a2182c1fe8b1725c62ba2038c5e912c60cbc101826f032e198c4af829b054207a409180dd01ee1bec37e875f00e21da432790071dea49dc8e44071865e3ed4178406f865e080c13781970cc617a44138825103e193c803874b1e1a3bd4114927705360a8418d83bd03ca048c37b406d8cd20ac2031c00d010232fc0fd869e8077003406a849f197e1a7a01cc5f10b422ea201bc00d008e193201ac65d09ee409c8fc402b9c2e4044906401380420f9491092d88023003477e835e801f0ccc841400d9ede00ac0078011006a004c0064035807200ec2b291430ac5003600680118056003c7e68063002200ec03880730b5a2dd48a285bd2275004e015800f1f9a004c0378037001e00d4015403792661624496400d801a01b405b8273006e00e46a48cf9053235c21d3c65f07e1003e1d3802b06a20ce400983d9001e09cc136806f09fa043c4aa893312e6423c2268b570cf21d9c5d7899a89fb070433b827304da197c1f188f911fe113487b43e38662423c2c887690c1626421d3c02b06a20d4c19c8273118209bc847876707b2003c46588df24e2233a009c02b00c60e9c1a9801311c90e9e031802b00de24dc01ac03500760e648a285bd0b9643c4293841e8027018c01580130b0e0e9c4d681c104e60ce41a88911040e1d9484743a7802201c47e6923906a63d0a009c06300560f644d6807107c601cc2d68013074e003403680b7001e25e41ce8d8a87e30cc496943e380de018c5ff406f80da01cc03183ed0892003405b8273006e00e40378d4719ea0a646b4406f87c6018c21a85eb04e6197c006806d016e00ec037891104de0cc4103908f259a1da41fb8b6724c10f8e21a806300560ce47e683e3135a141428f851d12f2263c1ce84f91ab90f8e036807300c60fb4224802b001a02dc01a801300761b2c1d3857307f232c42128ca880df00ac006806d016e0d4401a803b1ae60fe4652402b805625841f184fb00de24f21f1c02b00c626e41f8882712c21f543c885df007200ec037893d086a499c4d38b750cce221c2b282550113161c308406f8056018c4dc83f1104e401c139806f00da00d401d807100e62d5c7f38089132a0f8c27e841f0b7a17ec42288870bb709548c140898a7200ac4dc85df07be3d7491989190112221a1f8c02b04e6018c4dc800d00da02dc03989610fd224642ed88870112083c49e844922f210d41f885f9134d0fc601d83f11afd176e2ed883e8fd3177c32f83310bb61ad2139c063116a00ac45d806d001a004c03980b707b222bc1d382731132003c44f8515073a362c6c486090a3a3f04452400f8cf601cc00983d9074e01bc007856b0a3e131c89543d98022004c039930f07b23862139c063116a003403680b700e201cc2d68b7516ae09a41398895089210d46ab4159a33a1852031c02b00da0034008807100c616f40ac88bb1fc238548908f431ff602dc800415980c617cc2de803b0ba600d401c88070fd20564422c02b13060cd442e9121110d1fa601a8039100e00ac7f08887134e24f460b896082b3018c2f9803b0ba600d401c880702b2216446c88c50c2f08040c7415984da01c40088f431ff6018c2de803b0ba600d401c88070c0e00ac30b888710fe21dc89081c102b239bc2a68e8e8c2f01c40088f4300c616f401d85d3005601bc0368035007201cc30b8fe7184a44840e08907199e39bc11085908c2f00e40cb806d001a02dc6a145db805613dc60a89948b771a1c1a986c48b23081c9a0419383263aa414c8dc68ae735fc6c184251af90fd628285251f2a1a743e4858724850fce21a8abc87e300ac49e838112c10f66821851f07490dfe2f48b6e86f3140c0af4273916a0954429419385262cda015c6cd0055022601a8039041e44da015c02b12b63dbc044418f866a17ac29c818e811302242f5802b007622642e98063129e17d429c886704020cd40c7c19703263bd4139883f104e401c0c787f084e70fc41fe92a50b75064e19a85eb0fa61f6c3c086e10e6a209411683f5107d063e1f9822c81e717fc93140898056256c03185f3123d00ae7b7802b108a018c2fa803b0ba60044038808909f6063c34082ff01e6064c43b88a9107e207c7868c27120e0a0c4028273039a131c8eb41938076174c03185f50112063c17f84fb006e00e41c0837910a6229494984ff111e3a1c7558dd506862d3c0c9928c86f3) (ReplayFast.packedGroup 6 0x1e9c29688a71302197c136850d129a113c712900288a3253432e851908a20e5c1ce896b098e14b439a898088a30bfc4a6865d0cde014c352905d0b0e229c2b787df1efa1d24801878113024a4c4824053806600bc25b84c712d611347a8845108f1014632f87da809b02bc3a786cd009a21346fd87ad1081013636680af0e9e144c1ce86670cde01342c385a11dc21f943da805111c60bfc34086a1096e3d444ac40519dc23dac4198f34809b1b34057874f0cce190c02687ad11c5013e17586a4809b199c32186cd015e1d3c08381ab0a2619bc81c8513073a19bc29d804d00a6014441a88331fda3ef47e5856f0b261dd43e8879f0f7a013c08288570402484c21e842e809f013c02984930922113426147ad8692227a3a7c74f10921b344bb8dfb0356233495c886a8e9f199c263867f0f4e1a8466882eb05fe1b34018802f11c622cc32f826d053e1d1c7748f348e6b210c7ce90028aa71474298452d8cfe48fa083c735020e179c2a987d90f261d3c45684f309f6250c4a384c70cfe3e0428d91191a8214b2083c5e70aa61f643d687930fa61f7432d80af005a00cc08383db115a2b14770840109e6161c2198537099a132c423862312b11eee28b8f168e9f00b401983dd09f21012083c033005e13ec0834735815e00cc01785e50cb6154c3e987d91dd21eb43dd873510861d3c25b84c708f2112c2268967150a147428288928e9f179432d85530fb21eb428188430fa61f74432874e912725f433790388e9f1524057887d11261d3c35285ad03e207dc35285870396225c47188d3222a2b144664897805a00c4017868120ba1a8432082e51e5e32d48618cec912715240578069109a16b488086a505fe210243ec4410a6d219621f85368fb709b414f474f86220c3c22185368e6b179432d85530fa6140c3ed874f0e6a1f742a480af10fa25644ad910110ca232434091d511ee1e0444b86692102416432184cb035216b243ec84707c2212e22080ad1c221f8c26684cb0b56188a3ddc5e50aa61f643d6865b0f76247442184ff124d1eee2f285530fb21eb432d87bb124e2474421c4f70e651eee2f285530fb61d3c3e987370cb6210c27188f1040e1e041a0824b112609443c7c30906c51e06018802f06624ac2399c44f2491092622a867116a1087e5198552815f00b401980af1356177c36689b1049221f410f8931086a0f6c200878b0f2a10b42158e170a2a0e5c4c38971098e493a124c20104aa256c39587371d0a09241a3834103762374402810e843f00b410f84f30d6602c4651903102b9087e01680b10a0605748188cae815f25e405786b30f0222b449887bb0e661e3c425899907be261c10f894f23de21f2425c8ad12621e3c4cc85390aa61f4c3e186e1109607fc4aa48ad805a00cc90d484b90960ccc19a810f115a1e9c48f8971262a261a3c7c84b005a00c42d081ab131e21f4128820104551e064bc878f12e61e2a399c0af0d6625e401680330e661e4c3c0921b12611e0639587c3015e1acc3c085cd0c024a5c4d8887d043e261c94489528f0325e439787810aa626642f887330f261eec116c5a10c3502be4bc8961132200b401880af10fa080411649918e5e1cac4b9c78112e502be279884b0bea09840d589990aa61f643c9898f0b561eec8f785cb132224c420e80af1059264627d89528f7700b4019843308821eea4c7c02d0066188497184330f771eec49841ab84c200e42d081ab0c42217c48c898386221a924bcc5e50bda17ac4cc887d265624c24b0c961104e207c32789739dd2154c4cc884b125a26c46fd8f3511b9258635a865d12a5154e01880330cb6154a4adc02d00624b4210fc84b043d253e2e68031006614e42f2865b0aa61f4c3ed8735129e255694b887c929f17fc425802d0062080411686e1253a0f7c4988987043f0ccc47f810e801b003410f493d801a3b9a353c00d0d4d118e0068462926f00349a74933801a4712496c00d1f8d188e0068622834700340d14307801a0c1a494c00d25a90856006821488c300342304561801a1582491c00d1df9110e0068442923f00347114919801a3f92488c00d1931241e0068cbe89c7003427148ff801a3b8a24fc00d093d23e6006912c91e7003489248e5801a436a46fc00d1bfd23660069088919f00346a248cb801a3ec2416c00d10590c0600683008fc700343f1485f801a217a462c00d1fbd23060068f76917700347924029801a00a2040c00d010122d60068f18915f3f244f948a98c921a8244fc1c1113d026e04d83ea914b196c779489f9ec63dd4977489983a2412c0f886a4912b180c0e6488f801a0f4c7e24707867a1c1a1c9c0430725222e1a38f08910f07a417943a784de0e9a441c5071ab921fe198934890ef0d0462748718bce499a433c65d2081086e2d9821a857b19c415e48618cba3d5a342c65d256d15ae342856a90bb080c5ac470188661c021d4c5ed075115fe2e5857e90b3198470448538a164152325c1190c9517560b585d4909f09f403646c78d0a1b1a422c6871d690be633482f8902719a47c344c58cd21312403c66923191fee33490fa856f19a415b47e98a4241c23d9c133026a1a923b5c26123091d3628a908a8def19843fd41498bee05221f0c5f307c11b2e32e876a87cf170c1f3419f888a067a326c5e12489192e06d80f48c73)) (q (ReplayFast.packedGroup 6 0x275c2888f1710623df492c89fe82eb02bc4f3838f0256286c43d86cd14320d3c4eb867302ea28243d68a171ff6366c079417588b6146c47c84f0815f1b14189838f025621ec0578331138e0c241b1826704ca0d5c3f1905c815f21ec0958a1b0d8a0e3c19c817513ae0bfc4ff82070d96283c0578669138e309c7e1883925de282485a84c70a36042435285350b562462057c12b143627fc34082ff222e190c3508a170b0e12dc2638a09089a02ba0bac38f067205d2362ca1902561b3450d438fa06e0e3a361c83102724bca290cf990f8d0e3e0958a1b071e1b3450c438f93ae04ac50d834913ae04ac50d887b071e0d8413282670fc6137c29a91d70d4a141450b858720e50e3e4eb8309138e09b418782eb071e279c4ff865d0256286c339887b227e247c7a18a0f1ff6113c9048a1689bf111c22288b50d4a18641b0438f93ae0e3c0bac9ff02ea141432e82750256286c339887b25b627d427d925d1e22282422788f9263e283a1c7c331138e0b3e184835c82eb197413a812b143619cc2d78a0f02ea20c422841758cba09d40958a1b0ce63be495d921520a213cc27d844b02723c144fa412b82ea0e3c167812b142d0b3e16789d702ea19dc0e084df141247d41c744df8a3e05d2218c1c1068e081c13a87651dfd0e3e28e8a0e85c319a417d869e859f0b3c3a389e6859f1a1c1a986c50b8e05d435482ff059e06ec17082df0c820e3c35042cf86a63f3450b820702ea0d04127873b0e723dac7be8f6314121484507924713fd05d60ba8f3713ad05d68218a17038219ec1cc86c306720d442e589e7040e09d412791a50e72282477c87eb1dfe04e49458a0e8257180c0958f49141104ae1ef850f10ea21e40ba87c90f8e1f347a58fed18d23f2c3858e1708620ecc1cb839d142e1a0c301858503764c3c4eb8347020a19e4429824d02ee0b3c09580c9065b07945b6417588aa0f7c28784df027204ec4f3832d08aa0f7c28784df0276279c4eb81050cf205d41ce92ed142d1d261038fee8e8f0d441cc851d141e0d447e68a170e6a282433a91f50376070440289d68e6b0d44363472da20a1f2237ac33b074d09fe23c806d04fe3d0a36fc0db22d9169e207838c8b3704a486e45938c1e032421e45738a760e743fa456f81460fe437a44bb8a82199c32b447984f601b222ec02f0242031436b445186861af2203c67d0b2e199c34f438b89ee0f7c01a922d0b66383214fc1eb24a1023e04780b2838f071c2cd928684ef07ec0f6880e84573c74107827d04ee17e40d7814f0485087e1a88f9683a30d4483f912083570f340cfc0d30891041e2f2821f114902be1ce85131711014e28b81051f1a1eea028c0d104d10136083804d033e02bc0288053134a199c0d587f312f906ae2ef86670c8623ac0e886770a76257c22681aa83a309b445c8347038241dc442895b0e5a3da20d5c65d006600bc3bb87470f4a06ac80d847880a702bc0198001005e1aa433d80530cce190c34e869f096e132c263830920960eac20081d1119a0d1c0e0845106a236f20e8c02f03a223241ce81c11b81074633a853b00660004017865d089a11e43d587a51f7a1ddc1358657005a00cc017839d1dc2374c65c90450c12103c6ec4053845625344b5865d089a19d41ce851500a63c8435288a705d60bfc46b826d097501460cf80af0b0e01444d2822b12d607444a6422b8f4e15ac36388a711ae0ce41a883e31209074632e8675073a3b847e4851500a61f7c4c08f210e92147445383990f020d4448240518b0e02bc33385a700a2257c0e882ff0d021a8425b84c712fa0e742268b4683a323ac2c380af0c0e00cc30281d1068e07040e5881b0fce094412a86df110a093c2fc81ff040e245c7b88407048215748618d4e835700c401782eb061222e432f829e80a3169433385df015e00cc00081ab07560e2c28e867b0cce161c22e8f210d420bfc175822b1dc23f243ef88d30e920142115c8cd068e08aa22ec51d0a0a161c25b869b08ba12461a8835c88bb14ec22e839d1f922e24226894688bb23f499c8966871719ec35485a50cce161c1cc86c306720d4c1a885cd07161a6c303849108ba161c1b18251073a206c466445d86c63b9422e80d508123fcc224445d88ba00b401880330a6615cc0aa855d199911760188033005e1172248c033000200c4017840108a20e7422ecdb70aba374a228c8cd113a0f8c47e440181c647fa1c5c39906a60ce433d8f210d420bac29a901304560e749a8422b919a22741368fbe835719ec3548400833f02bc29d8033000206ac354867b033e161c11586670b4a16841c58401898e15ac28f845d0fae43ca1c5c0af005a0eac4bb839d0a2a3f244c6851d19c2430c6c4422b933e4bec256896b1f9226020cfc67b015e067c4cf894d25f612b47138fe112d6260448288d70cea1a120cfc67b015e199c321869d0d3e133426584c7209e0c3c82583ab0456174c2f88601033e186a115c0a70ff225da0d5c02d006200cc4d28851136e16840d5838b110a24ec2f6820107b64a74395878b0456466c200438b8cce1684971838b118a13344c14051806200bc175830900a2228a026c107015e013428c849108a2235c79a8833129a19bc32e80530cde00c4017874b1ed615bc2c386a505d60c243ed88a68923114446b866f0a760e5c1ce896b098e) (ReplayFast.packedGroup 6 0xd1c4424371a1aa018c380430b933e3432047c08f0a3a14a4292889d11ca1afc9138371075642bc3038aa3131e2a8c5b789990d520f9430389f502ba02c4056830b04d21a7c0ea8807158a25544c3897686e30f94265813524b60dc42cf87e3015a05721b8c6a90afa0e94012837101fe19a45b0498f83f60574068898e930f266c304898686171a648e182a508021194185801b0fc527d633385f71752038c7f1869e91cb227485788e5011d263e0588268928f42bc45348e58a4a14a48a289f521c12276292815a8b5f19742d741bf837e2d4a3bec5bd25ed02d64a3877c811f1aa4303867b0a52149426584cd02b6057486188e5016a2274068806903f209744b3806313661b04333808e91cb19ec34d869506c60d7403180d10d820054472898e913b430c30380b501a209a43f18235258e2274184806c96df34dc69181611a190c7e18f8fcc96cf0bfc1a9822896c31a7c07182a4931f03441ac88c100c6263c34f8069009643ba4b3c35f06ba0344483406381a2018a4b0c60f12cd23de4b0860b11ed2d763058e2896af2b8456f8fc915c92d1e5ab8b46958b34cc68f81611a112a8e5628aa296af183c5ab4aa39a6e2a8c6914ac58c1e2b1259bcd570c16363a551cb3715452d663078d5496af18247504b479d3a182c76c4b3782c2183c6864ac59a322a8e69581611a012a460668062909321246884a858b3e0202380d1570e02182c61449439e46250a519c1671a09286e32e8fb693af275c68a4a199c7605a46f24a17811a02ca1f2cf1b14110086210802107ca2a42507c0e3054e06cc32b802708c90c7e1a9831e941316fc2e7841693ff16fc2e7841e93f7037c96b49f5a186229a4b8c98312e22db24f3c3b3238e35f24ccc03f1331275e0b48d9491fb04c447e431f954615f418f9238938f269c76c4895830622524dcce5f171d17660fd80a284ff07b413f42398b7e17441214233846608e42ec494d8b7e174412043c98b7a4a6208cc94d02310eae1e483aa936f14e429d8b2e936310d452149ada342467c0a649ab82762eb24d3c3bd076e3afa4d2c9a7134a372c14b8e7e934f269414a82931b71064e0c98e82934b39dc6e182991d49263600f898c934300bc019802d196d267e0b38d769337046c0938e129333010c68541198232365c08e8da4932b008490e4991932205840b28e2c932337a40b48e3c81ef0ecc07b49718766362a43cce651b5639846f988791cd5229e4b888a6931f486446b8ecc931b008c0a649878236049c70742298d0e08a2146c54505191bce0a786f291a700fc4694983818e0f045b649778066031c4bb4947818a251a4bec0c71ad1229e4538d168efb25f44a346f38efa1bca4c0c16102ce05a471c494d824225324bec0c91a6d25e68db8027074925de1dc8b6c91e3051c01448d3808233fa466c7190339230602481ed01011df65bb8295052e3902379cda71b4a0a4c6d040739e061924840400592b601cc46980051b2e36ac6d28da91b46047415f83b903b64642002c11901f21bec09180051c8e37cc72a81db11e1048e6f88e531c8a036c15f81db217100163be86f30772471c00288c08233048c09081191bd5232646688c890370ee41c340a3808a206a002c3f9000a028a4b9d19f016525c64538d1d02ce33ea4b5cfa505e5259e3048e0a92c3336c3048cd892b7256c4b08d3692a7254c6804961818632724adc0bf018e32aa4accd3712ab182469f42e18d020b824a9c1691ab5253e6d586091b5d2536093811b1b31251e7a28d56928739343048e4e91f323e46744559879a034c2ac45558aaa17f248bc121122d23c615f88f09263103c855408f8bfa023a493c221014924761da8ce2922f049408c8df4920b046c0948d9e8ab3467c2ac48fd81ce044247cc16719e123de3078ce491e3048c87480f891d717e4471c6671e0d237633482a70cad235e11a921891a7010469448cd83ba07a472148c99c96076c72b48c19986076c66248b3824e48ea373c1e90dcd22b68108cae80a719c402946898d1212c2453c8a702c605b467e48a79a620584683456f801205840b28d1280132e3468b40039b6611bc00180090add228e90f8656910b070428a839d1109227e0e08d4c913b19243208bf8912f03449a944df89be1114223885f116a09941b0489389ee49ac7a69024910b3eb48d287550b7240aa43dc11f090e130243cc1191f4521d606a861907aa11221b5c1830aee01241e8855d1c3e4bac460836a90d7121c06d8c6c90cb3a340f8827e90af01ec9604851889a19e483e484da3d21baa424cd3b02c23492423c26f04ea28a2421ca2104ea28aa420c33b06862a1a40dc0cd0101203e4078cbb018e32ca407c0c3017e36aa402c55d220d1fe602481f101011fd613688ec837306e4883830f0d491f9e22a844f13f51f96066835e8fb719843328a628f7707a4093934505e51ed633085508f3f19f42d64225844a1534057478180f201fc13447758c163a7a037ca51140a01bc560474f867a2a1a3a5c341069a29e2164c67305911d1e2c3804e8d9714648ee46c584a24c9a22dca6b04da28aa1c7ca3104da29c20baca7904da28e2095d24100d902be0958a1b071e02bc4f381750272116c507834f13ae1444339903910623df493589fe88b702bc4f3814b02eb05d450780af13ce0e3c0958a1b069e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197432d865f14991bf617f86a48df709843c746e786660cd451644738bda11ca36fc61906c5035e05580d686b729041988aae85bf09ec17d90590d024ad212dc5a904b508a61a98fcd04520d6c16f466b90822ad22fecd1102ce35e22ebc001077a0ec464445af889e4a9a2d3cacf1f6a2a622b7c69b0c41159e13685ae8aab165c475452d955228b44f086171575131613a826f144512fe55689e51596305c518449186820e9a247cefb08a111ce2f280ae88d3065c786901684b7168412d86a688c717941d3441b86822b721f2c0451521061669d81851b250de669a8d2102c2342a004c3790012349c0b48cfa81db258407641b7836e2fbc5e0817117b902a612a89ec802702a400943e386760f8a1d5c0c318250306060892686f304e42b74371876a21ea0bac84702e90a6e0f0829a8643075c862431d82422412157c3cd0b4d05fe0eb817e854f131c296429d8fd2118a0f5c1eb11290a562f389e8852719f446c403b87a600ea146c65f053909fe2eb8910836f06dc0b2816b179106de6388163179d06be6aa8d0102ce34aa0c2c1691a21048e75187751db503d605f8ca281b30c841ab408f83e646044bc40219b9e37141498dba8023125c2994005800a00840aa8011000a42bc0478021029e3b9400488490d663582010c011011e3b9400290af0c0e03640a88503024603d434a802081eb00448218399011e181c00290af01b20d4c78f835106b23b9480e85c70d5219ec28181230b7a17340a883ab13321a7c27f80f5030a2dbc68180090ade2b140938a1912ee076c2128e34830b161c451826b16de00246b0843504fd03d634f83d7048610049ab869e81b3023c008901d0b9a0e6433d8005026a410c303835902ba038407f8669099614cc34f81231fae10243be855d0fd9023e008901d0d5200142e3813506c61e3c8e180fe800b001400881ae800b03642818607000a03642958011011e3b94068815320861aa433d8399203a16f401083d70d361a540fd8fd704d208d436c8353055e06dc2b340d9800a023c06880110c0e19ec1cc90c301ea048c0ad808d06a20d6408c8d03016209a420481f3030a1a7c247814d01b20a046b086b319ee45b476186fd0ebe221a140cd3b0d6634ba047c0050022430c1b1869b011d06be79b904e811f023c305818593ae34fa091c3d3156103de74d860f1d9103d60088532800b00141848011203a0014334909b0cf60e642e380f70b96173482183ab0672181c7a382af0d3e204c1358655030a0a040fb858707ae16b40d7855d01ea0dd42ef83630232094442b8ab10bb209a44ad853300ca13cc0148083013a04e4569821d04fe10d41ed8d370c2205ec40188010e1e3be43c6896d024509fe4038333021e29ac2cf8aaa843b358469741238806028410e831d23b6043a07bc6a9026246a2002c379000903d62e585bd0efa14ac20d4005802240742de904307560e6433d86a90c0e055c86f80f52042057c295895b06a20d4c1ac8f1f023206dc4d08d03000a358426584cd09fe05ec4c6827f0e1e12fc89d86f91fae03dc67a89a50dbe1eec71440f782f61c444cc80f712e21b9c45981db1ce900166818d2f19d634dc14a89b10246001421a847308d2182442188ed144109fe12f825d135906de1e7904524fe48c4333828c82570f7401a40f580220e640ab83512062057c29580d70996133427f8363061e26b2047c9531a5500860048b6f0c122642008c08f0022053c07a808f00220544070813501fe19ec28e85290996108401083e5092a13140a640f5811e00440a7808f206206dc2a38011011e038409a80ff0cf603d42a08653061219a4095869e836f023c00880e1026a03fc1848011011e1aa433d83710a52256c28e80f50d82038409a80ff0cd205440789199096e181c34f858704fe01b423c826b0caa09f40db89950aaa17f48d3859713320a9c24886b31ad112467568e891da239ac76383b111650a9e28e81390a0a10d415344658cba16d2153cb570cba0a9c935844f09ee4582153caeb15ea167c53f427f8cd2038415381f70cae283c1b984e50aae332a07ac0110c0e03d411c894d22d626ca07ac08f06e20044070813501fe181c18486a90cf6132c28e86c101c204d407f86690d3e119433584e5132a17e432b91a701ea08ec13f85851fad119633d86690d3e119411590ff109d0dc6008808f01c204d416780fe836f195c190866a81eb0a9c0fb90d081db2d747034011811e4664354867b0a3a14a429284cb099a227404690c3002226540a691a70046036407780ed133212ec901837102321fec24883ed07ca02b490790f5135a06dc0ea8db501ea22bc35988d681eb36d408c89991cc6253c379887901ea1bec21d8fa691af25f45b680f7134e3aea248c6a90cf6132c266808d029a0dc400b83631196248a1b8c0170d361a641b84011913a181c2488011241e225c18fc35106bd0046248869b06262274861808f011a132c292852923320c3c1a8896706be0c7c008801b0096235c0268219246225644728d6d11f20484457805702f61c3c3b7833705323a243048e8a91cb2394304830a91cb1acc6b848af915e031c6c648af933205ec5b6871313ce271a44ec52502bd22160008b6d12ee0ec4640480793ee22bc4f844e589ca47ca232c67b0d2a1aa486a832106aa43d48ca84648b3f) (ReplayFast.packedGroup 6 0x19442a18545098e4c8c2eb8483037e001c294875309d240746058093032a073c5b6811b0c8627ec5dd8bbd048a2e8a003c003016a027426381bf0c8a18f434f85430a8a4c8c24185bf0b8e18740008033000e1c0408f893d0c861d4c83c8c0b0126221408d8bb717620fdc16141bf8b7e171c30e86450b9e19440a885250a561ec427880070e020654289815518c230bc5e68b4d16d2088a05ac1bf000602742df85c70c3a02d41e9819f02bd06fe001852b016b06fc2e385bf0c3e0274380815f023e191431e869f0006150c2a284c72646120c0e681f5016a02ac41641cd8a86171c2df861f0e02047c49e800106ee323c00385d10a8e08f44678077039a302c049822505860fdc5c9847121d506fe04e87010c8a18f434f85c70b7e187c00180010066150c2a38545098e14943d89323023e11840ca84830a26098c6468c2f192e2fb409089f5130502769968002801b027400681be858b048408d8b7885874c44573419b800200cc0cd42638b7e171c30e8b8117362e64122c60b0a250896000803317d22e5c0cdc1cf02422db20acc4c70a45047e000854112ba24e41c089a281f308e40008541044902d600083770b7e151c0fa819a800f073c5f180c917a9000e322863d0d42000c05a8133061248da001c00702be000c322863d0d3a236c2a08543207a0e0c2df8441016a17443dd823d0612458a003c0030c8a15042a1863d0a4e140c34e88db03fa40f4223848523c200dc00388b5000215044928945070225ba05ac6450c7a1a8400180b5026619142a085430c7a1a7446d81fd207a111c48c8037150902d6322863d0d420c2400186450a8216fc2a185470c7a325434e88db070607f481e8447090a00dc24180b5017206fc022830322820b0c51640b587620002001c6450c7a1a8400180b502a214da05ac15900060c248b58a4d0a86151c79780b9023e0bfc8a08a0f048a03e405a835904c6059c0b08bc684c72e7c0eb8ba0848b000401986e316da25b45f18bbf048a2cea0acd17d000503e65e881d717a502d6000803302f62db438789d712da2d0461481591785000e67780b5146a29344078a410a82151c0fe815702f61c3c3888c1f0006458c5fa9241051e0c347bf821904c622ec07c8b9517220dc45bc40f98df200041bb90cf167203e2001ca4d000200cc3a98a3100822db40eb8c07180a2df40018b3c816b33bc29b81530a6e13cc2df81fd0b8e174432985410a8e0cac05a8fd301a20adc18882ff06b2451428182c5152225ca162ca190a823e6c16286cd03292a468aa8780950b01140df40b58c8a02d48409162816b07f42e385bf0c3e454495988bb090614dc52685d1047a1d4c1618a2d016a140c85b4a2d948200040198fa716da1ef45f28a2d18e90b0e00089d7058630b208fcb45023d28d6526800117ca2f8c51a8b7a949b00041dc83bb191529068bd9170901f00040e7880f17ca2f8c51ac003167528c60008b3f183a306c0018b7e945b00041bb8a34943300046378b8b22d22f1a112cbd117b62cec1128bf084c719142e3863d0d3a098c959411f97ca047c5ce4a0f808200fc5d049f59816079c0ef8c4d17ea30224ebc1df03b22fca4e3c9c717ae04745ce49c78236049c5d242ed868e029a0c3c5c5030e0bb2171c6ab1e4d07be0f782e287630ec41dd8c828f4708ec9658240858b0b141a489c68b271e8c2c941c98392275a4f4c67f23c612c2176c2ed1e85279e2e28c5885db0bb40e949d78af6454a272c65509610c7618e84e4922f377476e846f1d9d068691e80290342472a272c91709ca047c6cb460d8c1a10f24e3ca7706862a9a4d8c02f006236c2471c59711c5181601f8d048b3b167454242a385460caa2bac5750c09269e33a8b728a4314847e849a1962e17c612a8a04845b17c4116499f95a23ed454d42c5858a2b7453486f5154d266e59581c11535144e28685131631266633c8c20909b0e74426499184020f7c4c8862d0c623bc4978499187be3eec5a887c90c563b7a4c7c20124c1107622085f3083902261288088930f1024352497da2b64bba284c6710a1240ba4b8c8cb0f1d259e3f1869c86df09bc33290b284270d0c10942b58cd205041d0878f099a232a04dc36f013507ae0f582b485d3197c5d641ef83de0ba2139c39d04e525863a3920a8e93113486c46a38cfa199c351448f8cf209d462442898686123c77b4213a5de3bec3a4418b84260a240c5495b804e469a2e1c5c30b96186a4acc6691e8e2556324869e92a718fc323869e920b38bc0b78dec82db05b44828e5c8ddf244471881731bbd139618e89171b590ac613092ce81df03bc272422384461bbc158416d920a05b24a7c681109d253634086a10c820b923a5c3470e95200e4018d38842f005400c80b1042e0b9a493cd2702c635ea482c9051302379c0b58de28d231a5c3488656922305bc0b88dee920b058c0b08e2091f3058468248ed841e46aa457c0fd0b522312262c8af1d6d0e3e262838e91cb1b3405345fd8bfa34ea46cc8b506c5235e34091d2915f3734235846d1b9105b6719816d1bed228e05f8cae912b02fc6564887910e225244ec67d0afd225683480a6910f0d2c053487b93d60cd451b48798cbe1974528441b869a106a427c66922052106534833115b9201e66e8cc1057e3352401c1671a1d1eee0698a168eeb)) (q (ReplayFast.packedGroup 6 0x6f62888f950d9a41d4053405d80ba144436680a70ce640e400588350a6a3fb42198e1682ef40e422a88311efa4032044c6cd149d0176322850309e6022402e844f0412291c49f893b150e2c042ef865d04da0d1c287900307be218435c87c90f8e1f341cb8fc10c9e3d2c852870b0c1210ec307843904962bfc12685b711ce06f41638afd02ee3dec5b68299025216ba104c4f30a061914044805d041214d42198abc84130fcc005405d94a22a3458b85df15d20d1c104820f04f214d4287896312be2ba423e805d0526404c1f784631b22356c69e83bb04ae096409486e880bb2a3444c8b1503823a54724805d0252307c388817b017e354c8618cd684f30f7433f86ad0a0a10d470b87971efa1e345c38fbb080604e4225809f0656055c14582a50399082658b85df15d22684502883f0402063c19a88270c7a4c4c5888c23187e0d6435140898c8a13fc28184f30ca202245238af3150e142c33c826d0a4614d4290901316e1081633c84f08113140c27f86450ca2150410c831309e609e429a8433040a4774332844f1f2a1f1c7e58089014e2c8485289990cf2429a044c6651f2a1f1c3d487330f921f543c883dd089e083c2f08f4f07fe027c1bb837b070202241cd8293067215541048aa104da31a433c8f9925f2324c5f584b9017e4b7c7d640898f921f543e390a501122a821cdcb2f011317e44758089048108165348a570a16081213cc4ff0a4508267ca87c90f22193c4868b1c840b3e543e38fcb0f923ef47a5844f14ae28a445e88b90dda1c0432e8c190cf204145338337092646d483587710736082410282788ca32ba45288a8d160e197c53a826d08aa142c33c87c720d62ebc7e58b150e0a2c422a0c5030c8a194427f84f30a8214d4330911d202647742f78a4713f20cd410e45ef8bde195c50f865314d119864c383628a8313cc282800b0bbe195c5238af3150e27e419a85408caf113c1ee8f950f8e1b7437786570cc21c061a38a288ddf3e5436e88290f8e113c37686ef0ca62772377c83f1f96283433c89990e0a02ba376cf950f8e3f2c3e487910c9e113c52b8a290cf224343828a628caf3e543e48f4b0dba1f1c1ee844f0cae198633286610d23429431b820113b919863298a1c8caf28a453392531395194e19a8c188ca32ba45288b07140a197c19a926e8c8b13fc46f807306121e3c07e86a5093e215231ecae9151a2c541ee8f828bdf17842f78a1e8c6f14ec37643ef90ea0fba30fc34d0f39186e85780088c270d6419242e38a76081c669400180020b8a306c0010c25085e00082168baf000434845d1800223722e7c001129d08ce00082328b8f000442745c5800246a21b5c00106d5100600084008b7f0004975459b80022d5220cc0010831025e0008096854b000415244a9800212a2173c00105cd038e00080e28acf000473445478002195a286c50d0bd626422a2c5ed0bd627e22a1c2072031150633c856689e314ec31b888a816b02d47b08ee0817302e42cf448b9e420a8c52542c9873a1ae2027c1cb0382161c02782c8890b1b34586448396162a2495c89fc88c70f6c32684350f161e5421643ef86b21a921e0c5c50b9a186a1d8c7d1239d0e0e596850b164102e60e0863501710dc613a859e861b0cc42404303869a2642162c13b05790b0e13d82e4854709b42cf42959f36098498d42638ed6098410782a306c509162f589b7164e297c50a899b032e2f7c45282011ce60fbc3e54239886a2be2112cb1b15362be44cd81051c0237f41fc8cbc844724140b281691bc106560b681950dde26046f141cf82d61bba0b8c1cf044605c40b58d168447249c69e41cf839e34c40b28d1c839f249c72e41cd8c8222a20dfc6cd15f629142318ab283370f043064187a62e061a0cac1651221047e13a92fe81f3198414a40558066015205cc67515b502d628a8850813b0ed4435409388d6166a006c0d507a6241a003c0db0915000600385410a8e0034329800100da3f4c2e889b3235647c2001c151001100060498003002e47fc0039173001a2e0c04980070c8a18f4006869f0706000c2a188b122e6011c4e3804b007a000426388a1073a30e46408c0317c207844bb4093800e191431e800d0d3e000c1eb89b3099a2312006c3090006132c0068093026e001c322863d23fe4b1c070806302b900362e880030126054431e8137000e19142e784cb07ca05540064093861216fc001800703f21a6c09b800106ee173c8b9809d016a44cc504893307a61d4c24185d7012502d604e8007124602740039173000607e434d81370472034449984830bae02d41e98753012700dc6008093058a02e4000803316d902d6001800703f245cc11c80d1013a1a6c3a98c010126073c09b89330906000401984cb110a00dc162409d800614ac04e800722e616fc001869b0b8e186c3a98c01112e03e40e782ff00061a6c0008377191e00cc2a18545098e4c8c24188850336046c8278b78813b001c8b9823901a2054c001800703f204dc322863d099614941f280370011001e1b183090006001c0008377013a28241e980b513fe034c96388b4816b000c34d800700020ddc04e8a090ea6302c2e385cf0ca2150c2a284c70a524c8c274901d0906175c04981950336098a04ec503000f02d4322863d013a1a7c2df85c70c3a000c00080330b9e) (ReplayFast.packedGroup 6 0x19fc163832f03720ce41cd8587078a091457c8a7f15ea4ae44f942458a0a09141e0883510da1af43398a968783193c7de83c0848b297c122833514290f162418b0e87833cc454a81cb16450e6e90388f2872f0c24039878f115e23ca1c5d1d70b3219f43108359065d0cae26f8447088a0fbc46c43038626017427f86070a0613cc28285270656113c32e852323ca1e9c33f82c7065e0ce419b837506f627dc2f6830286f719bc5a84375950e2bfc1128a46866f19741ee85eb1f2a30643e486dd106e0cdc436902f0c5619cc3f8820113b10cde7ca87c90f221b743e383dd089e1b3c41d876f066e28741ba8b2e866f18dc3488201066d0dd61c092bd26490cae293850500ba13fc28184f30a4647943d3867f058e0cbc19c832b15d229ec57292b913dd0cbe1af835d04ca099c18886a712ce19041e08324865717ac195804f13222802027c3dd0a7621b441a883310623ef46348f7d1ffe403402789d086572c44528861714090b1e476815304c5013e31a804e85274c4c413425995822944583865f0525071633385970bf20712126c6cd156906fe5608a8d037e0cec103814106120d8c128863c837f2a3437a8a5081af0a940ab405d80ba40ec06b41bd9572124452540d781ae01740df80a709fe140c0de8b190a0613fc57b85eb09e63c8452e826d0dea167c56792ed165106fe06b805d0a0606f427f850309e6177c79081bf049a09645568a3f0dea29fa12cc38f0cba177c1ed82590682081c1d38a2314a6167c226867914b6443c1e2853914b109665388ac30b3e14540878463078a49ea126c67b06a2425c890835d209244fc1af8fcd0286051c2e685cb0d3a094430980290b0e438c32a837506ee09345758a7f016a2bd2126c4350c9a202430841bf9e422a245818a4b09161bd458592ed1571035e02e850309e63c8481d81bd01ae029c0df824d15ce2bc42328ab2849b0bb482b80a70bd6096412642938662420a12cc65d0bd60a4c51b882f0d7208943e3839704ae239c12c42938cba09e42da8a5484b328dc563899915a9095e83d8685021d093652783a7157d06fe1a8800b0d9106f633d851f208614d44068989021a117c01291de81af177c02e8f210a0613cc0de80d7037e08e4126850b155509362ef823907be2aac5358a2b08b63bb433c83470b6e1f24120cf4b1fda0cbc70b42398cba09e451085b5147906fe5548a3b0dea29ea06bcf210cf613fc28184f306a2425c8908fcd0d920d7c1ae9049227e04e40a181470b9a172c28285270c261a74014826b0caa161c87183751e02035c5ab8f650f921f1c36e8f4b105206fc4f8883f147906fe9388a83210e27da0dec05d09e606f41cc835107e6143c0df41bd89e614140de83f3037d035e33385f90d42157c18888b5119602ac06b81030481082632e844f021e3f2453790a5145d06fe2ef81bf0f2e3df4806933b0c624ce20dfc3dd086a10b20dec3dd0cf613cc1a890972242412489f8fcd06be0d7409c8143028e17342e5869d0c26136c01490e30caa1f241ba879106ee1932044c14311e1017602e84ff037a2c342818af7011213cc0df8acf0412417434082ff0dfa297435085870662199c2408b2484132b3c1a285eb159e0d5c16783a714b906fe02e84ff037a140c57b8089001614d4219906d014e19cc1a58c42837b1b34044c05d09fe2c3c2818af90bd62cb4279808915a2082454d81bd0a6a03f40df41bd89fe140c57c8b0f04122a6c27985050379082682e868105fe1bf452f86a10b0e0cc43338481164d06f657c85eb037a2cac0a081bf8dea297a0dec65d067a09d457c81bd211a08e452f83db06624aec3cb842c837b09d432e81be811313fc02e8b2d161e19742818af909e641b40448535086603f452f82090cfa09344c483db08be0e5c8d8842b0f2e1e3436d88710379093629a906d15362c6c08290131312044c8ee8d12841341b454d853501fa297c1368b2b0cee082433f899b068e089422584af095604041cb8756844b09b44b087f4841341b454d8b0f037f2c6c91282048113141427f8b0f0cba140c57c84f30112050452f823907b610b4231879706ee0e0436d81bd964e20fc2aa8a14811313fc54d85270a0a2c3c2818af909e62cac044908d1336226411c8a5f1d260f6c136842d08c61e64233906a811313fc5958a9b161e140c58d9225113208141368a5f00e64204184815520f243f4352840b0449017628184f300ba082404481bd0d9a2acc1a2868120ba0bfc3508667037d06f636680a715662b9c3398684811306f404485110cba1b347ca87cd0d02417417f86a50d423f0c2c3866704b22b546138a60811317ac1ee85110d9a2afc09d83450c520cc482e8088837b06f41ee85110d9a029c55f813b21610826104805d0a0613cc12b824d16022ad42ef827920ba291a13cc13b0cba09bc19886b5006a207c2dc9046849b095c2f583dd0cba1a0482e82ff0d4a1a842c3866704b22b5c531813b049909661ee838109fa153c28292fc84af2ba456085eb02762b0482e8a510cbe0cc435a881f1e1a4a42104c05d0a0608245748a87156a1a1413a813b0cda420452383310715082602e84f30412029c4438add162e1a1409d866d062e1ff2104c3f3041103f618480730f1e1a9407e849e849b0cc401a420995822a34287813b07ba418202ed06d00b9))) (q (q (ReplayFast.packedGroup 6 0x2bcc51e833104de061c57885df000a0d041038315074e1da427982410aa62baa0c3ca3d04b227c40dc8af30cf6040c55582030bda06e4579833112923e1425683390a0a2bac09d83df1fb618c40c3425983722bcc3008103155628f4137833106820c547f0930305621da453e84330b0e3fb47de81cb1c2e2bbc57586830959061e08193391555040e0dc8af304b22bc41a88fcd15de202c53e8817030e040c1a3889e84b306e45798351000a44842e6909303722bcc7e68aef124a29f444c83470382353480982390a6d06e612c827105262aac0dc8331066628f48f589f083730a4c55581b915d6144409d87c50c4e13dc56f41b985262aac13886b70d5637ec14a8adf15da27c40dc8a3d04de11a495741b985f206e2149d06d04e309c455586b70e8a28f41988a7d0ce6146414442778ade14da138c27113e229f43668af104024ae440e8aef03763fea138c6cd15e229f413085f50ed6063479a88350c9e3ef4138858703963dec577929f15d909c679a88351fda1464310861d086617fc2168aef0b7209c212cc6cd15e103a608a80e9065d095e492892d000a2bc2129c15d02b6430c83c8848840b14ec33a87491dc105be50980051429048e58b8add04f229a2076d32d0c41035e2898382811f03f402e84cb099a00d42928f37098e13cc28184ff20da023c06b8b0f15d22c1c076850b04b1035e27980fd00ba149426384cb099a00d479b82ff0a0613fc836808f01ae2b2456880ed0a1609dc1bd40d789e603f402e84cb099a00d42928f370a0613fc83684c7011e035c2ef84ff0a06149479b84f301da0cdc09d865d0bbe0d041d39217148d03b634084cd0996131c292866904f6416c78183e502a2186a06bcadd08362c5c5808b2d0bd604ec13c8b4f01ad023e366841b011e2c3455f82c51609023e0478ac7159e1424559408f8a26023c58c8af1027617ac1ee92ad0c5644f2047c65d0ce240e44188f7d1df21b6c8478c11075229744b88a12806b03f402e84c709fe095c00784cd099614ac29282c704a6140c827800509e60b2401a8651161d00d682785df000a12dc32e808f16362bcc52b83dd01da048c46585ef141a05bc19a803482470d8c34d894302d2048a076c5df000a03b44658a0d066a20fc1008ba7052503b61b1869b01d9023e9128679020a023c285885317721ebc7be93191f2a291a047c1050cf2489457c8a5f04da081437b8b2b011e2c9a164c30904fa1e3c8ec806d02a207cc051800884a70b1c27f82570bbe03f402e84c7000a003c26684cb096e13cc5468a93153619742858503150e0f747d582530b5e0ddc55080f10cce476432b88cb265a451a163c6cd04ad09de4658362811f199c2cb920111ce023c076425789fe03f402e8525001e1b6426384b7014e140c12b8b0d160a2c5c82b805284af095c5908b2d160240b44294257837a2c645788513086d06f6226805281af287c4b88a68801f13fc07e805d098e1494279800f2086001405380d7037a2afc2188b12837b41ec342825705922b1a06bcacf16320dc4594400f89fe140c07e805d099a132c26384b709e606f413b86cd0606003c18680d7067a0b1a06bc0d70a162c1a186cab51592142c807881910a50b1e32e82750b6a4c24506400f94f22a345438a9313ba1974285800e84ef03f402e84cb099a13fc0de84c709e6029c13b8add162e2c84232830284ef03f444380a700ba131c82784ff0a4a144c1ab82cf1c42041475981cf958e0cc452a41bd91964ba207ec06f0b3206f407e86fc837b01bc7fd80f30b3219f411c852b098e188413b895b1e8506e634086690b8a0b7a0cad045097505b60b681cf032901be03780fd899a132c29588c5265a188a037c2391fc201bc17f86fd0dbe14d2037c23900ba13fc28184f3061a141407e82c720da0a543ba84730a5a06e40de806f0d6a0d1440f813b09b10c3611c805d09fe140c279850501fa0b1c37e906d0b0e0a54239830d06ea40dc19c838b04f22fec05789c1040e38121c5c10f07be21b47858eec86f715146428c19156a09e452343758a8a321443043378922297a186c4bf08e61974186820706820ea4984887f103e18bc52f8ee908a10cbe83c911d1e8d08e602e80fd037d082622687f4837f017402784ff0a0613cc70a8527125a1dd47cb83391c2a141497d821f07364c0c2c3859908e608240de81bf037226ac296420988e60cbc22782090472043c51587f514d5082627e8f95183202bc3e3833304110cbe1c784bf26120c3207ec0fd072e14d2122c54513f20cd443341b98dce278419889c2809f017427f850309e606e4027874525c20912186c9f3015e0c344e24245860609141c7835709be14d40de865d058e12fc1a183a726122712181cb0f1536285450d8ad0837f2aa45fd89ee81af2b048d180d6809f06e402e8357009e137c29a404f89fe140c2798527009d035e5608bfb1409013e1ab85c91f360b3c0278bcb23ae16647fd867d0c7e0c3c3108f43003e008c4c6921901ad013e2828607037e013c227852323ca0c0c1a6837b021e2fec4fb430387ba17ac7ca92ab0f920d3431592f5066d013e1a6830317f6043c0278aa8860727bc0278a00837f32142a281bf089e197460c866b06e90b1e8f28522848b17b42f589f28373017427f850309e60cac29a838b060622641cb852323ca) (ReplayFast.packedGroup 6 0x2262f5812a80ab037c08884a300a9016609a90af20f2037c7978f390932171a02ac49905490136044801f041e43b413f85fb0516159c7c49021227e1fb40c181a502fa009c0f988ff01620fb410c8503241e3cbc07f8133231647fc03e81170842110402685ad113a15a423e805500b202fc3a140599a5a024c69c84c100be01641dd80a51c8a37c437882bf0e49024e3df87b90e4e25b405280571a524d5467e4055915a234c64f8ca103b6326c15f8ca7195a11ac02a404d80fa01341d2906f1a81013608b88d3041e08642c0804d21260d4414a852308fa0a04164809302f61c4460f82d1100e339c66f90bb19a90b4626083c31239024e4518895194e32a41b28092859333243598cc685030b2405f8280859302944b6870f02f623244dc428b841e1fb404481a5004e02c42fd85cb0a0649ca044c0b1041e022485f427f8516050c802408984fe3dc405885030efa05741c48088858f149411c42b78c3214da159cf950f8e1ea4992829910b1096e70a86010cf63344294822c8033131c33f80190fe618fc15986a504b6188422284471169096e26380190d4a07e433f87f30c7e0acc37e83110472246429b4259860204244f4406f8bd61dd435a401980321664263825900de14da12cc019098e089c19540198b5216ac2cc858723ca4bec26382270b92011c022801b002a019403382590bc614141f5825b0032149c30681ff056e0b1c27c84fb12950b1e42485fd064626b215bc921126a24bc49584f7251214ec2f2882a8033089c8f28587098e178c12c850525f6096c023867f009612c432a844b0b3214dc2798019126a24ac3378b5106720d2c35d88c68033131c29b84f3044e4bec8f285870bc60964282825b008e19fc02584b10896166400c8339056e40343e486dd0c9e20dc43689571e62267215bc9851316252c9a6886c8033131c29b822723ca161c2f182590a0a4bec12d80470cfe012c2588655089617a40338065003201142d485ab0b321aec453813902a226b45458325248211cc0ff89e7056e09443ba82c711aa262c1a6803b8cee00ea163c4f30a0a40343e4864f058e2544484899c858f0fd42a88869032e226a12dc94112ca265c27e89a8844f140c43e82c7044e11042f984cd05921404056825a85930b24263852325b50b2633d89490c02003c986423384660b1e11385a10a060f82119c681044e168422085f30b92212c023801b002e01242818e1125b61a6c34a920305ca105c141827b080208ca121c5031059089e97184410b86140c20e85f3082e3e7c2998537098e0b24034801b0032480c3338039046a06c418489530d3e0b1c24682270666090a113c4410a0614dc16484c71f3e17cc97185c3083a01a420b801b240600e411a8019036214cc1848953058e25640a784ef0cce1a7c33682cf06720b840c68505013e094412185ed044e1cac7748f0d0d7a267c430896485934b8c22085030a6e133426588c4858f138429142438cfa19ec33f868110de222442d87ad11010826163836282df11b425e403b83823db2007c16f023a0d4c1a8867b001e4ccc28e85cb052a14cc27484cd0c7e00ea0b7c2d1059209d4128833902de081c91a906482df04740478339023a0b4416486b704a20c1c10484cd09962314465816f06664c2a104c3590d4a07ec33d86a10cce04741a986a9061a14c429b82610d820fbc1ea85ad04121614746931704850c1e263851f0a610b9e3c08ab0848717ec12142c9823a0d641a983510d5219ec16480a70422003c14a86a10d4a14dc18686c10cce07ec1f7843f0bf616b410490ef1d1a4c5c121c2e704850c0e108851d05290b4608e835906a60d4416882c914ee08440078a6d052a14dc282851d08663f0453842d1823a0d641a9835105a20c0c1838857001e3b9418684c70422044c56389eb146e041419a8d04861b198429b430785a219ec08e835906a6097c12e87e304720a5435086a5105a1b0433383ef093e0f548a782091c3216141068e8d0fd90c0e33d811d06b219a4790869f03f60c0c12f87e286070d6433d86690d3e3c84168811d06a60d44128833908121e9c00289eb157e003c100873d0a66147456742d1823a0d641a982c984c20b1e13382650fc608e4330882c858b0614359821c852b08e42984233a12a139c0ad42098c06410c3548ab10a3e023c7369181046616fc914411d86b20d4c1a8811d1186123492d810f0096011c33d86a10d4a27a479086590b0e2404448820911f504761ac835306a20ce414a811d06620ccc446885b1e423ff44748211898e001208ec25106660cc433d8275008a081c108867718a60704138873b0e7231a47b58ef905a215c43cd811d0b0e07a4179869f0eb219a437c92c72496058467542118cf6496c00d80691fe222043348f211ffa1a7c4d78ed3000a152478989570fd21cf4108429584a20ce4985835304a2011c022821d0a3a21dc46a42938fae1712138c35d06c60ce47fc4259808e22aa12bc3090cd2190c17c85a9118a0d8a0c3c6670cfe165c473849b0d39040e49281b915e6040c555818704ae0ccc4f8827104b22bc2138c1b915e6061c0028f2083d7211434383530b764a8c13d82f5215e07aa12cc601060d095e0c381b915e63c8412c82570bca2bb212cc1b915e6061c7908adf000a219c578933515d5061e0818aab0372)) (q (ReplayFast.packedGroup 6 0xf408e84410036019400a815d06c60984059401b800e110401e86b700ca005c00a801b06b2056c0ae92c71fc60abc82d8bb30166098c1ab411d8d9a1abc359899310ce257205ac5190079014e02580490e2900f6029803c814b13fc1454053800e02d422093351c2a087c293806900ce01ac03289ad24b6011c5b3828324b601140238849060e1acc68280a509f2014c4b440b5808e496c0348b670cf61aa40038065002e01ac2248503016a047489083510b9a0d7c1ae832504d21954152920e823b0a0c92d806700ca01a403589ad0a3a14c4108848d135e25ec1b888e8816b01ac00380650892140c02380451ef20024453811d0d52001c033806500d201ac1af86c106a226b410b815c807b001c033801702b214141628441137a177c01e897f0a361e9c10988bf01fe0cd49078888807b001c1628441137a0564294852712ca1974033804b002e011c23e803d136a0e7416684f7132e0c1c124814b08da246c05a85870d4a1bf418488ef01fe04146ce40b5840a02d413788ef117e1a0416142cd873a001c293804b008a361a01ec04b0092006c0a0867d113a160c2c285870b2e16f42e69273062a02c4444825500790b16003815912ca006c035838d058a250427d852712820194025806b089203cc2e989b513520e741c08ec0858b25944a0800702b210cc4bf851b157a265a0acc04b008e056420a897e82b30564153c00700ca01ac2248503054d056600382c502b2265a162c4ff054f011402382c48493012c0228d84837314ec42687f682b31154219804b088203cc4a089b50a0e0f7c27c839d0e5a135a052c103020a231a029c39d1315001e0dc8007014a26f40ac8339009614644ae822d0d7a20cc4188fcb1efa3be492c899309fe0a9c29b897b096e11344d38053135e23a4345834f0586245461388b6845b0124023866d0ce619c4474897b05fe0b94263832282b3029400381b9059e22dc0228047114e26f428c822d0492002c0a581590a6d092609c806700ca01a40358915135a0d14198826f0a3625f44bd40a58372001c366806700ca005c022804700d2092405282cf0c1e03fc0d78269241e10d44a0424980960114023824911de0b3420a8ad312fe1b2c99742cd84920d5c4778965059a148c4cb84c707e614dc2818940859b0114023924d09fe052c4bf8849020a1acc68242498492177c4b2834f0d020b0c166891b117e265c84783a70ed213ec7a589411d0a40fc44442cd89ee0d3c34082c3123609e445f421392ca21844cb41b9800e0a0c0dc925b04261474166897b12ea24044b4853b0bbe4ce2166c0150372005c109851d029a141416682fb073a0c1a17dd25b021e262c09d83df22621f34385874d05f5084e1418045008e0c2c28a8d13020a084c0dc925b002e0054022804700d204745b38ad311d20534551430b92f6001429a42838096011c28f8414842706e4166804b002e005402280471aea35dc2128d7b0a3a053445341b9859a496c141830b06a21b1c02280470372084c0828d0686170d44166828324b623840258045037235d41ce86c704250a0e343835505050b3619c834705f61b1c166839d06150bee92d804700d22d9c47042cda4b6011c0348b6711a1084e46881c112e906e602480451a9900f648d88bf111221744d440078372084c00d8045008e01ac45380a5059a0c2c1d98425045a00f467e8d2f0d6617f428181510a4a0e346758803000e34ca01ec045008e02941858425045a0ecc453803d003601ac0b380c71a0a1acc2fe850302a214941c6831d19d233cc17d8d0916da11bc873430b809601140238d0b02ce34d2166c045008e06e4052804b1a62031c7cd860700ce019400d806900d635d468383b30236418c38987a1087a0fb44b98ca507f20e346b942138372084a124c341008e246c1a388d711dd084e28a847d1f2e012c02280471f36229c0528139045a148c27f814b0bfa14dc24686b30426080c1a083190ed22d8c6ba84231f1508b60228d7b0baa158a0dcc1b90c02496c19c822d044e006499a830b260604741a8835308e618842c382cd2672262c12488d4861714e429d899c85c7179499c42cd821e23d44808903073a13e44414249840e0704171876507b63ed4199886283730ce416681b923de173418541b98032089c02580f3066e092429d832f09e614cc29b8505096e06e2197c32f020621bc2868968865f4bbc41a88311efa4c54495898f10e5092619789750492262a19bc04b01e6089c00c801b008a01ac56984ff0a0a0e3429b85d3096e06e44ce893512ae13ec1c08d80837314ec436883510663f2c19b820124c206e44d38920866f21bc4d38868859b012c07989b50a76089c00c894112fe0f6c166862113ce161c77087df1ffe2224185c5f5066d0b362f583db06720944130888904020b347c188ee859b094410085ed0672012c022830b069e26d448d853b0666092c6b382cd1ad10cde9948261047a1e3c39842c38092011c161432f931613e449a428385061aea191c04b008e192427243158c2a148a17dc045008e343a161c2fb05850c2e02580490bfe37e2183c04b008a011c1bc42139112084c43742d182ba4b940af42c981a602ca145c51d09d50a06337879c841f251c0ad41a58ab6151a0bec05d0a5d04ae0938111818a0cb2052c30b1a6d024e70e81611cb5) (ReplayFast.packedGroup 6 0xcc414c8ab508ee41b404784b70a6e094c21981390055063600383df0319066627b8278831b2ba43e1850f1dd9001e0438125031a113c27e84f516d6198c1ee84b5096e10cc2828006831b0494043818d160e13e422a85dd14ea198c3e386dd133220a454686b520da0cc4560418d89f2181c263805d0a6e10cc0c0813905aa2e1a0c0c15b1e5e074a092c087024a2c5c07984f9030228140cc833115821dac47691d5031a027c5468f7b0fa61f643ee879324aa10cc0e591ef0bfe2c520ccc4f90302281413085f50bce198c35a8827103e193c7868f7b031a1dac11e8ac103fe4132092c1251602021c27b818113f2066455a84f70a921dac131818d02723dec885922c8333021c27b85e504f106069a1883e810f291c5288087024b3cc43e987c3105d001e3038006810f291c52880870f9248143d588590a921f6c092924b0dfe1f041c0844f09ea11d41e193150981021e52885e709ea0e041ee864f0f2229941ff909f03c6030c0cc808704361c6c0c041998bce14e49894125889e13d41c08859024a11d20c0c181043606620f5c5110fc1074e913884883a3083490841c7a44605720d4c2f7035211e20e2c68d0b8d047e33e81c481e703cc57481c702060114363833906a20d4c5548a7b040e4444572843107c6070401c8a3b0eca0a7409c811e838f01140798ae908fa00147908a3b038e2aa41a8906d1f9a29ec1518ae4838f03cc574804508fa00147908a3b0a2a081c1a083311dee1da47a58fed04820f6401c839d0a3a410c572418f811e14da07ec6670c860e8420387f32402239c18791b112f103ce366804595ce03cc554821f20da2ba453d8ae700322b7c02287ad15c903ce0228ae50a762b9c0798ae904b64cd457182e3007103ce573801915be011457283450a2e21b44188ef901e629ec8478257147503ce0228ae515ce006456f8517068a21b44198c6904ea222a022cae70b3219f47fd80f3008a2ba470a84ad003200e456f83df01fa28ec33482e1179614a48d38621004e3cf207ecf970672385428280fd043e2aa207ec13b04de0cc48a69130808b03f4022906d155103f67fd85990bfe06ec15889ef14f6080440e40658c4214dc1338265008d011607991b10ba62b8c32d85391ff606ec2cc85ff056227bc1018333003203f456f804514f60cfc0c740458b32071c17f86fd00ca0114299418f8ce23ed456c8feb1f8612247d74039807207445444039831e2c3c047803915720d4c7f0930f0ad616ec79b8b0d16162c0c0f585bd0a0a081c1a08573073a292c5708331102a3aba0e8c03904e619a455c82750576063c587867b0f4e3c84184869f16060844432859f161a3fec585418f80722ae41808a8904e6063c36686fb1619063e01c8ab906022a241398309060500e601c818f05f62c3a0c7c18f151200e424285f504c23fdc58580190f5a2c0a0c7d1d5007307444fe81d3149600e419a865f044e2b842f6820120da2a24104826d05d60c3c188818f201601ac3628b0883a7095c1848208807306340cb80391611074658689fd03a2292c19a86cd161e0d4489f81d283a32c340e886cd161d0c0e104848483a70d4489086031eb20ca48188b0b03a62a240e08d4a85f70d448ea8a8b151209ac17d41a383460132180c343090a0c045258c271f8620e4977801916050c0612b848484e7292c55c833104e62c3c33986cd161a0064964828884e7292c19d826f04e627f42f6820321f21d9c634830306022c32181d2fb16063eb40dd8ffb044e2c2c2298ae084e70cc4181830115c22c342f592fb0c024c0c1588b030866161c33c83db0a2a09cc5858595161214e47ad4303a60a2c3419d83018cf6081c84783e30ed22c2c30190430a0a39ea17dc73506a22c0c7e6859f161505f6098828081c7038c93c4007800e05f212cc00704b1082600382088487001c12142c7800e0b1a14ac00705290136003804c84af001c12b42cd800e0c0a162c0070655013e003804e837f001c0df4239800e08e202ec00700b903f600380fc806b001c01a408f800e023a006c0070019068600381a08587001c2ce42b5800e0ad2153c00725850a8600383008517001c8fb4063800e018a141c00716b50a06003888e8493001c150422d800e1c0a10bc007126d068e00381a28293001c0a44215800e24a2109c0070429056600383e68283001c230411d800e158205ac007088502ce003922a8103001c48f406b800e2462034c00709c5019e003849e80cb001c4794053800e3ea2025c00711950126003882c808f001c3f14045800e217a014c007005100f60038080802f001c45a401582d234c2003c015007a001c22080450ce202d4219804b069a40e441a879d1fda0f6c217839d01e624d200ac067054e001c294806b00ca11242818045002a00f435b8049002e23a43d68349135e4bbc0a08053113a20c445b85cd1df20c546138914802f0124023801680cf1b3401e4045802a00f41a680b5000e10cc02586cd12f61104079810312ea0f6c140401b85fe0b9200bc2ff129900560258047082a006c0038065002e005403585290a36053402280190891011619186ad0096011c2f48007007a019c032801700d211043f987a713d2175c07f844b241e09a41af83390d9a04744c9822d16a1006e00385290a4e146c02280471092012c2f48007114e)))) (q (q (q (ReplayFast.packedGroup 6 0x14ec61981db03861c8c3bd8109170a048c622812587760372091cc3300f230340ed82bb0a7e14ec0e187230e3204245c2810b17ee421402d8c550e521fbc0758c6507a2157415680270721042e29f8539052e0672084c05b18aa30cc15d853f0a7601e460681db03861ca43f780eb18ca1c84386812d01fa31145ec80551e5605ec61180bd03f6014a07ec2bb0a7e14ec03c8c0d03861c8c3bd87210082016c62a80550a7a14e401983bb0dae0e1c2358c5b02aa2f6405f8b4281d714ec29c81e90786163a03cc2d71866016c62a82bb00aa14ec29c807918ca07a41e1858f0fde1d8417840dd8a7a14e4237838680f30b5c61982dd05b20aec59a853f0a7201e409582dd05b22cd431f80fd025203ac611807905ae30cc02d8c550576015402183b50212314406480dd188a0db486b847917ee3cbc0188b85052e4522084c05b18aa0ed4021805517b2031406e8c45243e0db486b83ed081e2fdc82f8b4281fb03ac611807905ae30cc02d8c550576015429e853b08fa129c6258043076a0e7c3c387830ebe3ca41478f2f170a11745ec40eb81d6042c084806718a2048c2538c4b024a03f2091c0eb00f20b5c61982dd05b20aec59a853f0a720714091854681d701e416b8c3305ba0b6415d8b350a7e14e4075812b8a8e171c091c55b1e5e2fdc5c28297033a1c643ac829a81d70b7416c8b350c7e03ac09180fd0253312c1e58638824b031c5ec412397b202fc090cb430237430c5af40fd80b631541da804300f20b5c6198055166a14fc29c80dd188a0dac23c8bf71e5e00c45c286e3052e233206ec05b18aa0ed402182bb00aa14f429c803322fe01843ae8773070e11bc1778b85051e3cba03cc1f105ae30cc16c8b3501fa07840f280eb17ee308c0c185770236037441181b3025a021403c85a304d1046e31f8b35094a12a40848c5f1896019c2128c50820f181c02e40dd8b7e05641b940858bb22d7a02dcb3500b6021406e8c0d05ae30cc84280fd03d207840f2863f01d631945fb8c230572060c1b5855711c61c7206ec08503b60774619869b18c9021608d82bb0a7e14ec0838c0d03861c84391804100b62e14017853d21be2f1406e86d3010a2d0c86f8bd9170a00bc02a91fb004a056c1558c450a56314406383b90dad046e02d849d0942317c625842518a22d7c861849702ad041e0838bd8822f1284625804300aa030c1db91c0820f04c416d8c3f020e058c84e8bc4820f12740b58c5e81fb2cd40ed81e903c230346328bf705b20b740d240f9a19a2f12061c53d0a7611f42508c4b076e0e7a02dcb3500b1015629f853b00b62f64090812702362e146198ba700aa0aec16b8f2f181a1c5c061405597b2046c5d38121170a049c619812918aa045c59a8054818714fc29c828f055206745fb4035806a2c42050c4070b2e0c2407e4089808e017402440878d421334025836280df161c37e402b86820f7c287813b267218c4312862b0c663cb2009c007044e004c0158087066a0224128806f010e00ac0cb80070a92140c1b191291d010226037808700560cd441f8827200e460a037c4f7006900ae50f806f010e00d427b80890bca001c83685030142094c861814f0272030c452922d00561f2467b86090c9e0a643da40c3903e1f0c92c40a18a0605740af82d1028649e4186408993da32140444013800e152426785fb009a02c42818013038d022641f91390bb5021e0378a39006a001c02689cb040229a42ee8acc80e31ad440f8f0d07d101be189806f006a179427b812280df177499e4035806a4cfc5604035800e089c5288035140a0cd458b8e03162e162c0038a51006a41b45468a05066a065c2f2895f12c615243058503025609b40cb8663040201c41a3837f20161cbc39584d30e6e2ebc1608246806b0134003c06f01422b0404491d500de03cc0508ac10112001c2c38035162e23b4130809f0c4210cc92a90a31c2d00d6037808901422b0400380f3010e161c304827f24aa027c01a815f0f6603fa043c78b0f2a030a037c087089e03e427a92570702198c2a487c90f8e1b7432787a91052299423d829900dd03e60508089000e021c55a844f0cc649643e487c71fda4754543826d20d62bfc0618b010bea09847fb40c38c12385a050c007010e198c26780f90a96028440f80c315d249d419886b48187028440f80870a920492050c00701f2153404381910a9600c404482190a921f0c08383dd031a258c06184f906620494174900d104e04f409f84570141030e0c68963010e001c04480f9020e3c342a681910a9600c413782190cc6152429c81cb0eee115c22c84d509a20f741378331024a0c6c413820b01431e4436a83ff080a1bc406180a08397258c1ee87c30c5a13e409284dd104e04f409f879107fe101406191750de21b542128366831b021c00380f9020e1f0c940410795d2152c0cc40f9840e03e40438549103e041c092c4f9066201ba083cae904de0cc480b40f9810e03e429c83dd0bce1b8207cc4cf15d2179493a8278811304940438663020e2814044850f0565022627a85e70d6a0224413882502721e443d480f8820f021c19a8087032e04942a484f9020e305c5ef896306fa023c095ce811cb23f648948e9702563a9a092c087048a2ba2003c00715d2113c09285dd010e198c0c687d30f4a207c3da84f70d6a) (ReplayFast.packedGroup 6 0x8c07381ee809304740d0404382860d5a020c047009e0adc352403d806e09941338309007a011c0df8048807f051c014403d86220994035403784ce09941198047058a063a019c06705021a92018c01d01fd00be02e8530805b0c14980806c801b010c5ec802d18aa00c45d3816918be00342928c5a801b2d7c0178bd900622e9c8108c23005a31540068c4502d2317c24a811b1686314402a83fb00662e1407091ff1e5600b462a8c5117b2031c59a870f0e2625b43d080c103362fdc632868f0ba100ce5ec8b4318a20fec063800d188a00c45d3805520c61c3c389896d0df21e841d580c10c96066c10c8bf7051e2014632402f97b200c40198ba6805b2f6462883bf005a2e140178055006e1f0401f816f18b600346228031174e1e2401e8c4b0a0646c2016cc51077e00c45d38161178a2d7c0a8902118b6308c0a78b43005a0fec2c98036807f00346228031174e11f42439181189500f629e853b090e0e7a006c00d18aa14e429e803d07760e1c2358c5b024a2e140188ba702a22f140b08bd8801b2f64006804118a100365ec853d0a7200f41dc838507f22d0c0068b85103611c462d8031174e054c019c1611789003601e80330a7a14e40298c65077a0e145ec80571866016c0188ba7007e015429d8539001a308c0f380c500c21fbc305858c80af2f6429e8539007a014c63283bd070a04d40198031174e14ec0f480831846015c62883d301aa0a0446081f3181a2fdc190858f0fde1ca2029c1350066014c02f8c5100ce308c03c8c3317b2020e0188ba7007e0154088407980be314429e8539007a014c1c28135049214ac0698c5b07fa2d0a02fc5390a7a00f402980570709016e628805787f20fdc5a1815518b5014e1dc8c5100872f64020c031174e05845e2849716bd00f6019877f0ef21c9c01e83af00be0eec1dc83bd18aa31446328043170a033c020404380622e9c01f853f0a7a036c368808321a62d7a020c031174e14fc29d8135045a1fe46199355181900f65ec8773006600de0188ba7007e01540b08167178a2d7c61f90211846031403081e503b2079c0ef8c33181a31945fb818305a620f2018cbd900a600c462a918707e22f140b28c5e8063014c83c8b850062311402a83bb08de03743bd87730f721bfc25e809108fa0212018c031184601545ec80370e263caa01bc03718a2014c01e904f07e2128462f8425189500f63c2805320f22e145ec802f006e31440188c2300aa14f429d8c55077e00f46258043073e46cc619403d806e314462a83bf007a014c83c804108fa4602020cc55170a2f148c48c5b2362104c0ab403d80a641e45c2802f0062308c01b8c51019201543ff918709662f646198c5508fa07941df808b0f7e1ef438f87cf07263e9c08580eb189601045fb8c65181a060c8294037806e315402991871ea641e401282af02ad00de1e68031184601545ec803700ae00f40978c3300b6010c0c48c4a8087031402183b50659016e25b805320f208e40af403d80a641e401e8f7f01a6055a02bc02f005a2e145a1812d01a600f201bc07b00ee014c086801d016e2d7a018cbd9006200dc619805300ae27ec5c2805b18aa05f447e81d503e62f1405e8bf680b700c4029805713f62e1402d8c5b08da01e41f6840f16862a94042c4b3178901e601880371866014c02b89fb170a016c62d846d00aa460462583b509861efc3e780eb10ea319202dc4b70471015e01880371866016c02b8c5480b704c40be806703aa07cc632807917ed00de0fc803680af00c41e6805b170a11f4029805701160f0c0428c64811712dc02a816f011502160188b35076a312c1b48579081a025c5af4057896e00c41e6805b08fa01543df87b7183e1c7c3e787830e2203ac6328b65170a00c429e853b010a0e7c02b80bf1896042c5a1836912622fda02dc47d01aa015409682a700ce00f46198c6503aa07cc5fb807918aa0f0c1d880ea806300c402d847d17b2314462a83bf018e014c83c808598aa2f640298055170a0214045c23918b502163a0816e80b72d7c02d8b4301163e4a02dc05313f6045404f91be80632f6402d8c3318a204c41e78031010a3192018c131018e00c45fb81f301462d7a018c1e900a600c408b88fd13f62f145c280bd845e042a03cc0310a7614e4061811716961e1a02dc05300b641e45c2405b824203c404f812f00a63dfc0ab405380f23034084812f01f2311402d81d503ba07646328c2300a603345af405b81f231140848079181a010402d8c550576015429f853b03861c8405e81f501be308c01b8c51077e432c0904037879a035401b40df821202f40fa82bb0a7e14ec03c8c0d03861c8406f8b85005e03e4622804100b6315402a8bab18a20f3401b80cf819e2d7a05ec2bb0a7e14ec03c8c0d03861c8c38c80f9188a0424097805b18aa14e45fb817f043202f41df83c318a2319403381fd184615641108b42817b0aec29f853b00f230340e185390212037c39487ef0e4e2e1401780f9188a04bc02080550dca02f4141858f18c9037e0848079181a0aec29f853b0a72037c7978fe3051e2fdc0eb90c881f3042403c8c0d01f22e1406f80fd03ae3f8c5fb40f980b631541dd8079181a0aec02a853f0a7611bc06e877f0ee61c9c37f81c303b2308c5af80cd203e03e2084c079181a016c62a82bb0a7e)) (q (ReplayFast.packedGroup 6 0x19041728f2f213a056a005c0690296002c1094021806e003c1ac86b3013632141a788570086023c186825305a248dc085802080870d3c01b800f06b2023c040830d04a6297c021814705a204940688051142e199c0fd804881371acc19c86cd01362724047833310f60d3c0408253061a297409c84c7057a295204dc335066227ac1a7808f010200f4129830d142604e426387e7257d00062ba80e1046208dc2df8419000205340d1809a80970f5c025412b806e048e42b80fe82374c8490c404b826a012a085c1f30215045e09d8fa1158d023628c808c81fb20440e4825881f7140c94240df81fa442206ed2f5106a114206ac12712d6418a067cd2f11f2346a046c5151641022e82c82f50ff6140c06e80fb1c3e09ec355811701920b9432385ce810f1a0417f866920ba132c043407784f61a0417f8fd501160b92037c8e32302239a036c4c70a3e00ba02dc21f00ad013e567826f14b900a61af8f9700de3b9403680a700ee229c037806d014e01dc20881110a3a1a1c02d8fcd132a263402781ef005209ec046822905fa48dc0af40778822044428e868700b63f3436380cf0d8e104408890af02b501b603786c70576023c03684b3209e044c0328989250a215a036c2bb05da3b94036405b8cf6252402d406f8c0e015c35486070732044436380050a6e01bc06a811b26a619ec188804b01860f3417f911d00ee02d488d80a1114e17f40a786b3024501be303839902221b1c002853700ee046c8a285cb0b7a446c33d8fcd00de037c095869d07aa40f42ae82910c0e0e6408886c7000a14dc33d869d07aa45140cf83c8825719a43338285036a008c84a40df9ece451203bc11b228a173488d860703ea07e403b80df00dd046e8a285cd223619ec36380050c0e3f3435286a101f20f54333806f237616b422481f701bd03e635286a107aa3d52067d0af009e4252050c05d025101be1cc81110d8e3f3400281290cf642042ef80cf021e01bc12a836101423af40d7406f937e27944f182a31f9201bc4e640cf868200ac6aa8b5904aa35dc5038a111226497a050cd55019e34aa02bc05b0e6a001402b81a300b61cd4002867b06a20c7c0c7904910ea1a7202dc7351f1e4bb496280a700b6028458f853b03820d1c1ef811b1416068c07c8102823708047ff873e81f34b1497680a700b613e409540a1814e0d1c96292ed00b61154082850b07be03e202dcb1901722ca202bc351063e063c1ae913526a500660508ab30032016c535401980ae043c08d8ab50d9a2acc00c87ad0205028608d824c80af046c55a80570d9a2aca02bc5ff05761664050805700320ac40798775155e28ac22d810313be113429c911f066a4a6a08dc0551566046c556813f089e03ca08dc6070422046a09fc0f3049a19743038211027e2ab42878fc10866019209fc67b210228ac28e911b1e6e410c19c8a6b044a043a07dc5f721360be482c80fb034e06b405a92d9042904f606983d3002d04ce1d1868882631a5c07140938446024c71b412f8cee46f202cc12f02da055c0db817100b2404c29a412fa18605c2045cf3b215e4212010c08b004103be29882810a65030e0ae815f01de030a094d0130a6d031624b8536807b04bc062803d13b50316094813313a604c406289d4826304c40974133825e03944ea813189ee2742097c12f13ba04c436689da826304bc4ee813113aa0d341138019139e274c28489d08263023c12980e5011e04bc25990310bfa052c1ab412f811e04bc4ea851d014a03a48188184825f04c44ed92fb13a6145409789cd00561ac49474131825e27342ef82cd00562752097c7350257425c25983512062023c2fe41298d9a2772092c01314c5048e04284c50071031602a80a708fa031203fc26f242901de03f8077089104862c48204823b3f8416340b9873a145408280b88237147401741178b36039204fc09f02bd0446292805c821b103c0d5410b846a0142084c0051e6e0a52062c51d018903f6323930681f3425c09c933681d7245c0758ecb08e2376a075c46d01d5039628d84ff01ca03a485a40eb88d6375a074d1870529037e058823e81bb06a491785fb016202d40e8828a81b7489c10740cf82c63462064d0af213603a2063c34b068a29aa057c0af00262852061c0e1054902fe0618a9f017e015455040c5800a0a52061c6cd1542030c1668a9481871b34550867b04224204512865f0bbe0f7c287802b14e60d4439a8fcd151e2a7422a86750dd606e4100826b151602ba060c4c7052902fe00c8a8f0ce2145c1138a81007a02fc0bb8a94817f00645478671017e03040408139015e29cc1a28fdd1f8620e47dc40c181021adc97088e4817f020427f80e50d6e05748618357041d02f611c8536816f019c34e4097965a004c5984091832a0e52045cec31cf20a64753408589ee13e407940839042035a03dc133246d01e627c84fb007101b66b186b30bf901ae01b836080cb017429b4007800e2bf2030c311061e0194035869b00c10196188806b00c9018629b805b0471017e03d807d0f3e1eca02dc0372371015e01b878e80ab00dc1b1830f062201ac01b83631fc219ec7c286210d360b1c29b403d806e0d8c2798277006e0d8c188803c8083123c3b3403d861e01aa01bc037001e3e5a01bc26504ce00dc01e804080a719044aa404f850e) (ReplayFast.packedGroup 6 0x221c00e800d157e2c5c13a8f35106631a416582eb000101260208043801a2c1200ec01d008300fc28d84c7005d00fe00680388067180c589401d814e00348368b05157e40ec58b834525de20c477c8c27001e293a00dc35d00060d8a006c02d014e00cc006801d003600fc0de84b70a460a52019c00d003a006c06b803f163213dc01980a720da2b1c1a2802117f629540438a0a80670074006803f00362c6427b81eb0095006e021800d007e00cc1898041069a4bbc4188ef9106a3d2c10386ab003a092c127825103760d7c1ab808b0092289c31f86550c8e0a4c00d4049a11e04e40a28fdd1392465c058920f029208ec8c59294808700cc02084ff001a00fc1a692ef10623be484786db040e007402180490626029c1ab87eb0272036a024c00d007e0d3497788351e96092c12781d90ce2145c02484fb07b6498417f861f187603545f34049810e2912021c00d0086003c52240438cba13ec1d4800f1e810106006801d011a00cc006803f003a003c0008a5505fe0cc41448673014d00ce00e803300162b1a019c00d007e0d3497788370e1200740418041027205e408280328083002c006803f069a4bbc02081110092010c41a8f4b144e191c31f834d0d5603ec4f5820104960944811815b01c60002024c4fb001e0602021c00b15650106006801d010613fc0a0801f0176364c3598d6e801b00740218057009a00345678821042e029428e802720860eb4087839d20623622006c043009204e4052804f14260ccc02b804d089a00a432e800d06a6029c02085a6809f012409c804f014a007406480fb011e4c440e9404f809204e4052804300ae19ec103804d00520ce400e8a5d009e0cc4847800d0ed21d9c9308f4b24e22bdc125824f1652140c2fd80b104a206ec91c857f0f46107a024c207009a00a428a87070091013602b804300520ce400e8b19158e029428e813920862c7c103804d09f6040c06f80510ed23d2c12781c1009101467ee8543141602cc52a404d803a00a40218b190a3a015c56384ff20862c7c29d8207042e007c05d8027075a029409c83390cba361c6c98427009a06ec127873912161ac4777404d803a015c56380290672010c58c80a5027213b4505851d09fe410c10b8027075a007c05d8d87163e14ec8c78d5114aa15b4198836f062e112c98381028087007402b8043158e0084025c00f14a901261a980a68087142c02b844f09ee00a419c801d06a6495c1ef80a70f8e19e40828fcb1f824cdc08b8433096e063a01fc00f007e2cb400e80d714d2008456e804323aa0c9c50f8139066a224a021c03f165a29a40108add011e13dc00e80d71642113432e80a70cf20414136890f0b6e20fc50f81a304fe2c0408a82530bd60f745da813923f900fe005800f15ba0074590844d0cba29a4198826f0836423c3b3803f001a312201fc679006700b4053401d803a00b617f8000804304ec0cc833104de16cc2d8831b1f9e47e200ec7a70182007422784f701ca029c036865d24ae1f1c36e88371e6a025c53490a5030e2cca00ec7a7014e039452e826d00da2cb4339834b098e023c05e84331e6a20d4419879118d20004175830f06220b2c05a810126222bdc0e985eb07b6100c91b809e80030d8c000835c801f1e3c1678003806e000600180010f4e0084007835906ae032482c8077003a0b7a001c02100020d641a7881304fa215c3c09079005a028c01982c7000500ce0108857000209f401687a7001e03bc03485228043097c12e8001001e0d6404382b50112011c1ab80f9006601cc115805e800300dc021800102be00fc021800102ae0084073815f006e47ec02e403f898e0172010c0430002055c810815f004200dc088821c8003010c01080371e5e0004049811102b90006021835902a2000416886a480030d6400780372042008479780011a86012412f803f03e6012c4a6808906ae019c026898880930384091403f85720076203829e800300848108f2f06b2357c0218001080e34bc0f0860501ea049c0bd88b30e2202543ad82f105760afc78f8d4a80030d640108f2f2042357c0f081511ada181407080010086003c00e80f5024e05ec4598711075e02543ad82f119460aec0828357025647fc02683951ad626ec6b2401d8042408469740019e5e008401b800f06b219fc00e8049204248dc10e81350f6613248f186890d42101c0998b490c7603841ab88570002062c01f40499dca033a00ec3591e5e008401b804901fe48dc00e8f93019d012603a81350f6613240e68050808700dc1ac8049004201f4068800f06b2011c26684c703f607b412e805300860d5c281868102360b9203ed0c301a200dc1ac834f0216012402384cd098e07540fd81ed0226234c6af80cf043a053c294811900fa0bcc3ac86f90136369c3258dec813703546b4407d93621bcc4d2898303250126352806503f6102401980b113110086010825d06b2097c01b8049011200cc0d1898880a30b0c03e80fc8093008412f825d006e02241ac80330092483c4c44049801e00841ab868104be097401b808906b2011c07c86fd0b0e4c74017850523c600cc19c8251025a25340dd855b0af61d8c21989890fda07fc02486b100a21844420405190021cdc13840498d9a3d7c33881ce808700dc007835906ae215c3c0830d0d020b4406880631182))) (q (q (ReplayFast.packedGroup 6 0xb4031803d0cce1bd402a86ad003e006c008c67f098e1fcc098805123da004200bc00b001e1b3483682ff0026005c01480198cce4434010931c802f002c27b865d0bbe003c00286cd20da0164038400b8016131c010400b8016001404782ff0619002e00286cd0016003c047805100d2404c030804f00b2358a005c6cd007e0d1c002802b04aa0804007808f0a62010c136800b00820074366803f001e010c136800500560cd41a381870072009c74281970e6e405a002c0330009002601280bf0dea00a2002c009000a1b34007808f00360064025801f002e447402681d3066203146b6401980360c3c188800f098e01440c080b500f61ffc0af80ab009209241e385e90fe50026036800109f60014366806700f10016366847d007601b4007800109f213ec019801f0072008c006805300360174002801900120cc433c82eb002e141488e80572132386c1ed84350eaa1d447f6807f08fe10a201dc47d0066023c00f801b002e0144030804f202635e2017c023001a1bd4029401f81020084023802e803b00840238530803300742798033009e006200ec139020201b4000903109f601b4000807900da0004279803b003e1414039800d156e0d341ed86710f3a10cc21a801c80e701b4000800f0076007c28285eb00e62924011867107b61db431980dc80e70cc40398033009d007600e853680db02c400784f3241e057403d801a800b001443c406b800a17c2033c00500d90196002812480c700140574035800a00d2009c00500250186002874a80bf0014054405d800a05d202dc005108d01660028c8480af00148d14055800a27b2029c0051519013e0028356809b0014564404b800a295a023c0050a45010e0028a5e80830014595403f800a2a6a01bc005147100b600289ca8057001450a4029800a2b5a013c005164d00960028a6280470014528400d800a2b02003cb15000b013c007800700be003402b8029000600140588f91004600b403580fa800b00a4001903b0cf6001402b86a9021200b4028806100363cec025801b000201e406182531ab202ac02e80490c16053c12483c71bba3b7471580eb013a3b5a011c029203a000c1e4400d80be015c00286a90052042402881070d7e0032010c01b002f005c34d80210a5600aa010c055002f023c18480210082005a010c309004204f4168402180460c2418782ff0d260004002869b168e005c265803f004249fc9188025004e47fc02185c1006e2ea41fd81b1015623da021c09106be03640ad403f8d360ff41fb88f701962cda01bcc910c1630aa011c309026e014a00bc4cb002d008607b860b0c123a6200cc15d02b641e403a40118cfe199c00d869d0b4a005a000c001002200a41a9804f0032017c10880bd0096044c081808f02520a5400780370cf603cc32e86a90036003406180ab0092017412483c711d615f4010833106b604845214021819e01ec2624011807e00440078a4680230064137865f066200fc0198011150e008401d81030cf203cc226807f0ea2008c84c4021807e2be401080f2800f147400f40018002005402d803f0006001c4fc8255011e020402d803f001e291c02183351d2d001e02d803f01022be48368a870062003c523801b0cbe09b417580f3000e113c08f920b15fd00fe366801480470bac00d4015811e015400d40118032031c3a7400186be0004008825d04be011c011804c8023000400884c706ba014489a8066802300fc0a5801100b6148a008c03f20da0044074801480230164008803e80b300fc83682c701d20d7c1ae8015047203340fc8046807f41b401f82c700b100fe01f9227114d00fe836907902b500c619c8001205200fc19c80310fca419a018c059002a00c475e403f86720d7483682c706220c3c19c803f059e0d7c0298051004602d4032405389961a64349806305a1010e93a807901e500fe02a80528077146c00f402380062a2c00d86410c920c4405b401f801213fc26385308013008c0a0801f15a6434c0048015029601dc021803f00760d5c150801a80ef13fc2988141003e2b4c86980230012052c00a800500660d5a011c4ff0282008c8fd853080d702649114037803209bc421402b806e00aa00ac07700d6005468340779af6159469e4075a186053c45340739ac628cc697406d81ca2c1a035c01502d633f2018c4c7005d003600d830f0622030c05a80d3059200c44674001801a000202bc60700ad00de01b800080cf181c9a940658c0e0b9a030c6070141017e303806c80bb181c086402f8c0e00ba02ac0610001014e035800080a3181c032404f80aa0002026c6070111012e3038988803b007400040498c0e067a022c607112d010e99a8000807f111c000403b888a0002015c6210001003601b835e801700ec3a3812e8003002c2878001001a00ac35886af251d000602b8000802b05cc00a400d801a2afa016c11d0221007601b80ec80030074016800080670bfc00d4001814e19cc005800d001e293c0008abf066240ca000c00f001a293c047800106220c3c0198a03066a00fc02280b5048602f4020c0ad05a100fe0068a4f0cbe002c28884f9175a04e40c04033814e0034047800b0a22068c042804504a60f743618f16803b003458b400b807e002c024801d007e01040068043266602e40194049803a012408286790576) (ReplayFast.packedGroup 2 0x197427b8017003a000c189805b00c24c22001c01b003a005c047800b001e1b3400984f70bbe007c0328009066a09540188e9700063ac200fc2eb002e023c00584f7001e00142ef86cd0022016402e803700be0a3474b80f1008a057a008c6670d5a004400f401d802e023c00584f7001e133c00285df0d9a)) (q (ReplayFast.packedGroup 1 0x63668003001a003c00286cd00b2199c001800b001213e400085f700d6014c2c880070b2e1fcc0374009801e1b3400185df005d000e007800b0d9a) (ReplayFast.packedGroup 0 0xa800f0d9a002c00180350002003c04780110035000600082ff0031))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28143 : (runProg 6 (evenMask 217) (s28143,get4 s28143 0) p28143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3927 := (m.poolC true [37] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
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
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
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
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h23 h39 h62 h64 h78 h87 h94 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u7 := (R u39 (R u23 (R u15 Z301 15) 23) 39)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u55 := (R u53 (R u39 (R u23 Z2822 23) 39) 53)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28143 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z5152 u106 106),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1947,Z6372,Z1947,Z1947⟩,⟨(R u117 Z2834 117),Z7221,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4172,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1271 121),Z5448,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2193,Z6630,Z2193,Z2193⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7527 u94 94),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z493,Z4388,Z493,Z493⟩,⟨(R u124 Z1429 124),Z5704,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u78 Z2383 78),(R Z6905 u7 7),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3422⟩,⟨⟨(R u1 Z817 1),Z4625,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z6122,Z1729,Z1729⟩,⟨Z2662,(R Z7012 u7 7),Z2662,Z2662⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z5315,Z1088,Z1088⟩,⟨Z1976,Z6442,Z1976,Z1976⟩,⟨(R Z2910 u128 128),Z7262,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z249 u14 14),Z4280,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1313,Z5498,Z1313,Z1313⟩,⟨Z2224,(R Z6720 u7 7),Z2224,Z2224⟩,⟨(R (R u124 Z3101 124) u128 128),Z7683,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4476 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1485,Z5813,Z1485,Z1485⟩,⟨Z2439,(R Z6925 u7 7),Z2439,Z2439⟩,Z3498⟩,⟨⟨Z894,Z4678,Z894,Z894⟩,⟨Z1799,Z6182,Z1799,Z1799⟩,⟨(R u124 Z2703 124),(R Z7068 u80 80),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3914,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1126 u94 94),Z5357,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u112 Z2070 112),(R Z6534 u94 94),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2934 121),(R (R Z7401 u80 80) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4314,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1350,(R Z5550 u106 106),Z1350,Z1350⟩,⟨(R (R Z2267 u48 48) u60 60),Z6759,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3257,Z7799,Z3257,Z3257⟩⟩,⟨⟨(R Z624 u14 14),Z4512,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u23 (R u15 Z1567 15) 23),Z5982,(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6946 u7 7),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3546⟩,⟨⟨(R u23 Z935 23),Z5076,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u4 Z1837 4),(R Z6236 u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),Z7100,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4142,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1223 96),Z5404,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2126 121),(R Z6558 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2954 57),(R Z7462 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4352,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R Z5664 u106 106),Z1389,Z1389⟩,⟨Z2322,Z6866,Z2322,Z2322⟩,Z3341⟩,⟨⟨(R u15 Z706 15),(R Z4586 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z6064 u7 7) u94 94),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2608,(R Z6989 u7 7),Z2608,Z2608⟩,Z3587⟩,⟨⟨(R u4 Z984 4),(R Z5105 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),(R Z6322 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),(R Z7178 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3831,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z5159,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1957,Z6394,Z1957,Z1957⟩,⟨(R u64 Z2876 64),Z7235,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u1 Z182 1),Z4188,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1279 121),(R Z5465 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2202,Z6646,Z2202,Z2202⟩,⟨(R u121 Z3039 121),Z7553,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z529,Z4400,Z529,Z529⟩,⟨(R u124 (R u96 Z1433 96) 124),(R Z5762 u106 106),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2413,(R Z6909 u7 7),Z2413,Z2413⟩,Z3465⟩,⟨⟨(R u65 Z854 65),Z4630,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,(R Z6132 u94 94),Z1744,Z1744⟩,⟨Z2667,(R Z7019 u7 7),Z2667,Z2667⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,Z5326,Z1098,Z1098⟩,⟨(R (R u39 Z1998 39) u55 55),Z6470,(R (R u39 Z1998 39) u55 55),(R (R u39 Z1998 39) u55 55)⟩,⟨(R u57 Z2918 57),Z7281,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4290,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1328,(R Z5522 u106 106),Z1328,Z1328⟩,⟨Z2235,(R Z6724 u7 7),Z2235,Z2235⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7695 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4482,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1497 u94 94),Z5828,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u112 Z2485 112),(R (R Z6933 u7 7) u80 80),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3506⟩,⟨⟨Z901,Z4692,Z901,Z901⟩,⟨Z1815,(R Z6194 u94 94),Z1815,Z1815⟩,⟨(R u124 Z2709 124),(R Z7074 u80 80),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3938,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u23 (R Z1152 u7 7) 23) u55 55),(R Z5373 u106 106),(R (R u23 (R Z1152 u7 7) 23) u55 55),(R (R u23 (R Z1152 u7 7) 23) u55 55)⟩,⟨(R Z2079 u103 103),(R Z6540 u94 94),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2938 121),(R Z7420 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4329 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1363,Z5558,Z1363,Z1363⟩,⟨(R u124 Z2278 124),(R Z6789 u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3261 u128 128),Z7806,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4558 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u23 Z1571 23),Z6006,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2560,(R Z6957 u7 7),Z2560,Z2560⟩,Z3564⟩,⟨⟨Z958,Z5084,Z958,Z958⟩,⟨(R u68 Z1853 68),Z6260,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),(R Z7129 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4152 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1231 u87 87),Z5414,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2145,(R Z6564 u94 94),Z2145,Z2145⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7472 u80 80),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4356,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5671 u106 106),Z1393,Z1393⟩,⟨Z2342,(R Z6884 u7 7),Z2342,Z2342⟩,Z3355⟩,⟨⟨(R u15 Z712 15),Z4592,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1689 65),(R Z6070 u7 7),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R (R Z6995 u7 7) u94 94),Z2613,Z2613⟩,Z3594⟩,⟨⟨(R u4 Z990 4),Z5110,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1917 117),(R Z6334 u80 80),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2760 53),Z7186,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1059 117),Z5167,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,(R Z6412 u94 94),Z1966,Z1966⟩,⟨(R Z2882 u55 55),Z7245,(R Z2882 u55 55),(R Z2882 u55 55)⟩⟩,⟨⟨(R u65 Z208 65),Z4260,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1294,Z5477,Z1294,Z1294⟩,⟨Z2214,Z6668,Z2214,Z2214⟩,⟨(R u124 Z3087 124),Z7597,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z543,Z4406,Z543,Z543⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5778 u106 106),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R u15 Z2417 15),(R Z6913 u7 7),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3471⟩,⟨⟨Z873,Z4635,Z873,Z873⟩,⟨(R Z1762 u106 106),Z6142,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2691 u60 60),(R Z7028 u7 7),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1103,Z5332,Z1103,Z1103⟩,⟨(R (R u39 (R Z2003 u7 7) 39) u55 55),Z6486,(R (R u39 (R Z2003 u7 7) 39) u55 55),(R (R u39 (R Z2003 u7 7) 39) u55 55)⟩,⟨(R u57 Z2926 57),(R Z7298 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z274 78),Z4296,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1336 u94 94),Z5527,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2239,(R Z6728 u7 7),Z2239,Z2239⟩,⟨(R u64 (R u62 Z3173 62) 64),(R Z7737 u94 94),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4493,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u62 Z1507 62),Z5859,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R Z6937 u7 7) u80 80),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3531⟩,⟨⟨Z911,Z4705,Z911,Z911⟩,⟨(R u4 Z1822 4),Z6210,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),(R Z7085 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3970,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1182,(R Z5381 u106 106),Z1182,Z1182⟩,⟨(R u57 Z2091 57),(R Z6545 u94 94),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2942 121),(R (R Z7434 u80 80) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4336,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1367,Z5565,Z1367,Z1367⟩,⟨Z2296,Z6809,Z2296,Z2296⟩,⟨Z3317,Z7819,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z685 78),(R Z4568 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1583 96),(R Z6036 u7 7),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2582,(R Z6967 u7 7),Z2582,Z2582⟩,Z3574⟩,⟨⟨(R Z968 u87 87),(R Z5092 u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1860 68),(R Z6294 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),(R Z7135 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4158,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1244 57),Z5423,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2154,Z6592,Z2154,Z2154⟩,⟨(R u57 Z3011 57),Z7492,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z440,Z4373,Z440,Z440⟩,⟨(R (R Z1419 u32 32) u60 60),Z5676,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2347,(R Z6892 u7 7),Z2347,Z2347⟩,Z3375⟩,⟨⟨(R u15 Z721 15),Z4601,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u65 Z1700 65),(R Z6089 u7 7),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u55 55),(R (R Z6999 u7 7) u94 94),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3601⟩,⟨⟨(R u68 Z1006 68),Z5129,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1929,(R Z6342 u80 80),Z1929,Z1929⟩,⟨(R u117 Z2780 117),(R Z7194 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z5179,Z1076,Z1076⟩,⟨Z1972,Z6422,Z1972,Z1972⟩,⟨Z2904,(R Z7251 u94 94),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z218 65),(R Z4274 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1305,Z5484,Z1305,Z1305⟩,⟨Z2219,Z6704,Z2219,Z2219⟩,⟨(R u124 Z3094 124),Z7661,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4418,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1471 u61 61),Z5792,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u39 (R u15 Z2421 15) 39),(R Z6920 u7 7),(R u39 (R u15 Z2421 15) 39),(R u39 (R u15 Z2421 15) 39)⟩,Z3489⟩,⟨⟨Z885,Z4673,Z885,Z885⟩,⟨(R u39 Z1777 39),Z6158,(R u39 Z1777 39),(R u39 Z1777 39)⟩,⟨(R u124 Z2697 124),Z7042,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3886,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1118,Z5339,Z1118,Z1118⟩,⟨(R u39 Z2036 39),Z6506,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u121 Z2930 121),Z7367,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4309,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1340 u94 94),(R Z5543 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2246,Z6741,Z2246,Z2246⟩,⟨(R u64 Z3218 64),(R Z7746 u94 94),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z599,Z4500,Z599,Z599⟩,⟨Z1553,Z5958,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6941 u7 7) u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3538⟩,⟨⟨Z916,Z4718,Z916,Z916⟩,⟨(R u4 Z1831 4),Z6221,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z7089,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4130,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u23 Z1192 23),Z5391,(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R u57 Z2102 57),(R Z6552 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2946,(R (R Z7449 u80 80) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z387,Z4346,Z387,Z387⟩,⟨Z1381,Z5577,Z1381,Z1381⟩,⟨(R Z2318 u61 61),Z6823,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3325,Z7838,Z3325,Z3325⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4573 u106 106),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 Z1637 96),(R Z6050 u7 7),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2600,(R Z6978 u7 7),Z2600,Z2600⟩,Z3582⟩,⟨⟨(R u4 Z976 4),Z5097,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,(R (R Z6309 u80 80) u94 94),Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z7152,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4167,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1251 57),Z5430,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2160,Z6606,Z2160,Z2160⟩,⟨(R u57 Z3015 57),Z7518,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4382 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1423,Z5686,Z1423,Z1423⟩,⟨(R u62 Z2356 62),(R Z6899 u7 7),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3413⟩,⟨⟨(R u15 (R Z731 u7 7) 15),Z4606,(R u15 (R Z731 u7 7) 15),(R u15 (R Z731 u7 7) 15)⟩,⟨Z1720,Z6102,Z1720,Z1720⟩,⟨Z2647,(R Z7005 u7 7),Z2647,Z2647⟩,Z3632⟩,⟨⟨(R u68 Z1013 68),Z5137,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,(R Z6362 u94 94),Z1937,Z1937⟩,⟨(R u117 Z2786 117),(R Z7205 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),(R Z5153 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1948,Z6374,Z1948,Z1948⟩,⟨(R u117 Z2843 117),Z7224,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z175,Z4174,Z175,Z175⟩,⟨(R u121 Z1274 121),Z5449,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,Z6634,Z2194,Z2194⟩,⟨(R u121 Z3036 121),(R Z7529 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4392,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u124 Z1430 124),(R Z5753 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z6906 u7 7),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3424⟩,⟨⟨(R u65 Z840 65),Z4626,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,Z6126,Z1734,Z1734⟩,⟨Z2663,(R Z7013 u7 7),Z2663,Z2663⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,Z5319,Z1090,Z1090⟩,⟨(R u39 Z1978 39),(R Z6453 u94 94),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R Z2911 u128 128),Z7268,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z250 u14 14),Z4281,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1316,Z5499,Z1316,Z1316⟩,⟨Z2225,(R (R Z6721 u7 7) u94 94),Z2225,Z2225⟩,⟨(R u124 Z3102 124),Z7685,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4478,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1487,Z5823,Z1487,Z1487⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6926 u7 7),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3500⟩,⟨⟨Z895,Z4680,Z895,Z895⟩,⟨Z1805,Z6186,Z1805,Z1805⟩,⟨Z2704,(R Z7069 u80 80),Z2704,Z2704⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3926,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1127 u94 94),Z5358,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u112 Z2071 112),(R Z6536 u94 94),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2935 121),(R Z7412 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4316,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1355,Z5551,Z1355,Z1355⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6780 u80 80),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R Z3258 u128 128),Z7800,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4553 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u23 Z1568 23),(R Z5989 u94 94),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6949 u7 7) u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3548⟩,⟨⟨Z941,(R Z5078 u106 106),Z941,Z941⟩,⟨(R u4 Z1838 4),Z6246,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z7122,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4144,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1224,Z5407,Z1224,Z1224⟩,⟨(R u121 Z2128 121),(R Z6560 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),(R Z7466 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4353,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R Z5666 u106 106),Z1390,Z1390⟩,⟨Z2332,Z6867,Z2332,Z2332⟩,Z3351⟩,⟨⟨(R u15 Z708 15),(R Z4587 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z6065 u7 7),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2609,(R (R Z6992 u7 7) u94 94),Z2609,Z2609⟩,Z3589⟩,⟨⟨(R u4 Z986 4),Z5106,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1905 117),(R Z6326 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2757 53),Z7179,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1043 53),Z5161,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1961,Z6402,Z1961,Z1961⟩,⟨(R u64 Z2877 64),Z7236,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z202 65),Z4254,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),(R Z5469 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z6654,Z2207,Z2207⟩,⟨(R u121 Z3040 121),Z7562,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z535,Z4402,Z535,Z535⟩,⟨(R u124 Z1435 124),(R Z5763 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u15 Z2414 15),(R Z6910 u7 7),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3467⟩,⟨⟨Z859,Z4632,Z859,Z859⟩,⟨Z1750,Z6134,Z1750,Z1750⟩,⟨Z2678,(R Z7020 u7 7),Z2678,Z2678⟩,Z3671⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨Z1099,Z5328,Z1099,Z1099⟩,⟨(R (R u39 (R Z2000 u7 7) 39) u55 55),Z6472,(R (R u39 (R Z2000 u7 7) 39) u55 55),(R (R u39 (R Z2000 u7 7) 39) u55 55)⟩,⟨(R u57 Z2920 57),Z7288,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z268 78),Z4292,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1330,Z5523,Z1330,Z1330⟩,⟨Z2236,(R Z6725 u7 7),Z2236,Z2236⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7708,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4484,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1498 u94 94),Z5831,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u112 Z2491 112),(R (R Z6934 u7 7) u80 80),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3527⟩,⟨⟨Z903,Z4693,Z903,Z903⟩,⟨(R Z1816 u103 103),(R Z6196 u94 94),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u124 Z2710 124),(R Z7076 u80 80),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3954,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R u23 (R Z1153 u7 7) 23) u55 55),(R Z5374 u106 106),(R (R u23 (R Z1153 u7 7) 23) u55 55),(R (R u23 (R Z1153 u7 7) 23) u55 55)⟩,⟨Z2083,(R Z6541 u94 94),Z2083,Z2083⟩,⟨(R u121 Z2939 121),(R Z7421 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4330 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1364,Z5560,Z1364,Z1364⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6797,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3263,Z7810,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z635 78),(R Z4560 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u15 Z1572 15),Z6010,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2573,(R (R Z6961 u7 7) u94 94),Z2573,Z2573⟩,Z3566⟩,⟨⟨(R Z964 u87 87),Z5087,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1854 68),Z6262,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),(R Z7131 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4153,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1235,Z5419,Z1235,Z1235⟩,⟨Z2147,Z6570,Z2147,Z2147⟩,⟨(R u121 Z2981 121),(R Z7475 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4365,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,Z5672,Z1394,Z1394⟩,⟨Z2344,(R (R Z6886 u7 7) u80 80),Z2344,Z2344⟩,Z3357⟩,⟨⟨(R u15 Z715 15),Z4597,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1692 65),(R Z6074 u7 7),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R (R Z6996 u7 7) u94 94),Z2623,Z2623⟩,Z3595⟩,⟨⟨(R u68 Z999 68),Z5111,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1919 u103 103),(R Z6337 u80 80),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7191 u80 80),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),Z5168,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,Z6414,Z1968,Z1968⟩,⟨Z2891,Z7246,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z212 65),Z4265,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1299,Z5480,Z1299,Z1299⟩,⟨Z2215,Z6677,Z2215,Z2215⟩,⟨(R u124 Z3088 124),Z7618,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z544 u79 79),Z4407,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1447,(R Z5779 u106 106),Z1447,Z1447⟩,⟨(R u39 Z2418 39),(R Z6914 u7 7),(R u39 Z2418 39),(R u39 Z2418 39)⟩,Z3472⟩,⟨⟨Z877,Z4636,Z877,Z877⟩,⟨(R Z1763 u106 106),Z6146,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2692 u60 60),(R Z7031 u7 7),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3883,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1105,Z5334,Z1105,Z1105⟩,⟨Z2030,(R Z6493 u94 94),Z2030,Z2030⟩,⟨(R u57 Z2927 57),(R Z7304 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z277,Z4297,Z277,Z277⟩,⟨(R Z1337 u94 94),Z5528,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2240,(R Z6733 u80 80),Z2240,Z2240⟩,⟨(R u64 (R u62 Z3174 62) 64),(R Z7738 u94 94),(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4494,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u62 Z1509 62),Z5865,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R Z6938 u7 7) u80 80),(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3533⟩,⟨⟨Z913,Z4706,Z913,Z913⟩,⟨(R u4 Z1825 4),Z6214,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),Z7086,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4126,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u23 Z1185 23),Z5382,(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨(R u57 Z2093 57),(R Z6546 u94 94),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2943 121),(R Z7436 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4337,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1372,Z5572,Z1372,Z1372⟩,⟨Z2300,Z6810,Z2300,Z2300⟩,⟨Z3319,Z7820,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z687 78),(R Z4569 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1586 96),(R Z6038 u7 7),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2585,(R Z6968 u7 7),Z2585,Z2585⟩,Z3575⟩,⟨⟨(R Z969 u87 87),Z5093,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1862 68),(R Z6298 u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),Z7145,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4160,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1245 57),Z5425,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2156,Z6594,Z2156,Z2156⟩,⟨(R u57 Z3012 57),Z7495,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z456,Z4374,Z456,Z456⟩,⟨(R (R Z1420 u32 32) u60 60),Z5679,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2348,(R Z6893 u7 7),Z2348,Z2348⟩,Z3376⟩,⟨⟨(R u15 Z724 15),Z4602,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1703 65),(R Z6090 u7 7),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2639 u55 55),(R Z7001 u7 7),(R Z2639 u55 55),(R Z2639 u55 55)⟩,Z3613⟩,⟨⟨(R u68 Z1008 68),Z5130,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1931,Z6350,Z1931,Z1931⟩,⟨(R u117 Z2782 117),(R Z7196 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,Z5182,Z1082,Z1082⟩,⟨Z1973,Z6426,Z1973,Z1973⟩,⟨(R Z2906 u128 128),(R Z7252 u94 94),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4276 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1310,Z5487,Z1310,Z1310⟩,⟨Z2220,(R Z6714 u7 7),Z2220,Z2220⟩,⟨(R u124 Z3098 124),Z7665,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4420,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1472 u61 61),Z5795,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u112 Z2428 112),(R (R Z6922 u7 7) u94 94),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3491⟩,⟨⟨Z887,Z4674,Z887,Z887⟩,⟨Z1779,Z6162,Z1779,Z1779⟩,⟨Z2699,(R Z7043 u94 94),Z2699,Z2699⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3888,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1123 u94 94),(R Z5353 u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u39 Z2040 39),Z6517,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R u121 Z2931 121),Z7380,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4310,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1341,(R Z5545 u106 106),Z1341,Z1341⟩,⟨(R (R Z2263 u48 48) u60 60),Z6742,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R u64 Z3221 64),(R Z7757 u94 94),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4509,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u23 Z1564 23),(R Z5970 u80 80),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6942 u7 7) u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3539⟩,⟨⟨Z917,Z4719,Z917,Z917⟩,⟨(R u4 Z1833 4),Z6222,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R (R u53 Z2736 53) u55 55) u61 61),Z7091,(R (R (R u53 Z2736 53) u55 55) u61 61),(R (R (R u53 Z2736 53) u55 55) u61 61)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4132,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1208 u32 32),Z5392,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2121 121),(R Z6553 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2951 57) 62),(R (R Z7450 u80 80) u94 94),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4348,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,Z5580,Z1384,Z1384⟩,⟨(R Z2319 u61 61),Z6827,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3331,Z7840,Z3331,Z3331⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R Z4574 u106 106),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z6054 u7 7),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2601,(R Z6979 u7 7),Z2601,Z2601⟩,Z3583⟩,⟨⟨(R u4 Z978 4),Z5098,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 (R u39 Z1874 39) 53),(R (R Z6310 u80 80) u94 94),(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨Z2753,Z7165,Z2753,Z2753⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4168,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1265 121),(R Z5444 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2161,Z6610,Z2161,Z2161⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7522 u94 94),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4384 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u124 Z1424 124),Z5694,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u62 Z2365 62),(R Z6901 u7 7),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3417⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4608,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1723,(R Z6110 u80 80),Z1723,Z1723⟩,⟨Z2649,(R Z7006 u7 7),Z2649,Z2649⟩,Z3633⟩,⟨⟨(R u68 Z1015 68),(R Z5148 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1939,(R Z6364 u94 94),Z1939,Z1939⟩,⟨(R u117 Z2789 117),(R Z7217 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R Z5156 u106 106),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1949,Z6378,Z1949,Z1949⟩,⟨(R (R Z2857 u87 87) u103 103),(R Z7228 u94 94),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u1 Z180 1),Z4185,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1276 121),Z5450,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z6640,Z2196,Z2196⟩,⟨(R u121 Z3037 121),Z7531,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4397,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1431 96),(R Z5757 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2401,(R (R Z6907 u7 7) u94 94),Z2401,Z2401⟩,Z3446⟩,⟨⟨(R u65 Z845 65),Z4628,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z6129 u94 94),Z1735,Z1735⟩,⟨Z2665,(R Z7017 u7 7),Z2665,Z2665⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z5321,Z1093,Z1093⟩,⟨(R u39 Z1982 39),(R Z6454 u94 94),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u57 Z2916 57),Z7275,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z254 u14 14),Z4282,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1317,Z5502,Z1317,Z1317⟩,⟨Z2228,(R Z6722 u7 7),Z2228,Z2228⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7691 u94 94),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4480,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1495 u94 94),Z5824,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 Z2481 112),(R Z6928 u7 7),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3501⟩,⟨⟨Z897,Z4689,Z897,Z897⟩,⟨(R Z1813 u103 103),Z6190,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2706 124),(R Z7071 u80 80),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3927,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1128 u94 94),Z5359,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u112 Z2073 112),(R Z6537 u94 94),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2936 121),(R Z7415 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4322,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1358,Z5554,Z1358,Z1358⟩,⟨(R u112 Z2273 112),(R Z6782 u80 80),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3259 u128 128),Z7801,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4556 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u15 Z1569 15),Z5998,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6950 u7 7),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3550⟩,⟨⟨Z947,Z5080,Z947,Z947⟩,⟨(R u68 Z1848 68),(R Z6253 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z7124,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4149 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1226 96),Z5408,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2131 u106 106),(R Z6561 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2956 57),(R Z7468 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4354,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R Z5667 u106 106),Z1391,Z1391⟩,⟨Z2334,Z6872,Z2334,Z2334⟩,Z3352⟩,⟨⟨(R u15 Z709 15),(R Z4588 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u1 Z1663 1),(R Z6068 u7 7),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R (R Z6993 u7 7) u94 94),Z2610,Z2610⟩,Z3591⟩,⟨⟨(R u4 Z987 4),Z5107,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),(R Z6330 u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7181,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),Z5164,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1962,(R Z6409 u94 94),Z1962,Z1962⟩,⟨Z2878,(R Z7238 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z206 65),Z4256,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1282,(R Z5472 u106 106),Z1282,Z1282⟩,⟨Z2210,Z6662,Z2210,Z2210⟩,⟨(R u121 Z3041 121),(R Z7588 u94 94),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4404,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u124 Z1436 124),(R Z5764 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u39 Z2415 39),(R Z6911 u7 7),(R u39 Z2415 39),(R u39 Z2415 39)⟩,Z3469⟩,⟨⟨Z864,Z4633,Z864,Z864⟩,⟨(R Z1760 u106 106),Z6138,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2689,(R Z7023 u7 7),Z2689,Z2689⟩,Z3672⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3880,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1101,(R Z5330 u106 106),Z1101,Z1101⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u55 55),Z6474,(R (R u39 (R Z2001 u7 7) 39) u55 55),(R (R u39 (R Z2001 u7 7) 39) u55 55)⟩,⟨(R u57 Z2921 57),Z7290,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z269 78),Z4293,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1334,Z5524,Z1334,Z1334⟩,⟨Z2237,(R Z6726 u7 7),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7719,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4490,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,Z5834,Z1499,Z1499⟩,⟨(R (R u112 Z2501 112) u128 128),(R (R Z6935 u7 7) u80 80),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3528⟩,⟨⟨Z905,Z4694,Z905,Z905⟩,⟨(R Z1817 u103 103),Z6202,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2715,(R Z7077 u80 80),Z2715,Z2715⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3958,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R (R u23 (R Z1154 u7 7) 23) u55 55),(R Z5376 u106 106),(R (R u23 (R Z1154 u7 7) 23) u55 55),(R (R u23 (R Z1154 u7 7) 23) u55 55)⟩,⟨(R u57 Z2086 57),(R Z6542 u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2940 121),(R Z7428 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4333,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1365,Z5561,Z1365,Z1365⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6799,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7812,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4565 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u23 (R u15 Z1573 15) 23),Z6018,(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2576,(R Z6962 u7 7),Z2576,Z2576⟩,Z3568⟩,⟨⟨(R Z966 u87 87),Z5088,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1857 68),Z6282,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),(R Z7132 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4154,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1239 57),(R Z5421 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2149,Z6576,Z2149,Z2149⟩,⟨Z2999,(R Z7477 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z430 65),Z4366,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1415 u32 32),Z5674,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2345,(R Z6887 u7 7),Z2345,Z2345⟩,Z3359⟩,⟨⟨(R u15 Z717 15),Z4598,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1694 65),(R Z6076 u7 7),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2633,(R (R Z6997 u7 7) u94 94),Z2633,Z2633⟩,Z3596⟩,⟨⟨(R u68 Z1002 68),Z5114,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,(R Z6338 u80 80),Z1924,Z1924⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z7192 u80 80) u94 94),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),Z5171,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1969,Z6416,Z1969,Z1969⟩,⟨Z2897,(R Z7249 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z213 65),Z4266,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1300,Z5482,Z1300,Z1300⟩,⟨Z2216,Z6678,Z2216,Z2216⟩,⟨(R u124 Z3092 124),Z7624,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z545 u79 79),Z4408,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1469 u61 61),(R Z5782 u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u39 (R u15 Z2419 15) 39),(R Z6915 u7 7),(R u39 (R u15 Z2419 15) 39),(R u39 (R u15 Z2419 15) 39)⟩,Z3473⟩,⟨⟨Z879,Z4646,Z879,Z879⟩,⟨(R Z1764 u106 106),Z6150,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2693,(R Z7034 u7 7),Z2693,Z2693⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3884,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1114,Z5335,Z1114,Z1114⟩,⟨(R u39 Z2033 39),(R Z6494 u94 94),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u57 Z2928 57),Z7329,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4298,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1338,Z5531,Z1338,Z1338⟩,⟨Z2241,Z6734,Z2241,Z2241⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7743 u94 94),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u68 Z587 68),Z4496,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u62 Z1518 62),(R Z5914 u94 94),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R Z6939 u7 7) u80 80),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3534⟩,⟨⟨Z914,Z4708,Z914,Z914⟩,⟨(R u4 Z1827 4),Z6217,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),Z7087,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4128,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u23 Z1186 23),Z5386,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u57 Z2095 57),(R Z6549 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),(R Z7438 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4340,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1373,Z5573,Z1373,Z1373⟩,⟨Z2308,Z6813,Z2308,Z2308⟩,⟨Z3321,Z7827,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z696 78),(R Z4570 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1592,(R (R Z6042 u7 7) u80 80),Z1592,Z1592⟩,⟨Z2598,(R Z6973 u7 7),Z2598,Z2598⟩,Z3577⟩,⟨⟨Z970,Z5094,Z970,Z970⟩,⟨(R u68 Z1863 68),(R Z6302 u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),Z7148,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4165,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1248 57),Z5426,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2157,Z6596,Z2157,Z2157⟩,⟨(R u57 Z3013 57),Z7499,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4376,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1421 96),Z5682,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2353,(R Z6895 u7 7),Z2353,Z2353⟩,Z3380⟩,⟨⟨(R u15 (R Z729 u7 7) 15),Z4604,(R u15 (R Z729 u7 7) 15),(R u15 (R Z729 u7 7) 15)⟩,⟨Z1706,(R Z6092 u7 7),Z1706,Z1706⟩,⟨Z2645,(R Z7002 u7 7),Z2645,Z2645⟩,Z3620⟩,⟨⟨(R u68 Z1010 68),Z5132,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1933,Z6358,Z1933,Z1933⟩,⟨(R u117 Z2783 117),(R Z7197 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1084,Z5186,Z1084,Z1084⟩,⟨Z1974,Z6430,Z1974,Z1974⟩,⟨(R Z2907 u128 128),(R Z7254 u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z225,Z4277,Z225,Z225⟩,⟨Z1311,Z5494,Z1311,Z1311⟩,⟨Z2222,(R (R Z6716 u7 7) u80 80),Z2222,Z2222⟩,⟨(R (R u124 Z3099 124) u128 128),Z7674,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4473 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1473 u61 61),Z5806,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u112 Z2430 112),(R Z6923 u7 7),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3493⟩,⟨⟨Z888,Z4676,Z888,Z888⟩,⟨(R u39 Z1782 39),(R Z6174 u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u124 Z2700 124),Z7046,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3686⟩⟩,⟨⟨⟨Z88,Z3889,Z88,Z88⟩,⟨(R Z1124 u94 94),Z5354,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2056 u48 48),Z6526,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2932 121),Z7395,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z334,Z4311,Z334,Z334⟩,⟨Z1343,(R Z5546 u106 106),Z1343,Z1343⟩,⟨(R Z2264 u48 48),Z6751,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R Z3237 u55 55) u61 61),(R Z7759 u94 94),(R (R Z3237 u55 55) u61 61),(R (R Z3237 u55 55) u61 61)⟩⟩,⟨⟨Z618,Z4510,Z618,Z618⟩,⟨(R u15 Z1565 15),Z5974,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6943 u7 7) u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3540⟩,⟨⟨(R u23 Z922 23),Z4720,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u4 Z1834 4),Z6226,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),Z7098,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4134,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1219 96),Z5393,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2123 121),(R Z6556 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7458 u80 80),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4349,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,Z5583,Z1387,Z1387⟩,⟨(R Z2320 u61 61),Z6834,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3337,Z7844,Z3337,Z3337⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R Z4576 u106 106),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z6058 u7 7),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2602,(R Z6980 u7 7),Z2602,Z2602⟩,Z3585⟩,⟨⟨(R u4 Z980 4),Z5101,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),(R Z6316 u80 80),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),Z7168,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4169,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1268 121),Z5445,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6618,Z2189,Z2189⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7523 u94 94),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z478 78),Z4385,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1426 96),Z5697,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u112 Z2376 112),(R (R Z6902 u7 7) u80 80),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3418⟩,⟨⟨Z811,Z4617,Z811,Z811⟩,⟨Z1724,Z6114,Z1724,Z1724⟩,⟨Z2660,(R Z7009 u7 7),Z2660,Z2660⟩,Z3637⟩,⟨⟨(R u68 Z1016 68),(R Z5149 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1942,Z6368,Z1942,Z1942⟩,⟨(R Z2805 u126 126),Z7219,(R Z2805 u126 126),(R Z2805 u126 126)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5157,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1954,Z6382,Z1954,Z1954⟩,⟨Z2859,Z7232,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z181 1),Z4186,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1277 121),Z5453,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z6642,Z2198,Z2198⟩,⟨(R u121 Z3038 121),Z7542,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z517,Z4398,Z517,Z517⟩,⟨(R u96 Z1432 96),(R Z5760 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u39 Z2412 39),(R Z6908 u7 7),(R u39 Z2412 39),(R u39 Z2412 39)⟩,Z3462⟩,⟨⟨(R u65 Z849 65),Z4629,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,(R Z6130 u94 94),Z1736,Z1736⟩,⟨Z2666,(R Z7018 u7 7),Z2666,Z2666⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1097,Z5323,Z1097,Z1097⟩,⟨(R u39 Z1988 39),Z6462,(R u39 Z1988 39),(R u39 Z1988 39)⟩,⟨(R u57 Z2917 57),Z7280,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z257,Z4289,Z257,Z257⟩,⟨Z1322,Z5505,Z1322,Z1322⟩,⟨Z2230,(R Z6723 u7 7),Z2230,Z2230⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7693 u94 94),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4481,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1496 u94 94),Z5827,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 Z2482 112),(R Z6929 u7 7),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3505⟩,⟨⟨Z899,Z4690,Z899,Z899⟩,⟨(R Z1814 u103 103),(R Z6193 u94 94),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2707 124),(R (R Z7072 u80 80) u94 94),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3934 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u23 Z1151 23) u55 55),Z5362,(R (R u23 Z1151 23) u55 55),(R (R u23 Z1151 23) u55 55)⟩,⟨(R u112 Z2076 112),(R Z6538 u94 94),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2937 121),(R Z7417 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4324,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1361,Z5555,Z1361,Z1361⟩,⟨(R u124 (R u112 Z2274 112) 124),(R (R Z6783 u80 80) u94 94),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R Z3260 u128 128),Z7804,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4557 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u23 (R u15 Z1570 15) 23),Z6000,(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6953 u7 7),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3563⟩,⟨⟨Z952,Z5082,Z952,Z952⟩,⟨(R u68 Z1851 68),Z6258,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z7126,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4150 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1228 96),Z5411,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2138,(R Z6562 u94 94),Z2138,Z2138⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7471 u80 80),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4355,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R Z5668 u106 106),Z1392,Z1392⟩,⟨Z2336,Z6876,Z2336,Z2336⟩,Z3353⟩,⟨⟨(R u15 Z711 15),Z4589,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1680,(R Z6069 u7 7),Z1680,Z1680⟩,⟨Z2611,(R (R Z6994 u7 7) u94 94),Z2611,Z2611⟩,Z3593⟩,⟨⟨(R u4 Z989 4),Z5109,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1914 117),(R Z6333 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),Z7185,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),Z5166,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,(R Z6410 u94 94),Z1963,Z1963⟩,⟨(R u64 Z2879 64),Z7242,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u65 Z207 65),Z4258,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1288,Z5475,Z1288,Z1288⟩,⟨Z2212,Z6666,Z2212,Z2212⟩,⟨(R u124 Z3086 124),(R Z7589 u94 94),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z541 u79 79),Z4405,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5767 u106 106),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u39 (R u15 Z2416 15) 39),(R Z6912 u7 7),(R u39 (R u15 Z2416 15) 39),(R u39 (R u15 Z2416 15) 39)⟩,Z3470⟩,⟨⟨Z869,Z4634,Z869,Z869⟩,⟨Z1761,Z6140,Z1761,Z1761⟩,⟨(R Z2690 u60 60),(R Z7025 u7 7),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3881,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1102,Z5331,Z1102,Z1102⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u55 55),Z6482,(R (R u39 (R Z2002 u7 7) 39) u55 55),(R (R u39 (R Z2002 u7 7) 39) u55 55)⟩,⟨(R u57 Z2922 57),(R (R Z7297 u80 80) u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z270,Z4294,Z270,Z270⟩,⟨(R Z1335 u94 94),Z5526,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2238,(R Z6727 u7 7),Z2238,Z2238⟩,⟨(R u64 (R u62 Z3172 62) 64),(R Z7734 u94 94),(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4492,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1505,Z5856,Z1505,Z1505⟩,⟨(R u112 (R Z2502 u80 80) 112),(R (R (R Z6936 u7 7) u80 80) u94 94),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,Z3530⟩,⟨⟨Z908,Z4696,Z908,Z908⟩,⟨Z1818,Z6206,Z1818,Z1818⟩,⟨(R u53 Z2722 53),(R Z7080 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3959,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R (R u23 (R Z1155 u7 7) 23) u55 55),(R Z5378 u106 106),(R (R u23 (R Z1155 u7 7) 23) u55 55),(R (R u23 (R Z1155 u7 7) 23) u55 55)⟩,⟨(R u57 Z2089 57),(R Z6544 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2941 121),(R Z7432 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4334,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1366,Z5562,Z1366,Z1366⟩,⟨Z2295,(R Z6808 u94 94),Z2295,Z2295⟩,⟨(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64),Z7813,(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64),(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4566 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1580 96),(R Z6034 u7 7),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2581,(R Z6963 u7 7),Z2581,Z2581⟩,Z3570⟩,⟨⟨Z967,Z5090,Z967,Z967⟩,⟨(R u68 Z1859 68),Z6284,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),(R Z7133 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4156,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1242 57),Z5422,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z6582,Z2151,Z2151⟩,⟨(R u57 Z3010 57),(R Z7491 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4368,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1418 u60 60),Z5675,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2346,(R Z6888 u7 7),Z2346,Z2346⟩,Z3373⟩,⟨⟨(R u15 Z718 15),Z4600,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1698 65),(R Z6078 u7 7),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u55 55),(R (R Z6998 u7 7) u94 94),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3599⟩,⟨⟨(R u68 Z1004 68),(R Z5128 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1925,(R Z6340 u80 80),Z1925,Z1925⟩,⟨(R u53 Z2763 53),(R Z7193 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u87 87),Z5178,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1971,Z6418,Z1971,Z1971⟩,⟨Z2901,(R Z7250 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z214 65),(R Z4273 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,Z5483,Z1302,Z1302⟩,⟨Z2217,Z6702,Z2217,Z2217⟩,⟨(R u124 Z3093 124),(R Z7648 u94 94),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z546,Z4417,Z546,Z546⟩,⟨(R Z1470 u61 61),(R Z5785 u106 106),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u15 Z2420 15),(R (R Z6917 u7 7) u80 80),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3488⟩,⟨⟨Z882,Z4648,Z882,Z882⟩,⟨Z1765,Z6154,Z1765,Z1765⟩,⟨(R u124 Z2694 124),(R Z7038 u80 80),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3885,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1115,Z5336,Z1115,Z1115⟩,⟨(R u39 Z2034 39),Z6502,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7359 u94 94),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4300,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1339 u94 94),(R Z5542 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,Z6740,Z2242,Z2242⟩,⟨Z3211,(R Z7744 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z592 68),Z4498,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5954 u7 7),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R Z6940 u7 7) u80 80),(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,Z3536⟩,⟨⟨Z915,Z4717,Z915,Z915⟩,⟨(R u4 Z1828 4),Z6218,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),Z7088,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4129,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u23 Z1189 23),Z5389,(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨(R u57 Z2100 57),(R Z6550 u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2945 121),(R Z7442 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z384 u80 80),Z4345,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1375,Z5576,Z1375,Z1375⟩,⟨(R Z2316 u61 61),Z6815,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3323,Z7828,Z3323,Z3323⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z4572 u106 106),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z6046 u7 7),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2599,(R Z6976 u7 7),Z2599,Z2599⟩,Z3579⟩,⟨⟨(R u4 Z973 4),Z5096,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),(R Z6306 u80 80),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),Z7150,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4166,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1250 57),Z5427,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2159,Z6602,Z2159,Z2159⟩,⟨(R u57 Z3014 57),Z7516,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4381 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1422,Z5683,Z1422,Z1422⟩,⟨(R u62 Z2354 62),(R Z6897 u7 7),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3412⟩,⟨⟨(R u15 (R Z730 u7 7) 15),Z4605,(R u15 (R Z730 u7 7) 15),(R u15 (R Z730 u7 7) 15)⟩,⟨Z1712,(R Z6094 u7 7),Z1712,Z1712⟩,⟨Z2646,(R Z7003 u7 7),Z2646,Z2646⟩,Z3621⟩,⟨⟨(R u68 Z1012 68),Z5133,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1935,(R Z6361 u94 94),Z1935,Z1935⟩,⟨(R u117 Z2785 117),(R Z7199 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,Z5189,Z1087,Z1087⟩,⟨Z1975,Z6436,Z1975,Z1975⟩,⟨(R Z2909 u128 128),(R Z7255 u94 94),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z228,Z4278,Z228,Z228⟩,⟨Z1312,Z5495,Z1312,Z1312⟩,⟨Z2223,(R Z6718 u7 7),Z2223,Z2223⟩,⟨(R (R u124 Z3100 124) u128 128),Z7675,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4474 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1484,Z5807,Z1484,Z1484⟩,⟨(R u112 Z2433 112),(R Z6924 u7 7),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3495⟩,⟨⟨Z890,Z4677,Z890,Z890⟩,⟨Z1789,Z6178,Z1789,Z1789⟩,⟨(R u124 Z2701 124),Z7048,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3891,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1125,Z5355,Z1125,Z1125⟩,⟨(R u112 Z2067 112),(R Z6533 u94 94),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2933 121),(R Z7400 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4312,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1349,(R Z5547 u106 106),Z1349,Z1349⟩,⟨(R (R Z2265 u48 48) u60 60),(R Z6754 u94 94),(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨Z3256,Z7797,Z3256,Z3256⟩⟩,⟨⟨Z619,Z4511,Z619,Z619⟩,⟨Z1566,Z5978,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6944 u7 7) u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3543⟩,⟨⟨Z926,Z5074,Z926,Z926⟩,⟨(R u4 Z1836 4),(R Z6234 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z7099,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4136,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1222 96),Z5396,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2125 121),(R Z6557 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7461 u80 80),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4350,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R Z5663 u106 106),Z1388,Z1388⟩,⟨(R Z2321 u61 61),Z6864,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3339⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R Z4585 u106 106),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R Z6061 u7 7) u94 94),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2607,(R (R Z6982 u7 7) u94 94),Z2607,Z2607⟩,Z3586⟩,⟨⟨(R u4 Z982 4),Z5103,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 (R u39 Z1885 39) 53),(R Z6318 u80 80),(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7173 u80 80),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4170,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1270 121),Z5446,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2191,Z6622,Z2191,Z2191⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7525 u94 94),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z490 u106 106),Z4386,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z5701,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z6904 u7 7),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3420⟩,⟨⟨(R u1 Z814 1),Z4620,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,Z6118,Z1726,Z1726⟩,⟨Z2661,(R Z7010 u7 7),Z2661,Z2661⟩,Z3639⟩,⟨⟨Z1023,(R Z5151 u106 106),Z1023,Z1023⟩,⟨Z1945,Z6370,Z1945,Z1945⟩,⟨(R u117 Z2833 117),Z7220,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28143 ok28143)
