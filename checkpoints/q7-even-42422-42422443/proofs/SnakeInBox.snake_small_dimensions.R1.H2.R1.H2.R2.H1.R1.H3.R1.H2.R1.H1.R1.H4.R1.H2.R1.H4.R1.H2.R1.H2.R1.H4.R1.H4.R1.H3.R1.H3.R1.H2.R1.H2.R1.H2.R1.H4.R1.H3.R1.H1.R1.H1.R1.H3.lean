import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s14327 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 8560009908611962896406) (lf 286731) (lf 286731)) (lf 1396146124410372118) (lf 8389566565) (lf 8043699246124900122670)) (node (node (lf 9961448974183116652550) (lf 140750240546872) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 14027399365) (lf 3162407) (lf 119853210615862)) (node (lf 14698373275) (lf 6107586627) (lf 3457393) (lf 1080976068271849548)) (node (lf 15637815465) (lf 909387) (lf 112159112200268) (lf 1135032458745249888))) (node (node (node (lf 1155205) (lf 1153018271965249562) (lf 1155205) (lf 1155205)) (lf 104466155389082) (lf 1007707) (lf 1135002772065714222)) (node (node (lf 14026940557) (lf 140751984590908) (lf 14026940557) (lf 14026940557)) (lf 14698504331) (lf 3350935) (lf 918836584336949306)) (node (lf 1812127759) (lf 1558312547387064394) (lf 3506557) (lf 1135019264740130892)) (node (lf 129754184630436) (lf 7584194637) (lf 9060532308) (lf 990883186882166796))) (node (node (node (lf 1187975) (lf 140752387833888) (lf 1187975) (lf 1187975)) (lf 175925887369248) (lf 210015244730478) (lf 918833288486420532)) (node (node (lf 810731505810817156) (lf 990906280519008326) (lf 810731505810817156) (lf 810731505810817156)) (lf 8707854109071898132620) (lf 3227993) (lf 1026922976333447226)) (node (lf 10773348921001831055364) (lf 53332287299617) (lf 95666572148782) (lf 1135032458745249876)) (node (lf 105015105904807) (lf 8523751535) (lf 125353386082400) (lf 7305631307199385174030))) (node (node (node (lf 2885787659) (lf 140749300006960) (lf 2885787659) (lf 2885787659)) (lf 1630279) (lf 3195149) (lf 1135009369000722486)) (node (lf 5972893717) (lf 1071978770662473870) (lf 3375461) (lf 1080966172667330618)) (node (lf 1384489) (lf 57731273252903) (lf 1135006071070359604) (lf 125352782102614)) (node (lf 3959857203) (lf 141303419363537) (lf 138547391611004) (lf 6789140490831622602772)))) (node (node (node (node (lf 1138823) (lf 972859988790181910) (lf 1138823) (lf 1138823)) (lf 12416622745) (lf 7852433461) (lf 95663954755630)) (node (node (lf 2214731791) (lf 118760007204924) (lf 2214731791) (lf 2214731791)) (lf 15638077641) (lf 3457327) (lf 131948912312374)) (node (lf 14832378011) (lf 12544308434414017740820) (lf 3473779) (lf 8412697194487219961932)) (node (lf 10994520702000933650442) (lf 614443) (lf 112159246565452) (lf 1135039055815114848))) (node (node (node (lf 1105927) (lf 936853186433122330) (lf 1105927) (lf 1105927)) (lf 68723570860085) (lf 14020088513050675347516) (lf 837768492509249588)) (node (node (lf 1204243) (lf 17181687868) (lf 1204243) (lf 1204243)) (lf 12248998395249496195084) (lf 3342661) (lf 8855355991966666555450)) (node (lf 794657) (lf 122610379350219) (lf 3408255) (lf 138546787303508)) (node (lf 129754184581260) (lf 16175177957) (lf 8926511188) (lf 140746884087820))) (node (node (node (lf 1187973) (lf 936838887815741476) (lf 1187973) (lf 1187973)) (lf 13356277955) (lf 3293443) (lf 98964502904884)) (node (node (lf 5838659603) (lf 17181688028) (lf 5838659603) (lf 5838659603)) (lf 14027415695) (lf 3391835) (lf 981886979791339578)) (node (lf 15369281699) (lf 827491) (lf 1135002772669693998) (lf 1135039055815114836)) (node (lf 8781442908838841073806) (lf 8523735087) (lf 9060728928) (lf 1153012773601722382))) (node (node (node (lf 10403045515) (lf 1153030368069730352) (lf 10403045515) (lf 10403045515)) (lf 12027736542807803314182) (lf 3162383) (lf 1026932871938015286)) (node (lf 10805780631) (lf 62128917192777) (lf 3408231) (lf 112155958083660)) (node (lf 7046766631) (lf 62129454243941) (lf 119855827861558) (lf 138546921832534)) (node (lf 33538930286613) (lf 141303419314385) (lf 810743596881182766) (lf 7674674278363839266836)))) (node (node (node (node (lf 1335443) (lf 990906277297782806) (lf 1335443) (lf 1335443)) (lf 33539064422427) (lf 1908921) (lf 981880384734838830)) (node (node (lf 5436088337) (lf 17181425724) (lf 5436088337) (lf 5436088337)) (lf 1679563) (lf 3408183) (lf 1135032458745249846)) (node (lf 14832378005) (lf 53332287348821) (lf 3449251) (lf 1135019264605683788)) (node (lf 1400971) (lf 1941675) (lf 112159112544332) (lf 125352782119012))) (node (node (node (lf 581639) (lf 104464342548512) (lf 581639) (lf 581639)) (lf 12819316910) (lf 140754468831452) (lf 9297996781644673400884)) (node (node (lf 10134659219) (lf 120960239255632) (lf 10134659219) (lf 10134659219)) (lf 114912724082885) (lf 3490125) (lf 981886979388637242)) (node (lf 2617548835) (lf 120960977551514) (lf 3539327) (lf 1080983764853276756)) (node (lf 11142328842871013457934) (lf 16980484325) (lf 131950455947350) (lf 140752253452300))) (node (node (node (lf 1253521) (lf 104464745201702) (lf 1253521) (lf 1253521)) (lf 97926090784102505085681668) (lf 3383707) (lf 981883683269722164)) (node (lf 10201784454) (lf 14966988943) (lf 3539291) (lf 981886981804605498)) (node (lf 56628003282983) (lf 107598678076773038304280644) (lf 837768495663366196) (lf 1026940568519524438)) (node (lf 3288719401) (lf 1974385) (lf 125353252077668) (lf 120959030902798))) (node (node (node (lf 1206973497100812292) (lf 140752253747248) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 5436416069) (lf 3277077) (lf 6443139126)) (node (lf 14563877013) (lf 12396716473473078722576) (lf 3391851) (lf 112157031825484)) (node (lf 3825606697) (lf 13282160193960214593576) (lf 138547391594550) (lf 119855223930970)) (node (lf 101716973625493) (lf 8892402629997261095088) (lf 1135002771930923054) (lf 140750240251924)))) (node (node (node (node (lf 106501) (lf 7305631313796454940698) (lf 106501) (lf 106501)) (lf 94905178115550791936065562) (lf 15638143161) (lf 95665968119854)) (node (node (lf 11879456911) (lf 972891874627551292) (lf 11879456911) (lf 11879456911)) (lf 1663171) (lf 3391803) (lf 1135039055815114806)) (node (lf 120957017735308) (lf 12691760790363645214744) (lf 3391869) (lf 1080976068271980620)) (node (lf 11879669901) (lf 130857723052202) (lf 8926265428) (lf 990869992742436876))) (node (node (node (lf 1630343) (lf 140750240350240) (lf 1630343) (lf 1630343)) (lf 4094042145) (lf 210015244730478) (lf 8043699249423435006004)) (node (node (lf 10182836929063844724740) (lf 17181671614) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 121510062301325) (lf 3490133) (lf 1080966172667183162)) (node (lf 11476983971) (lf 16980353243) (lf 837765197128482862) (lf 6845890644)) (node (lf 131403519221927) (lf 2072813) (lf 1135026961925505114) (lf 7305604285601620901902))) (node (node (node (lf 1646761) (lf 990906278371524646) (lf 1646761) (lf 1646761)) (lf 8412634141899923931268) (lf 3260681) (lf 9298239976024551850036)) (node (lf 3825410071) (lf 999913480043151502) (lf 3440993) (lf 102263037886522)) (node (lf 783718705347707014) (lf 128108474179749) (lf 98964972666932) (lf 125351037239382)) (node (lf 16174686383) (lf 13577312605488510992432) (lf 9060728934) (lf 122060555796494))) (node (node (node (lf 1679501) (lf 936849882932019256) (lf 1679501) (lf 1679501)) (lf 13490512069) (lf 3522847) (lf 8456405046)) (node (lf 1269787) (lf 1080978823225868432) (lf 3285391) (lf 981896874993303628)) (node (lf 12416524455) (lf 893003) (lf 1026922978682372154) (lf 1135026961187127386)) (node (lf 12148048020) (lf 811091) (lf 9297996778346138517550) (lf 1153006177068728342))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1153009475603660822) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1515577) (lf 8389566549) (lf 9298077843139431333934)) (node (node (lf 783705509597364358) (lf 122060556140600) (lf 783705509597364358) (lf 783705509597364358)) (lf 14564270277) (lf 3309867) (lf 1026940568519524406)) (node (lf 981886983751221386) (lf 46734814781461) (lf 3482023) (lf 1135019264605601868)) (node (lf 15637881001) (lf 909355) (lf 112159246417996) (lf 125352782102624))) (node (node (node (lf 1220741) (lf 104463939895322) (lf 1220741) (lf 1220741)) (lf 12550750362) (lf 1007675) (lf 1135006070465806388)) (node (node (lf 11879587985) (lf 14899970108) (lf 11879587985) (lf 11879587985)) (lf 1679437) (lf 3375425) (lf 8043699252721969889338)) (node (lf 157232310468630) (lf 1558312547387064346) (lf 3539325) (lf 119852807929940)) (node (lf 1062946280492531852) (lf 8389501029) (lf 131950321729620) (lf 1153018271025725452))) (node (node (node (lf 1253511) (lf 1153018272636338212) (lf 1253511) (lf 1253511)) (lf 175925618933792) (lf 17249050865) (lf 981883680853753908)) (node (node (lf 1237015) (lf 140752254009424) (lf 1237015) (lf 1237015)) (lf 8707854107422429315212) (lf 3277145) (lf 102261427191866)) (node (lf 10773348927598900822020) (lf 193520556769360) (lf 1080959577006932014) (lf 131948912361556)) (node (lf 105015105904783) (lf 7584210991) (lf 9060532320) (lf 990879888481452046))) (node (node (node (lf 5033271307) (lf 120959031181360) (lf 5033271307) (lf 5033271307)) (lf 56630687899719) (lf 3244301) (lf 112155823800374)) (node (lf 5972959257) (lf 1712209) (lf 3424613) (lf 102263037935674)) (node (lf 2751782949) (lf 13208364209916567371846) (lf 98964973010996) (lf 138546787434582)) (node (lf 3959873587) (lf 132507191877809) (lf 138547525828732) (lf 7674584206371291693076)))) (node (node (node (node (lf 1204359) (lf 140747555176470) (lf 1204359) (lf 1204359)) (lf 101716906541208) (lf 2105577) (lf 1135002771931168814)) (node (node (lf 3288473615) (lf 14765506620) (lf 3288473615) (lf 3288473615)) (lf 1663051) (lf 3375413) (lf 138546787385398)) (node (lf 10403094669) (lf 48934106488855) (lf 3506547) (lf 9298140910026889052236)) (node (lf 1433771) (lf 109412288176133264657432618) (lf 1080976069681348684) (lf 131949851967584))) (node (node (node (lf 122887) (lf 140750240301082) (lf 122887) (lf 122887)) (lf 8389107765) (lf 1711436586065756220) (lf 8043618184630142189620)) (node (node (lf 1543675923) (lf 140753058463804) (lf 1543675923) (lf 1543675923)) (lf 12249124497688531386380) (lf 3342663) (lf 9298077849736501100602)) (node (lf 6509830169) (lf 122610379350171) (lf 3441023) (lf 8456421460)) (node (lf 1433647) (lf 16980517101) (lf 9060728916) (lf 140750240186380))) (node (node (node (lf 1253509) (lf 140748494700580) (lf 1253509) (lf 1253509)) (lf 13624713411) (lf 3416479) (lf 1135006070466068532)) (node (lf 5838921751) (lf 14966988999) (lf 3440987) (lf 8412697184591615311930)) (node (lf 15369412773) (lf 843875) (lf 95666438127662) (lf 131949851967572)) (node (lf 8781505959783715651726) (lf 1974511) (lf 125353251881060) (lf 1153018271159943182))) (node (node (node (lf 11476787339) (lf 1153035865627951152) (lf 11476787339) (lf 11476787339)) (lf 109964519030918) (lf 3178773) (lf 1135019264605519926)) (node (lf 12416393367) (lf 62128917192721) (lf 3424615) (lf 981896874993287244)) (node (lf 3288670245) (lf 62129454243913) (lf 125353251864630) (lf 1026940568519573594)) (node (lf 31339638464533) (lf 141303419314353) (lf 9297969756748374245422) (lf 936830091722719252)))) (node (node (node (node (lf 1597587) (lf 122060555862038) (lf 1597587) (lf 1597587)) (lf 11585104750433446281258) (lf 1777849) (lf 1026916379263762478)) (node (node (lf 5436219409) (lf 140750642249788) (lf 5436219409) (lf 5436219409)) (lf 13758980291) (lf 3424567) (lf 125352782102582)) (node (lf 14832377997) (lf 53332287332425) (lf 3187075) (lf 112158642536524)) (node (lf 12550791339) (lf 1958091) (lf 112159246762060) (lf 1135032458879664228))) (node (node (node (lf 1171591) (lf 120957016965152) (lf 1171591) (lf 1171591)) (lf 1564846) (lf 17181941996) (lf 837768495193604148)) (node (node (lf 10403111059) (lf 140751448555600) (lf 10403111059) (lf 10403111059)) (lf 121510062301381) (lf 3244369) (lf 102261024522298)) (node (lf 2886000675) (lf 122060489179290) (lf 138547525812229) (lf 1135026961187029076)) (node (lf 105015240155307) (lf 15906676941) (lf 138547525812310) (lf 7305586271203111387150))) (node (node (node (lf 1646737) (lf 120957419618342) (lf 1646737) (lf 1646737)) (lf 125907571876035) (lf 3178761) (lf 1135006070466150452)) (node (lf 10134634630) (lf 14966939791) (lf 3318163) (lf 1026922976333529146)) (node (lf 56628003266595) (lf 107598678076773038304280612) (lf 918833285130780677) (lf 1080983764853276758)) (node (lf 7583703087) (lf 62129856913489) (lf 125353386295396) (lf 140750240202766))) (node (node (node (lf 9887797105876965343236) (lf 140752387964976) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 5973286981) (lf 3326229) (lf 125351037141046)) (node (lf 12416458905) (lf 16174948557) (lf 3441003) (lf 1080976068271833164)) (node (lf 7046897705) (lf 16175145189) (lf 138547525812278) (lf 9298185953719744233562)) (node (lf 101167217803412) (lf 9445818464107209818288) (lf 837765193840148526) (lf 140752253517844)))) (node (node (node (node (lf 172037) (lf 990879889286758426) (lf 172037) (lf 172037)) (lf 11585104749883086422042) (lf 140753059381432) (lf 9298185929530488422446)) (node (node (lf 14026940559) (lf 120960238354492) (lf 14026940559) (lf 14026940559)) (lf 1794251) (lf 3473723) (lf 131949851967542)) (node (lf 2214813719) (lf 12691792317210438467608) (lf 3416479) (lf 1135019264605732940)) (node (lf 15906250917) (lf 1941613) (lf 6443139079) (lf 666609714691473420))) (node (node (node (lf 335889) (lf 999906880153747488) (lf 335889) (lf 335889)) (lf 3825606689) (lf 210015244730478) (lf 918833286473154612)) (node (node (lf 10182981044251920580612) (lf 17181687998) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 121509793800333) (lf 3359063) (lf 1135009369000935482)) (node (lf 93469629776035) (lf 16980353229) (lf 837765197262700590) (lf 131948912312404)) (node (lf 105015240155279) (lf 1941709) (lf 119855693938778) (lf 990876589946519566))) (node (node (node (lf 7379454317793767374980) (lf 1153022671488221232) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 1026930679425286276) (lf 3293449) (lf 1135006070600597556)) (node (lf 5972893719) (lf 1071971074081079438) (lf 3473761) (lf 8855464078357723643962)) (node (lf 783718705347707014) (lf 129757943210180) (lf 98965106982964) (lf 138546787385430)) (node (lf 16174686353) (lf 13577312605488510795824) (lf 1135039056419192944) (lf 140752253468686))) (node (node (node (lf 1171471) (lf 120958627577912) (lf 1171471) (lf 1171471)) (lf 14027399367) (lf 3178789) (lf 131948912230454)) (node (lf 6107389979) (lf 5839167571) (lf 3375473) (lf 112156629188684)) (node (lf 15637749927) (lf 892971) (lf 1135009369605242938) (lf 119855223980122)) (node (lf 31339772698647) (lf 811059) (lf 837765196658720814) (lf 6125039690877872898070))))) (node (node (node (node (node (lf 1138821) (lf 1153018271696814102) (lf 1138821) (lf 1138821)) (lf 3825655861) (lf 8389566517) (lf 918829989951537198)) (node (node (lf 1187857) (lf 107764890763324) (lf 1187857) (lf 1187857)) (lf 15638012101) (lf 3408175) (lf 1135026961187029046)) (node (lf 10805797013) (lf 48933972254741) (lf 3391859) (lf 112158642454604)) (node (lf 1400875) (lf 811083) (lf 112159246434380) (lf 138546787434592))) (node (node (node (lf 1351813) (lf 140747823611930) (lf 1351813) (lf 1351813)) (lf 4094124085) (lf 2072701) (lf 7527109350565335220276)) (node (node (lf 14027071633) (lf 127558113624124) (lf 14027071633) (lf 14027071633)) (lf 44535388872717) (lf 3522881) (lf 918836585008037946)) (node (lf 157232310435854) (lf 1558312547386998810) (lf 3359103) (lf 6443155540)) (node (lf 129754184630412) (lf 7315693645) (lf 131950455947348) (lf 7231952416195958210572))) (node (node (node (lf 1384583) (lf 7231952429390097743908) (lf 1384583) (lf 1384583)) (lf 1597507) (lf 17249042672) (lf 98962489638964)) (node (node (lf 5838675991) (lf 122060556402776) (lf 5838675991) (lf 5838675991)) (lf 14027415751) (lf 3342681) (lf 1135009369000951866)) (node (lf 10773348927599102173188) (lf 193520556769312) (lf 1080959577141149742) (lf 138546787434580)) (node (lf 105015105872015) (lf 8523735143) (lf 131950455947360) (lf 8560009904213916385294))) (node (node (node (lf 2885902347) (lf 140750240481328) (lf 2885902347) (lf 2885902347)) (lf 56630687883331) (lf 3260685) (lf 112155958018102)) (node (lf 5973155865) (lf 62128917192781) (lf 3457381) (lf 1080966173606936634)) (node (lf 3288670247) (lf 13208364209916567371814) (lf 102263641554998) (lf 1135039055815114838)) (node (lf 1482805) (lf 141303419347153) (lf 6862999539014284247086) (lf 1153018271562596372)))) (node (node (node (node (lf 1597575) (lf 120959030968342) (lf 1597575) (lf 1597575)) (lf 1531963) (lf 2105561) (lf 95665968021550)) (node (node (lf 3288473613) (lf 14899724348) (lf 3288473613) (lf 3288473613)) (lf 6107537483) (lf 3424565) (lf 8456503350)) (node (lf 14832328853) (lf 1540279456911474758) (lf 3539315) (lf 981896877409255500)) (node (lf 1400995) (lf 1958125) (lf 1080976069815566412) (lf 138546921832544))) (node (node (node (lf 188423) (lf 1153018272367902752) (lf 188423) (lf 188423)) (lf 12819316910) (lf 1711436586065690684) (lf 837768493180338228)) (node (node (lf 1812111379) (lf 140750643249220) (lf 1812111379) (lf 1812111379)) (lf 12249124496039062568972) (lf 3375437) (lf 918836587021303866)) (node (lf 6509830161) (lf 121510733373595) (lf 3473791) (lf 119853210615892)) (node (lf 26941189316623) (lf 16175177933) (lf 119855827861590) (lf 990900779068473356))) (node (node (node (lf 1384581) (lf 140750240383012) (lf 1384581) (lf 1384581)) (lf 1613893) (lf 3514795) (lf 981883681256456244)) (node (lf 84023517546404981246148614) (lf 16040730823) (lf 3473755) (lf 8855419042361449857082)) (node (lf 8412526037914533249156) (lf 1876069) (lf 95666572345390) (lf 138546921832532)) (node (lf 8781505959233624260750) (lf 16175194287) (lf 1080989263820882020) (lf 104463134588942))) (node (node (node (lf 13624270987) (lf 1153040263674527792) (lf 13624270987) (lf 13624270987)) (lf 5436416071) (lf 3195157) (lf 112158642372662)) (node (lf 14563877015) (lf 12396644407632368042000) (lf 3457383) (lf 112156629172300)) (node (lf 3825541157) (lf 62129454243881) (lf 8926314550) (lf 1080983764853325914)) (node (lf 33538661720085) (lf 132506789224625) (lf 810743598894448686) (lf 972858889278554132)))) (node (node (node (node (lf 1597603) (lf 140752253534230) (lf 1597603) (lf 1597603)) (lf 11585104750433446281242) (lf 17248887001) (lf 95664357507118)) (node (node (lf 9731956877) (lf 120959567183932) (lf 9731956877) (lf 9731956877)) (lf 14698520779) (lf 3473719) (lf 131948912361526)) (node (lf 14832279693) (lf 53332287332377) (lf 3219847) (lf 9298185946023162839116)) (node (lf 12550758563) (lf 1958059) (lf 9060401236) (lf 1135039055815114854))) (node (node (node (lf 1237127) (lf 140748226265120) (lf 1237127) (lf 1237127)) (lf 4094107697) (lf 17181941980) (lf 918833285667848244)) (node (node (lf 1220629) (lf 120960776126552) (lf 1220629) (lf 1220629)) (lf 130306155323589) (lf 3424597) (lf 1026922976333430842)) (node (lf 11208532131) (lf 139103053766861) (lf 9060728837) (lf 119855223881812)) (node (lf 97318524510351) (lf 1941733) (lf 9060728918) (lf 990874390923231246))) (node (node (node (lf 1384601) (lf 140748628918310) (lf 1384601) (lf 1384601)) (lf 125907840311491) (lf 3211529) (lf 98964503003188)) (node (lf 1677910037) (lf 14966907023) (lf 3375457) (lf 102261427273786)) (node (lf 56628540203047) (lf 107598678076771388835266596) (lf 918833288956182580) (lf 1135026961187029078)) (node (lf 11879702697) (lf 62129454063665) (lf 138547391594598) (lf 1153030365788028942))) (node (node (node (lf 1207006482650996740) (lf 1153049059767681072) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 5973352521) (lf 3162391) (lf 131948912214070)) (node (lf 14563942553) (lf 16174948553) (lf 3457387) (lf 1135019264605585484)) (node (lf 11342766245) (lf 15638241481) (lf 8926511158) (lf 1026940570264436826)) (node (lf 12349513892) (lf 958547) (lf 837765193974366254) (lf 7305604289999667413014)))) (node (node (node (node (lf 303109) (lf 8560009910810986151962) (lf 303109) (lf 303109)) (lf 105015911211163) (lf 1024123) (lf 1026916381008625710)) (node (node (lf 10805715085) (lf 140751447654460) (lf 10805715085) (lf 10805715085)) (lf 1663115) (lf 3506491) (lf 138546921832502)) (node (lf 2214813711) (lf 12691792317210304249880) (lf 3441021) (lf 112158642585676)) (node (lf 15906250893) (lf 7584194661) (lf 9060483156) (lf 855768600991186956))) (node (node (node (lf 598057) (lf 122060555943968) (lf 598057) (lf 598057)) (lf 175925887434800) (lf 25636626554) (lf 8855355988668131672116)) (node (node (lf 12147925139) (lf 140753059168360) (lf 12147925139) (lf 12147925139)) (lf 8707854109071898132676) (lf 3424599) (lf 102263037788218)) (node (lf 1351717) (lf 138553297944780) (lf 95666437783598) (lf 138546787385428)) (node (lf 131404458762415) (lf 1957999) (lf 119855828156506) (lf 1153006176531857422))) (node (node (node (lf 1006739467) (lf 104465416290352) (lf 1006739467) (lf 1006739467)) (lf 1026932878448541828) (lf 3326217) (lf 918836583665713206)) (node (lf 2214797333) (lf 1071978771065159822) (lf 3490145) (lf 9298185936127558189114)) (node (lf 92370185240710) (lf 129757943210148) (lf 1026919680013271092) (lf 8456503382)) (node (lf 1080961229026295952) (lf 13577312605488242360368) (lf 1135039056553410672) (lf 675621311992741908))) (node (node (node (lf 3154255887) (lf 140749836877880) (lf 3154255887) (lf 3154255887)) (lf 14564270279) (lf 3195173) (lf 138546787303478)) (node (lf 12550627475) (lf 6107603027) (lf 3408241) (lf 1026932871938097228)) (node (lf 11879653541) (lf 909411) (lf 1135009369739460666) (lf 1080983765792981082)) (node (lf 1396146674501828646) (lf 679987) (lf 918829987132964910) (lf 7305631311597431685142))))) (node (node (node (node (node (lf 1204357) (lf 104463671459862) (lf 1204357) (lf 1204357)) (lf 12416622761) (lf 7852564565) (lf 95663283666990)) (node (node (lf 1140973581) (lf 114361960628284) (lf 1140973581) (lf 1140973581)) (lf 14564335817) (lf 3440943) (lf 119855223881782)) (node (lf 10805797005) (lf 12544308436063486623812) (lf 3424627) (lf 981896875395989580)) (node (lf 3959808043) (lf 811051) (lf 112159246516300) (lf 8456552544))) (node (node (node (lf 1613957) (lf 882809990904578074) (lf 1613957) (lf 1613957)) (lf 8389107771) (lf 1711436586065756268) (lf 837768492375031860)) (node (node (lf 14027202705) (lf 17181671484) (lf 14027202705) (lf 14027202705)) (lf 12249124497688531386436) (lf 3547567) (lf 8412634134196832010298)) (node (lf 1318945) (lf 12765696388194831515674) (lf 3383707) (lf 125351037157460)) (node (lf 129753781928076) (lf 8389501005) (lf 138547391594580) (lf 104463000371212))) (node (node (node (lf 1646727) (lf 7674674287159932289060) (lf 1646727) (lf 1646727)) (lf 4765294659) (lf 3162371) (lf 1135006070466052148)) (node (node (lf 3691175955) (lf 140752254074968) (lf 3691175955) (lf 3691175955)) (lf 14966989003) (lf 3359067) (lf 102263037804602)) (node (lf 12148056227) (lf 193520556703776) (lf 1135002772535476270) (lf 8456552532)) (node (lf 8781505959783715651750) (lf 7449927727) (lf 138547525812320) (lf 1153009475066789902))) (node (node (node (lf 9597722763) (lf 1153029268558086192) (lf 9597722763) (lf 9597722763)) (lf 12027664485213765386246) (lf 3326221) (lf 981896874993221686)) (node (lf 10268893333) (lf 53331750395921) (lf 3506533) (lf 1135009369135480890)) (node (lf 3825541159) (lf 1908841) (lf 112159246352438) (lf 131949851967574)) (node (lf 33538930286629) (lf 141303419347121) (lf 7527082325669036064814) (lf 7231952420594004721684)))) (node (node (node (node (lf 1204363) (lf 140750240268310) (lf 1204363) (lf 1204363)) (lf 33539064487963) (lf 2105529) (lf 9298140893534214635566)) (node (node (lf 5435957261) (lf 127556100358204) (lf 5435957261) (lf 5435957261)) (lf 6107521091) (lf 3359031) (lf 1080989262411497526)) (node (lf 14832328845) (lf 1540279456911474710) (lf 3252619) (lf 1080976068271931468)) (node (lf 1532075) (lf 1941707) (lf 1135019265344110668) (lf 1135032458745266276))) (node (node (node (lf 319495) (lf 1153022670414479392) (lf 319495) (lf 319495)) (lf 1564858) (lf 14020088513050675347516) (lf 8855274923874838855732)) (node (node (lf 1812127763) (lf 140750777466950) (lf 1812127763) (lf 1812127763)) (lf 12249124497688531337228) (lf 3457357) (lf 102260353433658)) (node (lf 10805772432) (lf 122060556427466) (lf 3506559) (lf 1026940568519524436)) (node (lf 11142328842871013457958) (lf 1974509) (lf 9060483158) (lf 1044956069225103372))) (node (node (node (lf 1646725) (lf 1153018272770555942) (lf 1646725) (lf 1646725)) (lf 55531042086981) (lf 3547567) (lf 9298140896832749518900)) (node (lf 83573018345606) (lf 16040845521) (lf 3490139) (lf 9298140900131284402234)) (node (lf 1368103) (lf 57731139018789) (lf 98964972421172) (lf 119853210615894)) (node (lf 1450033) (lf 1958063) (lf 1135032459349426276) (lf 140747018305550))) (node (node (node (lf 1155085) (lf 122060556075056) (lf 1155085) (lf 1155085)) (lf 5973286983) (lf 3227925) (lf 119852807913526)) (node (lf 10805780629) (lf 12396716465226405969936) (lf 3309929) (lf 1026932871938080844)) (node (lf 7046766629) (lf 62129454227529) (lf 131950455947318) (lf 1135026961187078234)) (node (lf 93091568025198314593337380) (lf 141303419117745) (lf 1026916379263418414) (lf 140747420958740)))) (node (node (node (node (lf 7158066364012550996100) (lf 6125039693076896153626) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11585104750433446215706) (lf 17248886969) (lf 1135002771931267118)) (node (node (lf 10805715087) (lf 140750776483900) (lf 10805715087) (lf 10805715087)) (lf 13758980235) (lf 3359035) (lf 138546787434550)) (node (lf 87971266199692) (lf 103971162662587912732344344) (lf 3375485) (lf 1026932873683042380)) (node (lf 11879669925) (lf 1663147) (lf 6443139077) (lf 131949851967590))) (node (node (node (lf 1368199) (lf 120959031050272) (lf 1368199) (lf 1368199)) (lf 4094107681) (lf 16980476124) (lf 918833285802065972)) (node (node (lf 46732801155093) (lf 140751985426520) (lf 46732801155093) (lf 46732801155093)) (lf 114912724033677) (lf 3473749) (lf 102261427175482)) (node (lf 11476967587) (lf 14832853197) (lf 95666571755566) (lf 125351037239380)) (node (lf 105015240155303) (lf 16980484301) (lf 119855827910746) (lf 1153003977508569102))) (node (node (node (lf 1646745) (lf 140750240399398) (lf 1646745) (lf 1646745)) (lf 918844288368394372) (lf 3227913) (lf 1026919679543509044)) (node (lf 2214797335) (lf 16040845455) (lf 3408225) (lf 1135009369001033786)) (node (lf 88859811084653856798556166) (lf 130307766132933) (lf 918833285130780679) (lf 119855223881814)) (node (lf 11879702673) (lf 13577312605488510992464) (lf 138547525812326) (lf 990906276760911886))) (node (node (node (lf 1187981) (lf 104465953161272) (lf 1187981) (lf 1187981)) (lf 7047159881) (lf 3490079) (lf 138546787287094)) (node (lf 14564139161) (lf 16174948497) (lf 3506539) (lf 112158642438220)) (node (lf 11879653543) (lf 909421) (lf 102263641866298) (lf 1080983764853375066)) (node (lf 12349513876) (lf 958515) (lf 837765194645454894) (lf 990876590483390486)))) (node (node (node (node (lf 565253) (lf 1153009475872096282) (lf 565253) (lf 565253)) (lf 12752216234) (lf 1040507) (lf 1135002771931316270)) (node (node (lf 11879456909) (lf 120960775290940) (lf 11879456909) (lf 11879456909)) (lf 14698504387) (lf 3522875) (lf 918836584202731578)) (node (lf 2214780943) (lf 14564262040) (lf 3473789) (lf 1080976069211586636)) (node (lf 96768433094796) (lf 8389533805) (lf 125353251864660) (lf 999887087601975308))) (node (node (node (lf 79791760605869320014184452) (lf 140752253616160) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 175925887434784) (lf 210015244730478) (lf 9298077846437966217268)) (node (node (lf 12147957909) (lf 140752253911108) (lf 12147957909) (lf 12147957909)) (lf 8707800064226900869260) (lf 3211609) (lf 102261024538682)) (node (lf 10773132748219717271556) (lf 1827034) (lf 95666572099630) (lf 8456503380)) (node (lf 131403519221903) (lf 7584211047) (lf 125353251864672) (lf 6125039686479826386958))) (node (node (node (lf 1812045835) (lf 120958090706992) (lf 1812045835) (lf 1812045835)) (lf 1026932878649892996) (lf 3178765) (lf 1026922976333217846)) (node (lf 3825410069) (lf 1071978771065127054) (lf 3514795) (lf 1026922978078392378)) (node (lf 95668787273862) (lf 129757741613220) (lf 98965107032116) (lf 1135032458745249878)) (node (lf 3691421747) (lf 13577312604388730732592) (lf 131950456062064) (lf 1153003977911222292))) (node (node (node (lf 3154239499) (lf 972881985465417784) (lf 3154239499) (lf 3154239499)) (lf 15638012103) (lf 3260709) (lf 8456421430)) (node (lf 12550627467) (lf 6107619411) (lf 3441009) (lf 112157031841868)) (node (lf 12416524453) (lf 1007727) (lf 102263507894330) (lf 1135026961321525338)) (node (lf 1396146674501828630) (lf 13651140117477859147826) (lf 918829987267182638) (lf 990879889018322966))))))
set_option maxRecDepth 524288 in
private def p14327 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12a628884b48943128425444c589421312255c4a10955062626981888993134c27742f18a260bc2240c51309010ffe28683fe8907142c1ff445d8a120ffa1c5c4f70715116e279838a8313120c0c4403f88ba00fa22ac45b007d114e22a803e8893114c01f40038892000a156c24f074a101c156806f034e04f41aa449f893e129c29888ec87fb03ec10a83fd083e085c1c4838311da14a428d84c9064d084e21182128437108c10d42158846085210cc4230431109e20e8426885b1074216432588420c92190c42106410c8e2108322864f1084193435386920d4a1aac34906a91ffe17987fe92670eb44be41cb877624ca0bbc18b0395056e0bb815a924b00d4492427f82f609fa0acc03702b1057601b815c84d700e4135415f806e057a069c03501a5034601a80d0810700cc04140c180460302067c035019d0536012814c84b3009c12c4257804e095a12ec02704b9096e013825a84bf009c12f44e5875213920d1c3af0345111e1d18401123d0bc6223800280db09b4178406b810601ac0368398930320d444e83411141258e070801f12c5225641a887d04762182429c89506c2214a4bfc3c506c911061e384409037063c08381a48fff0f2c14882dc8f87206c3ff81210f8525f61e582f307e525ee46884e092970d2c1e3897a8a33252c28c497b82aa0d9247bc41d11ed10be20083a3083a10ba4bcc401074610a620e842892ef212c3f781eb10f925d6011802503f1153e011802503f2153a4b9c18711e110ae20e842a91b7061c46d497185fe0c8a47bc4290a4b23dc292423d8a46113c11e491d883a24742144963860a258a4b7c021004a069a4b6c423030e084a0d1c021004a07640c581a292d7077c10281fc92d3009c010896785e60a4415f495f92be00fa4b2c03f12be01d24abc2c90731240648082a689cb0dcc1ad447d8a06139222bc50f08ae00fa178c2f112ae00fa09fc03f08fa04fa271c4e30a22147223ac51308e9141628d850507fd116622c803e92c7258c05d8515897e11b628a846c92c709cc18e4961807e01c44afc46108a925760ff852b0927144424945078a22141c1ff44698a2611a21b1c22f038d09861e282db04c2110448c836288c31454230407780ee06922dfc5bf0b82016a4adc03f028211f623e845492b31264248445988b202ec27c847083730c7401f81b90985255e4ab8456898313044abc50f096517462e885d300b5234e469823c839707641e681ca92ab235c2018379084d1e5e24f84a709a110f6211843c898f1e5c2634953814604ba25ec51109792546253849e89db140c27645258a4a23b2482c8cf0a2d23c6211890491ab108c07d88d5042a0e24478494f85fe0c824a6c42301f60c92228c4c70252114426a83469297146c26b4949819608024a3c4dd125925161b483d892870bcc16d4941927a088a49fc1b9007d24f61cb833089eb13d41c5493b875e0a7614d829c9273107421e444b8896146248ac421051a0e9c48a493783260e6249ac4dd11d924c61dd89309267063c498c079034924be29384c6925b1084192892b870223b2494c129068d249e1e588fa89bb1074292852908a2112c28b84c9124d113622684dc924f0c94191837907ea109a492c0b301a50c3e188830e924701ec16e4921879223b214ec3cb07310a6614e8299002d247e20f8427123b243421dc41f078a10ea48bc291122d133e22684ce852f146c2644293852e0a4c00b491b91da1e563ca84c8923313ac29544af8a0612ba27dc8d109f5245e1dd88fa922b14a422584c90a4a114428b842707ea0c82489c3c111d924461d8835c921f0ed447d490d91ee1492485c23503f9121e24384eb8a2213aa484c187035d13c6278838a920f01e40d3490583c6084a481c321055624062638527095923fe0c381d3035d23f626388f78a4e145a244c503091106e627c845882b700dc0dc815a836f00dc0bb81b702b109fe13f88f691f7063c1cc48f7806e23da47cc295073123de0ae801504d511f628a847c91e705d447948f581e604ba479c037026a0572217c517085d125e20e8497093a11442268517099e0c8c19283f506f210ba478c3fd064d23be1d8843291db107c22048eb8512016a46fc051063d0c3617d83110619233e2938496910f107c0f1821b11c210ea442c8dd06851e5e29384d48f2b112c2944777910a1e9c15288868e87081411f471980de04f40d346e1877210ca252c311068510fe21f84cf089a237a21fc797094a1ddc21f8795083e1c6437084368e33233c3a146e18f2e12943bb843f0f2a107c1c883b70e320a3419280f901f6088c37044a5887e23343ca444f889e129246fc52f11c61e5a46ec8d109a91d0e19c833b0eee1c6414683208247032c091443f883e10fc37088df08a2145c46e84030e8523a6216837b04252376113842a887f107c21f851708a2237221fc41f11ce03e421f83f5087a14a4080844b0eee132419148e7831e088a21fc41f01f2109c1bb8379087e14a4080844b0eee132419248e5831e087a471c41f0879236610a83f711b1238629484998a36126246fc41f11bb149421e48db83c2084a46cc21706f610a221cc41f098e1324228844b0a2e14a42138377087113c628d84f091af108417e832091ab108407d821691a7128c468c5270a49233e17e8742919b0ce4465c3b9086d) (q (ReplayFast.packedGroup 6 0x52c25d8a1d0322063400b80bd03f1294622186e0949f0ddc1bd89f0949b0dcc22444918a0a12440fe40af861602bc0664a4b805a036c22b4a4980b2014c1e78a4787960772522c3cf05b527ae14289ea9487039422b4a41875e0fc2039c46100e523ae1c68395034106060c088ea92b30f2c14883ad073108060f1820112b2084a3ffc3ad05221ffc51fc1b5147b02640354a3b83a60f620d8c3c303610ec61d88436947314a424c89a488f7147c23e835488ef0e7423d412391c6048c23b852e946f061c44340eb81d6033a51ac461145101ce02e808700e5130e49f84c3063528ce255803e856f0a0415b825684fb09f407a831e9463118c03982a304ad257e02f808f12be28920cfc19f072206a2517c115034928b6124827904ad28ae141831e944b023c5124a2980be01ca133c26d04cd060e0c1805a801703d404b812e801302c40674007800e002c02d4005800a002402d425984960962076c28701da0c7a4fbc28513ed116600d8458944f006c070827508b128961528072939703b44e54067879e019a279c22509e5234e10288d311d906fe477833c836b06d40df8398944703b40674515802a053218bc0bb0a2a0c5a46fc05311bd23ae05388ea94430a940478074943f07a406f80b88fab0254033413f80be01c2098c131027d1f2604c81bb03b9085626889510429004601680110f6d09fe1da835a84d7092412d401180621f5400880ed04fa033c009826a802300bc3e480310faa09fc00880eb08350046067827f0022106c0bcc17902b906560ca821e943b0ecc12a835e94370eec0d3409f813e029c15f4a1985fe0c9a273c24f09cd0eae1d5843288730bfc21c414182de050250bc0eb01a128561da81a4942723b41c18212942311f426644e786a20a9c25884e6941f0a1412c4a0d849a0a9a505c0fb13a9136625e84d9068528261e083a105ca0f5a503c367039e0f62501c13502b126c60a583b50341256e07a84a1814a04ba240c0bd03ed11ee1b4835088cf1014114842888930ed44d844278806109a1b7c29106af0f3c50142df871a0e4c15f42d9832a088a15ac357056a09620abc2d905bd0506017801d0262256c0ab848108f611241b7814084a30944250846693a7029c17c405580aa274a502c0f5025d266e19b899a94070eec4814a0180ae04ba4ffc4a3047d256e00e836b06d2256a4fec0a303ba015409749fb80b207724fcc39f080a08ac21444ed871e0e5c0d040d982da007401680d9127d0b0e1dd82c288bb13b422e49f786b2096a4fac0ad0175020602e808093e7118403943fb87f627c647689ef91c2084a4f6c17d029907be0ef820503dd27ae1ac825e93d30f2447b49e7830e06c2033c0670105143613c850c848704a412149e5867e0cac47349e3825226624f0c12913bf23b446ec8dd068d27761a2876786221d9a253c1930445062607480d080070624001430f8622129c18749db8326087a4ecc311068926f61d289bc93af119423849d583c2089410a49d380a207724e7c93f139d274606581fe939f130c18c49cd874e10b24e5c0b3019d129e1a284a709a90886119822083ff08140ef81fe89ef03ec27b49c98252048a27bc22709ed271e07d89be938b08a4279407b80f606c24e1c403085527060c581a4843303ec10c49bf85fa0c8a4dec24f06a926ee0a581f88e8708ac3a149b985320e624dbc427121b243447149b587660d6a4d9c385064126c60a5835c935f24644a549ad8696141a4d5c405085525260f189489353032c187c2fb061d269e1cb81a4934b078c10a415f82f2057a4d1c389064d268602882f8933f052c4cec3b506bd23f620188d911fa142a4a0c1011281266e14a82c093330c444cbc8e311ba0d124cac403062210ac28c834493270a44160499187461004213498f876e263619d84369317051c0d0492b85fa24aa4bfc403062225fc1a242c1877601e4160443988720c841bc8381131314942134987899e261629788e293071024283492b880613e421c83210a5224aa4bfc4d709aa112c468842712fb0ddc4764695874a0c4420382fb049e0c1c15384af096d1a2614b83208cf7100c46c46758cea1a54344867b06221a6c21d852f089a14424b8c3b106b5143e127850e80d301a404149658202239a178c3a505e1143e287850a92ab14a44a7c2970a1513e614b844b09f1241e127831105f6101c183490383160e62474c18b11b70ed41cc48d9874e109a293c3a70a3623f42134431876e0cec218451b85fe144e14683208a2304a41a2450f860e12a426542f1849e0d4203ec07d05e10b661c982d88a1b092413544e989e213a2178c2f10891142e14688d684c3107c130406d806201b2284c01912c9140e21089028a031074474406b806601aa27cc41d12a913de20e88d889eb0d2c4bf4441883e1102279c42311b513be20f897089bf10844a744bb8776241a10bc423042d0d461a483508173006c05c4143803a050a0a0c01d0281094600f825080e300640384073803201ca03ac01900e9033601680cc810300ac0404157805e055a0a2c01d028902ee00d80ba84d300c413442678062099a1b2c34b06c9129e29384ba891f149c247447f89f211fa232c4f908c911be287846e88f3129c23c44b989be12e2258c4df096111de26f847689a7140c27a44b58a061402246c5110919) (ReplayFast.packedGroup 6 0x15641158978956f243411e45db851a1a220d1c1a31562176a55ac1a30b9915d61cf842c842b0854191423d956225d42b185e1009601240128027009a013c11e899d0ba108f62ba822b00420094102823d039e067a1d9c28b14650d7e1d9835e95670ed41af4a8383c208a45414ab183160ee44b74a2982522652273c3a509cd0c9e0f18326837706ec04149d793ae28a2038c09900e12abe0568458948709bc521430985f60c2248ec3a30802247218fc287063d02c60588a22955b118409f4aab81d204ba038c1bb00d1017602e80709553023c229402f805e05a42294001800201c20e6c22f039911ee1d1840108f62642261c30b0985260e20389829537089437349ef8456089c319498387462a6a11ec23d12f120fe113842c8fb71f6c40a811f107d250e0238043063d24661e5803900660a444a141b5836a01aa484c23911211d0e485890884d304a43a1403f84d200fa1c1c3c913dd0c9e17f83271346086c294838311d913d621d891909e90806065820084f30bec13c42af85fa260a154c2af06f20aa2271c67b09c626f24acc40112b127be47b88ed07ee27ba553c80b023e1f3a496c92f11a224b2552c98706492a8e17283a114cd2a8609e8aa0826300bc0984aa1839e23aa54fc2f109c619ea183c2fb060d2a7617e824f06110c1e188830692030e74127828d0a160b944804519889a24a2252c51909492a6e17884e308512a661b48a8c93b3089c4f44997844e0ff2199c29b066513de29084f68dc70e7c21346d58252276235bc6b70da91b0e09489968d6f04a435b86e306221b0a371c34509aa234447186e29423142c50889bc922b24544714a9791a2238a03bc3af00ed060e1448182952b0f04344450583be10242824a4791da13e4294413182c604c251ec099148e28f2182c86d0fca0c1443344e989d2252a406ca910672203224dc4b5093526c60c581d913612a4e14684d2937b101c4de4967875a259a178c40705e12a46080822288b726b422d4a8f85fa0bec3ab4a8d877e0f5a545c079033d2a26126836712e129060ec8a409347126414b89a2950f0f2c16d4a8587f2144a509c2e507420f6a4dcc3c107ad12ae1e589b884d312ac1344a078892281c4d848e186920e9421183c9030e134a21ec1e308460bf421e449d81961d521fec3fd11c2238a193c9510a62127426782ff11da0e04193436383160d8a0cdc1e31425065e0cb819b073111761a5845d129528de1e48a36942b063c50a4a83949e23da519c3cf120524ce1e58932893f0f0424f4969875a25a2133ca3304cd140e1e085029503062c4d849a39346086a21ec43d136614ac1be850689df246c27749b3884223b429589b30a510cd61db833493e30f240c389f094ff141c53ec4cb064129ee1ca81a485430ebc0d24295866e0a5214fc397053e0a844b7801692ab25544714a799236142a53bc2fd14eb03ec539c987064529c652f865493f727ec316822b0dad1fce3f988c7060a22fa19ac335086d26ce283829713650fc61e582f307e109e620f82789427293c4ac43ff930e13ba13cc27907fe141c4a8852b142509e61c382788f2b1e544df49fb844e08943294937879a24da4a2c8a111260c143f7493d879a2512499c7ff1265014e02989fa901b040449e47978f2e26fa3e8c7d1101a047c41b4a6f83b229b60c5893094d70bcc4c94147831e23ec25d8147073529a6140825e891f123c25149c7831612ea288c9c70a21240e1dc8902938f135c14b89c6931b074c4c644db896a136a533c1d307860f6a1afc027004a0d7a0bdc2fd02f5299608084a694c70f34119421f8466087a52cc23311c9279e11384030856145c467892f044e235210bc1d30786085c52c89e694c30a34155401f8036007c1844a5f81f6286c4eac79713a90f4e127840706920a341d0847d095e134c17883d3054d2976150829f002e12e60a381f4842f061c10b44838972120a52dc11b047d296608e8240890f0f3c14d839886cb06bc243836494af0d9c224413b831a04ea4cfc0250042067a12bc99f08920a1412b49f393e6114a52ac239106d23e61d688f894a7042c0d340eb828e069a059c0b301d528ee34c81d30be1280e203824f1406286e17e8a1a855b11f425782ac94370a341934a0394220d524f6c0eb019e271605f81f6931b0f0c1ec424b8496095a0e3c3cf038d1a2647682ff0d1214a224ac3af07e507f60c381e302aa07f40d784890929262e0c6898a931320d4412811d0f9d0b0e46888cf11da0e0c4784295852a01e4161413b828e04ea4acc2270852145c46788f1070623da4a2c18b075e0e62493c1d312890ad61e38369056924161d7829b124d16661dd8a1b13da0692287c467120a2712130c34b04c1140e1cf8988893f0e7c47b43fb851a140a15ac39f147509e61be83fa82f7101c28740af81b602ba0aec0dd0175039e14482b48013039c004409582f60572040c0870101019e04a806682eb05d4501401180560042135c27904d50fae24f88f087370a4c07e822283530e6c0d4873b07420e7c376898d0e7906a60d486b3031e294439e83a712b21bb218bc0e1062d06a60d4864514a61cfa0d4c5990e7a232c2cc873d073610cc19d86ed074a1cdc224814b07d606a408a81f88b3316742cc83a3074e1cdc0c886ec94a707841128a4e943b2544291842a8323))) (q (q (ReplayFast.packedGroup 6 0x1fac0f5884883cf14cc0f481e70fc514f606e8aae8a67211c3f481ed10f1149e07f80168a1f025c5554505905a1f2c08f88048a0320b408d880487bf20b4430823710b50f7640f87c70242200a1bbc3df06ee0f72278c1cf112a08e411a882e819b02ac06644e5838a05d2050c0a105f112b607a8a2a84e30a8c19e425184e2257a123c271048e094223fc2fd14e50c9e46187b1054a22fa149c7cb10420484402425985020be20cbc3a1096a12bc1538a8907ad051607d8326816f03cc05280b6828726bc490403b88420b9414683db09fa0a5c54284f080030544238846508fe05140a1803b0001020e007808282b704d40ad8037050a0d640cb829304b112ae4a680fb13a9120e18884668187030c3e1811b023e1eea23bc82710520a943ce421981f61e5c10c430985f6120c1844467910a244a220c3c114f110fe20384090cad070e0e18956883f0de41fa832087ef0784112821287a728e448943bd8d3619b4172868c87630e8417283de8753089c0f182c3149e145c41f42798812078413c405780ae26821d2c6ad0dbe1004293439b8ede144c38843938156287a114c087027d032611480c886fb0e041be8a7e84a328941528250870b2614267841f05fa0c841c0838511da1414294438785120be21aec8e7031e26ec1da814b14a50d4e2108a9286a3214c45243358f5a1e841b087ae8607089c476852909320b6e225842b07ee1402160c4ad125e142a00fc2fd003d0afe11582270c49008601084aa828f00840a342bd80422972157c021073506460108190830300840c0429980420a62149c0210525005e010801680b7008402d41318062290a00ec01d02610a7e1d1895884cf101c54e4265874a280a0a8c0d502a102b60568a1e837702640dd426387961ffa0d1c38f053d054e21083d282a302ac05c40c9889612640f0846706f6084a03fc389070e108417e82af14f901f6019803902ae0afc03f833f05360b6c52283cb00fa17142a285b1087e110429585290952112c06484370bb9032606484030b49032646c858d057a093418385a480fb01fc01c803302ae0cfc14d82db077a0e5452282bf00860104022804700fa032429f85c3088214b423e84b502a2171c1cf81530b7e0da41a98aa107b1054e1cf81530aee143c503855a82a31104296847d02a20ec42e0415186d211dc12682bd0b0e0bc42ce40c9807200cc0ab833f133600cc01c82bf00fe055c19f807d019210ec294844b034614bc2268151086e163a0d1c6e311b2068a0a9c1010661032603f89130a52112c06481530bad032603f80390066055c19f829b122614b425a8a450a822a8c064858880fb01fc01c8033057e01f448985290896054c21b85d682a71b8c2d0407d807200cc15f807d086e171c201859c80fb01fc489852f089a01f40a981510b09054e03f89130a52112c06485b30dc6165203ec0390066055c03f833f053629144c989130a5e1134294844b00fa1b8c2c1815185ca099a03ec07d1196152203ec8cb0b1e14cc172807c819300e40198157066a0cfa062c11d0f6901fe03f859306060e4c160407f860617641e585df079e153429a85c905ca16d403ec039006e00a401980351022216446087d7018a03240a9815104c6099403f807c860700cc01c82bf05b60a4414d85930b7a10dc2f188fd0b550afe1c6838f05b5099e019803510221f5c08f83468347266c2c1418380860104097414d83461b8a09bc09711e902de0108182809f00c418a831104cd013609488dd1225012e045808d0f3101260cf81a5026e0532013c3a906e60d72010c9750041008e1cb82be80430c0c01185630a7a008c2f08027004600842d4804912ce1642024c22b004601340258049009e009c27285d1074602dc2a584050852145c46784f30afe23f448285ba847b0a344a64023816e0124026802306a107f61ce83c9124e13ec21d402583c227c2011c23d14a2267c1d781cf12de008c0c7857a804729442a183c9047a008c01285470ac207cc2b8820303fa17522a3c54303c208944f84543847a02dc2a3853d94a20c0a11ec23d07a20c0a29cc22707050c0e05b8538847b0c0c011802503f2150c1d3823d0a7a153c4ec83af0aaa25bc0c7822b0aa1155611e854f0a7a150c1d389e88a4b149428b454f880a156229ec23d016e14f22a1c23d060625a42c04383830e0e0a181c5a3047b08f4181802709ca15ac2b6891d0456153a292c8d1124108f605b85430792149433d899104790c0e05b83030a730124026835183ba267a181c303080602dc0a08539031e0ebc4b74303924214a4225867b060625a44ba855486072484295849307920d441d1830306bf05544b54351880608ac47b4303804e13942e5423d8b9a0d7c2c5420b8a5a12d44dc40b792ea02da0d1c517033723444894141844e066a05bc5cf0aba012c026820b034627e4296852b0a5211f425a8493133a169c11e839d0782167c2038349083e06ac0108025004e08144b585050fc20c0c05b884506a21e940a081ed011a234a3f0c39d0046009401387e10fce0d3c1ec81cf133d27e6489823c933b2ac42b845cf8b3e157420383a3136e08f21ecc3c107b1169e55885608abb169c559855c8b4f2acc55a85a71562173a2d3c23d078214944fc459f8b4e0094013899d0b3d2ade20088d88b4f2adc55889750b4e) (ReplayFast.packedGroup 6 0x81416183d30a8e128c52d411981f60bf44d1402582320a244898529052e00940c78a9111ce03e438389bf0dd904661478025101a10f414489130a5a122408c80f9067e278c253804d0bfa0b8c0e981b104410a3e012880d087a278c3754025804a0a2621e803f14a2278c387403f94a21bca012c56d004a00fc1b3828908921bbc1b486f0851310f414488cd07821c1c07d84ee8513278c21e403f887a15b401289130a520a5c37088cd007e0a2437583b309bd0a26294829705f6278c383812b87660c8201fc9130a5a12d41e0803f131a0de41ce86890e121bac383844913320c441168417082a0a2201fc5fd0ae21802012c43d004a294431e89130a5a14a425a8297007e233431c84df06f20a2c4c68a330bcd00fe012843d14a218f44898529052e14ac25e852d09120f042a98557119a18d431c863b09be0a3c4cc812b09060c341c4828b07aa28cc2f381af02d20d8401f457185f629d2012c43d044a009413c85fd119a294437586f307820ecc344456d887a1a9409489990d3d15ae07c847e8a8b1014115890d0855146e0648544887b10f4382851b0e061ba446686f905fa11fc53a856a8a371c142b686f914ca1a841138a970a2e146a2b6c705132e238c26e856b8d42158e07c88e6887b1c142ff89210a520a5c21e86a10ac61c0c4b288e70df203e44a345638df61c1421e86a10bfe2484297844d0a5a12240948a51101a1c0437c833f03a61ba423f834701f20b8c0d88222887b10f4332451b93861ba221ec6e907521c0c21e8637070a146a21ec3a90e0610f428dc8cd0df110f61d4870314a21c044898529052e10f417e840706421bf4145820b089217fc1b381430dfd08060c3815504010e2e1c584cf0a35136e11584da88b7002450b81f6872f0ebc47d417787da24f41648176872b0d2c22d41b1830a0e541cb892303611586113822b0c5d15764c1877487170d2c1e3838a89d30d2c0c384e886ff23941b7823285d70f34520421b83c6086a158c3c311fd092e158824a807f0bac01f404f84da013a01dc3a100750df61be89b284a3006c128437d86fe0df22acc0e909411556094873a8aa3011c02082f887e70b4c1e582d1147e0fca14ec29d067d153641888070236208a28ac7cd100e048441144c187aa22aa176c27505da130428a454b84aa0b7a2a3c95d11d9145613a831a8a0f063c1dc8103071a0e6227fc0e10fb901261dd804883d30b940f48346892b1b4424a868685c300cc01c82e089a728cc0ca829889230d2c0ef8155040a124224dc49b14cd12564b986108803100c20086b487e313fc4c643ef83c6141a1f6c3cd03b212521d2c2c3040a27fa02bc05709410a0600d80190f35092e140824a814b029447a439b886e11121c3c0a707da0e1a1a8c6470622192a1a0c90910c90bfe1f78444847322a411c88728513222411b887e81430a24050405984be097402c851484170f3c47440638416244a030c06300c2134a08cc3c109dd02ce46580b312820464222822f1171070645482cb112d046605989410232070436c86d7127214a422589910da629344fd89ab0c59070605981c1023202cc113878d053624f419880f907e1083e1048546823302cc4a080b3023207060e0888a823302cc08c88b9038308c40afc18b12750466059829b127a08c452a8837116a218c1a083ef116102ce2a58119067e23940c78223107a08e411b886f110601c4059811e8233057c08c86cf0d8a1b9c1f2844514d61aac0bdc9870a3504661cd815f0a9604643aa873306220cfc462411987ca111408c87690e522554535870282330f9422282250232196c526874d0f260c440bd8a6b0e41046617f8225130a29cc26780f9041e137c28d8119070226cc0e080790c7d070603c86f5080e293438a415f873615341d2889f1066229c1a084451146226c16583e907de0b1c42f83e10d6e08ec1a8888b10f607040af43a58a9a08ac1f28445074a1b443158a4d0a9e1b2a21cc3a3136d0e962a683e5088a08ac21c86c70c66293453583a4887308ac21c8629149a1b042a7c90d132110e61158439125610042a78a4d0d69153e49586268a9b089c2a5439b8736152e19f88a287370f94222839b0db21b5c364892b0d650e6e113875b0ede1e3417f88e30a5229ac14b839a87cb0cfc46443e187c20f941cc42e187960b82216c0330072055a10ac1e10429107e216841f08550fc636b8617146e1a2a1d6c3ad07e1151e103805a8a8b14a447141b3836606f41cc411f907a204c08f87d88a871f4c4078121105514fe29f87c10ffa048440c453f8a7e1ee408f87f48a7f047408d87b2842b03ec10a428382be0a0a066c0d5019914ce2028a82828f0eec0a342af872e0aba280c6b706d21b7227dc08f13ad075e48984fb07b107560eb81d500b50a0e0ba81f484ff0a0c13f41c3838601aa278c08d011e21aa10ac2fd04290ba65538834807f0ba401f41a5877606921efc7c5103a048440043dd89e20f7a0dac2d303690e4608e87d2871f0f741c787bd023e1fe21c7c11d02361eda062c5011041030e1c780c3018a1f0a011c3910045136e11386268507236c141824a871f030c3fb4159802a05620cec8df140906660cc819d07310e361c789a682070e3453d400786920d2c3c84005800e001408141eb8c7e0b9432941e989b60f6a0f3c1e70a66)) (q (ReplayFast.packedGroup 6 0x11c061807d059e0b1c3ed839907c201d41db8444805303e401980350306047c014800d00fa0b8c01c83ff11c614bc28c85b6809729442a84039801a01f417185ad125a135449485ae805301f419b832d05c21542006c13300fa003422181c90bc5003603e85d90b92010402382f9001a263c2f1400d8bbe0efc03e82e3073e077400685d302d22a62006c39f083a0a8c1df834b0a6a01f41718039006e00a40068033136a16ac15b82b30dc60cd428f852100c212d422683db07ae0d0c025836b06da0c544f941dd8bbe0e7c03e82e306ce0f5c0b4c4fd08961b8c2d5413382d204cc0ee85e300fa0b8c020804705f2177c159839f0b56109c28f81e9096a26d41b38a8d0bb104ce0ee81e9026601f40f5833d056626d20f5c37303d304cc0ee85e300fa0b8c2e983a31322147c25a82710b2624642ef8a990bb1077609985bd0b9201f417184350676164c2d5828d11de174c34a85b4826704cc0ee83ab0bc5077603e813303930bcc2c985b50b920b8c2d584a50cf505a6019807d008600d425087da826701f4020804705f20cdc2da85c90b560c444a188c680fb05a42168043008200cc01a812f00fa04cc19f41bf8a92175c0aa8572832b042445c41758d6e15940aa853a82d310b40b48425088a05d401c803300fa0ca4543417592320cf403e416982d210b419f833900f905be228850a82d3111422185e30bae16cc1e2803900662a1c145829b0d1216e20b1c039006600d429f415d85360cbc084833282b30a341c54147882a09fa093c1d31296051c275837b07e103761d082e5093613ca06bc9fb009a035c06e815d024e05641e082e313c1037606e80d682b3013406b899b02b2058c06e815c82c708940f5415d844a19620acc0d701ba111411788b281bb089406e41278216196a06bc9fb009a04a431886c50216266435d404d93de089c115812701ba189406b899b05c601344fd412793de089c11589fb015a0374317410b93de2a6a07fc9ef0cb5037606c80dd01df0afc31f40dd853624f407780dd044e1792077c0dd074e136c4f78525084d03764fd865b06a21b0a06cc33714d5035e2b08658818b0e841e181d303d103062968912815f125c46a84cf09ed02b6172804c814720e41c8882a813f08d400040758082011c17c807c80930dbc0ee400180920004416809f00ea0a4c04b80ef025d027e000882d00ea012414988051042219409b885b10e61f9404f87a305aa1f544308869038a0e4c427846b03f611d4057800b10d9027e3f28001105a01d40248293100a04dc42d8861072611ac2388475013e00044168075100a012441088730526002c43680af01fd027e000882d00ea0124149880510ca04dc42d887303f6213c0e282d102ea21ac2788843032a0362024c001009220b204ec09d140901d603a8049104101d62878aab0f9602743d1807508c608a203ac09f0fca11bc03a8860813f04444384075815a285c42d4049821221c2000c12701ae0314000810d10e1000604f87a3024e035c06285050216201443982d110d6065406e802d01461f940008457127e118c238815103ca21c4195886103da210c2848a210546219c0df80588003035c40287e50156027c3d180c1024e141443982d110d6037443280a302d221d4024815d08e201d415182a510ce05bc0b4887510c205843d1884303da058c000884f069a07140ac8a0e809305a443a87e501561e8c02480b908e201d415182a502de219c421828504be0d34000407588ca01d20b7c2a3054a27ac433416982de05a40e48842809321840b087e503da210c024887502d20726272884e809321843f281ed1086079420c830506b201244f5409f81ae049c04f80c48217006c00c87e502161e8a0cac26d01ff0b5443440dd81220b4443540d7942e030609383dc8147035c06e880500121f9204fc10f10e1005e48b8017039606540c784bb0292005403c809f05be292412d409f839606f40c784bb02fa029c1f181dc80ab03f4473401791ce01e40c78599055e243c25d81cb02fa0eec1b780fd01fe015400b83e30a950156157805503ba0304051809f022e095429341a98466298c0e440c381861f4410e8004828f0f1c0aa836482670cac1c740c7851a054c0c282ac80071cfc063873d000618241e4820b0d66239c07c8101126a1cb2063c20b0d66203439680c70a520a5c4c786ed051a239c07c8324818f10ec39c400384421cf452882210e7a051c32283b904161acc338820503be1cfc0c98a910e5a1cec1e089130a8e14b42958529018e124c14b896b051e000c032c39b0869000e39f820b0d66088439e8671028e19140ef819315221cb40d581a90b2e166c19d837d0dda0fe4180828d06a62a94099806500050a3e1fa898f0a261bb2110c73f028e1514322414784161acc39f88e701f216744b2872d028e1bb41468aa4828f239453681bd028d082e338873f04161cec489852d0912088430482b102aa1ce2110c2210e7a0f3c14742218ce21cfc105873b1226062c29684b50782088432281a9053e281c39b428f8e7e082c39d83c112060a2c392868905361cb2144c8cb077228ba105c73f0512089c0d4820a8513294439e42218512088439e4289919a1cb411283fd0e7d088611381a90e7e082e1c183fd0c121cb414d89390a52112c4bc820b0e6d06c60f082250782) (ReplayFast.packedGroup 6 0xee01d8a590076015402382d9006700cc519404780ea0f44032803b00b600140c78055101a0ee407c810f0a0e069c02381cf03660a2c0318003078201bc3ca88ec80df0a2c38389130a5a0ab4097876a80c70f04489852d0a5214c425a8297089e284c19286390cce0814121405b80ea0f4401d806500c600140c7880d077201f409e88e514b2088c07c810f0a0e073c0d9828b00fe016c0378451064901fe1e883bd00fe01bc17283250c821344102844f048501fe38682e50ee1016e02d843f0e1a1dd4056877a80fb01d41e8803b00ca063c1dc81a7021e239a037c0030f060994389406380de108401d800500fa018c01f866d0c821c7417e840903be26b424884cb0256181203ec03b000a01d403780030e261954346878703be102417e828d074210841df807f0729018e01d8a5900ea0b94037806302de1922031c07505ca018a037c03b00ea001440686510e1a1dc41728a5900c700ec002818f00aa28cc05080330292047a01dc03b00c601d41e8806506760ce438686d10ca21dc406e861100de1dd4477807507a2019419c86d10ee20cec38680dd0c22062c11282e5002e28cc1e780a10eae0c440a3889880df062c03a83d100ca0ce400b877106761c3417283b9018612dc48387568077018c03a898f00761cfc01f80c70d7900ee4c7806300ea00ec3198655018e190201dc03b00c601d403786d900fa031648086de80df089410a403b931e018c096803b0db2195452f8712807700ec4c7806300de01f432080c5146501be096806f007504be0a4803280df01d417283a105fa04bc03783fa825f01d417283a1051a0ee44e0812f12e2093416082a6825f073c1b383b1129e13f2050c07507a20ee4050412d931e018c01f86490d7a0a3425540a1849625c41c380a11381047e1dc84370dc224440d38417022a079a063c2e51252131c11e40c5851612aa01dc03b00c601d41e880c500ca0cec3208605007e078411281870431031601d806300fb01d41e8806506761ab201dc06300ea00ec36c85fb0252031201dc06300ea01f401d85ed14be1832056c36909cd00ee1e181d3030e00ea03eca710005018e03a88cd131e01f4056812d018e047c1d083c10d120b944aa8062825b263c14680c6824712d425783a105560f6c03781cf1381018e4c2846713be018c26784b101c609dc18c812d064a298455684be823f29dc00140c794ee00fa056c98f004a01d4056864d002e089413c874e80fb263c466807500fa1a8c05686c880fb0ee44c78075078201f401f8003051a0e8417280c1095e12d41558a1314ce01bc0e789c10be501f61dc898f00ea0f04012828d0a161a2426686bf018e01f4360407580ea294439d898f119a1e2c38789550ed90326162839880eb294403a40c3849e11f425789bd0e320aa203ac065067201d43be8017025226643a940658772019203ac0c900ea0bf44c7811f0d5203ec061411f92aa1b943b38510819301d417e898f11ce03e40618a1b125e13544aa812913b9030e539871e80eb0ee421b80750d72063c06181090445030e03a86b9031e088c19d803f051a01d435c89e5031e01542aa83b901f2043c19285070f3e069c497817d09aa0d1c17182a5107628b40ab87c9008e28f203ac98f007e08f44c3874a807f1bdc01f89130dee01d42fe803f01861bbc0fe86f0818714ac24980c30d3e0d7431a80750bfa198c1af86f0816f026c0e1403f80ea17f437b803f0de20f1c37a88ed0a52112c0648635016e1a7c1ae89910ddd032637a822b135501d603a869f0187030c37a80b70ded030e01286f680eb299437b807503261ba400b822301f20ffa03ac69f0dee01d401286f4816f02dc294843b0de102de113844b019225e431a86ef149a15d4379407d851a0b940cb4075932e005e03a801711961cca00bc05b0d62109400b873480eb1cd403e873100ea000c02d86b1002e02b421886ea80fb1cd402d86b114a2005a03ac735088a0cec39880750005016e02d8a5880eb02b4375405b8e6a19bc0c980030252088c07c81230e45012e2258990802f1ccc28d864300962a5c00b85170e5e00dc4e686ea8097089c3994017952e10ba002c005002d012600280b6808f00142694045800a083a021c00503a900860028020808300140d14039800a0af201bc005032100d600281808067001414c400d80b60016002800d0676012c03e400d9196001600685c700fa010c2eb84a10009003601c800d006615142ad4033806615140064033808601f425080390abe0016002807d006e00cc01a838f02c604a422283e907be0d843fd87bf0242205a01cc11f007201f40228041126101161e5855080830104022804707c6012417c4039823e00e401b8033039a047c01c800d00ea030c2be4075825e078c03a83a90a9101d60c389f1044e01d2097c5730a6e265c29c8569073e0e9c2b788f90acd047e01c800d00fa00dc0198185031608b403a811f0aca14dc113889110a21f3417f81ad10b9047e0068039030a062c03a80c3044e078c1f589f1078a1502061c00d02ea1adc22384f514ae15e203ac57d0a9215cc0f1892113e214b42958489092606fc030c3c9121606ba01cc00511cd00a611c8840800b010c020812f005200cc01a80050656040411787d0800b00a40218041008a011c00289e5008a010401a80430066)))) (q (q (ReplayFast.packedGroup 6 0x1341c68103088a00a44ad800b05b901361c6810300b60134029813705b901360c782a1009a141c22283dc809b016c0c782a1034a141c50a819f088a088c082810903ee0164026405b831e0694150805700a702cc0c78223034a141c0294055821a02ca029c1010679013e3ed8071117101363f98327007d01260038754807b0b8c1304035879601aa018c42307dd003e16b800e80271094026400f813206d2004c00f001220d403e88a88013003c004880b00261f3c043812101121ea2009c8a9006a003c3d4808f00e5003e00987cf0012202c1748121001d004e45480671142027401e806705aa225c168889d1302229c0848097104a044c3d48053009200f403388a100621fbc004880b002602ac06a801b005a017c22c8055048a013a009c161002603cc00640558036292c5184053812e2802024c0670012202c01887ef01aa224c4a282a500b500f603388a100aa225c01887ef0012202c01e883502362094174889100e200040348052807b229c03a8055112e019c45080310fde00f402489450012202c0298121002604dc3e74055807a002440580310fde019c4508055009225144538a2d0566227413a82bb0f520a8c06a831b021212fc51a882480ab00c40338049128a22844538a2d0566227415180651069012603388a10012202c01887ef0156035418b80bb04ea09cc13b826f00de11ac44e88931156225c0738475059a033402a885503f6224443e80b700920ba201ec0671142002440580310fde02ac01688a90616225c036803d144e025201ec009101600c43f780ab01aa01b405d8473098a019c450803d063901b603388a10012202c1858897006214344a2406982ca05ac42a84e51095019e03f889d00ce237c004880b106a2244174811b104a01c40008069038a21540b288a905aa225c04880310fde035400d812907ba01b420c84c080cf229c07a807f113a002440580310fde03540168109022620943d481210f9e254c09b800110fa05c4033407f92b6002417482d1115100c6018807e813b09d40394089820e209203fc009101620d4453810d02362092032c0e301220bb2018c111114d003e0448824801322a40078a1710fa029c412800901621fbc06f827d112e00c4076889d00ca019c04e87a880cb21f40b3817102da2154032886080cf094425688928013003c00480670f52023c2ac889c80e70b4444e400980121ea4033c00f006b044c4534009942e21f445080e5014e209400780e9006a225c05080cf001202a43f782cb113a019c02d82a5112601fc009845880cf006443e88a101ca251403f82d5002628b43e78453054601ca01ac0a7104a006450b887d114200d40988463027d00d6053882500be285c43e800f01d205c40b98009002621844558067006a2272053c00f01130424453406791262514123400f942e2494412887d106a003c03389811142229c04480e300fa00243f7811705a20ae4008823b10c2029c1c38311115605cc29e4067939602b40588a1710fa20d408b806705a608ec0cc8860815b272c4c4400f942e003c44b82d5001e225c05a88a1014220d403e8011001202b205ac00f112e272c4128835023a0b543e7400f906a02d44e58825142e21f408e8a230f9e224400781bb0476000205ac009114209bc41a803100fa285c056c7ef106a228407180ad128a229c00980b505460aec28487a8802721f40b68012816b22843f780ad128a006c41a80e3127e11c405a897713d6106a05ac0b90152034a056c835003621f411d886101c606e443e816702da2154032c0651095004e009884a814f21f43f7801b11420e1c05388ab02e611544e784c9128a29a412c834d07a20dc2050c275012b0b2c44e408984de0702009c87d02ce05c40b9885510c2004c455407f8062004416a889680fb0244044889d05a21f3a03ac109104901be1378273112e09244494065826a06dc448406381c2006c13a8aa880b713ec4fa401393ee004c0ad405584920b34073809502720322029c0d5003600b413784c2808f042c07f403b800e1d32019c0070e4100962fd85f5000e17e42fb812912fe17ca003c3b9007610dc02a8115008e02f4019803b00b6052c09e83b9086e015408688e7022a23344c7807507a200940038233030a0a2402989d304be018c35681870c09018e23b877704221af43688a110dbd001e012803b00b6052c1dc843700aa043447380b5119a263c0038074804b00ec02d814b027a009202dc3b9007610cc20781f4808f06340754025804a011a003c0070006016c3b880650f05001e003803f151e018a003c0070d7a031436840078742001c211807d00de19e4032868680fb1dd43b0879102b21872037c1e3084601bc00b8757080e093c184406f88460e8414680650e8e18341df836909d101960a984b704cd018e01f866d0e2e1c34356871d0c0a101c0f1842106d21172012c3b9086e015408688e7119a263c03a802500ca018a023c8cd131e011c03a406580ca26f40cd84e080cb0b941e08017051a1a2406086af11c2048c3034063804a0f040238063002e176c393406385ca0f042418a790ea1015601d806303ed011e001805b00aa0e84032828d1422011a032c7710ed6101c1aa897b11c5018e1dc840f08650156001805b049e01543b5405b804a1c4a02ac24f051a011e3c18a950eb1) (q (ReplayFast.packedGroup 6 0x20e49d802a81032934015407d875a00aa03dc933005501e61e8811a80ef24f4015406984c600aa031c3d100d101561f3802a80a30f2c015404d875e00aa025c1d90055011e06880d300a2020a022c225074900e64e8848f04d100762018005085614842268129068a0c541a38523089e090411f817101260072017c005138500ae0158005025900ae06180c501fe04a4065830f00f9008e05c8071016a11040534019832a20e2008c00100561eac01183411072067445b88f5014a025c45987d3009a118c22f846108d20044000808d003202040e8806300aa285c088402b868220e408988b88047027c4404007800e08940504021800a28a200fc0050011007609184d7068e09d400584790806270c47e851d05de12a4259801f08ae292c0158124802b14c4471400b89a2148c20f4005800a01a40058015002702c41f2400b86fe004a002c013000a002c0c988e701fa0ebc0ec898b0041002e52c8012800b004c005801d081a004c0028015016202ca00ec013031e0ebc14e8013000a005405888c88037076c03b400b8036002c0ec8a5880370ebc0c7829c802f0dd4129835a802b2594009c013044e005400b80c10d7a23f427c8027090a13f401b86df1322145c497829111ae0e241c0801b0dca00741ab8024803b0ad435b401b852201e401b8a6f12ce0bcc012826b00462a1c0e7807a802f006c00b8915004e238c01b852900961ad200dc403125605343668a4d08721b2a00ac227003a1b641138013002a006c00e8a4d0dbe0e8c20184270a3a12a40178027120e1b1a017c295049a0c1c363401d8036100c00a822701b2009c1d3891f0d6d006e00a8013044e1af452680d90d6a03bc3574015802600540348a17007100561178013044e01a401c822b101e104c45b80db003607c4208884d089222f435b840104ee00740bc8283002a271c12e88ad069e1b6c28186de803b104445e81f1109a02f409d8857008200741b08067010a22bc41c8045012209ec459401b916e036c3f8801b02a202ac23681f9082222f435b88f304ee215c1b0802f115e02142868045052a22b413d802712c60b9c4594039890200e41178881046e20e403381f6802727bc02385610782089c11581310025011e113822b0026011c097862514de00941e48131948e136a097c047044e08ac48a8012820304040584031869200c2095c3c9060504463ef81111029008e03c89311516008c09e824d08f5048e14b844b083d028e05181890a85004e009862a81df238c07780dd01de14ac2548027120e01ba077c52908962adc013c0270cb9028605082bf0d4a04a421e8995007d009e01386a70d5a153c05040278d5a02840918625080a0afc24f86a9004e04f40f7848b091a234428e80ee82471ab405086b7089229341b386a9073e050c27a81d7004a053c0e783cf06c503be4be84288183005c060812f0da2089c4e1851f0a2e233c34380c1026204bc36882270246194447880ef092a06141c4812b0e1904c6060812f0da2089c096412f94b204bc1e68131122e1c32098c1230ca204bc00680c113620bac3ba8367153e005a097c1230ca2276c3be835d026204bc3864131922e06f40e5412f8eea005c0608a9f06d21dea091c0c103ca048c002870d074e08ac20284290a4211343b887570daa005a091c0c1024608ac096c0690011048e00b86d1025a061c30880c1045610141bd84290a3e12bc0ec8389025e04f40918a6d0e19048e1d780c109c6048c3ba82eb06b60b8c506412f8da204b40c3861103b20ebc0c281a0825b1b441fb80c10456101450e412b875e26c41568774824703041b383730ab903be06086d1044e29bc24a406580ca031a003c00701dd011e003804681af001c06b4121800e140208fc0070939046e0038a3a822f001c3c04115800e1a5a087c0070cc1043600386848217001c33e4109800e183a083c0070c3d040e00385ea81ff001c3c440f7800e1dba07ac0070d8903ce003863081e3001c3bc40ed800e182a075c0070d15039e003865281cb001c3c240e3800e1e32070c0070be1037e003869c81bb001c36b40d5800e1c42067c0070c2d033600386208193001c3b140c7800e1da2062c0070ec9030e00386988183001c3bf40bb800e188a05cc0070cb502de003864a816b001c32740b1800e0cf2057c0070c0502b6003870a8153001c33540a7800e18fa050c0070d550276003871a8137001c3b94099800e186a04ac0070e29023e003875e8117001c36e4089800e1e3a043c0070ced01fe003874080fb001c3a44075800e1d12039c0070e5101c6003864680df001c35d406d811a2582035c06b101203543f6406b81b613fa034c0070889019e08881050661019600380cb0d3900f61e0803d07ad01760bd801680630bec203803080b7078c0aa83c70e85015613a8a4a80a7014c02a405981f6089c057405380a61a4a02ac0070d21014e029865f00aa1a0c339814d120a1a3a02ac0530cbe238c2b184dc80a70164334805300a901664cb8683066e29ac33a814d0ce5015646c851711a2265c49089130d0617bc0af868e80a7100c339404d81160172014c2c9013624dc01a400d801a08244e2400d801a081c01488e703ee041402a400d85ee0bd40064029850e00a40fb81f901ee05fc17b800c805303c418f400b91ce041c0c785070542) (ReplayFast.packedGroup 5 0xae00689130a521264295849313a2282c07a837f000211040394029821a047c0ff80b4802f0034489852b005200ac1b48017022a01d401880c8802f005c01483670892048200bc017000200a40158369001a2594078844100e9005e014836708920dfc0908017001a03ec019847f010d00ce00b800d122614a40f18145023201ca00bc017005200ac1b480f0802f0dfc1178016805700a41b38449001a244c294805300fe00ac000837f045e022c0f181190136005e03180168057003401483670892014c03f89130a52126429584930a5a12d424483c10882026c4b2822f011600ac04c8033039e02ac0a78949011d00ce50981168057078c4b6805b011100a600689130a5a12d401481cf03a600ac019803702962a04000819f09da23ac1d087d5007a041a019c09914da0004504811680570034489852d08fa12d4014802b03a6073c2948499073a26e417180330002266c1bf893114da0614012810901f6086a019c00d122614b425a847d14120bc4001402b839e021c03c8a6d150200041788052805300341e083d906ee0dec1d0839d05c6000401b899b06fe022c029809b01f6221a006c0090019009e36c80210d8d003600680e3025200ac1b780cc803f279c36c401b830a121a004c0050011005e19b88b8802b239c07c891b14310046063803b00ca04a4187400d81be000407182e5018e00ec18884d9135100060008033087a00043898021007d001e025807709da063c00d8093005223cc0504001800e003400088e7006a007a006c03f029a0002003c0270002001400a895111c60b6c29440018002001c008800d031e239c10f80b30121004600080070152009c040809511c614ac21e8031007d001e05480a701aa001c01381290089001e05380a912ca02b41c2803e8003018c0048001039e00441178965002d000600480d5122614c422780630002090c10180a50902001c013896511ce07dc4f680b1020a013a015c0630356074c1198001005620e200bc0ad017200fa003c20d000a001c06280a900aa0ed40a58257002e027409380af1502010c05f820903e5015605489130a56015401f40c5800a02a4489852b041a001c01f83670892015604a80310879003e02a800e818708b4418400980c60022059c063006b103401a80c3039602ca061c04d103600d60258a588053013401a8029012102ce08080b2817b062c04140b9831e15ac11140ab8316071a052c0a9040a029a015c3d113f9006e00d802a801b003401540a1835200aa014c029005500d601a802a813f0e5c015409781b200aa049c177005502461f6802a811b0fcc0154085853a00aa02bc3d100ad))) (q (q (ReplayFast.packedGroup 4 0x4e0048003000e001401089c30cfe145c00e88cf0182259401389a511e2013407c8185010a0cca006c009001a004c19f807a8027004c006c0090536014404f8009000604a414d800d11760064051804d01190036004800c802308c406b851510461f34074811d0185001e00880038012001c05e801b0006005c003801f12ca1ada00fc12b0f0d006e30a8003800e000c00d89650049006e00180170c32111c30983c5001214cc04085e88007001c4b283c7002e0014001875d0db20804346400391da14a4225802f0005005e003801712ca037200bc0e3019e03ac072815503c60f240c3843b07d614b4295848909260182003c0070006005c071801f0ee1005e00b840312561b240a08680802f03dc07280dd01f60bf421d8529052e0c8a00ac13d03e9003603b8230800f00244738a59006a001a004c009001a005c489852b0a52124c24c80150046035c01580010776006c1b78029020625cc079401b922614c42278529093214b424480bb021e085c1fb801b01c100ae0068023045e005c01580dd01ce06c4075402b80c60a8c09482e51072015c459402993a206c407a402392ca005600689130a5212642958493002e0f0401480230176042c505810f06fe000414680148047003400b89130a56124c014802b016e0514079837f0045) (ReplayFast.packedGroup 3 0x1bc03881e1042606140414003800e278c001400b801a102c004800b12ca035c006840f000608bc14d840d0022019c0ae818911160cac089806b1112223c4118515100e21dc3d38281062605cc02f800f005a01b442e4011853608bc005801101ae222c446832b0a990046004807701a2249400580470021002e00680030016004c000840f000e238c296852b0a5211f425e844b0cf6005c00a89bc802f014c4d4808e8027002404b400b80120202003c0070006004c33c872b001600e4324400b8006004c3958679000e001400b80c10016016423c86bd0ac6272200bc0130e5619e40658007000a2594117845b100d)) (q (ReplayFast.packedGroup 2 0xc024895500e5000e00480010016001c001805c80130024006800b081601f419f80688017002400580970001002e0058005800e001448689cc8017259400780070016003420788e30a5a14ac2448493001201bc04381e3090212e4020807701da27c402d8074801f0024003896511c614a424c80d70016) (ReplayFast.packedGroup 0 0x60024002800080070024000800b000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14327 : (runProg 6 (evenMask 217) (s14327,get4 s14327 0) p14327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h46 h47 h64 h78 h86 h94 h96 h103 h106 h112 h123 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s14327 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z7200,(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1367 u31 31) u59 59),(R u57 Z2951 57),Z5250⟩,⟨⟨(R Z304 u39 39),(R (R Z7704 u31 31) u64 64),(R Z304 u39 39),(R Z304 u39 39)⟩,(R u68 Z1857 68),Z3498,(R (R Z5481 u91 91) u112 112)⟩,⟨(R u78 Z635 78),(R u57 Z2100 57),Z3829,(R Z5676 u107 107)⟩,⟨(R u68 Z1015 68),(R u53 Z2728 53),(R Z4474 u106 106),(R Z5841 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z7342 u64 64),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R (R Z1497 u94 94) u125 125),(R u57 (R u53 Z3122 53) 57),(R Z5312 u127 127)⟩,⟨⟨(R u68 Z373 68),(R (R Z7762 u64 64) u94 94),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u117 Z1917 117),Z3613,(R Z5523 u107 107)⟩,⟨(R u15 Z716 15),(R (R Z2316 u46 46) u47 47),Z3878,(R Z5707 u127 127)⟩,⟨(R (R u86 Z1124 86) u94 94),(R u53 Z2756 53),(R (R Z4572 u106 106) u115 115),(R Z6814 u46 46)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z7487 u47 47) u64 64),(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R (R Z3237 u31 31) u47 47) u59 59),(R Z5362 u127 127)⟩,⟨⟨(R Z490 u106 106),(R Z7819 u46 46),(R Z490 u106 106),(R Z490 u106 106)⟩,Z1974,Z3727,(R Z5553 u107 107)⟩,⟨(R Z887 u22 22),Z2472,(R Z4236 u115 115),(R Z5777 u106 106)⟩,⟨Z1166,(R u53 Z2808 53),(R Z4652 u112 112),Z6939⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z7651 u64 64) u94 94),(R u1 Z181 1),(R u1 Z181 1)⟩,Z1765,Z3373,(R Z5429 u91 91)⟩,⟨(R u4 Z561 4),(R u103 Z2029 103),Z3775,(R Z5577 u115 115)⟩,⟨Z970,Z2623,Z4306,(R (R Z5806 u107 107) u127 127)⟩,⟨(R u57 Z1242 57),Z2893,(R Z4730 u127 127),Z7084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7252 u94 94),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u124 Z1436 124),(R u57 Z2956 57),(R (R Z5270 u106 106) u112 112)⟩,⟨⟨(R u4 Z339 4),(R (R Z7736 u31 31) u94 94),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u68 Z1863 68),Z3540,(R (R Z5490 u91 91) u112 112)⟩,⟨(R u78 Z682 78),(R Z2161 u46 46),Z3839,Z5681⟩,⟨(R Z1044 u22 22),(R u53 Z2735 53),(R Z4496 u115 115),(R Z5848 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z7364 u31 31),Z88,Z88⟩,Z1507,(R Z3180 u64 64),(R Z5331 u107 107)⟩,⟨⟨Z387,(R (R (R Z7767 u47 47) u64 64) u94 94),Z387,Z387⟩,(R Z1946 u46 46),Z3641,Z5528⟩,⟨(R u32 (R u15 Z768 15) 32),Z2323,Z3882,(R (R Z5759 u106 106) u107 107)⟩,⟨(R (R u86 Z1128 86) u94 94),(R u117 Z2780 117),(R (R Z4586 u106 106) u127 127),(R (R Z6847 u64 64) u94 94)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z7525 u94 94),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u65 Z1689 65),Z3325,(R (R Z5381 u106 106) u127 127)⟩,⟨⟨(R u15 Z506 15),(R (R (R Z7850 u46 46) u47 47) u64 64),(R u15 Z506 15),(R u15 Z506 15)⟩,(R u103 Z2007 103),Z3735,(R Z5559 u112 112)⟩,⟨(R u86 Z897 86),(R u57 (R u53 Z2512 53) 57),Z4248,(R Z5784 u106 106)⟩,⟨Z1178,(R u53 Z2821 53),(R (R Z4672 u112 112) u127 127),(R Z6970 u64 64)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7672 u64 64),(R u65 Z212 65),(R u65 Z212 65)⟩,(R Z1788 u39 39),Z3382,(R Z5448 u91 91)⟩,⟨(R u68 Z577 68),Z2047,Z3786,(R (R Z5663 u106 106) u107 107)⟩,⟨(R u4 Z980 4),Z2667,(R Z4340 u91 91),(R (R Z5816 u107 107) u127 127)⟩,⟨Z1300,Z2902,(R Z5201 u112 112),Z7122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7279 u46 46),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1455,(R u124 (R u123 Z3087 123) 124),(R Z5291 u127 127)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z7740 u31 31) u64 64) u94 94),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u117 (R u103 Z1900 103) 117),Z3574,(R Z5497 u91 91)⟩,⟨(R u78 Z691 78),Z2243,Z3861,(R Z5691 u112 112)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R u117 Z2741 117),(R Z4510 u127 127),(R (R Z5856 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z7444 u31 31) u94 94),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z3205 u122 122) u125 125),Z5338⟩,⟨⟨(R u65 Z415 65),(R (R Z7783 u31 31) u46 46),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1951,Z3677,(R Z5543 u106 106)⟩,⟨(R u1 Z814 1),(R (R Z2346 u105 105) u125 125),Z3886,(R Z5764 u106 106)⟩,⟨(R Z1153 u31 31),(R u117 Z2784 117),(R Z4608 u107 107),(R (R Z6880 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z7588 u31 31) u94 94),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1734,Z3341,(R Z5396 u127 127)⟩,⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R u103 Z2012 103),Z3741,(R Z5565 u127 127)⟩,⟨Z924,Z2581,Z4258,(R Z5790 u107 107)⟩,⟨(R u32 Z1187 32),Z2859,(R Z4690 u127 127),(R (R Z7005 u31 31) u46 46)⟩⟩,⟨⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z7684 u46 46) u64 64),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,(R u4 Z1831 4),Z3417,(R (R (R Z5466 u91 91) u106 106) u112 112)⟩,⟨(R u68 Z587 68),(R Z2055 u39 39),Z3803,(R (R Z5667 u106 106) u115 115)⟩,⟨(R u4 Z987 4),(R Z2692 u60 60),(R Z4362 u91 91),(R (R Z5822 u112 112) u127 127)⟩,⟨Z1328,Z2908,(R Z5220 u91 91),(R (R Z7144 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z7300,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1472,(R u124 Z3098 124),(R (R Z5297 u112 112) u127 127)⟩,⟨⟨(R u68 Z366 68),(R Z7754 u94 94),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u117 (R u103 Z1909 103) 117),Z3591,(R Z5504 u91 91)⟩,⟨(R (R u78 Z702 78) u94 94),(R Z2266 u60 60),Z3874,(R Z5698 u115 115)⟩,⟨(R u86 Z1105 86),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4562 u106 106) u112 112),(R Z6727 u46 46)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z7460 u31 31) u64 64),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u32 Z1620 32),(R (R (R Z3232 u47 47) u59 59) u64 64),Z5355⟩,⟨⟨(R Z461 u14 14),(R (R (R Z7793 u31 31) u46 46) u64 64),(R Z461 u14 14),(R Z461 u14 14)⟩,Z1965,Z3713,(R Z5547 u106 106)⟩,⟨(R u65 Z849 65),(R u78 Z2384 78),Z4198,(R (R (R Z5769 u106 106) u112 112) u115 115)⟩,⟨Z1162,(R u117 (R u86 Z2788 86) 117),Z4644,Z6925⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7619 u46 46),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1761,Z3355,Z5413⟩,⟨(R u4 Z554 4),(R u103 Z2025 103),Z3760,(R (R Z5571 u112 112) u127 127)⟩,⟨(R Z964 u91 91),Z2602,(R Z4274 u106 106),(R (R Z5796 u107 107) u112 112)⟩,⟨(R u86 Z1212 86),(R Z2881 u64 64),(R (R Z4708 u115 115) u127 127),(R (R Z7031 u46 46) u47 47)⟩⟩,⟨⟨⟨(R u86 (R u78 Z274 78) 86),(R Z7691 u94 94),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,(R u68 Z1848 68),Z3467,(R (R (R Z5472 u91 91) u106 106) u127 127)⟩,⟨Z599,(R Z2082 u112 112),Z3823,(R Z5672 u107 107)⟩,⟨(R u68 Z1004 68),(R u53 Z2724 53),Z4400,(R Z5830 u115 115)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R u57 Z2926 57),Z5233,(R Z7187 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7201 u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1394,(R u57 Z2952 57),Z5256⟩,⟨⟨(R Z328 u79 79),(R (R Z7727 u46 46) u47 47),(R Z328 u79 79),(R Z328 u79 79)⟩,(R u68 Z1859 68),Z3524,(R Z5482 u91 91)⟩,⟨(R Z651 u79 79),Z2145,Z3830,(R Z5678 u107 107)⟩,⟨(R u68 Z1016 68),(R u53 Z2729 53),(R Z4476 u106 106),(R (R Z5842 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z7353 u31 31) u94 94),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u57 (R u53 Z3123 53) 57),(R Z5325 u91 91)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z7763 u46 46) u47 47) u94 94),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1924,Z3614,Z5524⟩,⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R (R Z2318 u46 46) u47 47),Z3879,(R (R Z5753 u106 106) u107 107)⟩,⟨(R u86 Z1125 86),(R u53 Z2758 53),(R Z4574 u106 106),(R Z6828 u64 64)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z7511 u64 64),(R u68 Z161 68),(R u68 Z161 68)⟩,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u124 Z3301 124),(R Z5374 u106 106)⟩,⟨⟨Z493,(R (R Z7839 u46 46) u64 64),Z493,Z493⟩,Z1975,Z3729,(R (R Z5554 u107 107) u115 115)⟩,⟨(R Z889 u22 22),(R (R (R Z2475 u46 46) u47 47) u64 64),Z4238,(R (R Z5779 u106 106) u115 115)⟩,⟨Z1169,(R u53 Z2810 53),(R (R Z4656 u112 112) u115 115),(R Z6942 u46 46)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z7656 u31 31) u46 46),(R u1 Z182 1),(R u1 Z182 1)⟩,Z1773,Z3375,(R (R Z5444 u91 91) u106 106)⟩,⟨(R u4 Z564 4),Z2030,Z3778,(R (R Z5580 u115 115) u127 127)⟩,⟨(R u4 Z973 4),(R Z2634 u59 59),(R Z4310 u127 127),(R (R Z5809 u107 107) u115 115)⟩,⟨(R u57 Z1248 57),Z2895,(R Z4732 u127 127),Z7089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7256 u64 64) u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1441 u91 91) u96 96),(R u124 (R u123 Z3083 123) 124),(R Z5275 u106 106)⟩,⟨⟨(R u4 Z340 4),(R (R (R Z7737 u31 31) u46 46) u94 94),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1871,Z3563,(R (R Z5492 u91 91) u112 112)⟩,⟨(R u78 Z683 78),Z2198,Z3840,Z5685⟩,⟨(R u117 (R u86 Z1053 86) 117),(R u53 Z2736 53),Z4498,(R (R Z5849 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z7369 u31 31) u64 64),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u32 Z1513 32),(R (R Z3181 u46 46) u64 64),Z5332⟩,⟨⟨(R u1 Z389 1),(R (R Z7768 u64 64) u94 94),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1948 u46 46),Z3651,Z5530⟩,⟨(R u32 Z777 32),Z2325,Z3883,(R (R (R Z5760 u106 106) u107 107) u127 127)⟩,⟨Z1129,(R u117 Z2781 117),(R (R Z4588 u106 106) u127 127),(R (R Z6855 u31 31) u64 64)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z7530 u64 64) u94 94),(R u68 Z165 68),(R u68 Z165 68)⟩,(R u65 Z1692 65),Z3331,(R Z5388 u107 107)⟩,⟨(R u15 Z512 15),(R u103 Z2008 103),Z3737,Z5560⟩,⟨(R u86 Z908 86),(R u57 (R u53 Z2518 53) 57),(R Z4250 u127 127),(R (R Z5785 u106 106) u127 127)⟩,⟨Z1179,(R u117 (R u103 Z2835 103) 117),(R Z4674 u115 115),(R Z6981 u64 64)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z7677 u64 64),(R u65 Z213 65),(R u65 Z213 65)⟩,(R (R Z1815 u107 107) u115 115),Z3412,(R Z5452 u91 91)⟩,⟨(R u68 Z580 68),Z2050,Z3787,(R Z5664 u106 106)⟩,⟨(R u4 Z982 4),Z2672,(R Z4346 u91 91),(R Z5817 u112 112)⟩,⟨Z1302,Z2903,Z5206,(R Z7131 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7287 u46 46) u47 47),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1469 u31 31),(R u124 (R u123 Z3088 123) 124),(R Z5292 u112 112)⟩,⟨⟨(R u4 Z353 4),(R (R Z7747 u64 64) u94 94),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u117 Z1903 117),Z3575,(R (R Z5498 u91 91) u127 127)⟩,⟨(R u78 Z693 78),Z2253,Z3866,(R (R Z5692 u112 112) u127 127)⟩,⟨(R u117 Z1064 117),(R u117 Z2744 117),(R Z4512 u127 127),(R Z5862 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7449 u46 46) u94 94),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z5339 u127 127)⟩,⟨⟨(R u65 Z424 65),(R (R Z7786 u31 31) u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1961,Z3691,(R (R Z5544 u106 106) u112 112)⟩,⟨(R u1 Z823 1),(R (R Z2347 u105 105) u125 125),Z3966,(R Z5766 u106 106)⟩,⟨Z1157,(R u117 Z2785 117),(R Z4616 u107 107),Z6910⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z7593 u46 46) u94 94),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1741,Z3351,(R Z5401 u112 112)⟩,⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R u103 Z2018 103),Z3756,(R Z5566 u112 112)⟩,⟨Z930,Z2582,Z4265,(R Z5792 u107 107)⟩,⟨(R u32 Z1191 32),Z2865,(R Z4692 u127 127),(R (R Z7008 u31 31) u64 64)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z7686 u47 47) u64 64),(R Z250 u14 14),(R Z250 u14 14)⟩,(R u4 Z1833 4),Z3420,(R (R Z5467 u91 91) u106 106)⟩,⟨(R u68 Z589 68),(R u103 Z2059 103),Z3805,(R Z5668 u106 106)⟩,⟨(R u4 Z990 4),(R u124 Z2703 124),(R Z4364 u91 91),Z5826⟩,⟨(R (R Z1335 u89 89) u94 94),Z2909,(R Z5225 u106 106),(R (R Z7169 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z7303 u46 46),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R Z1473 u31 31),(R u124 (R Z3104 u122 122) 124),Z5301⟩,⟨⟨(R u68 Z367 68),(R (R Z7755 u46 46) u94 94),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u117 (R u103 Z1911 103) 117),Z3594,(R (R Z5505 u91 91) u127 127)⟩,⟨(R u15 Z706 15),(R Z2267 u60 60),Z3875,(R Z5700 u115 115)⟩,⟨(R u86 Z1115 86),Z2753,(R (R Z4563 u106 106) u112 112),(R Z6738 u94 94)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z7465 u47 47),(R u4 Z153 4),(R u4 Z153 4)⟩,(R u32 Z1623 32),(R (R (R Z3233 u31 31) u59 59) u64 64),(R Z5356 u112 112)⟩,⟨⟨(R Z462 u14 14),(R (R (R Z7795 u31 31) u47 47) u64 64),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1968,Z3716,(R Z5549 u106 106)⟩,⟨(R (R Z859 u89 89) u113 113),(R u78 Z2394 78),Z4200,(R (R Z5770 u106 106) u112 112)⟩,⟨Z1163,(R u117 (R u86 Z2789 86) 117),(R Z4646 u127 127),(R Z6928 u46 46)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z7642 u64 64),(R u68 Z174 68),(R u68 Z174 68)⟩,(R Z1762 u106 106),Z3357,(R Z5417 u127 127)⟩,⟨(R u4 Z555 4),(R u103 Z2026 103),Z3761,Z5573⟩,⟨(R Z966 u115 115),(R (R Z2607 u113 113) u122 122),(R Z4288 u112 112),(R (R Z5800 u107 107) u112 112)⟩,⟨(R u86 Z1224 86),(R Z2883 u64 64),Z4714,(R (R Z7033 u46 46) u64 64)⟩⟩,⟨⟨⟨Z281,(R (R Z7693 u46 46) u94 94),Z281,Z281⟩,(R u68 Z1851 68),Z3488,(R (R Z5477 u91 91) u107 107)⟩,⟨(R u15 Z615 15),(R u57 Z2086 57),Z3826,(R (R Z5673 u107 107) u112 112)⟩,⟨(R u68 Z1006 68),(R u53 Z2725 53),Z4414,(R (R Z5831 u115 115) u127 127)⟩,⟨Z1349,(R u57 Z2927 57),(R Z5234 u127 127),Z7189⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7237 u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u32 Z1395 32),(R u57 Z2953 57),(R Z5257 u127 127)⟩,⟨⟨Z334,(R (R Z7733 u31 31) u94 94),Z334,Z334⟩,(R u68 Z1860 68),Z3538,(R Z5486 u91 91)⟩,⟨(R u78 Z679 78),Z2151,Z3835,(R (R Z5679 u107 107) u127 127)⟩,⟨Z1023,(R u53 Z2731 53),(R Z4480 u107 107),(R (R Z5845 u112 112) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z7361 u64 64) u94 94),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u32 Z1501 32),Z3158,Z5328⟩,⟨⟨(R u68 Z378 68),(R (R Z7764 u46 46) u94 94),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1937,Z3619,(R Z5525 u112 112)⟩,⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R (R Z2319 u46 46) u47 47),Z3880,(R (R (R Z5754 u106 106) u107 107) u112 112)⟩,⟨(R (R u86 Z1126 86) u94 94),(R u53 Z2759 53),(R Z4576 u106 106),Z6831⟩⟩,⟨⟨⟨(R u68 Z162 68),Z7514,(R u68 Z162 68),(R u68 Z162 68)⟩,Z1659,(R (R (R Z3314 u96 96) u112 112) u127 127),(R (R Z5375 u106 106) u112 112)⟩,⟨⟨(R u15 Z500 15),(R (R Z7843 u46 46) u47 47),(R u15 Z500 15),(R u15 Z500 15)⟩,(R u103 Z2004 103),Z3732,(R Z5557 u107 107)⟩,⟨(R Z890 u22 22),(R (R (R Z2477 u46 46) u47 47) u64 64),Z4240,(R (R Z5781 u106 106) u115 115)⟩,⟨Z1172,(R u53 Z2817 53),(R Z4660 u112 112),Z6944⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z7659 u31 31) u64 64),(R u1 Z192 1),(R u1 Z192 1)⟩,Z1779,Z3376,(R (R Z5445 u91 91) u107 107)⟩,⟨(R u4 Z566 4),Z2044,Z3780,(R Z5583 u127 127)⟩,⟨(R u4 Z976 4),(R Z2635 u59 59),(R Z4316 u91 91),(R Z5812 u107 107)⟩,⟨Z1288,Z2899,Z5194,(R Z7117 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7261 u31 31) u46 46),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1447,(R u124 (R u123 Z3084 123) 124),(R (R Z5276 u106 106) u127 127)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z7738 u31 31) u47 47) u94 94),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u53 Z1879 53),Z3566,(R (R (R Z5493 u91 91) u112 112) u127 127)⟩,⟨(R u78 Z685 78),(R (R Z2210 u47 47) u59 59),Z3841,(R Z5686 u127 127)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R u117 Z2737 117),Z4500,(R (R Z5852 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z7433 u64 64),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z3182 u46 46) u64 64),(R Z5333 u112 112)⟩,⟨⟨(R u1 Z392 1),(R (R Z7775 u31 31) u64 64),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1949 u46 46),Z3671,(R Z5531 u127 127)⟩,⟨(R u32 Z778 32),Z2330,Z3884,(R (R Z5761 u106 106) u112 112)⟩,⟨Z1135,(R u117 Z2782 117),(R Z4592 u107 107),(R Z6865 u46 46)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z7538 u31 31) u64 64),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1712,Z3337,(R Z5390 u112 112)⟩,⟨Z517,(R u103 Z2009 103),Z3738,Z5562⟩,⟨Z914,Z2560,(R Z4252 u127 127),(R (R Z5788 u106 106) u127 127)⟩,⟨Z1181,(R u117 Z2836 117),Z4678,(R (R Z6992 u31 31) u94 94)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z7681 u64 64),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u4 Z1825 4),Z3413,(R (R Z5453 u91 91) u127 127)⟩,⟨(R u68 Z581 68),(R Z2052 u39 39),Z3789,(R (R Z5665 u106 106) u112 112)⟩,⟨(R u4 Z984 4),Z2673,(R (R Z4350 u91 91) u115 115),(R Z5819 u112 112)⟩,⟨Z1305,Z2904,(R Z5207 u127 127),(R Z7132 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7289 u46 46) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1470 u31 31),(R u124 Z3095 124),(R (R Z5293 u112 112) u115 115)⟩,⟨⟨(R u68 Z361 68),(R (R Z7750 u46 46) u94 94),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u117 Z1905 117),Z3577,(R (R Z5499 u91 91) u115 115)⟩,⟨(R u78 Z696 78),Z2255,Z3868,Z5696⟩,⟨(R u117 Z1067 117),(R u117 Z2745 117),(R (R Z4556 u106 106) u107 107),(R Z5864 u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7452 u64 64) u94 94),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u32 Z1617 32),(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z5353 u106 106)⟩,⟨⟨Z440,(R (R Z7787 u31 31) u46 46),Z440,Z440⟩,Z1962,Z3710,(R Z5545 u106 106)⟩,⟨(R u65 Z840 65),Z2382,(R Z3970 u127 127),(R (R Z5767 u106 106) u127 127)⟩,⟨Z1158,(R u117 (R u86 Z2786 86) 117),(R (R Z4620 u107 107) u127 127),(R Z6913 u46 46)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z7596 u64 64) u94 94),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1744,Z3352,(R (R Z5402 u112 112) u127 127)⟩,⟨(R u4 Z548 4),(R u103 Z2021 103),Z3758,(R (R Z5567 u112 112) u115 115)⟩,⟨Z935,Z2585,Z4266,(R Z5794 u107 107)⟩,⟨(R u86 Z1209 86),Z2878,(R Z4702 u115 115),(R Z7021 u64 64)⟩⟩,⟨⟨⟨(R (R Z254 u14 14) u22 22),(R Z7687 u64 64),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,(R u4 Z1836 4),Z3422,(R (R Z5469 u91 91) u106 106)⟩,⟨(R u68 Z590 68),(R u103 Z2062 103),Z3806,(R Z5670 u106 106)⟩,⟨(R u68 Z999 68),(R u124 Z2706 124),(R (R Z4366 u91 91) u127 127),(R Z5827 u127 127)⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),(R u57 Z2917 57),(R Z5226 u107 107),Z7181⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z7305,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1487,(R u57 (R u53 Z3110 53) 57),(R Z5302 u127 127)⟩,⟨⟨(R u68 Z371 68),(R (R Z7758 u64 64) u94 94),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u117 (R u103 Z1913 103) 117),Z3595,(R (R Z5508 u91 91) u127 127)⟩,⟨(R u15 Z707 15),(R Z2268 u60 60),Z3876,(R (R Z5701 u115 115) u127 127)⟩,⟨(R u86 Z1118 86),(R u53 Z2754 53),(R (R Z4564 u106 106) u112 112),(R Z6770 u31 31)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z7483 u46 46) u47 47),(R u4 Z157 4),(R u4 Z157 4)⟩,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u59 59) u64 64),Z5359⟩,⟨⟨(R u78 Z472 78),(R (R Z7796 u31 31) u64 64),(R u78 Z472 78),(R u78 Z472 78)⟩,Z1971,Z3719,(R (R Z5550 u106 106) u127 127)⟩,⟨Z864,(R (R Z2395 u106 106) u112 112),(R Z4214 u106 106),(R (R Z5772 u106 106) u112 112)⟩,⟨Z1164,Z2806,(R Z4648 u127 127),(R Z6931 u64 64)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7643 u31 31) u94 94),(R u1 Z176 1),(R u1 Z176 1)⟩,(R Z1763 u106 106),Z3359,(R Z5419 u91 91)⟩,⟨(R u4 Z557 4),(R u103 Z2027 103),Z3762,Z5575⟩,⟨(R (R Z967 u91 91) u115 115),(R (R Z2608 u113 113) u122 122),Z4290,(R (R (R Z5801 u107 107) u112 112) u127 127)⟩,⟨(R Z1233 u96 96),(R Z2884 u64 64),Z4716,(R Z7043 u94 94)⟩⟩,⟨⟨⟨(R u15 Z289 15),(R (R Z7696 u64 64) u94 94),(R u15 Z289 15),(R u15 Z289 15)⟩,(R u68 Z1853 68),Z3489,(R (R Z5479 u91 91) u107 107)⟩,⟨(R u78 Z631 78),(R u57 Z2089 57),Z3827,(R Z5674 u107 107)⟩,⟨(R u68 Z1008 68),(R u53 Z2726 53),Z4416,(R Z5834 u127 127)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u57 Z2928 57),(R Z5248 u106 106),Z7195⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7248 u31 31) u94 94),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u124 Z1435 124),(R u57 Z2954 57),(R (R Z5268 u106 106) u107 107)⟩,⟨⟨(R u4 Z335 4),(R (R Z7735 u31 31) u94 94),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u68 Z1862 68),Z3539,(R (R Z5487 u91 91) u127 127)⟩,⟨(R u78 Z680 78),(R Z2157 u46 46),Z3837,(R Z5680 u112 112)⟩,⟨(R u53 Z1038 53),(R u53 Z2732 53),(R Z4488 u112 112),(R (R (R Z5846 u112 112) u115 115) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z7362 u31 31),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u32 Z1504 32),(R (R Z3179 u46 46) u64 64),(R Z5330 u106 106)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z7765 u46 46) u64 64) u94 94),(R u68 Z379 68),(R u68 Z379 68)⟩,(R Z1945 u46 46),Z3620,Z5526⟩,⟨Z758,(R Z2320 u46 46),Z3881,(R (R Z5755 u106 106) u107 107)⟩,⟨(R (R u86 Z1127 86) u94 94),(R u53 Z2761 53),(R Z4582 u106 106),(R (R Z6839 u31 31) u94 94)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z7516,(R u68 Z163 68),(R u68 Z163 68)⟩,(R u1 Z1663 1),Z3317,(R Z5380 u106 106)⟩,⟨⟨(R u15 Z505 15),(R (R Z7845 u46 46) u64 64),(R u15 Z505 15),(R u15 Z505 15)⟩,(R u103 Z2005 103),Z3733,(R (R Z5558 u107 107) u127 127)⟩,⟨(R u86 Z895 86),(R (R (R Z2478 u46 46) u47 47) u64 64),Z4246,(R (R (R Z5782 u106 106) u115 115) u127 127)⟩,⟨Z1177,(R u53 Z2819 53),(R Z4668 u112 112),(R Z6945 u64 64)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z7666 u64 64),(R u65 Z202 65),(R u65 Z202 65)⟩,(R Z1787 u39 39),Z3380,(R Z5446 u91 91)⟩,⟨(R u68 Z574 68),Z2045,Z3782,(R Z5586 u127 127)⟩,⟨(R u4 Z978 4),Z2666,(R Z4324 u91 91),(R (R Z5813 u107 107) u127 127)⟩,⟨Z1299,Z2900,Z5196,Z7120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7264 u31 31) u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1453,(R u124 (R u123 Z3085 123) 124),Z5290⟩,⟨⟨(R u4 Z347 4),(R (R Z7739 u31 31) u94 94),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u53 Z1888 53),Z3572,(R Z5495 u91 91)⟩,⟨(R u78 Z687 78),(R (R Z2212 u47 47) u59 59),Z3854,(R Z5689 u112 112)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R u117 Z2740 117),Z4508,(R Z5855 u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z7443 u64 64),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R Z3183 u46 46),Z5336⟩,⟨⟨(R u1 Z398 1),(R (R Z7781 u31 31) u64 64),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1950 u46 46),Z3675,(R (R Z5542 u106 106) u107 107)⟩,⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z2342 u105 105) u125 125),Z3885,(R Z5762 u106 106)⟩,⟨(R Z1151 u31 31),(R u117 (R u86 Z2783 86) 117),(R (R Z4596 u107 107) u112 112),(R Z6879 u46 46)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z7577 u64 64),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1729,Z3339,Z5395⟩,⟨(R (R Z540 u79 79) u91 91),(R u103 Z2011 103),Z3739,Z5564⟩,⟨Z917,Z2576,(R Z4254 u91 91),(R (R Z5789 u107 107) u112 112)⟩,⟨Z1182,(R u117 (R u103 Z2848 103) 117),Z4686,(R (R Z7000 u64 64) u94 94)⟩⟩,⟨⟨⟨Z228,(R (R Z7682 u46 46) u47 47),Z228,Z228⟩,(R u4 Z1827 4),Z3415,(R (R Z5465 u91 91) u106 106)⟩,⟨(R u68 Z583 68),(R Z2053 u39 39),Z3799,(R Z5666 u106 106)⟩,⟨(R u4 Z986 4),Z2678,(R Z4356 u91 91),(R Z5821 u112 112)⟩,⟨Z1310,Z2905,(R Z5216 u91 91),(R (R Z7136 u64 64) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7294,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1471 u31 31),(R u124 Z3096 124),(R Z5296 u112 112)⟩,⟨⟨(R u68 Z365 68),(R (R Z7753 u64 64) u94 94),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u117 Z1907 117),Z3589,(R (R Z5501 u91 91) u115 115)⟩,⟨(R (R u78 Z699 78) u94 94),Z2264,Z3873,(R Z5697 u127 127)⟩,⟨(R u86 Z1103 86),(R u117 Z2751 117),(R (R Z4561 u106 106) u112 112),(R (R Z5865 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7457 u31 31) u46 46),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u32 Z1618 32),(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z5354 u107 107)⟩,⟨⟨Z456,(R (R Z7790 u31 31) u64 64),Z456,Z456⟩,Z1963,Z3712,(R (R Z5546 u106 106) u115 115)⟩,⟨(R u65 Z843 65),(R u78 Z2383 78),(R Z4196 u91 91),(R (R Z5768 u106 106) u112 112)⟩,⟨Z1160,(R u117 Z2787 117),(R Z4624 u112 112),(R Z6916 u64 64)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7604 u31 31) u64 64),(R u68 Z172 68),(R u68 Z172 68)⟩,(R Z1760 u106 106),Z3353,(R Z5407 u127 127)⟩,⟨(R u4 Z551 4),(R u103 Z2023 103),Z3759,(R Z5570 u112 112)⟩,⟨Z940,Z2598,Z4267,(R (R Z5795 u107 107) u127 127)⟩,⟨(R u86 Z1211 86),(R Z2880 u64 64),(R Z4704 u115 115),(R Z7023 u46 46)⟩⟩,⟨⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z7688 u31 31) u94 94),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,(R u4 Z1838 4),Z3465,(R (R Z5471 u91 91) u106 106)⟩,⟨(R u68 Z592 68),(R u103 Z2066 103),Z3808,(R (R Z5671 u106 106) u127 127)⟩,⟨(R u68 Z1002 68),(R u53 Z2721 53),(R Z4396 u112 112),(R Z5828 u115 115)⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),(R u57 Z2918 57),(R Z5228 u112 112),(R Z7184 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z7306 u64 64),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u57 (R u53 Z3116 53) 57),(R Z5305 u115 115)⟩,⟨⟨(R u68 Z372 68),(R (R Z7759 u46 46) u94 94),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u117 Z1914 117),Z3596,(R Z5522 u106 106)⟩,⟨(R u15 Z710 15),(R (R (R Z2290 u106 106) u107 107) u112 112),Z3877,(R Z5704 u127 127)⟩,⟨(R (R u86 Z1123 86) u94 94),(R u53 Z2755 53),(R Z4566 u106 106),(R Z6790 u47 47)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z7485 u46 46) u64 64),(R u4 Z158 4),(R u4 Z158 4)⟩,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64),Z5361⟩,⟨⟨(R u78 Z478 78),(R (R Z7814 u46 46) u64 64),(R u78 Z478 78),(R u78 Z478 78)⟩,Z1973,Z3726,(R (R Z5552 u107 107) u112 112)⟩,⟨(R Z885 u22 22),(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127),(R Z4228 u112 112),(R (R (R Z5773 u106 106) u112 112) u127 127)⟩,⟨Z1165,(R u53 Z2807 53),(R Z4650 u112 112),Z6933⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7648 u46 46) u94 94),(R u1 Z180 1),(R u1 Z180 1)⟩,(R Z1764 u106 106),Z3372,(R Z5425 u91 91)⟩,⟨(R u4 Z560 4),(R u103 Z2028 103),Z3763,(R Z5576 u127 127)⟩,⟨(R (R Z968 u91 91) u115 115),(R (R Z2611 u113 113) u122 122),(R Z4296 u115 115),(R Z5805 u107 107)⟩,⟨(R u57 Z1239 57),(R Z2885 u64 64),(R Z4720 u127 127),(R Z7052 u64 64)⟩⟩,⟨⟨⟨(R u15 Z295 15),(R Z7700 u31 31),(R u15 Z295 15),(R u15 Z295 15)⟩,(R u68 Z1854 68),Z3493,(R (R (R Z5480 u91 91) u107 107) u127 127)⟩,⟨(R u78 Z633 78),(R u57 Z2095 57),Z3828,(R (R Z5675 u107 107) u115 115)⟩,⟨(R u68 Z1010 68),(R u53 Z2727 53),(R Z4418 u127 127),(R Z5837 u127 127)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R u57 Z2929 57) u59 59),(R Z5249 u107 107),(R Z7198 u46 46)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14327 ok14327)
