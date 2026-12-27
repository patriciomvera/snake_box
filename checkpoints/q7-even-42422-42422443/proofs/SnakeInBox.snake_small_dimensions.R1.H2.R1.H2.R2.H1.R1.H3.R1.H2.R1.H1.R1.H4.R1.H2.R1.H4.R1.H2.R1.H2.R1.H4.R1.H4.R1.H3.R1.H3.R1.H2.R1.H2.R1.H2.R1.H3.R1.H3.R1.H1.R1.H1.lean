import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s30776 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 7010609509406131847194) (lf 90117)) (node (lf 92370051022980) (lf 1080987064797626464) (lf 92370051022980) (lf 92370051022980)) (node (lf 127008023060679) (lf 9298077849736501100602) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960214593576) (lf 1022435873407041568) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1646761) (lf 3441023) (lf 96768163708966) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 112155421147180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302181903) (lf 8265123241897275113548) (lf 5302181903) (lf 5302181903)) (node (lf 8523735087) (lf 16845881406) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 8926167092) (lf 8560262135479863541828) (lf 14161207443)) (node (lf 64324987297813) (lf 7896125293534955274286) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691760790363645214744) (lf 1144039658134208596) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16443580601) (lf 6493920524759159963662) (lf 16443580601) (lf 16443580601))) (node (node (lf 14832328845) (lf 1035940073541779532) (lf 14832328845) (lf 14832328845)) (node (lf 8523341883) (lf 1135024762163740724) (lf 8523341883) (lf 8523341883)) (node (lf 1040471) (lf 1044959917515800588) (lf 1040471) (lf 1040471)) (node (lf 3359011) (lf 8560027921910960783380) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1597575) (lf 3318163) (lf 8117360113933724549152) (lf 1597575)) (node (lf 127005875364007) (lf 1135033558995271782) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094345) (lf 8043744288718243676218) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 1044959919126413348) (lf 893027) (lf 893027))) (node (node (lf 42334217707533) (lf 5234851847) (lf 7674701315354766327856) (lf 42334217707533)) (node (lf 105015240155303) (lf 139646433083436) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178579089) (lf 9372026965513663807564) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192074449) (lf 16846028880) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782145171) (lf 138547525812276) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 8855401021365870575662) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 9371972927815693402198) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056379) (lf 6051252710184853962766) (lf 2056379) (lf 2056379))) (node (node (lf 990895282450497676) (lf 126452763508814) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911309487) (lf 1144046255204073524) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709890896033) (lf 1022438071222370318) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408175) (lf 120956211920916) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1613957) (lf 3359083) (lf 7969930276531855818784) (lf 1613957)) (node (lf 7046897705) (lf 95663149137964) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 8855464078357723643962) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 882802292242808880) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 139646432804869) (lf 7674701319752812838968) (lf 1187857)) (node (lf 7583703087) (lf 1135026961187029036) (lf 7583703087) (lf 7583703087)) (node (lf 14698569923) (lf 1135026961187029070) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 7231790286609372577804) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 1144014369836744758) (lf 5973155865) (lf 5973155865)) (node (lf 12416639129) (lf 1144014369366392884) (lf 12416639129) (lf 12416639129)) (node (lf 68725718556749) (lf 9371981937213971415130) (lf 68725718556749) (lf 68725718556749)) (node (lf 17114808558) (lf 7231916388498450808846) (lf 17114808558) (lf 17114808558))) (node (node (lf 221199) (lf 125353251864660) (lf 221199) (lf 221199)) (node (lf 1441185969646010416) (lf 1144014369366589494) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1876069) (lf 15234924564) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 8117288050842128351254) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598041) (lf 3539315) (lf 7231970443788607258660) (lf 598041)) (node (lf 3959808043) (lf 139646432870444) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947140) (lf 1144026463994495052) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177957) (lf 15235219512) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 1008901982968873006) (lf 8560226102284798001212) (lf 11879456909)) (node (lf 3691421747) (lf 1135002771930906670) (lf 3691421747) (lf 3691421747)) (node (lf 5973401623) (lf 981902372551442516) (lf 5973401623) (lf 5973401623)) (node (lf 8389566549) (lf 7674593209172499939340) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627475) (lf 1144016568860000314) (lf 12550627475) (lf 12550627475)) (node (lf 4094124085) (lf 5637783604) (lf 4094124085) (lf 4094124085)) (node (lf 8523620443) (lf 9372081021903331885156) (lf 8523620443) (lf 8523620443)) (node (lf 3326217) (lf 108861181181966) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 1080981567373705302) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 8855446061760190873654) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 1022413882771505178) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260741) (lf 114359276273686) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548875) (lf 3178841) (lf 104463939911706) (lf 548875)) (node (lf 125355601207428) (lf 1144037459580928096) (lf 125355601207428) (lf 125355601207428)) (node (lf 8486466154191170060422) (lf 981886979388588090) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145191) (lf 16845635616) (lf 16175145191) (lf 16175145191))) (node (node (lf 2885787659) (lf 8926167047) (lf 7969840207837843128358) (lf 2885787659)) (node (lf 26941189349415) (lf 1008918473160097836) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434573) (lf 9298140910026889052236) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194287) (lf 15235317828) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 117656804573236) (lf 8117504250012521594950) (lf 1220629)) (node (lf 1499191) (lf 9371864819434403758126) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 1144046255204073556) (lf 15101272279) (lf 15101272279)) (node (lf 16376463544) (lf 6936651389728249266190) (lf 16376463544) (lf 16376463544))) (node (node (lf 14832378005) (lf 1144026464464650316) (lf 14832378005) (lf 14832378005)) (node (lf 516143) (lf 1080983764853276724) (lf 516143) (lf 516143)) (node (lf 6510321745) (lf 1022399588314824718) (lf 6510321745) (lf 6510321745)) (node (lf 3260709) (lf 96766955749396) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3391845) (lf 7010609512704666730528) (lf 1335443)) (node (lf 8486322024707362447494) (lf 1135039056553410672) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564270279) (lf 9371909862027747311674) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 1022420480646676518) (lf 614443) (lf 614443))) (node (node (lf 13758472331) (lf 9060384812) (lf 8117450194722365145136) (lf 13758472331)) (node (lf 131403519221903) (lf 131948912214060) (lf 131403519221903) (lf 131403519221903)) (node (lf 1008921229187940496) (lf 123151745450062) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132507057660081) (lf 16846094424) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963870386017198214) (lf 139647037456436) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 100617327796375) (lf 9298140893534214635566) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224362949183415074970) (lf 9372081014206750490710) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020088513050675216444) (lf 7231844330904412749838) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4228128795) (lf 138547525812302) (lf 4228128795) (lf 4228128795)) (node (lf 105015844192430) (lf 9371783759039157452854) (lf 105015844192430) (lf 105015844192430)) (node (lf 123709823844512) (lf 1022405086275698708) (lf 123709823844512) (lf 123709823844512)) (node (lf 3244337) (lf 6936669408524805292054) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3539307) (lf 127554087092256) (lf 319495)) (node (lf 15637749927) (lf 1026916379263352876) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 9298194943326812946490) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 936845487771353136) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 95666437521454) (lf 107764488110136) (lf 5435957263)) (node (lf 7583703085) (lf 1135030259721961516) (lf 7583703085) (lf 7583703085)) (node (lf 51132995624981) (lf 1080987063388209230) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007267) (lf 8117243009348296425484) (lf 2007267) (lf 2007267))) (node (node (lf 14563877015) (lf 102263507501114) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665754) (lf 1026922976333217844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 8486529217773582450784) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162371) (lf 101164599672846) (lf 3162371) (lf 3162371))) (node (node (lf 516119) (lf 138547391594580) (lf 516119) (lf 516119)) (node (lf 1597507) (lf 1080963973643927606) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 1022407285433204758) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506491) (lf 8117360108436166410262) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253511) (lf 3187075) (lf 7231979450987862016036) (lf 1253511)) (node (lf 12550758563) (lf 1008906378532012076) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 1026932871938080844) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 1022425979681292348) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 1080959577141149742) (lf 120958896275516) (lf 14027202705)) (node (lf 3959873587) (lf 8043600166933097791534) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 1144031961552699476) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852433461) (lf 96766418878476) (lf 7852433461) (lf 7852433461))) (node (node (lf 14698373275) (lf 112155823800325) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 125351037091892) (lf 68723570860085) (lf 68723570860085)) (node (lf 794711) (lf 1022395190134030348) (lf 794711) (lf 794711)) (node (lf 3260685) (lf 120955809267726) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 1144031962157006934) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115943860034904068) (lf 9298185933928534933558) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1071984270166999238) (lf 1044959918455324698) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3260743) (lf 6493974574551758274586) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293529) (lf 7010501426313609642016) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1035953267681312868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 1135009369000886330) (lf 4899528773) (lf 4899528773)) (node (lf 15638257833) (lf 1022420480512458788) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476770955) (lf 8925904940) (lf 114360350015526) (lf 11476770955)) (node (lf 34637904994319) (lf 5637783596) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192721) (lf 8855446073854818779212) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 1022438074980466758) (lf 1974385) (lf 1974385))) (node (node (lf 10182981044251920580612) (lf 125353251864628) (lf 120960238452816) (lf 10182981044251920580612)) (node (lf 65425170161703) (lf 1080959575597367342) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272265) (lf 9298140915524447191126) (lf 15101272265) (lf 15101272265)) (node (lf 2056315) (lf 82472901722126) (lf 2056315) (lf 2056315))) (node (node (lf 12684796045) (lf 9060384846) (lf 12684796045) (lf 12684796045)) (node (lf 4228341815) (lf 1080987063388209204) (lf 4228341815) (lf 4228341815)) (node (lf 6510223393) (lf 1022408384407977998) (lf 6510223393) (lf 6510223393)) (node (lf 3260711) (lf 8117414150532183326740) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3539301) (lf 7674701306558673305632) (lf 1089541)) (node (lf 3288670247) (lf 1144046255808168048) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 8855419042361449857082) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 936839988602601510) (lf 2056429) (lf 2056429))) (node (node (lf 5301985295) (lf 123154228576300) (lf 114361021104176) (lf 5301985295)) (node (lf 8781442908838841073806) (lf 1008923970718318636) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609772716176) (lf 1008923970718318670) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8892402629997261095088) (lf 15571116136) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214797335) (lf 100064484294710) (lf 2214797335) (lf 2214797335)) (node (lf 828762948696850582) (lf 9298167915131978907694) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555817037) (lf 9298167939321234718810) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104127525053) (lf 6493992582353198022670) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 270359) (lf 117656670355540) (lf 270359) (lf 270359)) (node (lf 139650796011694) (lf 8412634131997808754742) (lf 139650796011694) (lf 139650796011694)) (node (lf 827491) (lf 1022418280415428628) (lf 827491) (lf 827491)) (node (lf 3424565) (lf 7674539171474529533974) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3441009) (lf 7231916400593078714404) (lf 1368199)) (node (lf 12416589993) (lf 112155286732844) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 9372080998813587701818) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 11811971120) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 837765197128482862) (lf 8117423179721670639676) (lf 3288604689)) (node (lf 132503030849681) (lf 1135032458745249836) (lf 132503030849681) (lf 132503030849681)) (node (lf 48933972254741) (lf 1080989262411497550) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 87970325725196) (lf 2056403) (lf 2056403))) (node (node (lf 12416458905) (lf 963872583899070522) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559979) (lf 112155421147188) (lf 105016045559979) (lf 105016045559979)) (node (lf 16980353243) (lf 8855473106447699329120) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 103363622961166) (lf 3514795) (lf 3514795))) (node (node (lf 794657) (lf 139647037456468) (lf 794657) (lf 794657)) (node (lf 13624713411) (lf 8412679167994082541622) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 1022431474689376278) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408193) (lf 7010609507207108591638) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1253509) (lf 3416479) (lf 7674728330355460833316) (lf 1253509)) (node (lf 24741897609229) (lf 918836583665713196) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 1144026463994544204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 1022438074309378108) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 1144009971924451374) (lf 114361960628286) (lf 1812111379)) (node (lf 12550824099) (lf 7896044228741662457902) (lf 12550824099) (lf 12550824099)) (node (lf 972895731106496662) (lf 1080983764853276756) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523800679) (lf 103363488743436) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805797013) (lf 963882476215304197) (lf 10805797013) (lf 10805797013)) (node (lf 8389107757) (lf 119852807913524) (lf 8389107757) (lf 8389107757)) (node (lf 6107619407) (lf 1022407284762116108) (lf 6107619407) (lf 6107619407)) (node (lf 3195157) (lf 6493947549655459119124) (lf 3195157) (lf 3195157))) (node (node (lf 55528894308389) (lf 1080983766262743130) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878448541828) (lf 9372080996614564446262) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 1022408385615937568) (lf 1908841) (lf 1908841)) (node (lf 3457357) (lf 8117288053041151606810) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 91270202834976) (lf 1597573)) (node (lf 127005338443943) (lf 1144039658738401380) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416069) (lf 1035930175722389562) (lf 5436416069) (lf 5436416069)) (node (lf 16175145161) (lf 936838889090973732) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624270987) (lf 102263507337260) (lf 7010609521500759752752) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 125351037091884) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085556937) (lf 9298185946023162839116) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 1022435876628267088) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3691175955) (lf 126452897726516) (lf 3691175955) (lf 3691175955)) (node (lf 105015777091763) (lf 1080959575597416494) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869851) (lf 8855446079352376918102) (lf 6241869851) (lf 6241869851)) (node (lf 1007675) (lf 7231817309306648477710) (lf 1007675) (lf 1007675))) (node (node (lf 846764701211852940) (lf 119855827861582) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8523341883) (lf 1144039658134208564) (lf 8523341883) (lf 8523341883)) (node (lf 53332287299617) (lf 1022425976594284558) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440941) (lf 8117450179329202356244) (lf 3440941) (lf 3440941)))) (node (node (node (lf 565253) (lf 3539303) (lf 8560172043696106668064) (lf 565253)) (node (lf 3825541157) (lf 95661001654316) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443769540) (lf 8486511182484352008250) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056431) (lf 16845684774) (lf 2056431) (lf 2056431))) (node (node (lf 79174434898054) (lf 131950321729580) (lf 127555160834096) (lf 79174434898054)) (node (lf 1450033) (lf 1008926169741606956) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1008926169741606990) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 6051171644292049518604) (lf 974965) (lf 974965))) (node (node (lf 3825410069) (lf 1035927978779656246) (lf 3825410069) (lf 3825410069)) (node (lf 3825655849) (lf 9372026949020989390894) (lf 3825655849) (lf 3825655849)) (node (lf 68725718605901) (lf 9298185953719744233562) (lf 68725718605901) (lf 68725718605901)) (node (lf 1139548160517701820) (lf 91268994875406) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1812127759) (lf 123151745449989) (lf 1812127759) (lf 1812127759)) (node (lf 4094107697) (lf 1026920777310126134) (lf 4094107697) (lf 4094107697)) (node (lf 1876195) (lf 936830092997951508) (lf 1876195) (lf 1876195)) (node (lf 3408183) (lf 6936696430122569564182) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598023) (lf 3359091) (lf 96768029491236) (lf 598023)) (node (lf 3154485291) (lf 123151745187884) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140421) (lf 1008918473160114252) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 1022421581366280248) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 95666571952174) (lf 8117450201319434911804) (lf 10805715087)) (node (lf 131953275027600) (lf 1144046255204073516) (lf 131953275027600) (lf 131953275027600)) (node (lf 1761367) (lf 1144040757645852750) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 7010501415318493364236) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 1035930177937129530) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1008918473160097844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353229) (lf 9372026976508780085344) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 104463134605326) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 1008923973335646294) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 8412697182392592056374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 15234940950) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359043) (lf 7674728322658879438870) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1384593) (lf 3539325) (lf 114360215797796) (lf 1384593)) (node (lf 33538124849165) (lf 1026922976333217836) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465223) (lf 8486466156383682871372) (lf 5436465223) (lf 5436465223)) (node (lf 8523735143) (lf 15235252284) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 112159112134708) (lf 108864805060676) (lf 12013707411)) (node (lf 33538930286629) (lf 9297996778346138517550) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348821) (lf 1035951066443415636) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 120955675049996) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094669) (lf 981896877879017548) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 138546787287092) (lf 1564735) (lf 1564735)) (node (lf 745551) (lf 1130511268005314572) (lf 745551) (lf 745551)) (node (lf 3326229) (lf 6789140490831622602772) (lf 3326229) (lf 3326229))) (node (node (lf 88255274414891845003001860) (lf 1144034161180262490) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 8043699252721969889338) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243881) (lf 1022421579755667488) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244369) (lf 6936768489915630878746) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548871) (lf 3473749) (lf 8560136011600552755226) (lf 548871)) (node (lf 1026913085091496068) (lf 1080987064931844192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127008023044291) (lf 9371864826031473524794) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 1022438072430329888) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7379454317793767374980) (lf 3473791) (lf 7231952430489609371686) (lf 7379454317793767374980)) (node (lf 90673421238057828838834188) (lf 112155823800364) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364581849158054887438) (lf 8412697194487219961932) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449731119) (lf 1022425980218163268) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 5637570567) (lf 118760409858116) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 8043699246124900122670) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691792317210438467608) (lf 1135033558256894036) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443449529) (lf 81373390077966) (lf 16443449529) (lf 16443449529))) (node (node (lf 14832607387) (lf 1080976069681348684) (lf 14832607387) (lf 14832607387)) (node (lf 4228309039) (lf 1144031961552699444) (lf 4228309039) (lf 4228309039)) (node (lf 1040463) (lf 15234859020) (lf 1040463) (lf 1040463)) (node (lf 3424547) (lf 6936723450620822208532) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1204363) (lf 3490145) (lf 96767761055776) (lf 1204363)) (node (lf 6715398561535624495238) (lf 1144040758115811430) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047159881) (lf 8265105217603160948794) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 15235055652) (lf 892971) (lf 892971))) (node (node (lf 9887652990688889487364) (lf 9060335660) (lf 7969849220534656024624) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 117653516222508) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353737) (lf 9372081008709192351820) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 1022438076188426328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 819738705199775878) (lf 139646432870405) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107859607) (lf 8265123225404600696878) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820241098) (lf 8855473100950141190230) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2072701) (lf 6493974567954688507918) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853150860) (lf 131950321729614) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 140200551866551) (lf 1144052852273938484) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709622460577) (lf 15234875406) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440943) (lf 127553281785876) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1105927) (lf 3391851) (lf 114359947362336) (lf 1105927)) (node (lf 11342766245) (lf 963865983540641836) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 9298185936127558189114) (lf 6107521035) (lf 6107521035)) (node (lf 2056395) (lf 1022425978875985968) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 139646903238700) (lf 104465953177656) (lf 1140973581)) (node (lf 3288703017) (lf 1144034160575987756) (lf 3288703017) (lf 3288703017)) (node (lf 14698569875) (lf 1144034160575987790) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 7674512144379207122956) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 1144014369970962486) (lf 10268893333) (lf 10268893333)) (node (lf 101717040758936) (lf 918836583665713204) (lf 101717040758936) (lf 101717040758936)) (node (lf 12839366271999406669900) (lf 9298239996915272777818) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 140204511707326) (lf 7674638246268285353998) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 516123) (lf 125351037140999) (lf 516123) (lf 516123)) (node (lf 1441185969646010400) (lf 981884780365381686) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 57731139018789) (lf 16845537300) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 87970996813846) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869320014184452) (lf 3252619) (lf 7674692301558441803812) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 100060793061420) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939107644646129676) (lf 963882476215369804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980517101) (lf 16845832248) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940557) (lf 1026916381478387758) (lf 114361826410556) (lf 14026940557)) (node (lf 3959857203) (lf 1144009971319865390) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1026938369496236116) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 7231916387398939181068) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111123) (lf 1144016568994218042) (lf 14698111123) (lf 14698111123)) (node (lf 4094124077) (lf 117653516173364) (lf 4094124077) (lf 4094124077)) (node (lf 794715) (lf 9298240003512342544486) (lf 794715) (lf 794715)) (node (lf 3178765) (lf 8117504219226196017166) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 1135024762768031830) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 9298167919530025418806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 1022420479841370138) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342661) (lf 118757322850326) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3211609) (lf 114359544709146) (lf 286739)) (node (lf 1368103) (lf 1144037459110920199) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789254) (lf 1008908577555464250) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404873) (lf 1022408385884373028) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5033271307) (lf 138547391594503) (lf 103365233573926) (lf 5033271307)) (node (lf 26941189349391) (lf 1080976068271767596) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192783) (lf 9371927886321861476428) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 16845930564) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801122323) (lf 119855693643828) (lf 114362497499206) (lf 46732801122323)) (node (lf 65425170178103) (lf 95663149400110) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709622509721) (lf 1144052852273938516) (lf 123709622509721) (lf 123709622509721)) (node (lf 16376332472) (lf 7010438366023221690382) (lf 16376332472) (lf 16376332472))) (node (node (lf 12684894349) (lf 1144026463994478599) (lf 12684894349) (lf 12684894349)) (node (lf 8523341871) (lf 1135026961187029044) (lf 8523341871) (lf 8523341871)) (node (lf 6510321697) (lf 1022401787338113038) (lf 6510321697) (lf 6510321697)) (node (lf 3309861) (lf 101165002326036) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3424613) (lf 7231970441589584003104) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1144046255204073477) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 8265123232001670463546) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 1130506871703568422) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758505101) (lf 117656670355500) (lf 107763951239216) (lf 13758505101)) (node (lf 105015105872015) (lf 138546787287084) (lf 105015105872015) (lf 105015105872015)) (node (lf 1080978823225868432) (lf 138546787287118) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132506789224625) (lf 1044959922884509788) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 963870385950048390) (lf 918834388467810358) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642742935) (lf 9371927869829187059758) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126020317460381850) (lf 8412724223781565628506) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14020088513050138345532) (lf 7674566188674247294990) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 270363) (lf 139646903238734) (lf 270363) (lf 270363)) (node (lf 1144019321196298414) (lf 918834385179476022) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123709823778976) (lf 1022407285298987028) (lf 123709823778976) (lf 123709823778976)) (node (lf 3309873) (lf 7010456384819777716246) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3285391) (lf 6789149506826970382372) (lf 581639)) (node (lf 11879653541) (lf 1135002771930857516) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 9371981919621785370682) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 1022435874480783408) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 95666571739182) (lf 8560226100085774745656) (lf 2214731789)) (node (lf 7583703057) (lf 1144037459110920236) (lf 7583703057) (lf 7583703057)) (node (lf 46734814781461) (lf 1135030259721961550) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 82472767504396) (lf 2007251) (lf 2007251))) (node (node (lf 10805780629) (lf 102263641718842) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550600218) (lf 1080966172666970164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305051) (lf 8855464099248444571744) (lf 15101305051) (lf 15101305051)) (node (lf 3227907) (lf 7010609502809062080526) (lf 3227907) (lf 3227907))) (node (node (lf 516111) (lf 138547525812308) (lf 516111) (lf 516111)) (node (lf 4765294659) (lf 1144014369366638646) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 1022413882503069718) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522875) (lf 96767089967126) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3219847) (lf 8117423166527531106340) (lf 1384583)) (node (lf 12550758539) (lf 1026920777309929516) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301325) (lf 1035940071327039564) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 1130512370738184252) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674638256168252850316) (lf 1135002772535476270) (lf 127555966140476) (lf 7674638256168252850316)) (node (lf 12550856883) (lf 8412535048407959912494) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 1008926169741606996) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072821) (lf 7674674273965792755724) (lf 2072821) (lf 2072821))) (node (node (lf 120409073868947) (lf 112159112200268) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570860077) (lf 131948912164916) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523620431) (lf 1022399588180606988) (lf 8523620431) (lf 8523620431)) (node (lf 3326221) (lf 127552879132686) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 1008926172358901850) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 9371972910223507357750) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071984270166999206) (lf 15234973722) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3293511) (lf 6936696432321592819738) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 7231862355198526914592) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1080989263820882020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 1144016568389845050) (lf 5436416071) (lf 5436416071)) (node (lf 16175145189) (lf 1022424878559035428) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624254603) (lf 9060122668) (lf 120957419880486) (lf 13624254603)) (node (lf 34637770711055) (lf 117653516173356) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553310987325458780586000) (lf 9298167931624653324364) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856913489) (lf 1044959921408114758) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182981059645284720644) (lf 125351036878855) (lf 120960775323736) (lf 10182981059645284720644)) (node (lf 93696104730989123407855654) (lf 1135002771931119662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272217) (lf 9371927891819419615318) (lf 15101272217) (lf 15101272217)) (node (lf 1024123) (lf 5903651735997144842254) (lf 1024123) (lf 1024123))) (node (node (lf 14832279693) (lf 117656670355534) (lf 14832279693) (lf 14832279693)) (node (lf 69823216705591) (lf 1135030259721961524) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555800657) (lf 1022413881966198798) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309863) (lf 103364025614356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 106501) (lf 3359079) (lf 8117423164328507850784) (lf 106501)) (node (lf 3825541159) (lf 1144052852743716988) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 9298140900131284402234) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 1022435873809694758) (lf 1941707) (lf 1941707))) (node (node (lf 81605370723237347941498886) (lf 123154362794028) (lf 8117540266714912718896) (lf 81605370723237347941498886)) (node (lf 8781505959783715651726) (lf 1026938369496236076) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 1080981565829988430) (lf 1728595) (lf 1728595)) (node (lf 1085498367919390896) (lf 16846225512) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825410071) (lf 981884783251111990) (lf 3825410071) (lf 3825410071)) (node (lf 855784546461073558) (lf 9371954891426951331886) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725987057755) (lf 9371954915616207143002) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054703836) (lf 7674584203072756809742) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4228128783) (lf 117656804573268) (lf 4228128783) (lf 4228128783)) (node (lf 4228325425) (lf 9371864823832450269238) (lf 4228325425) (lf 4228325425)) (node (lf 843875) (lf 1022420479438716948) (lf 843875) (lf 843875)) (node (lf 3473717) (lf 8117261029244364079126) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3457393) (lf 7674638258362913259556) (lf 1630343)) (node (lf 15637815465) (lf 5234917420) (lf 15637815465) (lf 15637815465)) (node (lf 44535388921869) (lf 112155823816780) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 15235153968) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 837765197262700590) (lf 104466221613116) (lf 5436088337)) (node (lf 97318457376912) (lf 1144039658134208556) (lf 97318457376912) (lf 97318457376912)) (node (lf 51132995510293) (lf 1135032458745249870) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056371) (lf 6125057699778824273932) (lf 2056371) (lf 2056371))) (node (node (lf 14563942553) (lf 981886982408585274) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 112155823800372) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218701) (lf 9298194964217533874272) (lf 139103322218701) (lf 139103322218701)) (node (lf 3547567) (lf 7231979438893234110478) (lf 3547567) (lf 3547567))) (node (node (lf 15100813465) (lf 981902375437156438) (lf 15100813465) (lf 15100813465)) (node (lf 14161584323) (lf 8486466144289054965814) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 1022435872735952918) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473729) (lf 7674692293861860409366) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1384581) (lf 3441021) (lf 8117450188125295378468) (lf 1384581)) (node (lf 33538393350181) (lf 963872580610506796) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 8043744298613848326220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751535) (lf 1044959920737026108) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812127763) (lf 100064484048948) (lf 120959030493246) (lf 1812127763)) (node (lf 12550824083) (lf 8043618181331607306286) (lf 12550824083) (lf 12550824083)) (node (lf 118761685827734) (lf 1135026961187029076) (lf 118761685827734) (lf 118761685827734)) (node (lf 8523800663) (lf 7674701295563557027852) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805797005) (lf 963882479369502796) (lf 10805797005) (lf 10805797005)) (node (lf 68723570810925) (lf 123151745450036) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523571287) (lf 1022408384273760268) (lf 8523571287) (lf 8523571287)) (node (lf 3227925) (lf 87970862596116) (lf 3227925) (lf 3227925))) (node (node (lf 55528894341157) (lf 1135026961791287386) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649892996) (lf 918836583800078394) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243941) (lf 1022413883174158368) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490125) (lf 87971265249306) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 7010555469509138186272) (lf 1138823)) (node (lf 100617059360931) (lf 1080990363332509798) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973286981) (lf 1080966172667183162) (lf 5973286981) (lf 5973286981)) (node (lf 16175145129) (lf 1022431475628900388) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624369291) (lf 102263641554988) (lf 7231970450385677025328) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 126450682937388) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178579145) (lf 9371972922318135263308) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992432) (lf 1022438075651555408) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5838921751) (lf 131950321729588) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 1135002771931168814) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584816600607743361050) (lf 9298167937122211463254) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072827) (lf 7674539167076483022862) (lf 2072827) (lf 2072827))) (node (node (lf 990879889287708812) (lf 123154228576334) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4228309039) (lf 1135033558256894004) (lf 4228309039) (lf 4228309039)) (node (lf 12986944727638820388896) (lf 936826794463068174) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3457325) (lf 107762072190996) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1155205) (lf 3178857) (lf 107762877497376) (lf 1155205)) (node (lf 7046766629) (lf 819750793317302316) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 8855446063959214129210) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 1022420481317765168) (lf 1958091) (lf 1958091))) (node (node (lf 783705509597364358) (lf 131950455947308) (lf 7674692312553558081592) (lf 783705509597364358)) (node (lf 3288719405) (lf 1026940568519524396) (lf 3288719405) (lf 3288719405)) (node (lf 14698602707) (lf 1026940568519524430) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 6493893502061884063756) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 1080963975053443126) (lf 5972893717) (lf 5972893717)) (node (lf 3825639465) (lf 9372080992216517935150) (lf 3825639465) (lf 3825639465)) (node (lf 53332555767885) (lf 9371972930014716657754) (lf 53332555767885) (lf 53332555767885)) (node (lf 9335178535360133824700) (lf 6789194530728616263694) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4228079639) (lf 123154228576340) (lf 4228079639) (lf 4228079639)) (node (lf 4094107681) (lf 1035927976699084854) (lf 4094107681) (lf 4094107681)) (node (lf 1892579) (lf 1022435872601735188) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 7010483406417541988374) (lf 3424567) (lf 3424567)))) (node (node (node (lf 204817) (lf 3391859) (lf 7231952429390097743908) (lf 204817)) (node (lf 3020251171) (lf 125351036878892) (lf 3020251171) (lf 3020251171)) (node (lf 44535388872717) (lf 1026932871938031692) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 936849884207251512) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 95666437783598) (lf 8560172059089269456956) (lf 11879456911)) (node (lf 1080961229026295952) (lf 1144052852273938476) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5973401683) (lf 1135039055815114830) (lf 5973401683) (lf 5973401683)) (node (lf 1126034062429536434) (lf 7231862344203410636812) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 6107389979) (lf 1080966174210916410) (lf 6107389979) (lf 6107389979)) (node (lf 9224218816401005428890) (lf 1080976068271767604) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1135030266232520908) (lf 9372081019704308629600) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3227913) (lf 8117450176030667472910) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 1026938371710943318) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 8855419040162426601526) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 16845553686) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490115) (lf 8117450180428713984022) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1646737) (lf 3359103) (lf 8117540260117842952228) (lf 1646737)) (node (lf 59926403915789) (lf 1080966172666970156) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523106831) (lf 8855401037858544992332) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 16845865020) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 112159246352436) (lf 7969930296323065118788) (lf 14161191059)) (node (lf 33538930286613) (lf 9371783754641110941742) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691792317210438565960) (lf 1080987063388209236) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7986667575) (lf 127552744914956) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684845205) (lf 1008918475777507404) (lf 12684845205) (lf 12684845205)) (node (lf 4228341815) (lf 139646433132596) (lf 4228341815) (lf 4228341815)) (node (lf 1040475) (lf 1022425976460066828) (lf 1040475) (lf 1040475)) (node (lf 3162391) (lf 7231862348601457147924) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414894044026257412) (lf 1026943869269082208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 8265060181606887161914) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 1022424878290599968) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260753) (lf 7231916395095520575514) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 155659) (lf 3490133) (lf 103364428267546) (lf 155659)) (node (lf 1026913085091496068) (lf 1135030260326170720) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 963880284776317062) (lf 102260219166778) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257893) (lf 1044959918857977888) (lf 15638257893) (lf 15638257893))) (node (node (lf 1006739467) (lf 3539327) (lf 8560118003799113007142) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 963882476215304236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 8486484170782192386124) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 1022431477776384068) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 9060384820) (lf 120959433146436) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 8265060175009817395246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691792317210304249880) (lf 1144040757645852756) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 15638143161) (lf 5682272792713718054926) (lf 15638143161) (lf 15638143161))) (node (node (lf 10805747853) (lf 1135019265209892940) (lf 10805747853) (lf 10805747853)) (node (lf 516151) (lf 1008926169741606964) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 16845471756) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 6936768486617095995412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3514795) (lf 7674674284960909033504) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1144040758250029158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 8486466146488078221370) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 16845668388) (lf 909355) (lf 909355))) (node (node (lf 9887797105876965343236) (lf 8926167084) (lf 104465416306736) (lf 9887797105876965343236)) (node (lf 105015240155279) (lf 119852807913516) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353681) (lf 117653516222542) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 1044959922616074328) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 963853893275631750) (lf 139646903238708) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015642841255) (lf 8412697177994545545262) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126020867820241050) (lf 9298239994716249522262) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 14020088513050675347548) (lf 6936696425724523053070) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214813719) (lf 131950455947342) (lf 2214813719) (lf 2214813719)) (node (lf 140200551866543) (lf 8043618185729653817398) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709823844560) (lf 16845488142) (lf 123709823844560) (lf 123709823844560)) (node (lf 3457327) (lf 5903651740395191353366) (lf 3457327) (lf 3457327)))) (node (node (node (lf 122887) (lf 3441003) (lf 118757993938976) (lf 122887)) (node (lf 11879653543) (lf 981880382318559276) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 9371972912422530613306) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 936845486160740400) (lf 2056363) (lf 2056363))) (node (node (lf 2214731791) (lf 139646432804871) (lf 7674728341350577111096) (lf 2214731791)) (node (lf 62125695672361) (lf 1026943867054456876) (lf 62125695672361) (lf 62125695672361)) (node (lf 981902380672499858) (lf 1026943867054456910) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 111830139851395718072385586) (lf 7231799293808627335180) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 918836587491065914) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 102260219002932) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 9372026973210245202010) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114808510) (lf 8117360104038119899150) (lf 17114808510) (lf 17114808510))) (node (node (lf 4228046863) (lf 126452763508820) (lf 4228046863) (lf 4228046863)) (node (lf 1441185969645944864) (lf 1008906378532257846) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 107598678076773038304280644) (lf 1022401787874983958) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 7231916392896497319958) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1106053) (lf 3309943) (lf 8117414159328276348964) (lf 1106053)) (node (lf 12550791339) (lf 963870381587218476) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301387) (lf 981896874993287244) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177933) (lf 1022421581634715708) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 1035923580733145134) (lf 8117540273311982485564) (lf 11879587985)) (node (lf 3557187619) (lf 6863008546213539004462) (lf 3557187619) (lf 3557187619)) (node (lf 5839052823) (lf 1080981565829988436) (lf 5839052823) (lf 5839052823)) (node (lf 7852564565) (lf 7674638245168773726220) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627467) (lf 112159112151116) (lf 12550627467) (lf 12550627467)) (node (lf 8389107771) (lf 119852807864372) (lf 8389107771) (lf 8389107771)) (node (lf 6510272591) (lf 9372026979807314968678) (lf 6510272591) (lf 6510272591)) (node (lf 3195149) (lf 114358739402766) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 1135024762902249558) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 9371954895824997842998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 1022431474957811738) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162439) (lf 120956346138646) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3227993) (lf 120956614574106) (lf 548883)) (node (lf 56628003266595) (lf 1144037459715145824) (lf 56628003266595) (lf 56628003266595)) (node (lf 1035945575395639430) (lf 1035930175722340410) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 1022413883442593828) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9597722763) (lf 95666437472300) (lf 104464745218086) (lf 9597722763)) (node (lf 34637904994343) (lf 1135019264605519916) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 8412724216084984234060) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 1022431477910601798) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801155093) (lf 123154228576308) (lf 8560262142076933308496) (lf 46732801155093)) (node (lf 31339772698647) (lf 981880382318821422) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 8265123247394833252438) (lf 14564384969) (lf 14564384969)) (node (lf 134155989614776) (lf 7231799294908138962958) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 14832377997) (lf 1144026464598868044) (lf 14832377997) (lf 14832377997)) (node (lf 1040447) (lf 1144034160575987764) (lf 1040447) (lf 1040447)) (node (lf 6510288977) (lf 1022405085873045518) (lf 6510288977) (lf 6510288977)) (node (lf 3162407) (lf 7231970434992514236436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3457381) (lf 7674692299359418548256) (lf 1597603)) (node (lf 1384489) (lf 1144046255673950320) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 8412697184591615311930) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 1022421580158320678) (lf 1958125) (lf 1958125))) (node (node (lf 918813498284261508) (lf 119855693643820) (lf 108863462883376) (lf 918813498284261508)) (node (lf 7010555477762724118670) (lf 139646433132588) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1080987069898653840) (lf 139646433132622) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085498367919587536) (lf 15235514460) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1253401) (lf 100064484245558) (lf 1253401) (lf 1253401)) (node (lf 855785096552530086) (lf 8412724199592309817390) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1810525) (lf 8486511200076538052698) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 8117288046444081840142) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214780943) (lf 139646433083399) (lf 2214780943) (lf 2214780943)) (node (lf 139650796044470) (lf 7896125297933001785398) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709555343520) (lf 1022408384810631188) (lf 123709555343520) (lf 123709555343520)) (node (lf 3375413) (lf 7231817313704694988822) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1171591) (lf 3375473) (lf 7231871364596804927524) (lf 1171591)) (node (lf 12416524453) (lf 1144009971319816236) (lf 12416524453) (lf 12416524453)) (node (lf 14698504331) (lf 9298239979323086733370) (lf 14698504331) (lf 14698504331)) (node (lf 7584194661) (lf 1022438073504071728) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 819750798618968110) (lf 120958627840056) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 1035953265466703916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51133264076869) (lf 1144037459110920270) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007219) (lf 6051252709085342334988) (lf 2007219) (lf 2007219))) (node (node (lf 12416393365) (lf 102263507550266) (lf 12416393365) (lf 12416393365)) (node (lf 94905178115550791936065562) (lf 1135009369000722484) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139103053766861) (lf 9298185957018279116896) (lf 139103053766861) (lf 139103053766861)) (node (lf 3260675) (lf 7674692289463813898254) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 139646903238740) (lf 1318945) (lf 1318945)) (node (lf 97322144410151951708749891) (lf 8043744286519220420662) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130307497435301) (lf 1022420479572934678) (lf 130307497435301) (lf 130307497435301)) (node (lf 3350935) (lf 7674674279463350894614) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646727) (lf 3375485) (lf 104464611000356) (lf 1646727)) (node (lf 837765199679471754) (lf 1080963973643681836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854109071898132676) (lf 1080976068271833164) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399366860) (lf 1022431477239513148) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1204243) (lf 1135002772669693998) (lf 107764890763326) (lf 1204243)) (node (lf 12282388643) (lf 9371765740242601426990) (lf 12282388643) (lf 12282388643)) (node (lf 118761685926086) (lf 1026940568519524436) (lf 118761685926086) (lf 118761685926086)) (node (lf 2007269) (lf 7231970430594467725324) (lf 2007269) (lf 2007269))) (node (node (lf 120409073868939) (lf 112155823800327) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094074925) (lf 138546787237940) (lf 4094074925) (lf 4094074925)) (node (lf 794703) (lf 1022401787203895308) (lf 794703) (lf 794703)) (node (lf 3162383) (lf 5682272796012252938260) (lf 3162383) (lf 3162383))) (node (node (lf 55528894275619) (lf 1026940570734198874) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412634141899923931268) (lf 9371981917422762115126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1044962122311188646) (lf 16845586458) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3342663) (lf 7010483408616565243930) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 90170691190816) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 1135032459349426276) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286983) (lf 981886979388637242) (lf 5973286983) (lf 5973286983)) (node (lf 15638241481) (lf 1130511269615927332) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403045515) (lf 100064484048940) (lf 7674674293757002055728) (lf 10403045515)) (node (lf 91276186993368266130636814) (lf 119852807864364) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 101553901350691461298454544) (lf 9371954907919625748556) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129722499121) (lf 15235334214) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 83572884127876) (lf 125353386082356) (lf 127558113624156) (lf 83572884127876)) (node (lf 93696104730989123407855638) (lf 981880382318870574) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905540248) (lf 8412724221582542372950) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040507) (lf 6493947546356924235790) (lf 1040507) (lf 1040507))) (node (node (lf 14832607381) (lf 117656804573262) (lf 14832607381) (lf 14832607381)) (node (lf 4228341807) (lf 1144037459110920244) (lf 4228341807) (lf 4228341807)) (node (lf 53332555800609) (lf 1022420479036063758) (lf 53332555800609) (lf 53332555800609)) (node (lf 3375405) (lf 104463537258516) (lf 3375405) (lf 3375405)))) (node (node (node (lf 172037) (lf 3424615) (lf 104464342564896) (lf 172037)) (node (lf 7046766631) (lf 1144052852273938439) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 9371927876426256826426) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 1044959919260631078) (lf 1941675) (lf 1941675))) (node (node (lf 96216999387275) (lf 125353251864620) (lf 118759067680816) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 1080981565829988396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 1135024762163740750) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367650955440) (lf 5682236762817187397644) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5972893719) (lf 981884783385329718) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 9371972905825460846638) (lf 1515577) (lf 1515577)) (node (lf 51133398294605) (lf 8486529214475047567450) (lf 51133398294605) (lf 51133398294605)) (node (lf 1139548161054703804) (lf 90169483231246) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 270351) (lf 119855693643860) (lf 270351) (lf 270351)) (node (lf 4228325409) (lf 981884780365332534) (lf 4228325409) (lf 4228325409)) (node (lf 811075) (lf 1130511268542185492) (lf 811075) (lf 811075)) (node (lf 3522869) (lf 8559982887014198624278) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204807) (lf 3482023) (lf 8117360116132747804708) (lf 204807)) (node (lf 15637881001) (lf 117653515960364) (lf 15637881001) (lf 15637881001)) (node (lf 42336231399437) (lf 963882476215320652) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 16845766704) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 918829990421299246) (lf 7674728343549600366652) (lf 5436219409)) (node (lf 131953275027624) (lf 1144040757645852716) (lf 131953275027624) (lf 131953275027624)) (node (lf 102762974726248130400632900) (lf 1144039658134208590) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 6493992581253686394892) (lf 1859795) (lf 1859795))) (node (node (lf 14564139161) (lf 1008908580172857402) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648923) (lf 963882476215304244) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305037) (lf 9371981940512506298464) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 7674701296663068655630) (lf 3383707) (lf 3383707))) (node (node (lf 15100813457) (lf 981902375571374166) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 8855401025763917086774) (lf 13624729795) (lf 13624729795)) (node (lf 8707908163813707907236) (lf 1022438071759241238) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522881) (lf 103364159832086) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1646725) (lf 3473789) (lf 8560172045895129923620) (lf 1646725)) (node (lf 26941055082509) (lf 981886979388424236) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 8265105227498765598796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 1130531062436134972) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 100064618266676) (lf 127556100358206) (lf 10134659219)) (node (lf 837769598262853778) (lf 8264979110216524578862) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 118211594469526) (lf 1144034160575987796) (lf 118211594469526) (lf 118211594469526)) (node (lf 8523800631) (lf 107761535320076) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684894363) (lf 963882476215304199) (lf 12684894363) (lf 12684894363)) (node (lf 16980091067) (lf 125351037141044) (lf 16980091067) (lf 16980091067)) (node (lf 745559) (lf 1022413881831981068) (lf 745559) (lf 745559)) (node (lf 3277077) (lf 6125057704176870785044) (lf 3277077) (lf 3277077))) (node (node (lf 88253503491431971867082756) (lf 1135026961925505114) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 918836584202731578) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 1022418281220735008) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457359) (lf 91269800181786) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 7674638256163890004000) (lf 1204359)) (node (lf 127005338427555) (lf 1080990363466727526) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 1135009369000935482) (lf 7047028805) (lf 7047028805)) (node (lf 8855486620552901755048) (lf 1022435873675477028) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7453250302387237781643) (lf 112159112134700) (lf 7674692308155511570480) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 131948912164908) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353741) (lf 9371981929517390020684) (lf 132506252353741) (lf 132506252353741)) (node (lf 111225344864161882050265136) (lf 1044959922079203408) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 84023517546404981246148614) (lf 131950455947316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 1144009971320127534) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 9371954913417183887446) (lf 121510733439131) (lf 121510733439131)) (node (lf 2089211) (lf 8117261024846317568014) (lf 2089211) (lf 2089211))) (node (node (lf 990895282853200020) (lf 123154362794062) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 69823216672815) (lf 1144040757645852724) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890961617) (lf 1022431474152505358) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522861) (lf 114359142055956) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1220741) (lf 3260777) (lf 8560181050895361425440) (lf 1220741)) (node (lf 3825606697) (lf 918829986595848236) (lf 3825606697) (lf 3825606697)) (node (lf 5302231115) (lf 9298167921729048674362) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 1022421580829409328) (lf 1958059) (lf 1958059))) (node (node (lf 95667176464518) (lf 138547391594540) (lf 8560136028093227171896) (lf 95667176464518)) (node (lf 26941189365777) (lf 1035947767908483116) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430134467) (lf 1035947767908483150) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 7674485122781442850828) (lf 974947) (lf 974947))) (node (node (lf 3825475609) (lf 1080963975187660854) (lf 3825475609) (lf 3825475609)) (node (lf 3825639449) (lf 1080963973643681844) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 8855473103149164445786) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089087) (lf 6936768483318561112078) (lf 2089087) (lf 2089087))) (node (node (lf 221207) (lf 123151745449991) (lf 221207) (lf 221207)) (node (lf 4094042145) (lf 1080963973643878454) (lf 4094042145) (lf 4094042145)) (node (lf 1859779) (lf 1022438071625023508) (lf 1859779) (lf 1859779)) (node (lf 3473719) (lf 7231844335302459260950) (lf 3473719) (lf 3473719)))) (node (node (node (lf 335889) (lf 3424627) (lf 8560118002699601379364) (lf 335889)) (node (lf 3959791659) (lf 131948911951916) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140365) (lf 1080976068271784012) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389500973) (lf 1022438074040942648) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940559) (lf 963865986829303854) (lf 107764756545596) (lf 14026940559)) (node (lf 131953274978448) (lf 981880382318608430) (lf 131953274978448) (lf 131953274978448)) (node (lf 5973401671) (lf 1144046255204073550) (lf 5973401671) (lf 5973401671)) (node (lf 2007157) (lf 7674584201973245181964) (lf 2007157) (lf 2007157))) (node (node (lf 50031738707987) (lf 1135009369605242938) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227823600260169882) (lf 1135019264605519924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510305367) (lf 9371981942711529554020) (lf 6510305367) (lf 6510305367)) (node (lf 3260681) (lf 107761669537806) (lf 3260681) (lf 3260681))) (node (node (lf 87650737709102135901454371) (lf 1026938371845161046) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 55531042021443) (lf 9371927874227233570870) (lf 55531042021443) (lf 55531042021443)) (node (lf 65427989127207) (lf 1022405086678351898) (lf 65427989127207) (lf 65427989127207)) (node (lf 3195205) (lf 108861718052886) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384601) (lf 3383707) (lf 8560262117887677497380) (lf 1384601)) (node (lf 90671650296583557193433100) (lf 1135009369000722476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7449747535) (lf 9298122895628379537484) (lf 7449747535) (lf 7449747535)) (node (lf 7449927727) (lf 936853182742134846) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 8926117940) (lf 8560226106682844512324) (lf 10403111059)) (node (lf 31339638464533) (lf 918829986730311726) (lf 31339638464533) (lf 31339638464533)) (node (lf 103971162662587912732344344) (lf 1135030259721961556) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13798732086115580952630) (lf 5682263785514463297550) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14832328853) (lf 1026932874152804428) (lf 14832328853) (lf 14832328853)) (node (lf 4228341807) (lf 1008923970718318644) (lf 4228341807) (lf 4228341807)) (node (lf 8523538511) (lf 1022431474018287628) (lf 8523538511) (lf 8523538511)) (node (lf 3211543) (lf 7305649324896429572116) (lf 3211543) (lf 3211543))) (node (node (lf 88255274414894044227608580) (lf 1026943869403299936) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821732469624815622) (lf 8486421110491804434490) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 1022425977802244128) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342673) (lf 8117360110635189665818) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286731) (lf 3539285) (lf 7674701303260138422298) (lf 286731)) (node (lf 125355399856260) (lf 1135030260460388448) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035937878814244998) (lf 963872580610670650) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608659625) (lf 15235022880) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1812045835) (lf 95666437472263) (lf 101166210285606) (lf 1812045835)) (node (lf 1433647) (lf 981896874993221676) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 8855419052257054507084) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114734831) (lf 1044959921273897028) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 117656670355508) (lf 127556503011396) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 8855355985369596788782) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622509769) (lf 1135039055815114836) (lf 123709622509769) (lf 123709622509769)) (node (lf 16376463576) (lf 5903633721598635327502) (lf 16376463576) (lf 16376463576))) (node (node (lf 12684894357) (lf 1144026463994478597) (lf 12684894357) (lf 12684894357)) (node (lf 8523341879) (lf 1026940568519524404) (lf 8523341879) (lf 8523341879)) (node (lf 6510321753) (lf 1022398488803180558) (lf 6510321753) (lf 6510321753)) (node (lf 3227941) (lf 7674638249566820237332) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3375461) (lf 101165807632416) (lf 1597579)) (node (lf 8486322021408760414342) (lf 1135039056419192944) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399367) (lf 8855401027962940342330) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 1022418281623388198) (lf 811051) (lf 811051))) (node (node (lf 9887797121270329483268) (lf 5637505031) (lf 7674728336952530599984) (lf 9887797121270329483268)) (node (lf 131404458762415) (lf 123151745450028) (lf 131404458762415) (lf 131404458762415)) (node (lf 1080987069898653896) (lf 119852807913550) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856689) (lf 15235481688) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7896026202252887867526) (lf 139646432870407) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642841239) (lf 8855419035764380090414) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126020867820175514) (lf 9372026971011221946454) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 14020088513050675347516) (lf 7010483402019495477262) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214813711) (lf 138547391594574) (lf 2214813711) (lf 2214813711)) (node (lf 140200551833775) (lf 8412553067204515938358) (lf 140200551833775) (lf 140200551833775)) (node (lf 1013430876934635680) (lf 1022399588717477908) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3522863) (lf 6493947550754970746902) (lf 3522863) (lf 3522863)))) (node (node (node (lf 188423) (lf 3457387) (lf 120957017227296) (lf 188423)) (node (lf 12416524455) (lf 1008901980485435436) (lf 12416524455) (lf 12416524455)) (node (lf 14698520779) (lf 8855473085556978401338) (lf 14698520779) (lf 14698520779)) (node (lf 1663147) (lf 1022431476434206768) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 139647037456428) (lf 8117450199120411656248) (lf 3288473615)) (node (lf 3288702993) (lf 1080987063388209196) (lf 3288702993) (lf 3288702993)) (node (lf 51132995625029) (lf 1035951066443415630) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056437) (lf 7674521151578461880332) (lf 2056437) (lf 2056437))) (node (node (lf 12416393367) (lf 918836587625283642) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665770) (lf 1008908577555300404) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890977997) (lf 9372081016405773746266) (lf 123709890977997) (lf 123709890977997)) (node (lf 140204511707326) (lf 96766553096206) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 188431) (lf 131950321729620) (lf 188431) (lf 188431)) (node (lf 1441184869865881632) (lf 1026920777310175286) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 107598678076773038304280612) (lf 1022405086409916438) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473723) (lf 7674638250666331865110) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187975) (lf 3449251) (lf 103365099356196) (lf 1187975)) (node (lf 11745452171) (lf 981884780365135916) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301381) (lf 1008918473160163404) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484325) (lf 1022424880169648188) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027071633) (lf 1080959577006932014) (lf 118759872987196) (lf 14027071633)) (node (lf 3557187603) (lf 7896026214343152943150) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 1135024762163740756) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 8117360102938608271372) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111115) (lf 112159246368844) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 123151745400884) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523620439) (lf 9372081028500401651824) (lf 8523620439) (lf 8523620439)) (node (lf 3244301) (lf 118756785979406) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 1144031962022789206) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115941660810297348) (lf 8855464076158700388406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 1022438072027676698) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 127553416003606) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548899) (lf 3277145) (lf 127553684439066) (lf 548899)) (node (lf 56628540203047) (lf 1035953267547095140) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 1080966172667134010) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1022418281489170468) (lf 15638257865) (lf 15638257865))) (node (node (lf 10403029131) (lf 95666571690028) (lf 108862791794726) (lf 10403029131)) (node (lf 26941189316623) (lf 1144026463994478636) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192777) (lf 8486511192379956658252) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718383) (lf 1022435875957178438) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182836929063844724740) (lf 123154362794036) (lf 118761215164496) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 1008901980485697582) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384921) (lf 8855419057754612645974) (lf 14564384921) (lf 14564384921)) (node (lf 15571026104) (lf 8117243010447808053262) (lf 15571026104) (lf 15571026104))) (node (node (lf 14832607393) (lf 8926167118) (lf 14832607393) (lf 14832607393)) (node (lf 34638576148527) (lf 1026943867054456884) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288929) (lf 1022407284896333838) (lf 6510288929) (lf 6510288929)) (node (lf 3227943) (lf 7969840197942238478356) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 103364830920736) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 1144046255204073479) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 8486484160886587736122) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 1022425978204897318) (lf 1941731) (lf 1941731))) (node (node (lf 43433863536651) (lf 119855827861548) (lf 8117504237917893689392) (lf 43433863536651)) (node (lf 8781505959783715651750) (lf 981902372551442476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898621072) (lf 981902372551442510) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085498367919587504) (lf 16846127196) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1677910037) (lf 100064618463286) (lf 1677910037) (lf 1677910037)) (node (lf 855785096552530070) (lf 8855446057362144362542) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 53332555817045) (lf 8855446081551400173658) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020088509751603462204) (lf 87970459942926) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 4228128791) (lf 139647037456462) (lf 4228128791) (lf 4228128791)) (node (lf 139650796044462) (lf 8043699250522946633782) (lf 139650796044462) (lf 139650796044462)) (node (lf 1013430876934635680) (lf 1022413882368851988) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3391797) (lf 7305604289999667413014) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3408241) (lf 6936768495413189017636) (lf 1237127)) (node (lf 15637749925) (lf 102258474123308) (lf 15637749925) (lf 15637749925)) (node (lf 981896882577490058) (lf 9372026955618059157562) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8389533805) (lf 1044959919931719728) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 819750798753185838) (lf 127555697705016) (lf 5435957261)) (node (lf 132503030849705) (lf 1080989262411497516) (lf 132503030849705) (lf 132503030849705)) (node (lf 51133264076821) (lf 1035953265466703950) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056419) (lf 7674566187574735667212) (lf 2056419) (lf 2056419))) (node (node (lf 14563877013) (lf 102263641767994) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559987) (lf 1144016568389681204) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832853197) (lf 9371972933313251541088) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 8560136005003482988558) (lf 3416479) (lf 3416479))) (node (node (lf 6509830169) (lf 139646433132551) (lf 6509830169) (lf 6509830169)) (node (lf 13356277955) (lf 8265105215404137693238) (lf 13356277955) (lf 13356277955)) (node (lf 134705543946405) (lf 1022425977131155478) (lf 134705543946405) (lf 134705543946405)) (node (lf 3375425) (lf 101165136543766) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1187973) (lf 3391869) (lf 7305793448880598712356) (lf 1187973)) (node (lf 26941055131661) (lf 1144014369366392876) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 1135019264605585484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 1022435875286089788) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1144009971790233646) (lf 8117504245614475083838) (lf 1543675923)) (node (lf 12282388627) (lf 837765193437495342) (lf 12282388627) (lf 12282388627)) (node (lf 118761685926038) (lf 1035947767908483156) (lf 118761685926038) (lf 118761685926038)) (node (lf 16980549861) (lf 8560136003903971360780) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983751221386) (lf 112159246417996) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8389107765) (lf 139646433083444) (lf 8389107765) (lf 8389107765)) (node (lf 1040481) (lf 1022405085738827788) (lf 1040481) (lf 1040481)) (node (lf 3178773) (lf 5903651739295679725588) (lf 3178773) (lf 3178773))) (node (node (lf 55528357437477) (lf 1026940570868416602) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026930679425286276) (lf 9372026953419035902006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071983720075411622) (lf 1022407286104293408) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440973) (lf 7231844337501482516506) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 7305658338692754096160) (lf 1335429)) (node (lf 100616656707747) (lf 1144039658604183652) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047028807) (lf 1008908577555513402) (lf 7047028807) (lf 7047028807)) (node (lf 15638241449) (lf 1022425978070679588) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476787339) (lf 100064618266668) (lf 101166881374256) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 123151745400876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461164236816) (lf 8855464088253328293964) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129454063665) (lf 16845946950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 126452763508788) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 1008901980485746734) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 8486511197877514797142) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 7010456380421731205134) (lf 1007707) (lf 1007707))) (node (node (lf 14832607373) (lf 119855693643854) (lf 14832607373) (lf 14832607373)) (node (lf 69823216705583) (lf 1135032458745249844) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555735073) (lf 1022421578547707918) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391789) (lf 7674728321559367811092) (lf 3391789) (lf 3391789)))) (node (node (node (lf 303109) (lf 3457383) (lf 7305793446681575456800) (lf 303109)) (node (lf 3288670245) (lf 1144052852877934716) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 8412724206189379584058) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 15235072038) (lf 1958115) (lf 1958115))) (node (node (lf 783705509597364358) (lf 126452763508780) (lf 120958090969136) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 1144031961552699436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107603027) (lf 1144031961552699470) (lf 6107603027) (lf 6107603027)) (node (lf 1085497268139327664) (lf 5903597691702104670220) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214797333) (lf 1026920779524898870) (lf 2214797333) (lf 2214797333)) (node (lf 3825655861) (lf 9298239972726016966702) (lf 3825655861) (lf 3825655861)) (node (lf 68725718605909) (lf 8855464095949909688410) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054572732) (lf 7674593210272011567118) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 516129) (lf 119855827861588) (lf 516129) (lf 516129)) (node (lf 4228259873) (lf 1008906378532208694) (lf 4228259873) (lf 4228259873)) (node (lf 811043) (lf 1022425976996937748) (lf 811043) (lf 811043)) (node (lf 3359031) (lf 84672461881366) (lf 3359031) (lf 3359031)))) (node (node (node (lf 335879) (lf 3539313) (lf 8560081973902582349860) (lf 335879)) (node (lf 1400875) (lf 119852807651372) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 981896874993238092) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693645) (lf 1022420481854636088) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 95666437734446) (lf 7969876248729490063420) (lf 9731956877)) (node (lf 1080961229026295952) (lf 1135039055815114796) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762974726246480931749908) (lf 1135033558256894030) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 6936714439023520940044) (lf 1859763) (lf 1859763))) (node (node (lf 7969822190145161576596) (lf 1026922978548154426) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150620029098) (lf 981896874993221684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980386013) (lf 9298240000213807661152) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 8117423154432903200782) (lf 3178761) (lf 3178761))) (node (node (lf 123156108083344) (lf 1008923973201428566) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161600707) (lf 9371909859828724056118) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 1044959918186889238) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3547567) (lf 104463671476246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253521) (lf 3506557) (lf 107763145932836) (lf 1253521)) (node (lf 33538393350157) (lf 1008908577555300396) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898083468) (lf 8412679180088710447180) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 12617277500) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 102263507337268) (lf 8560181070686570725444) (lf 10403094675)) (node (lf 29140480991253) (lf 8486340039101441851438) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 1026943867054456916) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 114358605185036) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832378011) (lf 963882479503720524) (lf 14832378011) (lf 14832378011)) (node (lf 16912982202) (lf 131948912214068) (lf 16912982202) (lf 16912982202)) (node (lf 8523571279) (lf 1022420478901846028) (lf 8523571279) (lf 8523571279)) (node (lf 3293461) (lf 6493992585651732906004) (lf 3293461) (lf 3293461))) (node (node (lf 88255274378863047984037892) (lf 1144034161046044762) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 7896125300132025040954) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498665) (lf 1022420480244023328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211601) (lf 6789194537325686030362) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335431) (lf 3342685) (lf 7969786161343779700768) (lf 1335431)) (node (lf 127005875298467) (lf 1135033558861054054) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973352521) (lf 1144016568389894202) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 1022438072698765348) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 8926117932) (lf 103365904662576) (lf 1155085)) (node (lf 97318524510351) (lf 138546787237932) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085556881) (lf 9298239989218691383372) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510795824) (lf 15235416144) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118209782161559) (lf 138547391594548) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 8043744282121173909550) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733373595) (lf 8486529212276024311894) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056411) (lf 84671925010446) (lf 2056411) (lf 2056411))) (node (node (lf 990895282853200012) (lf 125353251864654) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8523341879) (lf 1135039055815114804) (lf 8523341879) (lf 8523341879)) (node (lf 123709890961569) (lf 1022435872199081998) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359023) (lf 118757188632596) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1351813) (lf 3309929) (lf 108862389141536) (lf 1351813)) (node (lf 7046832169) (lf 95662746484780) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 9371954898024021098554) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 1022424879364341808) (lf 1859787) (lf 1859787))) (node (node (lf 95667109314694) (lf 138547525812268) (lf 103366441533496) (lf 95667109314694)) (node (lf 62125695688749) (lf 1080983764853276716) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 1080983764853276750) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 78074720927756) (lf 974899) (lf 974899))) (node (node (lf 5972959257) (lf 1135007170581987382) (lf 5972959257) (lf 5972959257)) (node (lf 12416639145) (lf 1135007169977434164) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057741) (lf 9298194960918998990938) (lf 68725987057741) (lf 68725987057741)) (node (lf 14093884496544902529086) (lf 7010555459613533536270) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228079631) (lf 123154362794068) (lf 4228079631) (lf 4228079631)) (node (lf 3825606689) (lf 1135007169977630774) (lf 3825606689) (lf 3825606689)) (node (lf 1859747) (lf 1044959918052671508) (lf 1859747) (lf 1859747)) (node (lf 3522871) (lf 7674566193072293806102) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598033) (lf 3506547) (lf 101166076067876) (lf 598033)) (node (lf 3020251147) (lf 138546787024940) (lf 3020251147) (lf 3020251147)) (node (lf 51132458639373) (lf 1135019264605536332) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315497005) (lf 1044959920468590648) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 981880385204600878) (lf 108864268189756) (lf 10805715085)) (node (lf 1466419) (lf 1080959575597154350) (lf 1466419) (lf 1466419)) (node (lf 7986683991) (lf 1144052852273938510) (lf 7986683991) (lf 7986683991)) (node (lf 8389566565) (lf 90169349013516) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738707979) (lf 1135009369739460666) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548349) (lf 1144026463994478644) (lf 1548349) (lf 1548349)) (node (lf 6510305359) (lf 9372026978707803340900) (lf 6510305359) (lf 6510305359)) (node (lf 3293449) (lf 8117459183229922230286) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 1080981567239487574) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 8412724203990356328502) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 1022407285701640218) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 8117504223624242528278) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646745) (lf 3408255) (lf 120957285662756) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 1144016568389681196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465167) (lf 9371909871923351961676) (lf 5436465167) (lf 5436465167)) (node (lf 8523735119) (lf 15235268670) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 9060335668) (lf 114362363281476) (lf 12013723795)) (node (lf 33538661720085) (lf 918829987132964910) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691792317210438565912) (lf 1144037459110920276) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16443580633) (lf 6051198666989325418510) (lf 16443580633) (lf 16443580633))) (node (node (lf 12684845197) (lf 1035940073407561804) (lf 12684845197) (lf 12684845197)) (node (lf 516155) (lf 1080981565829988404) (lf 516155) (lf 516155)) (node (lf 712783) (lf 1022438071088152588) (lf 712783) (lf 712783)) (node (lf 3326231) (lf 8117306064141126238228) (lf 3326231) (lf 3326231))) (node (node (lf 125905424130211) (lf 1035951068658057312) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821735768226848774) (lf 8855355991966666555450) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282128667113555558440) (lf 1022431475360464928) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375445) (lf 96767358402586) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p30776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51c1a08dc31c12376c01a80ef01a2011c46e91ef044e080c0168e2507de08dc745841b09a21d763ae806291bb1c7439083ab076e3a02322cea91caa1b443228639009e013402880531bb6369471c82b11d2e13c414784e311b9486690c8111243b202c3b8c86b0ee1484e9028d3912b2483407180e7094a1284909521b8a72325290cc41b0a09484e2e08ea91c12484c6c2521780c6028c90ace750eb1484e38f83f30ab63a2c75784cd08be1654633520d8d561c1490680e71cc6484c72a520f8a66483a906c7050d56186c7318e55241a020c0a99213877e3822908cceb0a823202907c5390a6e319a906c639009a191402882b1009e1b4c1988e631caa376c6d28e39061a0a3c46745718ae215742af8561196d15c69068ccd0ae23472906c5730aee32c2686ccb90afa34322b2cd130aca330a905c5670ad632ba698cd312416324c29a8cfca41714bc2988c6e9a6334c4644853b19e548262c58eaea40f12940414b3f85c60ba459f51ff862a22043ddc8670f7547f6373885d90ce217436247af90e21eba3b6c8690ed947be38e86450c721c841d682ae9d671fdc73ac86b0ec939ae0a98e2b81ca020a4accd39240a1b3c31c86c70d5e1ab438491fd04a203a44ac8e6b0106457402985eb1c5628824acc9591cd700fc0208eb31c4a170c745495981d21b1c3848251057247f4041915d0c721b3c2f580530dbe19543638709066a1c7438887211c562564512836507020f043a887269c573acc71c85df1d2d34e690286cf0c721b1c8f791ff1a72184c35786ad0ba21c2412880e90082020c8ae8e2b0e4239ec1b88365113538ae31c86cf0bd6014c3908a2112be38ac1b188be9c5739d471585df1cd5481631c86c70c321ab4901c4330e0d480607380829a7347bc3908d39169239ea8ffd1ef0e4247f473d861323fe310c1b08b96a3ff184c5a4c36f06ca2d228fec6c70e0e055438451fb88fe36928fcc40b08f23a5a4f7c9ef13da020a8fbc9fb13fa020a3c2c7850eb11d763ae811110961dd28fac50522db018c8b6880ea3e71d6c43187f88f0f218c3c351f1942e286404151ef8e420dda69cc71f0e3a35842bd8d38a3db03740415125a24a0f028f5c155010547a612e836b0695479e25d83d708094796199832d01fa051c09251a781ce075c03f84aea06705d40c19032903b1c7434791a68f971f2c3eb881ca3c71c743458742862f1bec18b51e181ca075a8efc15504a247760748082a3b71f5c3e5483790aa20da8bfc62b22fe1f1a8bec719072645f28ecc2bb0531475e43d87c10e7f1c5439f86bf068d4756256886ca3a71a6c15c82aea39f1c641bd917c8d871c641bf815b239e0d2431486c2a3a303a4258808105b9473e1bf9128a39b0fdc74a45e38b66178a8e5c0db0171472631f86d50a510c5e08d8316a38f0dc415d83c4a38b10c4041519d8e4244741ad911f05e20bcc8ce51c3a2da018a88ec7210c8e09a4135911c8eab1d543ca51c18cca1ab28dfc8470c5546f63438740a337152439b86cb0a4521be39086d905e20bcc8cd852a8e9f1d3c43751bb89121a7a8dcc75510da1c9a8dbc2650c9146d611085ea902b21f440a51b38e2619741b882bb0e56208e1e2875190de21c43e842d98ea2208a16ac2d900f20b528d8c65b235946be34087150dea0e7439f51ad8e2a1c948d5c7a723531c5437886790e7d1cbe32d86e10e5d469e1d28742874f0e9c3a151a58492090c2e951a38b7616fc11248418eaa210431548438c560a5c42188710f414686396919f8c5621b443e884090371d4440d519d889a466a0b5c09b02d6466e225802ea3331124222802ea32f0b2434d51958b7a16fc017519390ea1fc642a87f0a3231a6c8c7c86f10e2213a8c6d1231099462e33991898e2a1cfa8c3c2c90d3d46162dc86ef0cce174a3d3d17310f51d4e3a987a6906b219c41a512da25a18aa2f1c3f70bc5460e07082daa30318ac40c917f90aa211a8bec2e9068d45ee0a48122a2f312ec27a517784c20b0414b5175902a45ce43e886c8f4b21543d251718f4a2154441516f81ea04528b6c84b0eb945ae17786db02020cba8b4c3cf080d080e01f82430405459e1908342a2cb014412282a10445458e25d852481f303ec07c86daa2c3109c25551598db213b281ec03d029a020a81cc5e508564562101c1df040540de81b903d082240e281bc417083a40da000c0090002134c1f1515980a245628afc31f05420ea28aec051048e020a8adc3a90d1e0eb28acc227005a10228abc0530856020a8aad0490d2e410a3c2c86b0f0945461219150a2a705440eb515180a2077c113514f80a2091411447e590d21f928a6c49901051b0e361851aa2971c6c33386ef0e69452621a8082a28f217443387c4a28b01dc28a44ad90fa1f02253c4a700f612b288dd11b0a5544c62d886e70cb244c28a1c3370785450640a84b707c21d543ff84d4a27f16e42e847d58ea61f5289ec42f0e0d44ee3958623068d44e6371865d06e61c9a89bc56f1ac944d643f87c390e21f0a899c2e3068d44c60f985c8a25f1c5434082590e7e18ac43f912d90e2210a895c3cf084a1bb41f751298e2e056c1a5512785761a041c583c10e7e44963e7912390fa21ea890c65d06e21caa88fc5290db20d6a88ec52922371304261802ea23316ec34682210bdd445e03b807d05b9) (ReplayFast.packedGroup 6 0x25741b1837720cd148645e86590be216c4419891f0dce0db42e3882b10ce1e6413f825704ba19244ae82eb103a0e841ae86db146614842bd89f2906719642f885b10d9a1b7438085c7123e209c415836d10fa219c419879904fe189412e895d103a0e84519832d0de2082c2f04e2584ba0d8c8e74ddb923e01043888a15015e17c44758765117a361637385b10cb20aec12c836d0b8e09fc502c82b10ce1e624bfc2bb12fd278e1708337062525e63d287c691bb107c106488ba28e1b123cfc87d0f3d02be057875b807e1d9471145f7845e38d2106d21500c502be0208711142a00fc24b89790d9a272448f89e3127e02bc754820d0d121ab445e836d0bee26141f0906102ea0ddc13283a106b91d0e14f82a506b917de038806f093a075a106c0410e2228544e48d85015e3aa448f85f700e6019400b8225143e006403a820d11ba23ac037803f00e6134c45e82d306da0aec827818f20a908360398065002e0894475806f007e0104826828f05a6414205dc063242a029a057c0af0eca083405d89e3127e25e448f89c90dba01043888a150b62125c34486af0d5a0ae445e865906da097c13f879910ce20ac2e483e1130a12743ad83a7146502be10680bb11d617dc05789a68bef23ac3b28ecd117908366c28a1f12f2247c4e480410e22285401e803f0bee07c47c0907509a241f4381833b20b902ee05d820c857b1a2413283a1056d02ee4e480410e2228543b2888b140a0f844c282bd117a125c05d8e150d120a943568743093a376a70ac06f00e60b4a15ec88b007600fc75c80cb1e4102ee037801300ca00fc357868911d602ec15e8f30940b00ec01f80412026032c76d488b807600fc7124765923e01043888e8b1429083670a80410e2228546c28e63143e247c4e4888b006200fc5028ea9041a23ac34486af1da60434031875910d61d9477f8f5387c241da77fc03b0062004c032803f014a472c75c4ed380ca006403a88dd880e2372106cd85143e247c4e480410e2228544458031050e3b3477f810d0216018c3ab875910d221ac3a48765014600ec018803f00823b6c76983dd041a004277fc06f007a004c032803f01763bfa766c28700de004c032803f00e60aec16980bb1e613aa648f8e8b83e622f2502ce1500821c4450a8d851cc6287c48f89c9111600ec0188065003200fc03a8e8b11d61a2435688bd03e6101c46e810d00c61d6443587651d520f844c280a5093a3b340e88a049d5300fc020904d20ea177c8374ea18d0e1d0a745c0b1134d398e50f89c9008217d41ef91069c2b361448f80410e222854032801700e6125c11286890d5e1ab48f78743117a28cc0f98e149c4b03140618ecc9c2b27240208711142a00fc1c6875b20d212741f089849b0b278c49f8d3904421a1435685e9139201043888a1500de004c032801900ea125c4d380bb080a36148de8ddb8eb628ca6c2c22111d6010424e8509130a1c3c1f0831f23c628cc1c580b11ea5278e020871113c628526bcc03f0082412c84285c3210534e634285ea93c70c2448f8071007e010403983370686433c82f85c3219125e624b8979237a28ca4e2c4ad0f9d25fe12c829692f3269c2b5857d140a278c4acc5090e0d237601e803f1f023df42ef8f748e2316e4388475b940a15ac4d347118dda184c2e844978e3a1c7c69c8959092e1c443ad88dd093a27123adc03b0082190c238875b13091c4624b803b0082256430485f11a721c7c38e87110c861c8432a86df1af211c46c2875b12fe25144bc896b070214dc8d64d858dbe19542d889f712c226244e6853906ca0f843968e970b8935e624b803b007e256438f86ab1bb636146bc4ddb807600fc38e8d85118535e644f8577115927164f989c514652376304871f0e3a35e446e89f3146615dc4d349c58ac2281246ec6570be216c438f871d0e221c8436f88dd138936d642a882c9b0b395471282751b0935e64c489790aee25924e2c94d114a25ac4e689c5136a0dac12e8679087e14e48d048dd8dbe195401e803b007e01042d8871107c215042e28d791b6a3854415886710e61cb413c880d85fe22423adcea11d16116c6c2464590c61d6c0314639892a47cc0314497892e1b1c90289590c3618e432286b31a72237471586090d22382440687051bb6398a3c2c0630f0a07d274bc82b10ce21ca6edc72106ee0eec73d480d9d421b1c7158e0901a61c2c754841f027e166424a87f90fee218c435880d0eca141428184d91bb610241e78e8b00720f8426884cd1b863abc81e819301b636146d280850149376e26e8e96892f1b1c90289590c3618e432286b311ba38ac30486911d42382406991fb0e163aa409f859923f23a84754841f0da21364281880d10c61fe424b91691bb613c406d920d828e020a8b4c451080e45a40138e8b08b6361407080aca3f73a84906850f0106036c8fd520da3f23a828f7c2a1044938e61a080829c5739ac497870a8ef721a43bd49358a26020a497c1511c552376026805311ba1c144978ddb1269216e438885b0d89376e7508e9708f6369249ac6d1009e014c27889951d52138c74b492f809e376a46ec051009e1c7c38e86d3066223746ed892f061a398a497c0511c7123764a189350aee24ba322cd3912b2481490986c7241a1c2c35586090c36170472a8ea90c8a020c81e812d02a2)) (q (ReplayFast.packedGroup 6 0x3dd630d833f0e113ca6035801f04093bfe027805106653b6e7948fbd03723fba766cff11f8206e479647c18e263b6a3aac7550f813ae636584e70e15398e2d888270f5a171c18185f1066a1c2243dc6df0caa16c438988270f5a21b42e4830709a61cb2416c6df0caa1c9e389872684db16ec42340af905a01043888911015e3b3476987130caa1b7c393886d10fa21ec0578e6304da3b34769882d11ee0ddc1c08eb921a5398e057826d1d9a20b40208711092e398a769c37106ca2262731c6890e26244447b8891124a195436f8365074e23cc7318e249d9b02bc24b826d105a2074492826520ea1c4c020871112221b7c32a872710da21f443d8eb91d9a01c403986cd05d623cc1a183870e1246a430489169d9b0d740b4857b12153ae61bc91a9122e16ec7694d798a72387a416c0af06de20b46bc83771cf135e641685bb015e0dbc371826d00821c440388073103a35e41bc83a106863dd26bcc26d105a207431f86410dae16ec057836f0dc60104388803b092e0d5c1ae8169030605d423a8eb912fa285c507865b1d5120b6057836f04da01c40398497105a0ddc6bc83431dfd35e61b7868900821c441d38ecd1af2285c4ab838121a535e61b7803f1af2419c86981f30702226276cc7b30f3721543cd4ecd86de1b8c020871106f23b4c808836f0dc600fc32a8d791bb6419c0f988b69af300fc83788c2905b02bc136807100e63b341a1901500e201cc1a1826d00821c4440e882d142e24dc19b8387218520b6136881d00e201cc1a18265015e0dbc0208711092e3b6477f882d0e121b341ae816902ea060c75c482d8caa0dbc38986e30e4e21d442a882d0b6217c430485c71af207cc82ac38711293b66038807306863b6280ac3a506f20dbc37180410e223b4c7bacf752023285c82e88b49eeb35e476c4ed38d1218242f582a1209535e6371865506de376c01f88b71da635e277fc03d007e419c7c982fd217d3b6601f894111863b4e19b81f320bd3b361368265015e0dbc371868900821c4424b83a705d60e841ab835d02d205d40c18eb9142e22d432e838d1bb6283c30491b49d733ae41c6803f118627dc0f98ecd141220e44c4853920fd20e601d804110713b360e890149d7319541b786e3007e010475c8ddb20da3b4c0f98609116d3ae601d803f0082230c0f990111db241a483581d108be28244c48839893a11da136c0af00821c4424b883904da3ae47ba426d815e1b8c41c826d0b760104388849706de3bfc47188e50caa3b348de88ee9e4307447034eff84da20e4057836f06ee18dc037803d008201cc7338db320fa0b4c3578e3b0e0a0aec73784d1114920e613685bb015e125c41c8eff1192019403991a30b7623cc71b820f122d3bfe02087111e4224444648917124a195436f838b20ed20e613685bb015e010438884971dfe415402087110b7646f441c507d807a00fc6d98e1105fa395a77fc0af06de1b8c13685bb00821c4424b8f211dfe41f41c588e311ca1954754507d807e388c01e8dc105fa39841b78e7900e201bc009806500e639fc1a99167016e37ac6ec81b91b453bfe50b88ef00de00fc03982d3118607cc15d8e0c84db02bc24b826d20f93ae675c87131222232447b86550dbe1a041b28efea0fb01bc039907d122e0b4c825507d9eea23241c580410e22244436f865520ef376c83ac37111213dd68de892484db02bc020871100ca005c039826d0446211c7ba905580e201cc1a1806500e6005c11186e306de415447188cd11ca19541c38ddaa0ab0dbc3718713071635e437a8337224e421c10788b69af324dc49c86551bb520e603880730686019400b8223128223bc50b8a2307060b8419b85b10cfa1be41078d79062617c43df85e10fae20e2826c261239d1ca638987289efb09848994f7580821c4424b91bd1efa285a423c6091a7109b61369055015e1b8c020871100de01cc169904b108e238c45a8a0f06de0e2c32e8dda908f195482681f306e616c4037807305a61b8c389803b007e0104393906720ee3b7c82c887504de0aec42a818f11ca211c83f86790c56117c21d847511a909b624b91bd00821c4450b80af00de00fc03984970b6219547ba82d306ee412c1364f7580de00fc0398f2111de0b4c7ba5055815e1b8c020871100de01cc24b905511c60dbc8de8a1707160b4c45a904b20bb19746ed8a0ea0ab02bc371806f00e6125c32a82d3209641741bb90550caa16c401f826d84da0dcc837c1f320cd09b600b801304da1c4c4618899111a22dc343836504c20b8c1be867d0c920d1c21d917ea0bb01bc03982d30caa1b8c7908f7d20ab41341b981f3007e405482c82bb076e376c472504d8dc6223445b836f0716376a825c6091f031a143574f7d80de01cc169803f11de3dd646182bb03e64162790c3a31d413bfe1308edb8e4e45cc8eb4ed3a1ea170c87647f590aa1fd2766cddb1d730e2c1c088d09d530e346ed4e8b83a20f0a731d1b90f8138d643c87d50781376e38991ab0e4d361626892188eb7082c15740af8eb602ba3b2c1f31bb514860f98d84815f01043888a15117a02bc2f887650a4224fc48f8ddb8cb216c4373836d05c20cdc2e389f3860620ce41688550f6514863b28ddb0d1202bc3048a1f00821c4450a806f0026019424b8521057220cc13283a101720aca419c8bd007e) (ReplayFast.packedGroup 6 0x5a48ce525f86c609741a5525d86a60eb292dc4470a9e14a292cc37f2481495e43f874f0e49495632a86df0e49494e0a8808297ab111c5ea525187a60faa927c68b0e81493632e83710e4d492e3eb87f8a48b18148d1c5e90bda18b434691a3248a088a3d3c7a70e4d49260f08200a48f0374159524583be174a921c2e306d2490639391d5069148fe3f888028aa7154c8fc460f8a22183c383523d8aae1cca91dd043207e11ec79752398aae169291bc3e30fc6018a91ac6670dde1cca919c375075948c6214842b0e0d174630a85d0a427199c909522f812a02da916c6eb224210dc385522b828e048a914c6eb17b5489e12a861ca44b09441a1522384ca0d5a910c61d0e0d487e0f98866a433025405f48718cae21c290ad1750e591dee08e877b0e99484e377913ea40b0dd48fdc5570e6d47e63358732a3e702548da51ef812a02e28f4c6330e65479e3478740a3cb17148f1c4d523af201441751cb8aa21cca8e4c65b0e4946fe335854d0e6546f606e80bca37319ac39a519b8ab219ac39c4f7d894e2f6e33585590e652f562a38522977b2f547be87410c762ef42bc856d17b62f848b3c4bb0a96148a89dcf2f035e3c42893c24b041144863758708a23f094c30e511b8056048a7becbef0b062ef2731c0fd024524be27984ed097e048a43ec4bb0a4521c61f085c490d71954396486981b602f2433c6e71cc502ee01980ba90cb1c4c89d4099809a0262431ceff23c9218638f911a90bf1c5489345d18b72174242cc71f23352156390911e8bc316cc2f043a78e3a0e9a3a1c7210e85214e38c8f7c909701448f7484984a224ba422c71923d120fe3899120907b051c8b3482981c20b721a5c719069517162d885c4821f00d408741fb806e07ea0fbc03703ed07e601b81f883eb00dc0fa43e580720f921f1c03907c50f9e01c83e6814700cc05140a580660292053c033014d0476023811c8167011405942138092084a108c0490421044e01a811287d300e41f441fd806e07f210ac0490429044601a811087f7012c1fd43fd80960ff21fcc04b07f10ffe02583fe8f2f21c43cb482590e220a23c1c87d0f051d8643e87608ebf21f43af47b790fa1eda008c84b00211f8642587e08f23212c3c8478990961e223b4c84b0ed11fee425883c8fd3212c3fd47e790961fa23a5c8630e951f7e43187de8f1f218c3c7477390c61dca3ebc8630fcd1efe3eb87be8f6b1f5c3da479d8fae1e721e6c8250799201641288048fe720943f9482b90aa46fa410c85510a5077643381dc8f63219c3d8480190ce200240fc86710551f363e6881e8fc71f343f148138f9a204a3fec7cd0ff91fb63e687ec8dfb208437e47dd904220fa3d5c8210f551e4e41087928f1720843c547db90d61f723a4c8690e911e36434878c8dfb219437e46c590c21b123ecc85f0d891e0e42c86c48c5721243154781908a18aa1e6c7db07991d863ec83cc83bb1e0c0ee475f8f020772031c76100c51d663af80628eaf1d64031474d8eae018a008c74d00211d2e3a58010868f1c641a343498e320d221a6c71906991c9638987248e5b1c4c396472b8e261caa28dc7170a35171e2d885c68b9316c42e450ed80a643b2842c04d210940462de9010a2f7013c8bd4ea18e3a3a828dac04d239534e62dd8d389073199441c44978e36125a8d5c05323cd469638e91bca34716e48d2516f807a45ba8b1c71f22c540e6124903884470144111422580a20892113c051044d08ae028822a8813014c204440d80a61032203c053080d101602984048817014c20547458e3a1d123a3c71d0e8d08a602882288a4f1c7c29345258e3e14921aec72106b914ae38f852a8a471c7c29145298e3e14a239bc71b0e6d07a62df81e887b316f41ec40bf809a02fa2f7c5bb0bdd04960278124824f013c093412b809e04aa094c04f025102f602680bc816f013405b40b9809a02e2056c03b0159045601e81148247013c09145d38b72174a2ebc5b90bad17b62dd85ec8bd716ec2f545e98b7617a2100c03f0401082601f8208840b00fc1024207807e081a1f6c04107d90fae02083ea87e301041f843ef80820fba1f9c04107e50d5e390835686b31c841ac435b8e420d6a89cc713227117562dc85d48bb316e42ec473b8e361cea39cc71b0e711cd638d87348e671c6c3995107809a441a834c71320d13ca601f8f288e23198438851a18e3e47228bfc051234544ae020912a9dbf18b43a0427384ee09cc76f4bd597aa15fc5de501983a2408a3a4c74900211d0638e8740813302dc04b80990c913fd6031810f0ee21d6259bcff52032069c79c4ad79ed6069c8074a4b95ae0b041648a4a95af2cdc15d8ad687af10242de83d70db545ce36d810722d112f6320826b04d21b6c25e84bf005d45a632091689b0b04ec01c8d84a2d318fc04e9194a28f40bc85f83bf213d44ce0d1819d011e02b22f0c6790bc1441e06e9084a1db0f5420350c98d921c1a842c0990171420e13283a1056541de02680510561211e2dd8221108d41d637685b90ba61c241268fc0a0df1bb43098706a0d719640f9827ea0d31c5c38a8d46a02b405482fc05309e53ef61a08fbc8ba31bb489e85d0a0bb1b2c385501589e613bc1eb8406a02310a421783d8926b144449a4ff18292051c3854fef8d9a3f06383870902aa0d0a7dec33f0105))) (q (q (ReplayFast.packedGroup 6 0x12c7b0802b005203d420485e79e06012c7b080491e72179c89586ed271e3d7479a84d10b86270a489c04b1ec2012479c90391ed60ca40a4812701ea44ac38186ed1e063d747a482030bcb3cd417e85c312250ca60248f3900963d846d28da322d605242748429266a013c19483230e1217941eb516ba7263cbc0a28da51b4645ac9cbd333024545ae9c98f2f028a012479c804b1ec236946d1832b06520c8c8b5939702494e4e0248f3927260cac1918f59076a3d229c9c04b1ec2368c9c98da5266604ac9cbc4eb0db54e4e0248f39272e012c7b0832903ca4e4c1135397848a091c7a383bf1e914e561238226a72717943835307a60e048a8b7c14322dd4e460ef8200a71f0814101824f0bd54e362ec824f227d2bf6246848b15f94e2e07080e908e14e2606c922ea70f1aa43518648a70b111c2a3852690df1b64437426b8c8e09a41358860a6bf0f849af53838dea46229c0c4470a454dfe1268208a6fb00a4102536984da412c35b824526d11ade34286090d591ad635b862d0d694dee332849d0d594de60a28124a6ef49348c79196a37f1bac8df5375828e04a29b9c87510421a62437c52b089a21ba9b8c74f0e4d4dbe8ed888523114db61c39188a6d717cc3389196a6d303a41695367859209fa1abc2eb06ad465e3299196a6cb115c140526ba5e20b849355363a4a20fac1e784eca6c336d440c535f8b8a11849aec7f3105d44f61f9843122794d6e1278208a6b310c41f953578ce60e0497c5355938a0f029a9c2c907814d4612e8346904b2094427534f82a64d3607381d6a69717cc2e253498dc60da43935347829e14529a2c169268712ec92d5137a26e35429a0d33b029204948bd84e7064e4ce299ed33d26822a942998aaaa68314bc29e8ac0a67f186c0578082a67b2a9c55c853715914cee07f810126731bfc36d42938526084299bc2fd03e94cd60939333820203fc36d530d82924c3223bc5ef0c3911be23b863308dd4cc61768342a65f0bc4134835a953710441e5811115360f8a352c78d04220a1c05b46a18d4a1a84324477f8fda1dfa996c4d107960f8a3d5c7590f560b32995c38b06fa0e0c5d447e387c61f8c3b55329810201fc1a1532783a24112992c1d120854c8e23584b0a63f038c257531d810201f428a52b380fa4aca95bc15303ad464616d825104a61c3a80ccf650382402a54fc62d0c7611ca54dc7e30ef1123e24782c90582479c548c56d147d22860408079095d17e62f983e4891f479c3488585091e4c7498f90b5086612bc0739018891f479c24784918d220b52247d24f23ce07443a0866f0c7a1d14858902309161244246848f0b1a162485a90b7031a3ba485b818f031205dc7c485f9025e04e47e5909706420ea48bd80ff06b517e685b85f9031e06240bb909f1f123ffc1b680f1010e4adc08745f99536228454080bb0ab217e454f8a910dc2193c8c85321882e191298fc5850b1e469c811531d81d212bc98dc08105b54c668a18751262f193c371836f0e4d4c5634682210bd50f1e1e3869b10421f4a989c3f307d61454010861712694ba606b92e8a623040c36d47a98ee61ea2987c59d0a294c362748124a6171bb42e95309863a1b6a983c3290db54c163c387670145172e2e583eea60703c4088478b8ee204423bbc78b0eed4ade95b80a48167021405953019cea029297fc08d01ae02e239fd123095a1cfa97ec7d10f9e1f0c891873ea5f71b5c19852f98e324be441587c711061cfa97cc6bd0d824bde8c49135a26a0d1a97ac24b040946468c88724a5e7093410252f185c20cdc18152ef8dc214f439452ed81ca454a8e2c04123892d365a6836314bd4bae1b6836114f94ba604680ac9a5b34b467c853319dd34b629e85371a594b9e25d84eea5cb131436d52e394ee0dc461e52e19116214a961d2c307814b7e74b85c49ef700d401c80371ef538ce7478e330bbe3a9296ec4cf02214b6e1908128a5b31d643ee8600897312e425a8cf4a5af19743708726a5ab098414c52d3811a02da968c1d903e94b3e15280db05a5293e1b8836506de293a966c041007611c2965c65d0e554a663909298a5630bac95852c981b202f23bec10f0ee21df2963c1b91e4d4b1631a835aa5871e5c3e852ad870a4ab2960c2e124ed4afe3a89142a57b0cd41e152bb8476470a95cc65725154ade3b48774a56b0b8c1b08348a56701dc16d52b1874209941ae52af887e118a956c11b0df60c52955c6eb0e0d4aa63758734a54f0bac1d087bea54b196c39552a381fa04928d9c38923650c5619b82e106294a861c4825924e11efe13287bf24454a7e607848717fd4a761d18746a53718f41ae529985d61b6a94bc3db0bb14a560f986e70b8d4a4e1b48852a5231b8439443a78d1e0e9a947c6eb0e15029e06580a6a51b07cc181528387460bac9418746a5170f842e4528996b6121c5b5514386de450a3dfc18306b90d561aa86da8d8b1efc36252878ea618aa942c4bd06b549163769244a4f31b8c32e9278a50718f4940c35d03060d5a93fc08d005d49f60a18122a4f7083c14b527986e61cb293bc5b30df2217262ec441087e317293ac6e30e5149ce12e836b239d49c6058868305310c5e1748316a4df0ba41a4526d829204a2935c7b50d8949a61238228a4cf0aec1e0526580ee12c2931c1450245498633483eea33b) (ReplayFast.packedGroup 6 0x193ca1e53f38c9e50e2908c36324214e0e33993828a0b108c28253cb885a510a900c04f24010a1609c8284a66f08bc9e5532d826e04423b0c415265916de11c93368b6b16d43b041dd8b6e07723afc5b70ebd0f362da83cc8287050c9f953038b464c0a968c22f25a151a60a681148167030c05952db828e4b6a2f0c6f10bc1212e122884aa8cf09444144055808a0152a32c42f27354dbe21390ec892f18c424b517d87264dbc8be546386de0b0471a9316a8c30e8c1ab5257a4ae4e0aa2fc7c91036146a90ec13b243951761be935527bd516e8ed88790e5151662568346a8af111c2a78526a8ab50242f44cf7954e196467b865d19fa197c63394538ab248d297bc61f0c464bda8f5c25123d5506e1f680270159459642d87b9062513fe18f916489f70faca0d83ee80c313ec03084fea8a30e84169544f810201fc1118029024d5136040807b05a61a2416e52dd81e204ec96e544b89ba1634281450582821412a24c0390fbe191400183e2a88f036c917544580420fbaa21c04101c611a4041802107d93cf60718f3ca293094c8a446498cca1922a20c65b087e14e42305201828a480214fc16502c2465204cc29f01b60262a1fc43d08c150f6164924d2877463c34f543985821a6a2a9c6eb0aa550de2798eb909d950d62de85bb0daa13b4a19c427080d0ad615a8cb70af2344a15ac57f0aea330a156c2b50c7a0ab214cc677053150c62d98671108150be3029314a85b1bac39b45e78cce179aa15c145024a130c2915261a4c211caa14cdb50b91488e1759222a69719349a5542781b247ba9f4c1f3209d00269f48479001150960a383210245508e73a9402a62319842e94ce38b86338a79ec46901591f760e08f3c8bff1f742ff4105820a4c42a10c45d283b0214a0e541f80fa01e40eb541d81860292a0dc6690ba550660ec8210a82f10a404154158e0603e2a09c427080950468e1880f0a05503e06e80b88f17021c067820d28091dfe08e877f07f91406280878b1015503621883eea81710ac20443c980560f2409284d907f150261e7842507d5501e2178514a80b033c22d80a4a807021c05240098ff21fdc3eb8e750012104c1fc540184aa020a9ffc15301b2075a9fec24706854fee30986610d5d4fe69998124a7ef0c9c36d53f588b20f8a9f9c0f502494fc618c86daa7df093c8ab400980120292990c04b26414fb600a801d01054fae009801b01054fa6209847909254f9e22f80a4a72301dc03c831906854c0e21980e7095148de02583cb246d024e09b93028123024404986488b9710c42e5424384864e429f2c32b22c91d7601a875ca7c7052495153e18076037c04153df86c20df442952118702097439f51258dea0e1c19b91252311483e1e983f09a63483c69892110a7a14fc632520fa41e34c2154c55b0306452a14fc29f055219229eec0f109a62a6a142c0f105fa043a13ec27d0c460a129edc79304254f660168204a7af00dc09a804708464aea9eac0f10276133c90ec111243a13f29e9c0fd22f5451603d914483f308bc0ec81f8a7a312bc25493cf8cca11d28a4c0e922914f3601c841b238536b66d685df1b6d4ef604a9194a777013c02892fa9b634ef47078e5705fe36c274ecda902763802743c2fb0272043a742ce851d0e106474e45f7a77617dc71053cb85fe4b429e4c13f026e36ea9e3c0cb278b021c05153c38b7216fc97a53c181aa031c6ce53bf85fe2dd29ded3bd1b660be46d553bd85f60bf470853bb847608d47054e8588421074742478583b21e129dcc0cb01a635f26c8c049008a36429dbcdb709c6369a9dac0f11b094ece06191c2a76316e42df92f2a75f12b43d64dfb8b8637ea9d6c04b008e373a9d5c6d509dd4ea62698b74a4634e9c70192311c014e9e9d385990b2e3a8a9d3ce9b0b2a3a629d2c3e11d114e8e2dc85bf2743093c10251e58cae0f848f2539f9d121344753539d9bf61344700539b8b7216f41f753998b7216ec913911f1ecd1f763ee8758a727038c359538f9d4e3a7c2cc8e06a64717cc75852318b2637fa72fce211b7e0bf472f49ff8b7216ec4ff89fd0be6280a901c0e3264545b607184a8a2d71b2421a9202a2a31b249184cb18b0632c281cc6e70b860c0a686c73d0ae234326facdf51bde0bf46d44f679c0e39841df8e529b4b091411249c384aa0d0a489c5b90b76240e03f807d0c39222625486b28e0303a425745e78dde1cea2f2c16702c600ba1f3c9c50789015602380551e210ca68b684fc83cb18b431a82b280b3079417a405580923ce402a83231e920ca40258f6122de3c0c02c8f6722561bb437f8f5d040617947b54059a2de3c0c0248f3900aa0c8c7a4832907ce134402c8f5c87cf012479c890305fa3cd4376820280b30ca4025912b1ec10156194804b1ec201548958f5c80ab45bc781805900963d842f384e91ece136419480491e721344444890307ce01542e082031e6a170c17e8f6b0e023d221f3c04f0b1e16347978f65028a039c041915d04863d2417e8f3480b3012c7b085e709d23d9c26c80491e7210042158427084a45447b58f651eba3cd42c685c300aa13448b78f0280ab000c02a805909fa0f9c3f0880e8bcf0ca40248f3900963d8481c8f6b12263d9c4e1807f0102049c01480f50bce089a4e1c9131ece012c7b080491e7240e47b5812b0652)) (q (ReplayFast.packedGroup 6 0x56b65c8848916cd56ae3a2915ba2b61d02ad4d2110f29569e3318732ab4b475442255a38cfe55f2ad0c58318b1566632f95988c4f1f0c313912cab3f148c0c1852aa4f7096415d927aab3b05a42a894b6ab3712ec29555998cfe10f497c52678ea2499aacbc4ad26a156561c5958ea5430aec95054558d0a5152421c5b30cfa083c42154558c06515489f5593a6b20fcc21686acaae3557456382bb165d3e867d0911309a24412971d57125c5564697b946ca30f194c8c3558f8d02462268bd1a91a2d56360b492b0ab1705a4a2b4cb18b0232c2961c36d28ea0aec9615589ab0a561e2c1857b1971561669985791999516ea2d8852ab073d440da902eab0356045c9836d159156061b7837114b146de34491b6aaff439c86e84d11f2555f632e83710f4d55ee218939aaaf310ac2795577a08e43341df90b6aaeb0914169557383823d42ab8c3652adf0d8c564556d8e3a1a3c8db556b888e153c43e531b80f64c6aab4c66b0ab2559e1ba8738aacb48d41f7511d82d24472ab1cf51038e3f52ab0c075008200ec03793d12599499e1b89266aabf10b41f9555d85920b04523555b8f6e1f3aaacc1d10789555e1ba9222aaab1a2c2f454ad858252b2aa9c42f07e555461be884f109a215c3e1879f0faa537aa2fc25d06c6517aaa7c2c10cee1a7aaa6c041007e1762aa5c563186155260e883850785551e21e94e6aa8b019c017416ba92a086c0b542818cba493415d8259050221d2aa1c4ad29d5550609084bf020d54fe439924ca4cf0e0c933553d8a8214dc645553ba49a47549a854cd88e6533423a55398c7e1b6aa9bc6e10e2654d625a94dc8c4f189c36083468ec71d243b155338a124b9aa98c4df10b954be2e183e4aa5b00ec01e819aaa572f741c18b2aa93714dca4d55298dda4e32a93c6cb0e1954962108644aa470f84a1f5521956e15fc550551f8842124aa8ec41b2821546e1b88a7eaa332b4c2f98ad4aa2f15e455055158092011414d54ef87c253baa89c485287154468ea924caa1f0d94a86c6e10a6e1ca4361886caa1717c498a46c3895a20541b286c2aa13014402985eea9bf0b0433b834b29be4b52a83c7272a0b538c43646c38a6e1b0aa81cadf05762972a80cabf05762c9aa69c4b729a553fe1c492709d673acc24954fd870a4d4e926875126a553ee2a5816922c553e60b494b6a9ef03c408754f5806a00e426b529d8cd2175294dc2eb07464a6c94e535386e24d4aa6ec5b329b953ce1bf8346a90b0bb4a4247cb86fe056ca5a87cb256953c6244943ea3af475c2e448258dca19444128870a9df135c9578109013e0662445c71905d2389437d888a8d270f8437285b1087e14d43288db50fe220ac438869308c10d2e1be8261069553b61bd926ea9d70dfc9a854e9a6ba4abaa2fc37f28bd1f6626a88050fb1539e2d9867b1055539625d86daa9c7205425686c2a55f14d4957450b8a16055aa70c2ef005d537e0d383c485031e6c140535586c64d549a854dd8dee2172a6dc7c7095a1e943e782970782082c19a832ca9b309841609355068d535e07b8114a9ab10bc1f554b58a6a52d2a69c4410a35460629a843f2301534616483c4a8bf12dc0ad8535087e517c89454cf88a61a7aa65c3d32995533624c83eea99710c41f554c98ca2193464c5301a6021d5aa63c02b02dd4d8629a9360a98b0e0c1e254c380fa01dc16954c181c202b28c0d181296952fe32f882aa97b094416954bb877a3c22a5cc0fd28493c260d881b51e1146ee33a91ba84d709ac437835aa96f149429386d90c8e0d6a79fc1b51e7d4d8637283e126c252d625b843f0a352096412869aa9671e0c4135361a6c21722a58c62d0c7611b2a57c42f07dd52b633b869aa95718142f554a98346038489952238742488aa49d38d29260faa1e8c3d107d5527603187fd092549162a591628ba71bb430292450ba6175c21283cf0cd20faaa4bd49d292e2b622ffc4210bfd529e2ab873aa94b053c08a53e986da4fa2a51c24b291d528632685f326d6209494a549f82920492a4ec2c905762ce2a4dc4b70a35526607482dca92f0b045265495855e46d415b5159a2b245ec27a5493a71a020421882010ba55246329828080131174004485b8e2e12dc42d548f81b60b72a46c26b10de0d729c6c5d9271a0802a45c57919bd1ef61c3938286270c4c14b87a50f7952262f8869aa50f1a0c15d8259250d521e37a9123095a462431291cea90b098c10d81e8a48320b443684ad22461b7c32a924106961afc31291888b8f195436f85c6a907152ca4053f38cee4fcaa40d47b0bca149429384c328ff1134017547d843e07a2a3dc4c10896148a8a6c49f229951c6a388726a50f11049439270a8f30d84326946f0eaa4d42a3bc67306da0b24892547586da0aec12c906aa8c34a7431e9460a8e70d94130882d28e347548e7546f83e609749b351d38d1a4c5411085f123a551b61b2872710da12b41c086f5239e18943d3545990da1894a2c519d8a9646725eac4bb17a9216639c863310b151ae1b98259057e44e4835945d8f3a21e23d3c7a72311481e2519206a8974d248ea9292a6a30b8c1b39350a67f186499f5313885e4c4a942c7212509495e32792568013033c00445018276140291bc411246d12f639084bc87af014c1eb517d8dea45f2a21c36128b950f620a944aa873) (ReplayFast.packedGroup 6 0x59ee027805309e946c64e386e1236159e64d289a3005d46c64c191b114355236a4696778ade59d62c18cc8abbf499c607948d2a6f16042c18cb2a91b05a45168a31291a0de4135835f10de3424a2b8ca117422b642a0927910ea1e94a9b8bbd25622ce4a4b825924e23372a9bcba124f221cc3d88d090dc20c24170833725e2577c0f58d5f0b721bb42e98d652a6e51646934c0fa4ce313c2c18c0eab370bb436d5267a4ce566c61d856d181d566e9338c0f0afe587461352678e8a499c2bf856d0e8218ec0b4959b0a4e152c68c526787462ef41d28b112b3a336c5b58a9d0dc6499a93ec0f524f9505e0299416ace705a4a4647d98dca14ec3ec49c5866e2712872d59b0c761d1a7c8d0d91f2213448725671a7be1d54a3a429b83a2597214ac29b0c4a0a528b2c2e10dd20cdc8b2504d8cfa4132b37c36b04ba0e5cb36c6810f81472629c91c8862f0e4418b566b884e1022b34c6bb0e4d51c63709470aa731c7ca9c852aa253098493889792251599e0548474a33f16c432a919f105952b69ef962d29595996adb8e97257151b643a8db525294e0e36f946ca26b09741b583810f831f049c186bb22694e0e8c486b90f810e4e1c99382acc7193c393504d871e41341078979052d5986178826906b9499e19b92668ea31d4489c565f888a30e2421c2590576210a2f1c67b0bc559761c29142abcf0e0ca3154e5811e00baa2cc71f29c9435e1c092f72bce516439345658ae215927c7cf8f09a6435a7e7cf491f9e06b4813478580921e12943c389250d470634391c0938b0d8c71289c52a91596e9268751238d4d7632b88710a764d72ae9c7192ba5594eb29846cacb3199424e9657888e151c236565588ca1ab2b29c19708e1591eb238870aca31ab435780e90951593e323846cac9b42ac2e19058ac97036c1519574ac9315b466156479d2e56daad1c3872b4550fe14180cd04fd4d769ae943e84e318a4138564184b244b2b14d1a915ed56ee25b83e10a6a135a3bec0ef025e1df2a74c3e129d24ae2920c3812481464e326854107c2464cadb518fa31e4722ad2d31b29e303a42555193a32653c2ab5c54110e23a5c39654ef896e53ba8d9c1d12365499e933924caaa30e34abe53fb82b245d6a5a91752b6d312ead295ba989355449f94c478d9658a43a04c398cca46da617c87510424fca612c07f00fa18743874c0d8dda3032138c27108c5303634391de97fb1bac91e4af795ee31245fe8c4b0b0630325fecbfd1872575c6234bfd8ada303257bd641184a4fec61c8af717fa55ac2b18c2eac834fec2b48c38a7f74fec612857f18194fee57b8bfd17aa311eb208c2e983310a42044af7983256dc43a8821181a160c62591a523ce311c57b82c12375477e330861327f641bc2e886ad23be1c22b22c0e505b9463e8c7954eac8711ec7f05401886a5002b20c5791819472e33186eb239558fe16491baac7b0b041e2563b8dea4db2b01c5092c0558e619b94629803198c3328c00853b09140f1829d04451e161178784ac6f1bac39956358e06139c36d50c3876e430ab19c027004a524ab18c87107c253a2b05c4f709a2582a88ec8550aa24472aefd27906e607ccaef8872ac5f16b40c485a48b8f171c74b9254ac5b20843e3561381de1d72a88d5111c4920ae21f882aa36f1c848db528b8dca4a2aab0c8392ac14ae637292b8ab6f1b84adb48718dca21c2a64c64f299151f6176947ca52b196494a48558aa20dd40b4835b0d9a584c42a49f38cb24a540f989f2abaf152476f95b32bad1e0693b8780ac5714dc2a08c86ac53152c31d8522ac4f10cc25456258c5a1cd29bdc49d08e611bc54f8445281a4deab11c48508e5578632e95e0ac1f01fcb0756218aae48d291fd23f08c5587e25b84b51a2558763a0863b22cd586e0ac9244ac33199caa656178e8218ec2a8887ca87f0f84a1f4f9b899a3e6ab0ac077095150fe243943eac2718cc39d56118a76328ab07c077095558363388698ac171184b04c4850b59581e256834cac0b09841a351bb8ca246eab01c5ad09e6109c80a56018aae1ce21f6c3cf07d957fe245869eabfb19cc34c55fb951a14ec55555f98ca22a32afbc63b08e957d638c868104c220aa62dc48b091a316a5a8c48d16a121662a48858abe71a2415855f18a9616aa8f4c5250a4e1b2c8f4559185d20e4cac844c78992131c7cd55ef8c6618ec35755ed8d1a17aaaf5c0f7294957a624e86b48c17182c34284010bd11f662d883e10fb1579e97b87a6abcb0984af155d7abae1ccaaedc01d2bb5578e8ea8346abc30dac93991d5a3aa1cb2aefc7b1060555863329560abbb193c39255db80d204528c0c65f23015766339867f1991468e89f94092345575e3658522a2fb09748be55d5a66604aa92bc67324ad574e13095c4aba309741b595bb23aa0d1aacec3752b3952fe21e94beab9f281483553af85c609740f9834d275e0c1aae6c39926a1572e0158029292557262568826ab8f1d1c31d887c9e9706d47a555c58d0610f442053818a9e4e02ae1c6d929c2112c295547fa8f651fc29155c182ce113429555bf84365252adec44710f956ee1b592d6a8b70da4a2d544b872a512aadcc0d90171324e6498ccb0912355aad6d5ad16b156de2a091c8a9c30bb4a7055b590fa56ce31d8740ab63037491755af8e8a1d041a9863b2b35)))) (q (q (q (ReplayFast.packedGroup 6 0xd7419096bb00de019cb5b56bbad0205442dc862f2d76095430c933f23e224a429088f0aaeb364471a84310c6e190436b862f2aea231c461954306ba0c84b5b8e051b8e37740dc834112a2363406e80db0d655ade36a86d70d9e1b240c392c922e555d636b864106b6550e4638ed391860a7a6c8cd911da63d9a6e2cdc51b1606b46ee4ddf9bbe378413a8d6ca7cb21cc89c4ed39b223b4c7038e7907763982769c3771da63854a6192fb1b224eec71a86410dae1b249f2835d2a860b4c967807b01c245a407a812103361c2c28a854b0569550e1298de9035638129f2d3bb0dae0d4c14f832d00de55d2769c35f277638d4218863f0b724ac4953829f2ac228cc4928a1713121b8c32a956b139936462dd85bf2d7e364412282251da60ddc0ba92b09da75afc6c885bf25f64f94b5b864106ae358472fca4f1cf135862dc8adb1ac22e8a6c8d6bf01ca5adc9dd8e3508621b5c1968e5f05a65adc36b84312d7e0cb471a93bb25f605148f08e5f2d86039418482872a86488c7698083240e3644b62ca4f15b60d8c6284d91881e36447398e111cae38a46ca8e6d086e00dc11c81d904220324737878d02821d32b61c0e528a20dda72fc379039a190436b85b900e60b3c12983af053e0d6c0c38e5f14c22e645d18ae30dbe596ab5fd3bb2d7e10c2769ca33124a3b4c83e56bf8d925afcb60c1530e155afe31b862f0d661abcb5ec0e7267d4c8e7268e1f04ea35fa6b0cc511ac24c8ab5dc6370c5e1abab5bd6b7086218dc31793a327861ac2b5bd6992d6e5ae62d1934ead6f10c436487090d563d9a71ac6c90be238d438444098b7616f42748408ad6b18fc317852d08da359469856b38a7a14fc6384f21a3c23c82b57d139269229fa71ac5f10c5e10c431b8e350d5d4e6636f96aea43714b46b2921a9c6b0ae419a9399086218bc50c80af2d65286636b85b91252286477f836f06f238d441656b3886217c4a8c56afa49a20b41b78a60ad3b1efc1bb5667a49a5174a3a5641853e0d6aa8cc6370c5e1ab48b580e91f794e662f88e39886218dc31786c9146e28cc35686af1eea1c248b580e91c714bee36b85bb0b7e0cbc42592fa9bf737ec6f7532386ce3842710ce2104ea36026b0cd6103e62b6a90dd3230a66486a991cd330a7e322a607c63f0c5e599a23bc24f181e10dc23b4d658b7e16f4b4e4b398ce219d466c4431967216e42dd8d6526464e642f892270e0a10c4b5995191d4e3a242dc85bb2c82591c2668ead0aaa5abaa8ccb391aca4c8c9cc82552d4e5acc9d8923d1746546456d4e8d9d1a3a0c22d8d7aad674e646b285b90b76489c2188705264616e45cc8d01247a35841b78ea71d1239e426684d11d5a06546e0523d8c5e1b2491e53999aca4c8c36496b30e0e4e6475856b38dae1b3c2dc85bb0d92357486485110a120f5c6908e9507ee3352b58c2e306d20c0ab57ca8f0b7216ec64e8c9b29422d7a71fcdaf09a238fab56c62f0d92062c0c6873aa64735942dc85bb2646244c91387052d4e10d4b5681d7271d5ab62dd85b91672353c6aa8b9529422b2aa8cc2dd059207cc7065323967216e42dd95191a9e4c8c6aa56ab83e63882a8ccd6516723ac419f95190592394c16e80e51e414e669d88e230b8651947444d658d925a6c48996a70e1610dc6b281d727315aa67118e5304ea360a6b2c6c90e16142421b8d650b3e4e626b2c63f0daa3592b53c5b90b765a9603d80790c395a8e2468acaad4319c49bb569f80f60b72b4ec5e523415a4e0e88d4eaa3316e42dd9518ad231a5c72955438dae0a94151832c9acb148c15a4b3997422ce49d88d64a85707cc56c4d658b72357c56c81f31c452ce66b28c4f0b72357c36b969b0be25a4419683a11672148456c4d658b72357c2dd8d650c7e1b5c36487192a862e8437382e32d36244cb48870b065a0cc421b83790c3a4e6403c81d72d2614242cf92b51a12349ca15961f29ba1f12b4dc6c90e115a66364870aad2f0b8c373825d03e641ac76c8302aa870cd4b4b85b91abe2e8437382e315b207cc18195430f595a5e1b18ad89b4b369419656958e1610dc88f53bd81fa4ef2b49c15902b635142a591a0ad2316e42dd86c904921c2cb47c4370c395a3672c8e3d077e37e2b45c5bb0b7a02c41fb840d1b315a2621984aead0f0e8c3a256858a124aaab41c6350c7a1aba841c68921055a0607294bca3db10cc8f6567fa08e1644888567da08e444c2cc9110ac832dec6828aad1a125284680421f805a087c20355df858242daaa8c6e12ad552de15d82c911cd4fbe1b2872a92a7538436d49518c32186c041494b8de655424a3d3ef12aa251c4a5857f0af225445ea8952a4cf3da47f281ad208d251e933895b128e019c036894b09561224029804d22173d94240910aa4cf499c2c1894aa7df014c02793ef12a645e42c291f8a91b12ecb3d53ef8abe252a933d1a512c547e603680690a29253e4aa853d129d476634595089de71bac8fc4ad795ae4122775c6090bd13b8632e9640981f00fc9f74a319dc23bcc775831f048e088a500ca010ace15cc6974a019a32158468749e384b247624f0c6f5070e278a4efd267181e5234aef8a3113be160469249df86ea05a4a5b85491402159c4ef89e104d528065008a0304d5577eaef8a319ace28c4516911cabbf53ecb3b548d981e499caef94fb2919) (ReplayFast.packedGroup 6 0x2d3a478c36d06c2230c7108a7e875716ec2df8277050e08ac47883ab1c5a083c1eb8e59066e2e72478cd97278623c410785bb0b7235741eb8b9d15aa286619b81f31c1d23c636b864111e20d6c1af8d97057216ec2df8277050e08ac1eb85b91c4e0cdc1ba8a61173a2e645d182590cfa0a5c50c87a091e316ec2df8277050e08ac91e828704ee16ec478820f14460a7a6cbc28707ae09dc73f92f307625a3471e9389051e365a979c277050e190436b83b106b939fe2dd85bf04ee0a1c115923c9c2737341868e2892c738dc4b18e7e87af384c1eb86c928ca1c1a6d6cdad1b7d4b366fe8df10bbe38128fac0d323e928965128eb0a47b0ec4716521b8b7616fc9ca4e839d06170c70b43d79c2618bc1eb86370d5e4f0c35680e904a209dc99485b92192055473991f0a2d346846984a259c6e177c74a48f19286289410788f087af16fc2dc92f307ad420e12894989d574e746d44e739d623a242e18e2287af39cc1eb8e130b723ac47448e230b8643246a781551e410f5e73985bb04ee16fc12882271c261b5c36785b90d924324288850907ae3ac47448e231c6e3a542ef85c31ab93a366fd8e049ce7384c2dc8eb11d12388c72985c31abe0b245694de98dca37a271fce3f1c95393e6e093b51bd538d69da8de09c57357ca158ba09c43190436b96409c27384c2dc82770e0a16f4a068d610be22ab46808bcb0eca2dea709c25504ee05341a1407780ee0d0a6fac6370c8218bc16895750561258e1468e52886309542dc85bb0d92489c71593a686834a54ae4935084ef16fc2dc827708621b247ba82050c5e18fc709834127764bec91687090e1605249cd86ab12c62544715938b01c20b442188277245a4e6c364870b081205242df85b91eea08142dd8e211aba2e6466a8c9b1d1a0fdc690850902420454b498df49c431b2438485f10e1616e42dd8e211c9e2e745af8b6f1d1a0fdc5c1850916f64d7471a4e218d921c242f8870b151e2a847108509155a4d745654e4f8a4207cc6c88b0892c718fc2dc862f0076285c4618925259a07cc6c889888683384c13b86c90c5e1cd47398375068210c413b862f0c6e1ab48b585b90d923dd407491f11c9e0cd415c873506be258ca8c89612d2e24924b1c9292d2e258a739ce131c9e0cd415c86c904ee18bc218873506be1ccc2dc86ab0e0a48f40c78375271e30fc6a796971729393e21886c904ee3dd446188c72a321aac30c87051c564e3c91e8aca9c2716fc2dc827708621b247ba82050c5e1ccc39a86370d5e18649cd8e13032a063c7b387052d5235845564e399186231c4a84e359596353c5ca8521166538862dd8ad5151e2adc55083f71d19384e31786c90e6a065c3994d919c3635c422d8e129af318dc31786b11c9e16e42df807901c608147104a198e9e20b213bca19146e09dc6c884310c6e18bc6bc96b701c24e4a6bcce39143309dc6c88e350862190436b908302f235e450c8eab274e4e7c739835b1cbd3aae036803b0946126c90d81931d55286619f814d086218dc3178a190d62038c9f68114943300ec19a82b901c228647de4d799b2210c413b90830c3205e419f814d0c821b5c08a819127da0d6c0708d78a107420c13b8d91086216e42de833f06824f2c9d3939f281a45a29d3c6370c5e1aca841c2771b2210c431b862f210645a4357939f81c205fc9cf8376a2d338d4739836f06e22982841c2771b2210c431b86410dae18bc84193a724460d5c1ad83210c321c14a2391690d65511e38284310c320d0412a803b0daa16ec07094471f7a455c51288f109e226bcb4589e8a74f420c6c88277086218dc31786190e0a45a435980e102fe4e7e95894bca2d3364413b803b01c63ef46b089d0a1070ddc6c8825504ee00ec19a84310b720d0430c8d79057203847de91f11252231c4b18e5f2d2d35e66c88277007610c431b86410c5e1acc72f80e31c763ef46bc82bb20ee23c2733cd771cce116c7364e5f86ca546a6f4c6552ad535869cf8dc084ef364413b93b11ac135e66c88e35086218bc463837715b65adc5278e729ac335841bb8e5f15b535861bb8d6106e239e213bcd911c6a10c432086d704ee35e40378067276237a414f835b06ba0c84b54835f00ce01bc31f86d50dae1b3c31786c901b603a48b9819508e6073431b85b90c5e1ab438285af274e5a4c6ad8c9519fe3b4e32c95509bd336442188e3504ee35e40378067039a1b5432086d71da6036c074954303a20d6c1ae916915960c840838de9032a1c142d74ed38c6e18bc0e88acb094a1aca6bccd791da63644a5e8e35086216e49d88341210623bc4788b3515c62544b5550839b220d0419f8e35086216e415d90831c9e18648f850839b2238d4218862f0a420aec49496b71c9d3b4e13b8d911c6a10c432086d70c5e231caa1835d06425adc6f4cdd7034a37a26bcc6d707424ac477f8ed30dae0e8477f92b11b2210c431f85b9254e05a414f9561276224945198a1713ee26240f98d7884ef10c436b827707424ac49118eff210605d46c88e35086218bc70296b786824cfa841c6370c5e0b44841957581ba1acaaa2cd6f1be609d46f74277aaea364432086d72d6e0d6c0b081652a8a5aeca5e8d6f1bee09dc6f956bb82c20594aa28d911c6a5aec21855458b7e16f40379544ad6f55d46c88e350862190436b8e0702ea)) (q (ReplayFast.packedGroup 6 0x1fac6738d9f09c6347a673c4d90192031c7238e4b17de138c72147eb80be339c68f80c727561faa68fcd931b3235ac9e04ce78daa017c1fa84f10fd6031c6c380ef1546367a63cc03b0b7e16f46fa4aa380be3a2426885008fd73a241ed8e4b1b5e38fc72680ef243a339c2998ce08eff023402d8e8907b6360c0668d691aea4eac5f7877f1c8637cc6e58e4b09c61fac0c48daf1c7e03bc54d80a115451fae74483db0c7e18bc23a8d7b1c991dfe6ba8d6927562fbc63c808d01823a241ed85b90b763fd46b9877f061238f48a98dc71c0238149668dfd09c6347a3bfcd7318f2360c061808d01821dfc59a91531b191dfe6b98d751fea35a49d58bef18f2023402d805f00ba03047448d8122a638046f892cd1bfa0f2c27183fd0efe1fac00593da9b0335cc63c808d0182454c6e34d739aea3fd49168d699ae6360c067808d1bfe054c63c8d689ae7030463c92b71b060334061808d1b1a37cc91e808d1fea2cd49668e051bfa371c74483db0daa16e42dd84f509ca347e68f93c31bf531e66c180cd0186033c0468e8907b618fc31785bb1ae636046ce85a317de16746e38d8d1be637f47018ff5166a139422f92cd08ea31e26cec0cf1d3d360674f86d5247a13d26b9c6d509de360c06680c3011a3a246b98d751b3a38cc6c08dc70b42373c6bd8dd49c673a242dd8e011b3e392c2d08ff5166a373c7518e3308be31e26cece8907b618fc31784750b42381a6c0c585019a030c046805b00be3a242dc85bb1b0236346f98dfd1fea2cd41e584e3259a0ff463c8d1f0fca0f8440484fc9b033a242d08dcf1af63ab26bacd830186033c6e88d751b3935ee22f84cd18c535d606081bd23de37926b9c5bb0b7a502c8644d6ba7562fba6b4c0c103ad0236065808d1ad206c46b54d6d88664d1a6b4c0cb011a35d49dc8ff51b0203146b48b351ae648f46bd85df24fe01349de8d6ca4ff3a242dc85bb007e283c2e18d709adb032c04681ab1ad9491e0288e3d23d64bea046c0c51b4602348da8d74a47b16ec2de94329feb10d47fa43f987960fe26bac0d11aea06c46e58e2d03563782706c22d047e08ec70652338826470a8e2c417238538362dc85bf040a383251bc0db146d3b4ea1187569d231dbc79093ac9c5f03c43ae4df989425a9a6e9c2552389089e31b86410b7616fc1238225044e457418f80e9248d35e60278d789aeb03440658d74991f04fc0988dd29433138c194476f8096012471746a5951232445ac8c8d2942323a187ced31d21035e6fc8def166a37c40ec80ed011a035c6d486d50dae371c083830f02fe1a946fb876f143140f612a903c9d133a24a328e892af64322916c6c90e19486e0979612a41705140eb507d8b7216ec364849d0b46489c3854ff58b7216ec355911e9e430c8c90d4ed39d46138c6ea4e8f86d61cb273fc6550dbe376a72cceb12d223a7a686d20b1a19373e72c84dd09c2373a72cce8f09ca374a71cc145254538b602780fd17d9102621484089a7f1b54696c04f00a613c2681cd2d1aa6340c2978d3e9beb013493f4d97886614526bcc0f523292fbe2dd85bd2cd52fb62df85bd0076539259ac245054645fa572c087019a028a51bc2a5245d286617f810e93a3001c051496381de3fd24a1c2a525a524a61c38ae491e318bc36494a687af39640d281a71b110eae0268051056d09de1d5838504ed0abe36487090e16053c4a8427784ee0abc2dc88f0855f09dc1d583790b7616fc157822b12c62bb2157c3d707560de413b86370c821b2415789290e110eae1eb862f0d92286451b8f671cf20eac0c78732875709dc2dc83ab17d62fc451b8e2d0be21b7c1eb8f670b762fb44a186c90e16054c4e88bef2d4229ba50cc277075625044a1862f0d920d7c39a8a1917e128de13b85b9075623c65f593c311e2388a50cc3651c422ea24e8c6370c5e5af435948f194de07cc5a043ab91e2365c1bb8a1911e2365c1d589d107ae28dc6bc8e60946f28dc0348f21141928de73f862f015e09dc71e8df50d920f5c38486ab0e161b5436b86cf0b7216f499f8ff1029e5034b5a829f0e8645cc0cb8eac93a3365c50c8e7f04ee38f4478835f07560f5c2dc85bd0d921c2438586ab04a61864289940d146e274459a8df523e128de31f862f2ca5274636483d70e1217c44e88b3b161237a458e49d187ae1b2438585130e12094c2f8862f015e09dc71e8df5126a38e451b89d11da6263273fc3d71ccb16e42dd86c92d2a1c2271ec5bb0b7e09141134e1382a647826bcc33715c5286673f83d71c2638f431b85b90c5e16ec3648a1914c22e745cc86df2d422e843598f670b461c2a50cce13143239fc71e83d71cca09dc2dc85bb14c22e745cc939910ea20849b58ba11af224a4b4c8f671bea4ada6bcc6c91c0a1c346bc92b69cff17c47164e6583a22e5272ccdc70372363271ecd971c262e8a716c3d72d35389ea36882c9c270f5c19b8e60949b0974af14a19875629342dc8b3507ae16fc1038a1915c5365e1eb8d971cb223c413b92329b2f365c707c62f0d921cca6cbc3d70b720cdc5cc922d0ab24e6c5af93a516f524a62dd85bf0492089a478c8f11cca0f5c72b89291b2e383c83e8e209c1f0f5c72b8929124a38826cbc277075924a602780511c2523c61eb85b911e200740348f29125204546d848f191e2249453083631c42) (ReplayFast.packedGroup 6 0x175c2ec86690c0a26d444e88b7117a15046c98d728bc325042f0866d1ad226eca3b89c9127d19b64a0866d109e1f0cae685e1142a1bac4ab8837240a27ea41bc5e1142a2504336884f0f8657344ab883712c227b241bc561128119b62f0866d142a20dc4a0807100de01cc03a96370aa227bc2b0855713f520de32586630cd625f44a0806f0076010403982dd142619cc164869f0eb742ac22d8ee88cdb250401f80411ad21bb42eb89bb0be236b22f0c03f008244e443a88371042271c33686ed0bb219a42f0466d938e2504038806f00e601d450994770eb51786391894d128200fc020866d0bc21bb42eb85410be236b44c149c780e201bc020807300ea1c444e3875b968a24da2f0c6350c5a1c8c4a0806f007e010403982dd0cda1bb42eb86050be236b48d88a1b06f21d6c2f04dad8ce6465a6d5d2791d2e44c26d3d31522320884382930d066125364a689c980e601c403780751689271e1b88941070e197489c86e310e6376c3dd8a0f13c2082c13649bb808228543888a26936b010445a8711117125ae023921a929b25344a0803f008224c44e087110dda271c2eb85f1114a19cc8cb918d0f7925364a0803b0082369c4dd89311b5636b44e486df129a25ac41c846f138e1214452867328712536416835f0caa1b7c01e803b239226d40d08169270625326d6c9412c6e198c45289c728ee24026d5cda7137614b492a8557139136a63048706937726ec4a04da790da448c4a089310dea4db44a0867f131d368645c826d116d367e01d8041088e153c9e745d58cc217526cec38724ad364e5a290548a9b19ac01d80410a99363e1ba88f68a9b111c2a6847489af0bdc26b4d8d87c207cc839477b808e1dea2e3c1f30b8d288e81c9130941316c48fe49f7837a3c1a4f3cfed258e3eea4a0d1e7128226ae4e688c31ad2285c492806f007e01cc0f989ab145a275e16e82c920b126ae6b48a17007e010433196370ab23d4c4c4496184ca21524a0c9cd124a1ba401e803b14661c4c46183731446285c2d881f3135627dc4eb854b12c206848b189e706ee12d495889410df649aa4b0c1f306e605640b4896105c60974b03887a93af07cc32e8373139a1ba4037803b008201d4504853d0e5a21d46da928b1312153c22393d108dd26ae46181f30cba0dcc37485370e5a21d46da9131252a4a2c4c489d71412157c4d549d78be200f400c803f00ea155441c8f7f13ae134434685e920f614242024a23924a230c374803f00821c4437685d7145a17c430296a11445362e4ab8d6912b9360632a865d1169293632e8a4c9af716c4420879520d535d637291e49ad7249448685611215338e3348ce293af28b42f98a2293a74a541b395ce9327279c0208d6b1326274c2b5965913ad338e376954c968b338c5a28083074e35d46bd8d8717aa36044b285831311361e6c385830afe279a6c3c9ab0b02264a6c0cd7b1b02160c4a4d16729f6152c319894922c60e640ac88fd1b0e58dc4d34d8785c61ba42a0865b1b0d36066bd83a7124a1ba48b394fb0a9618cc4b0916305c60564b1b8a330a82196c6c04d8987c244c26bdc3a71af5361e1b491d5069136061b4872d10da12b41bf8348937715bc4dd4d7b9af6160c2b7899a9af726ac2b68a089aeb2d1404183a7139a160c4c74d738c9e46b26b5c57b0aea279a6b4c6ef2c31338e5a28083074e338c6b48579135535a65a280830af6338e1d389f70b06265a5a2c3a719c626bc1d38ce31689347e028804d0c8e18ec15b4ce399c6339e2c085831329338e029804f09ea12ec5f7c57b0b0626625bcc5810af627525a2c053009e15e42bf89f922f227a2551d41d08f63aca1f6c42507d924160198045276516de2db877705091fae1c6837f15f51dfe927840a81af195c9af405b811a3a2436a86d70b7216fc3bf805b1b8e06340c28173031637546d381071b9a134c63c8d89018e035c6e58dd725ea37242e193be81af016c06480c71ba23fd46e5405b8efe016c04681851c0d016e3bf808d1d12016c0b9817f030236a470184d301ae37cc06392ff1b19035e0468df71b523a241ed85b90b7e4bd406b8def19ce363202dc77f011a1b5436b810718f235a436a86d7020e1fac3bf803b00b6030431f85b90b7e06340c596ad0a522a8c06480c717de168c2198b4525ea3fd492389050372379a482ce8907b616ec6818d3108a2303c8ca80531b5a014c74480ef09a62a6c4828e6905fe385a5a2c1b91bc12a8e63c81bd1b151fae3bf803b1d1218fc36a86410dae16e42df85bd0fd64bd406b8d1f020e35ac0c6818b2d5a14a41ad8aa31b3e361c6d08d951b1e134417f8905168a2dc45bc802f06d614e40548a8295471dfc3f580d71a3e35ac0c5818d0b7e16e497a8e8901922fbc7fa8aa31d4a36ec70e8e6f1d46170c17f93a897df06e46f24aa38b7e16e497a8e8927562fbc7fa8aa31b7a36ac9db8dbf099a338a551ce8907b616e42688aa31d2639a470b8e83277d2a8e0778aa29ad702346b4c3d71bb9347e2df85b925ea3a241ed808d02e605fc7008da91bde36346fb84d119cf0bfc0648b751bfe3fd474640d78b7e1dfc2dc92f5011a016c02e80c10daa1b5c63c810702e648bc15280d68fd702343f58df31c0236a406a80ef1bfe48f46fe8aa389c62a8a3f5c77f0c7e1b5436b818d02e65ab4294810718f2))) (q (q (ReplayFast.packedGroup 6 0x46e444e879f116212c42468f8705fe414a3cfc6eb23f51e1e46687730582132c375806500de01cc01882db0f0e0d7c1b691b923f623e4037803b007e01d448684b1091a3b9413c90528f0f0194037807300620b6c46687730582427c265825f0f3e1e1c1ba8d8a8f3f363c26547878ee62334160806500de01cc01882db007e0104b2685208ee70194037807300620b6c2658d69119a00fc0208a13123622e42908715a96e5932265c4cb00620194037803f00e61c5416d90588e2b097c0188a2705822332265c25f0062289c46682c104be247c45e825f0062289c46686810e2a0194037803b008201cc12c865303e60b5c50a90ab1dd2394437687730996213c4c2845522591dce01f80412a9a175c3259488873b11748534297a70e11c213dc8cd04b21a0447c894520d60e5c39f87948063097c466879f07160e7412c86810576214caca88830f4a0a5c48f951513c6019470a803d007600c401f80410d360d7c82c8f8921563ba4728885f047209ec0618085027244bc22a80a50ece1dcc3c3864502260f7c0fc48538f3e097c48f86f10f3e01943319369122d1e7e1ce88cd05760e2c340825f10a61bc43cf86631ad2019470a803f26d241640f98a0e8f3f1a4450f89bb04da51d410587950f3e25fa429c8cd073a0db41c5869104be5654441887f0f361f0ca3a88531b1626ec3b1c3750d350e761ce825f117a1a6e33192a8873b097c1ce88bc8a8f5954b28439d9122198c1af88cd00ca0e2c9b488b7235221fc3e1885306ea226212fc065073a19cc47288f30a8e236c4648065111a44e443a88210f3636d41b9888700de1a4403982d70c9e00f401d8031007e0b249bb94390d3617c412f825b0cd2238c0f991311daa3ddc1ee940502161d8a334c03f00824a722a3c5470b0615ec4cb4547913e0e74456946b0c9e19cc15f88e511e622ac29695dd10ea208434f848500e201bc01d804100e601d4223854708e219a42b791f6915b0e74339889f11ca23cc455857b1216151c2b7890c915700ec020951308dd227e45688ab0afa227a456c8e50af622b45ea856f116124ae1b4885a8d37019401f80410d3641ac2f8929d11c523ce36e86e10dbe132c4e048e591ca160c4b248e58e7a361c2bd8583131e265c2b7894913352336032892a912b0d9442dc39710b520e63428eea873b20e41ce88a490b70984b3648398cba0e74032883911b6240434086e306e60aec1c5924d224a1e9c43689310de6448c42d89b0873b20e41ce889500ca23341c58073002e088c020871104da24dc49c8e7f06de23ca44ac065112a21b489188e51257160c46b4895ab6e1b84391924d112a02ba472c8e52b2a216c379890691cb0104388873d10b65654379899313b625cc41b88aa90b7216c378959490b715bc2bd8583132e26841368609133654cc28483230e1d20e603288e7107221b4256891b10b6277c2bd89f090b70e5c9494839923644e445c439d80ca20e44738681073a1bd4370957d117120e641c86e100ca01cc00b8309044609b447286790dea0e1cabe888c907320e48d7887f0e9e56dc42d88f900821c4437084472ac214b46c0872490b746bc44087bb0d020e740398065002e0c2411186f51256195442d892d841e2782495c6e111bf0dbc3d348958cca227242dc0410e2209b450748398dea1b8403283870af6237c340957d115920de1f085411b5519b65098ce31305178645e8d691169132e01f80410cd21762263c6f506ca5642032c94d12821c542f085b10dca132c03284c7112222f44e488950dea0e1c1708551115a12dc42d916510fe082c3de91a91b41131e2f084cb00ca14b492a88730f7621b489184c7128201c4037807300ea22e43de8b451129131e4a0869111220dbc4e48895070e278473f820b1b410196265894d0bc201c4037803d008201cc03a84c700ca19b444883e12cca15047cc82fd218e2d141a140658bc2132c263883700ca250444888b90be64c5c45b886d262a448c3de8894906f19544a686e51282591c448836f0e4e21d4410866d0076010444e88b908de1214afe466d913a20e4ab0889f1162111c2af88ac80cb1954391894d0dca2504038806f00ca00ec02085f12c8e22441b7872710ea208444e846f090a57f445c8665267d131e2658891099619b4038806f00e601d445c8b45099625342f086e50b62250438a8071007a01040398343112a1bd41c382e1066e462c440885d098e4332336c8bd0a9b198cb1b44cb80e201bc0398075168a17842a6836d0cda07cc4a686e50b62250403880730686132c4968837125524b64a6803f00823d4a41bcd9f125a15dc49944cb929a250438a803d007e0104265466d8a9a0db42f081f30cda253437285b112821c54038806f007a00fc020807300ea2d141a1893b09971bd419b926b1ef2132c82d466d80de00fc039869113ad15362f089410e7a01bc039866d123e20dc16e891b0592258447c854d0aa635aa4b0c94d0082255e1f090aa906f01c4037807300ea2d14336891f0dd6198c39a835f128201cc4798837122e19e48be8d8e906f18247e0466d8bc219644a686e512820dc44e488f30dea0e1c3d3867f11f917864a68941007e01042f089111ad21c4437685d7123e246c2f888910dc219cc9bb45e18bc222d44a686e9128201c4037803f008201cc03a8d690dda) (ReplayFast.packedGroup 6 0xcc76944c5849a4df4a344483883200e4069813d0ead11561e584d327e90fd601980c30e990c0619f832c85af004c383905d04aa494a148c01322921aac88b42898832108487b427b9a020b8c057836704ba34040f986590be209ecb388b1d05121ecc3cd827f28de0ae468486630d121aba144c2e31a021b9c1818335224109ee68086591a160d144e796af06ce097417181f30dce196443a887310da36d43cd87b1095a44c413f943f2d620c1c1a6841d047a04e471740af8dce0d9c12e89d313e60ecc1a0407384ba0d8ca79407180e240d41d9902680e30efc861406f88360f8a032c037257501062468489181500fe009808323d6094c384403b802603a48a491eb0e1100c6346942f2956090c2e940198cc2184c98540178026013c90640158dc214dc90a949a802709ec032806f002600fc0398071015e02dc01882db051217c400a88eb144e269c4c286690582285414888bc802b0a242f88031007e010400a8017098a25f200bc031002a01c44c1806511aa0b04144806f00e60b6c01f80412c99005614485f100ca01bc039807105b600fc0208669002a22e444688b50582593200ac2890be219a4032806f00e601c416d803f0082005438a88e2802b0a242f88669015e005433b86e300760104a1c946b090a267c237848b0aaa27ea00ac2890be219a4032806f00e601c416d8013016e02bc00a8017003200fcb3c8a13296e0a460f980b11e610a260388031015e0a2414888b90a4219b2148c289006202bc13d828b130a22f42908ce314290a2e61793168513019403880af04f623ac47388d70dc619d49bb888c80eb18b43a3403d8dc60da4af2403180e20194037803b008201cc01e803105b61d6a018c03100e2268c03282c111ad00f601880711346019446b82c100de01c4032807305b601c4037807508a212ac85840318062019403888e70cea02bc13d88eb0dc61224a1c888c80630a2432f8259087a00c4057807104f600f42448a270e2644e443a94e7249e286a01ec06f00e2019403982d700ea11442558013016e02bc01d803d051609d41488ebc807b197c12c806f00e2019403982d70d0610f403a8451095602bc13d803d007e39247c390531c8a0c0417f912d297e213c43a869f0e4e289a144c07104f622e414488bc8523019401e803b002e00fc7618edd1dca0bf4148828f14610a2e038806f00ea1144255801300ca02dc01f80b11e650a26244865100de01d40388451095602bc01e803f00821c4c37182890e4e1c94145845f20e20bfc7cb428b807a00ec01f8ec305fe3b72144c4890ca21a0c21e806f00ea01c422884ab0062004c03280b7015e005c039887510da1fd4410869f0d3217c414584831b360fd4ae295550512089479b428b89121944032803d002e00fc039829105160a3cae28e311cfa36e470c8223063e0bf472d4031806201c4516827b1466019447780af262e21d441093f30be200fc0208455142e131637685d688ab00c403288ef04f628cc98b88750f3651d446142818c9e512a057c0711236019446482c100de01cc16d801300ea02dc47e80b10af215fc2b6890b120e24345ea88f9095612247a14071898a09ec038891f0e26019446480410e22182448880af122e1b7c33286a70cfa23e4448825905760dc4140919f08aa42aa262c071098a01944648e1511220aec85c44c580e20194464803f008217c426289111c2a224415d964c898b00fc02085d480e309ec018806500821c440388a3311d6285475086e7117a59c4a3a81f306da25743cc83a30f624bc449f407180821c44018806500e201bc0398075234a23bc8f884c5118517869a881f3095a219a262c6e32ccd09ee032806f00e609ec2f082da84f7019426285e1296e09ec01d803f0e63427c774827920b1178613d869a898b09ec262869b1171131613d803f00ca223401e82c1213e3e24406905888af0984826427b86ea09ec927845684f717841bc807100de09ec0eb801500261cc40b7952d0ab2131447b890b11f22244a2f8900898b1314398c4570dd609ec6b4807100e601d42a895b52b4e145491044c580ca3854038806f04f6075c1af8015002605bca9687310ab21e1c19a877305c613123c3c4570dd609ec6b4806f00e601d4384861d0d0e2222262c27b1ad201943b984c5068e12b43e78e8b11c227ecb3888b08ee71c8c03288d11b164b0c44c45e18e8a115a265c6e725191316032826104ba223222bc031135509ee13d83c78cc62ff213dc5570062019426288ef145a19dc1e385531312195c13d86eb00de00ec02080730e6e0d7c46182d704b20afc8548ee31c82115c6bd8924898b35a400a801900e601d4aeb924f0c3a5a1426291210dd61c6c3a087450c6e114e9f88fef0db50f1e6b4803100e201bc039807523e2575c4f68579133d09ee018898907c2273212fc6591af500c646683c70ee60b04032806f00e600c416d825f007e010413d85e111221934b2694ac84f723341e38261068a1dcc16084cb1ad21a04329836324224d5c3ca884d08765244aa78453090a1e1c13d897c8f0f00ec020866b08e10f1e3c388cd0ee60b04032806f00e600c416d84cb0d02097c02085e11122226442983c70aa622944ab889c878f22c41ba864d007a00fc020904f1f0a426c17e85c303a20f1a429c6eb00de00f401f807506be)) (q (ReplayFast.packedGroup 6 0x11fc23c8f608e633b7c39942738e6209cc48b47558eaa22aa520d6250e8d0d1e1b5825d0cba59a41a349a18dda26824e8c2c9148126ee2d485a50ff3054407386688fbf0ecc83543fb8cba59ba0fec04d137507ee1e587d70fbe17e41fd405d821e1dd43b4878903fa07ec02e89d08a03108c12094108003116420c80cf09261fe43fb87df1cea00049f3442b80a610ac81e44e389c603bc280488782a614522ecc2e306c21b8c44341e18b721764a94802903c24b9265bcf151fd206b47d34a0583e641ac50292b8996315248f44117822e3b340d281ad1e3930be80585911fe5303617182e916812fbe2438a9c97a71bd437886f317a52b462468ad094f3036c041424980a2092404142f585ea524c1f58a78968b1b948a094b4968707841034b0785c617861b385e095cb1b943748b9894470d9c5114ad3965e12245874ad189122a5a419c4cb106644c2567c2790b860a52566c041253e30ea020c04117f6122c5f94ac59ffe402c34b900e84f72dec556827b183d2aee0e48fb6956716442c7910e953755e438343ab8c6a18b41d54a9992522bea53cc1e10bb129ae32c921e939f17c44e74a2385c60d049a885f10f8e1f143878db50f620cd45114a5b8ada15a465b4a498ade32c22b8cbef056915962b8856485eb00ac01682f48acb34342b28d3291f3170c20e92d8906b2ea41708b4e8f470dd43cf4295852a2a6c569473d866e55222f1d50527dd0a569278acd0e7a2d0c8d291e70e8a2b145678a4906f22a6452d82c111f229e41d18a6b01621be410782950f4620d42f18ae5156523e6160826129fe23e43d08abb0f861d3caeb960513e62b4252dca5b15a2575c5838aba94b70dbc52d4b43a34a123c5674ae595322b942bc8aba960f15e454c4ae5ac3a2b4a54dc583153102be17180ae94672b64b518a8e946312dc21f83e1257228b4417858d0fe61182516c3e123c64ae2452c55715951cde39b87390d9a4b1215bc67304ba0b241c08363242227d497c884d299d08861c386f506ca0ba445292f710da4fba109c68d04ca0e8411092b1292a025415b400f801e084a513c07f24c9287e7f0845b1d95286e328848d2c1928261718a0881f703ec08a4401848a0c8c00b914f0802513a50cc0cf280522261b488888fc7501422d87e2942f28f40588a80942b0b2415d8b0682d7099495883a11a3e05aa509c5b90dda1b6a507c14f280d2836375860920961adca8491210e0e10cc0aa803a93f70dd42ad49f584ba19cc16495a929210fb61f6920f2aa613b24f9c6bb2cc523f634188fc8e570d943954091812202b2461c253048a34e2395c64f0e5621d443688790f4a12b43ea88c290571c5c41549f18a1241ba4f7c0e3095527b6b0785a690cb0d941c0918910fe1f0c3a787290d7621924f1c489120d276e1be94d8939b00cc01c8535087e194491f89cc93af174492849d381f252924e7c3350e1d273625b94f493970c1c76c828293930dbc1b28b42938f093441e420d819a08c41068ae4844f4cdc17f87890eea043a009c013044d0abe00982ae9383004c6bc49bb802647b214fc013053d26d60098e209363004ca8c4431802610c24d5c0131ac925460098950934f004ca0b49538026254a4d1c0131819268600991de933f004c88e426b802609aa4cdc01329c1265e009947e9327004cae1498f8026520a4c4c01329512616009914c9307004ca40497d802646724b9c013240d2596009920092c3004c8f545e5802617924aec013229121be009886e92af004c989494d80264a1225ec013097925260099132928b004c8b9494180263ef249ac013126924fe0098e6a9093004c424493b8026466249cc013232921860098860926f004c8ae49338026455a017c013005d020e0098082926304d450c439d92620e74857845b21510e7622f839c92633b9c77284591dc524962bc8a86923f116c764491b96020aec54249179de209d4833409b8136113a435c6df10d5244638e86da845308a493482490e1d1b4628485a48d171b5436886cb2ba90896347868b04492436009843323b9242e89d81c503663f0a483c65b231d22460258890807b0b8c01e49018e263b8247ec713233d23e61ca912891ef1b648ac4785806e1e12311c6572a4515962c2856484e3188c13845d580961752479c655270523be1b3969691d71b8cb5848e78cba3a3a472c43520f9238e2df959a91c31b94add48db8cae58c246bc65729d122de1b388b691ab195c9b0410f825e043a468c0f11d0d0fe620883f8919b08bca0c48c98b7a597a177c2ef2a81230e1ca94de917b19949bd48b98e2e4a1a45bc6e7275d22d6371945a91630e9cad548ad8cc25152455c65326cd1a4e38b8692914b0e1ca43489f807248da44ec013086e094c735410f81de043a44cc323245522460699232911b223481a81cb1e5d22360db81b51eb122263a787c305c64d243118346910f1bcc86b416d802659ca0b5c01302da18ec0b548679fca06e47b44853834e3c3a406c80d0a6614bc4e5480d936e14f44fa47158e2a1fd6506856d135d1e1e26980ef025e2a6a3b9c067003602b238ac56f0e291d6e16e90768e2b160c4ce46a79d8a11747ec466d80d2019c0eb45b783b216da306c60d1f01192620d84cd2891025e88380bd017212bc25480970d121922334c0132801175620b80648ba7) (q (ReplayFast.packedGroup 6 0x554c29586ff23ce1a4416a89e69acb12047b149e7a3ce4b24981924f08163c147758ac50b0a167c0438edb09260d3e0e08f6483731d0431b874503720d3c6bc8e15196d0d3e0dc819b13ce16743a08637069e1c146bc8de0869f06e40cd89e70b3a155c0cc87410c6e1d1438e87091af20d3c92787410c5a479c3488f431d750d3e6b2834f06ed279e8f3869123f245144f3931b256600fa4f3c691094e4c740dc87451dba1c1476c883d13cd3b760dc914523ce1c2421b851502923aee05e8cb683731d0431b862d249e102c8f387450e3a1a4498192c91d2e1614288859f03aa35e477e81b90e0a3b6c7758ac5010e37f477d84939dd63aec22e80a50ed61ff41448917092537f638292512aa64fc483a41b98d22479c74b81d51dfa167c3a0863b0a4e18dc6bc92c92606054c38489570d2234040dc8a15124906e66fe8edd0372134c7724f4583623eda7a1c0eb2d4a02fc01295289dfb144c2888efc92f325e496a4f099e1240ba79ecfcb035e42926e5ced91b96387434b8e049e77284ca574f3786a6242a492c92515013cce0aa85149e6303140658ebe960b451c5828e1c991b2d64646834117f53aee06780d501923aea15fc2bf1c393c7698e91f90e12041478e8155005e404428a4f2bab02451a229c4530e11381670290429e3b1c2436d815526613c6603c83429e2b1bac39a81830e65361e6808273142e361a789d41528d13c3e3768f06888b11bc335923508e611141f74dc59e1e42e2576caed1da1251636486d70daa25121ebc3d71b8906761bb819c9e1f42042ef90ac9e1b1a5c87a4f0b8c5a57da783c70901f251a2782c88719c610dc771c55b1dc506e67a08ffb03723f12780c06b007d3bf601f806b05b53bee7b2900b03723f82433c8672019385615288689baf375c70a4ef781c200fa6f0ced9158a06946f08e190d2e3f9a775cee91df61a5c77b4ee79f123e8c34b8f9c9dcb31942bc8c529dc734c476dd111216e1a5c88a4da19db636840d381a51e193b86375877381c21dcc01f4edf9f12134c8554cb7801a3b7c78f81ad1f6d0a661608298877f32dc00683bf1f9d2b4e88895df15a53b7e0d381a51e213b767e48ffd03723d12766c0db007d39067b983bf1f15386670c8ffe90a725044cd870904920cc208bce41022e214c7664ed9a2aa408a76ac6e12bc13b4e0168404815b06c47d7408f811e02b2767d4651d793b2e237802708924982764cebd0326362a762c2c926793b0e80181c11e9d3b06842852a9d7b18bc31f846c9d6f18bc31f847492731b5c36a89389d4b10bc1e84e41822e3eca27dc42f07a613ea71ed47b1c85049e0a4812693cf279c7208697036238f274bd145256d3a4eb4484709d1b02f40e24d7982923a3253cc25314f10fd61fa8d789d1f3d0c0e38fc698b7316c6628c5b09123232746c71d27f1102e214840a9887094ca474b398ce62ce253eca4f06c2310c9f48a7c9d171a3c1584a3985920b0451c4bbf97c6122c5df47dd8fba3fe2743cfd3038e3d32741c2c115a539f683190e10b864352735d55d091637c272dd00703823d52728cff703823cea724c7672839391e32786532bf1391632793731c8938be09b8e2e9c8b1b8cb314695804a1a5218dc035007200cc76042b386361b6c32082b296a31a44ad6848b16a1390e01394c69c8306ac0d88fb49af73a34aa2829485670acc8bf428988260a220e2cd7b03891a56014816e857f1a540208ad3057e2b44546944b14a138fe31a964e9273041c49c41bb83763faa4f3c1ab13cd368678c81ad1f590fd61fa90bb077a42526bcd01d1b4240924f3c1b11f6107164f38d791e2607147d24e3d83563e9a4b5cb43040e16fc36d476da18a3f34865841d047e25aa1fac3bb077e4272059c3f50eda02ca719c051048a020a718c0d9241538869518ffe9c3b408c7a381ad1f95386681181a51f95242e4858f59206a06b47eb4a79809a29e270bd3eb0159361e7ae8f511ed62b3c79a4d7b9af235ec0d981af1e092bb6813903b1b0e3fcc82181390f150e461c88aec9c2b408c84f83bb212d034e0698e15019e032475b4e159d9e030c79540d38196034c0628ebc8a8714642a14afd8fc62bf2702cf65035a3f8265bc7e3196d37f67b881c11e01190e21686429bf7074c0ea8082876b425c81183b52149372616482c11489190e0718dc88c6318c432184729beb20b436f92de9be30b241608a3e9bcb0b0451e4dd78572375a6f0d00b208606947f04dd7a28e2c161de83b9204d2bf677e8f6f035a3db2569c69115fa2b4c5824dd1874e49b208ec0ef023924c602389309b973f9c0d68f6a911f0b24160888e9b934fac79e4db9809647126d0c3b92059049e07e812689071dc42414d9f8dda44fa6cdc153280d364e2b196489b1f11649ee478b88321e2a6c5c62f0c7e11c24fbc9f70245361e0258049202d23de8438231212d09061209524897b0bac25e42f385e623da6c0c02d271935ee7d58fed035a3c5a6bccd79037e06a40dd8f069af3279c0d381a51e1527de27393f68fc706ac006c00d038227da006cf13038e3e92002cd8509a2001400687e29ad7117422d8f5a9ad3454cb6081d69acb532c36d4d019a02359477c84591de9359622d845d2209338e3758ce30e6134367a38fff03723f2a680d0ff1dee117c8884ce38dd6063c76f8734922f) (ReplayFast.packedGroup 6 0x6c47f244538e06143cb1a831d272d03ae287934d0d22187445080eb1c124824ac440eb80821c0c38280eb09ce02b60568d86868358dc319887d068111160c5817f1db90d060208705141e3b6cb1b862d0e820c96ac485890ade111416490b081d71b6c2298fc1063a242a020c0eb0082061c0bd819c81d745bc020c04102fe01040c5916301d61f74075804103162c14287871b0dd6383cb1b912125d218b43a08cb709ce2c8c9a081e50fd6396c735853281d7458c020818b1de64bfcabb933d0592408c0da8f468083010425d80eb020b14940b4837681d7010425d96370c66148a020cb0508de010469881051a623abc77186ff0a1e1a44075819b09ce075c9ff96a726664d0498382ad15a504160ba957681d7066c9ff886680834484b1b86350c5a1bac5828e0f0e3611bc287850d0e820104082837502ea05bc04a80eb04920ac41d7888c808358dc31687410be248d41dc850f0d220dd40cd81d727fe5a9419281e50fd6396c6808f5916a2010462d8341142d0c9631a862d075e0eb415882ef064a369a318d5890ade364a237d5bd08de05d49ff8b050c622a7c767850f1de62c6c27384e90e82245c1bb8b230dfe2b1476d85192b1215bc6614b23a5324e5a58dc46f02ea3bcc9ff88671d8a3432237cb0508de2a7c0cd8b1b0dda1bfca578ed91db6390c1a987470b16562258dcb051d9e14347658631033604140b7835306aa139c0388f3d20452c162868691263e143c9a6819b141e0ddc1a986910c3a143c9a6888c95fb227c0cd835506a6139c4854a0f8d223bcc2534217842e0cc23f5c3890fd514ce79f901a8817102c58b8b1b0a662c524f3d5bd094d227ea328eb6901b20344df8a070a6e27aa3f1d251281213d23eecd312aed0ed603883b48c3b0374b4443558e420d5228ec52f1a8d1116561852f1559102e205852f0a7a2ca2205cb230a6e2cc21dfd22906ed0ee691a842f088a554a165c2c10592290a0dcced3040d06760ce8ff3037a3f0a0cec1ab1e8900366b2910880031a44249871d00021d0431b800d032206147898dd6801b1d040008691001a06740dc80010e8218dc38e818902fa050c1658de0801b0004af580010e8218dc31d862d0e3a00342398f0b08660b2c78794a500560fba006c7410c6e000438e82cb001a1d0431b80010e3a18ec293862d2c6e050c8f38ebb13a616ac38191bd077d003600081710e82000431b863b0e3a1a44293851d1e260034165c6ff13a506760c98555141e1872063c17b1bad003638486ed2aa6279a000c0c7000200340a4819d024a4f8c6e886911d0e1c743a0863726760b5476e419d80020634063c19d0002031c0068149024a008ca6040c7818e0676006814900021c743488741024a4f8c316802b020203fcb1b8a13295e52c46fe926d2d0e0672063c00d02920004927871d0d221d0497f812527c6102c316863b0c6e040407f96370a4e4cec9998a130e06554c75d851113de16ac0c58ac51dce3b6c48b834f018e42e486783b91d85031e34b87dd1ca23b7c17d8b60815b06d40d88f10801b0afc0638001249e1a4497f840b160a10cc0718e87095e144c70e869101c612ac2348451095e4bfc8f382cb111e2614116800d02fe52ec6c3400d822e2bf43f1800d1b4204dc05684d3113d2c1600092ff018e32dc6e5817f0e0a2c12743c46b0371031e00080df0d223a1c063825123ce0b6a743c69102a6000406f818b256e05cc74380c6922f245c8854e87a3ce1d042888efd0c7a38cc366833106b656aa063c00101be05cc8f392c9256e14443bf85a31df6031c6864dfd8866168c98f4d9b819203547a34d879f86071c79749579e8e072c8524925886653c23b6d0db08b63bba063c9171be1000615f8000817b193ca1d966280031d0405e80010d22187428e80c708ce068a063c741017a00048cd86910c3a10bc28e8a9f0aaa14540aa848f1e5502f63488741000218748f380c7017a46f454f40bd817a15548a240bda3ce02f230ec63b0c5a3c2c238859d0ed9031e34887410002147431687450c3a119cb1b80c70335187630e86910e82000428e8a9f10a7060c65b476da28a5a2230ec71d02920494015810101fe3cea28ec63b0c5a13048a28d9b1d2513062cf85a3153d124e8f382d487eb10fc00a400180020afe8f3849083731674253400187ea0afc382800103724f8c8f3818324322c121fac1b90e8200043a2862d2c6e124a15fc1b90e8218b478a800103724f8c8f384c124320afc2ce8dca857f479c90c87410e3a18dc0c193e30c761a44253855b02ce05a428e82bf1e3a1c0c1fa44c180021d140dc84938346031e1a98376810b107420b90f88003000421b88870b3e06e43a086ff2606054c3a293e30c7618b492791e70d2205d40ea8957010a18749ad806b09263404063449382ce05a429184c110a60ea2063c2731249021630b9529003e37ea000c1b9284e4c0c671874527c61d0431b862d249e102c8f3871d0d2205d40bb8edb1d2e16142888d870dda1c0c623955300023e747b28e8f1d0e031c5258dc9077214dc3b640019dd6124c7738917010a37c40008f409b0f3bac3848dfd1b3e4dfc6c341b9a3ce12440dc4d79826e04f47c541b983721bac37f87410c761b2c2958ebb1af2066c2ce8edd958a06ac76c4ebb8d22129c7714d798e8218ec0dc86cb0dda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15bc0208452854f0a9c8d2834f05b20a9c02095af06350d3e15391a505b20a9c020834f199215e4b0b8d2e869f0b640208cfb18760d7c6ab950d0b3634ba16cc2d906ea0a9c8d282d9054e0104ad7862305b20a9c020881d0ac6350c593853d069d119e2b1856d197d0b6615382d92c2e0a9c8d282a705b21bac020846719c61bac39891e70306158c5938e1905762afa16cc2a70082166c16c91a50c47158c678459b854e56cc2fc42d9854e4694153804106be0b621a7d1b3157d0b661a792ef10da552c16c859b074e2ef22cdd2ef10f21f5443686c30e7a2e2216cc4ad0d8630c45c493df164d0a9e15382d9092333fc223c58319510b662b7856d19590a9e3188491239618c424882d9088e0a9c311838d0b3621b489185832352331c30495ef0bf1166e1af8afc854f0ddc22382d909220d7c6ad8ccd192a2e5437082a70cb61cb443a87f10f4a166c56588372542353c5998661236d2bf6adb92d71511188e2c18cca8b3732547528b050e2212143118d4e85b315bc318849106be13dc0e88afd0a7a4a4443b82d90b3612142fc8b058c6618ec3594afd8ada337a223c4470c612bb62c18cb895af15ec6754a798ac633d2508c6e316e527de5618b8d106e34ea435c61320e9147629e851c8e030df4b0246c78abe351a2f7c9510d5d124602084908b6f34246278d4519421f2c5d04491acee114e6ac856d19b9029e2b780a68817158c6a2440980820ee61dc8d450ade34ba1dcc57b0ac635621a7c5631a850c6e66485791a5d0bce32c8b06857f158461842a78a8214f464a42898c2651144a841fb8a7a07ec5c68ac31b5634ea0fdc53d096e135440088730abe21ac66a40a78af634ba020c041014e4f0c204863f0c5e3a241ed96531d3e3a241ed85b90b761a44286911f1ce6316a06dca251421029e3488041014e1bac286911701b603ae0268ecc81b71a4402080a70a1a1bac06d911724523b8416a840923ce1f6c0c187330b6e0ee43198d010bf232542bd8c8081b7445c0728f012c89034e06d91b523e621a453c8e33004e57b4203837705e61d0a053c409014e034c25d871f0082384cae085f9236a18ec7528741015a22340a484e913ee245c36e80eb02fe060c68085b718b103ae0208e13015a13a4446869105aa0a9c59c891705720d7c80c869516a244941bb83a11c8e2efc7548bba81a710240208e13014e156c15f80d2814f029cade80a7092201042048e1323ce034e2db9588814f12448f384910082029c0268e1501b617ba053c18f111a063c0c18195032e12442a78409015a05241a7845103f6010415080ad0292102c204837708a61bb41d080a7224e03ac7bd40a7966e1b1c274891701a61bfc0758ad7051208d4053805506361644a4e434f869e2c12248c49100811a565768695091631822f7c50f0a1a00fc366969c854f0a9c15085ee8bf312ecacf45b7acfe16242c59042888f12ec223959e88ef143c01d44098d2201042198700810b3fb40e08f2680e3594c2ad4041808201c40c78085030637ac70381a51bb1021603884771cb201040c786911d1200e4a3284d90812065425384511ca63ac47038dc11d2a03447068085026e17e223bc04103061a440208071122610dcb5382490b7218dc23b8705032a065c7308e371c4637ac6e096a90b6d01c6020818f00e12bb624686948fb707ec65b40a795da3dca038c0410306029c37f819d0082139c3ed87050a1e2bf42ad871b13ee01c2582cc2f2b112bf6027871f28b22d849cb47db814e010460686ff09ce15640c1850f08162c8c1bb461d83fa02b2233cafd0e8907ee2058b04814f01040c7850d00821a4460684e9014e3b6425386911db2480c22884670c3a40dc7689049207e40ec797848103f6392230eced90d2218722fcc04b0eae018c3ed87ed0bf1029e3488cc3094e1a4428680411986480c60684e9032a136422884671a060c6c68680a7036a18747a34d0d836a18747b540a7810a029a18dc1371af2370c22940a7847e0344025831b26421d343ab87670fca1f6c2fc8ef50592029a681c1b50c3a3d822fcc3cb0bf20ff2661c04103063b72606c041030606725b0d5c11325115e1608456968b383c58dcad31d5901c60388444960b27dc4464afd8e3a05244fbd33313ed2b4e4d58d30913f104c44f4ac58caa37d2179c2eb05e5296e2b78a5a954714d45a24835981a20d2506c66314190ade32882b688ab104422a4a9f86ca490208ec12f0239285e1268200941f05148f049e78cae53ba450c4cf2c1500ee219803a8ba7032c2e9489f819e2a8a421c71723011f761c188428d2b33342448c94888b42940e18ffe881738240d58dec876f411c0d5900c834f3da482381a720190c960da81b71ead03ae9cb917b0dda00aca57404180821c140758e590e06143c192871f2b6a5164229871508160edc97f8dca881712ec38f81d702ea01e42948fc1089a112c4a943b78e0a1c0c72c871f1e0e3b640cd81671b9602e49c88f3d076e0d0678690f0864b010438280eb088a03ac020870506823b8c54f874100821c1407583251db503ae2868691263e1a444f3834101d6227c112cd311d5903ae287934d00821c0c34880eb0e3a129c30e88a113a6010438e845324ce01041a087030e0a14340cd8afd0d2a390c3a091e7249e089420584071a060b046e2446fa08e) (ReplayFast.packedGroup 6 0x39ba6d3c5851b7223da002c4191d1239bc7368d77000a36ca6c2cd851b7929f64da92231b4d166e2dc8a4f169a166c53e83bd09c536e62d781811b71370e7448e6f1b0a36ca6dcc5851b5f3a247278ea6991f3a247378db3276a378a111ce890446392c71a8dae85670c7c1594135991e04d26ccc29f06ed011602580451b311066744841908363a626d5c29f00d6369e03483429ae31b5c14f83531dfd25163678051166a3c844a24759a7923a72003c0491d1200e43ab87591cea1e4c10888cd000e386ca028d709b4b3a247518e9b1b7a00146bf4da18b5e06542d785851ac3065c47bce891d4e106c7448ea71d3e37040028d8289c73a241ed8eaa864f45442078e8907b63a9c6b08e951b82138c6ec423d849e5a3a0d2ce031bce06946ea42318e0e26ec38541359c0204d46e34223846e08c470541e39ce65aa414a41bb8c6a078c11141b3847a23da0d4c327036606a478f41af9b4206bc0dd8fb88b2743a4873859321c506be0d781a91f5136868148fd1034a40026cfc46b22d900b68c29213040200b41f54d9388b60d42020c0410001362e11a8db89b0f1424947460d8dd64aa401f870a845741742784223844618341154d8189de35f436c894c9afb1b2c27747859d1236f46f393b51d450036006847908fe3d7a17cc2f90f0935e66be8d79221a107487d4d7d883e106421091009af3106c21190fc9acb18146cf4929870e1bd48ff963a8bdf0e04494435586aa17ba51cca392a052d465a895ac96172bfc58c848916152d462c28b51251101de03c807689b7136ca984d0d85825312681c1f30cb20a0a506c6851419286e4288a1a9987006469d4c2f965635041078bdc8afb15f42bb8573196515f665f857d1a1d307650a8a8a981b0aec55a4bbf8716563c8b8897e95d30e2c1c38ae897770e0c33e927a96eb0aec12c827e83c31bb40f04473893a19942394b39907e4a945414b37a6ae1a7c04f843b2c452c8eb16954e8c2309841cb92f8843b098c10e4219843218442f5429984c20df414c4b07828e4cd2494c38b12512bf649a870695db1c6417186e925c10f56376870681370f5404d4ad1866e579a559c44d0896347c0174aab905a1c9c32e829494231b845084a998dc61b7c5c742f184ca0b4a134c26905e207a253cced708b64182059c04501652946319863b0d591db63b690e094931b2c38443418682429234ad1a523ce46422c3c5870d2908f6119823d2101289e79880c31e5d282674483db1b15280e11e823f217927f69948a271e3212c2486c90d13f907866c081e0921b2acc48649fd956641124dfc04f028e25040944099a20e1aa4351809892f7039c8a942178db2085a49dc70b0d9a0cc2013d40f004e504a486c58d20850c9e7f98f2f037e40d2095c0ff064e04aa45ac8b51f2123e65248d1d0afe3332461ca8915a22b1a45acf8f099a133c7c6408187e60fc404093d89163134c7cf4695a166163c81043558d2a0d521c8c391153121beb5996111a151f6e37086df0dc62dd210ec21d056116567568ea70b2a381a39ec5b10e320b8ca5991308e631bac94c47158e322822363c37f1751188e3278673226917be34a8d588b372aac1b18c1c88a7114cb3e45898cf2151e32e91348a3b2544383407f80fe585223bc23b11f1114e2c3858b0b124102048c0e3012110260f580188513186414443b9877214f429f8c6c8773327c29d8d0686ab32842438cdc86a30bf413a8a5085df3a2422f84591af9025e06e809685b330ec1c08d58854f0dfc44487d12cb9034e1ca88b4807f034c36a967b007d07ee4df89fd07c225ea01fc03f01a607ec2a889aa83f700fc0698e0f007e15640fd91a5054e5622167c7051ecd07ee0698e890b7201041678cfb039f352c1f08c9080e3388c758823b039e23e201fc0d30daa59ec0698071135607ec286939b0a1e00fc112407181a618fc2fc8070807f18fc31786c905b24e2c01f42d98c6e18bc35786b31bf24cfa168c0eb03fa1aca167c1fb234a0a9e069856f04ed0a5e02683d680e307ec28680d3273618dc31f862f0d92143c2ad8071094211dc2f741fb81a607ec31f85f883f701041dc80d30c6e1d02069c1fb052e472c0fd82970dd6516425d80d30082280c153835510dd0a9e0698041054e0b54b3a88b11ab10a5e0fd948d03f60a5c1bb934502d212ec38f850d10de17e499c86330c76594214bc1fb0082124c1bb41fb83f64694069958515da034c2bd958483f7034c0208d2f08a615ec6ac40d381a60dd416c40d381a60b640b484bb08121c84286948d22c617e443786330c764ce42a340d38812469415382d91c26143c28680d303f615bc53c851d052e07441a9903303963cb214bc51d076d07ee16c82cf05d6102415389fb254e060c332859b03f63bfc1ae9661097a1c0c6d241fb859e15bc16c83510e4206540c182ef032e27ec153850d0a1e034c1758e1308120d7c53c84f7196e013c273832b142619948938ae503f60f6c0f4893b052d0b3e28782a71c26102428680d3059e0ec444642cf8a1e143416782d10e2a020a2cdc50f11861a14a84890d0d6d07ee0fd86c719bd102616c84090082124e1a289de88130b641538409103a0b5216cc2d9234a0b64229c493054d0b6616c83770a9a060c153818f0a1e143437580eb0fb50f9e16782d101050d3e1f3807285b3)) (q (ReplayFast.packedGroup 6 0x4c0fe9083020f0b4c15e8106829b0334317800702aa48949e1807104a21c1431b846b0d5a460c9118106822f03340038155244a01c431786c90e6a1c1408b8199029a16741de414d8c5e1b2439a82510c6e16ec2de86ad291e0b7416a807b00ce29f420380e3016e16140bc411784a220a4a60801b1361041e31786c90e6a3a241ed85b91cf237047118e7316920bfc5cb40ef8c6e16e431785bb0d921acc11e870881db060407740eb816e39e2066c071019a381a071c5bf0b7a156c2f2819880e33a241ed807101c6041c07580710c5e58dc071814d1d5903ae071800702f6053c36480ed0a2203ac32081170c7e02744e083d681c703b40388007007e3a241ed86c901c63b3c75b8ff50e1210cc799849d28cd038e0388007007e038c8fc8b4481c701c400380ed0c6e18fc36a862f0d92144c28881170336038c0bf86ad0e1203a4128822327d64fb4291816e82ff001c076811700e2066c31796370b7616f401f8c191fea3a242dd8d99052e3ab4177896f12ce260426983f71b6d038e00380ed124a038a08bc5110a261b243b9410783223ada076c117000e00fc0768d6d020d045e0038071020e10cc076803f23f214540a481171d120f6c75b817f181e24e208bc007007e03b403891f90c5e58dc5698116829b05ec8b4411780e23ab2083c62f0c6e041c35880711d120f6c75e80ed2c6e396475683b9022e33ea083c0ed000e00fc31b862f086e1acc489851481db1b2408380ed0e1206449d8808c826b31b4b158c9e820f001c03885bd007e18fc2dc862f01c603b409a849f299a05fc3648709000e14444df8106826b03b436487092762023400380ed01c6144431786370d5e27ba076c2cf000d038e2d58071832a01c201fc509007d01c6364807101da038c7fa870881db01c436480ed0e11045e74485b9039d03b60038117030603b208bc6370b7218bc2dd93c3049e1accb4740ed80e2001c07185bb0b7a03b401f8c19008b0114077ce891c0e3a7c7118dc11bd6398411c8483050903b60718007086e1b2428980eb1c0e06d46d140e39ece01c60c18070811b3a241ed85b903c501c600380710b3a10cc01f8f3280e3001c38293b11d120f6c31f862f0b7616f4046803f18323a440cb965300e225142fb8e890072381c74f8dc11bd6360c09b878a80e33a4400387050c6e18bc3568e8900720f6c2dc81af1cb235ec0388e8907b63a142dc8ac71922352c6ef8d9107c2170c0f78e2f1b7d023600387050c6e18bc35693b102aa3a241ed863f0daa16e42dd85bd0d9214242888741183214ac13b857d032e39644a280eb144a245c7398cce808b011459a876e800f5a64046814d29ae001c076808d22de576c74483db0c7e18bc07184752342053409a86c90e0e58dc3348d3101ba045a071c0ed0c5e02340c88739000e038c8d0814d026a1b24383916b0b2a0954334842b002e34fc4ec880d061d03b6046800703264ec40ca86410dae0d6c0a6862f0d921c1c8b587351fea004c05b8e89007239bc6f18db91aee384471d8e29083609d4024820c800f02340a694d7011a04d474483db0c7e16e431785bb01da11c40039231234245bc0d28d3105de1534352400781da03bc31786c90e6a001c04640ef832a0232076c08d026a3a241ed862f03263af48d096370449023614f808d01da04d42ca81fb053e16540468135034618bcb1b8e2d2b0203ba0fdc6c90e0e3fd431796371d120f6c31f85b902fe11d40fd89ab1a623a8c6de84d127464c8c553429f853e381a077cdb31b8603bc6e643bd8b7e16f42ad85e500da019c254429f8d921c1c0768ff5011a060c066c0cd1ca502366d785950c5e1b2414f873501da1d6474485bf0d92065c50b87071b823fd40468e53077a38046ee84e32a8a37bc20d80f1114e08dc3ae43bd83a236ba066c3bd1cf102360468df3019a35ba14fc0ed026a18dc36a86c90e0e45ac12a829f24b637e400b93ab0e82159214fc6c90daa1b5ca9c855a81db04d474483db08320a7c75e92310b3603b46d282ef18ce1e1626684d31b7503b674485b903f626ac317817f17da1ce40768d311b0a3a8a2cdc29f23423a241ed8ebd026a1e147078d30853f4e3c14f818111ed0a7e9c7829e863f190436b883d06b90a7e09a86410dae18bc6b0835b25524b8c64741078dae1b5408341af811a37fc06a8df2826b5a6409a81af02fa16a209ac1350b51088e6b88daa826b06bc09a85b90b761b242aa855703061c1c8b58ff504aa489c252923d286a005c6e78223052f3a242dc897713660f844ee42238d921c1c2df85b927420a7c2cd8e78835f1b243858135035e05342dc85bb0d921c1c8b58255244e12944b98017052d06be364870b0eb23a2409a8585007216e431785bb0b7e1b249d881af0336155c383916b1fea095491384a5247a005c748805b1b9e0f5c02696b7272a088ca8e8ea6835f04d407186d50dae1b24383916b04aa005c083c10718f20f5a0bcce8907b6399c7368d771b2a227c73441358d921c2c6d3813502fa169a09acda102f223c46d380078d921c1c9d8814d083245bc08a81350046270c12a86410dae0d6c003831f035e02de52792eb1699001e18486d70666371402d86370c5e0f5c96786b32d4e02dc14380071c6d05e66d38e8907b63b240bc916f25d20f5a6e2ce23045e38da6dccdf7027e) (ReplayFast.packedGroup 6 0xee63708485120e45d4adb8ae30356070c43c836f0faa525c1e2438f8686155c2aa838f19462ecc65083850dc22d7c19b9353151d0e3e2ab948b0686196c21f91752b6e05640d58875033a41143f8927d11423dca1b5c28b06a3273ca3143438af232b2193cdc92a010c7e0f9803883c31c6c33381e0861f28546f28c1c85eb0b044e842ef8be2122433a869c85af03a434a42d196520b046a1412b8d164dd4094812b0e1e284c48142cf85e208320d1c5830345055e19881570491001600286a0857b001458342b3800a4fda04cc0050131024600280908563001439842af800a4fe214fc0051e0d0a5e00289d2850b001461c4097800a025a13bc005261109d60028910847b00144a94231800a5162112c005272d088e0029634843b00148db4219800a55b2106c005270d0816002933283fb001494c41fb800a4cea0f1c0052681073e002933881f3001407c41bb800a1b6a0d7c65d0cb62a3a0d4c3650bc5069631a863d0d59068e2c08cae833f2fe43958b02832730243958b0c810b064c04281ab036a3c5a0cbc6cd0e15064e1bc81a882ff1a0430841798d022efa0a7c4f70b0d0536373873c822f1b645b0405b8a5e016a083c29d037503de6c3860c81df027c51340438cee010a01dc50d007503b61b189f481d71a3410e40e38d9613ea06dc68d0431033637289e68153091c159408d8d9a0bd203dc6590bc101c601b847680b71b9451840458d960b5a021c37d22ed00ee6be8a9a80731b945164013828a4d32003cc691cfe31aa002c07b000e001400986370c7e1b5428485230e8215c2003c007002600140c4852d0c6e190436b85b90c5e1b2401c80430e6a05dc1ad894700764eec3848f291fea36c483b891511ea248444988cb05d20e3c36f836b149900ee0218007031a016c00940398c5e1b2402187350086004c32086d7000e05dc1ad8039000a251c0c68a090312167c74483db00764f0c6d888fb1242224c1b58e6680774bb4003401380f6001c3648707000a34fc029804f0026239401d4013800e1614038800500a601340228185002501160388e8907b63af4002804f00a634fc14b830f008a25bc22c8e9e80e301c403dc0050cda001a038c0051a7e014c02785550077373c14b40058076001cb5c800480775a6401d800712f6001201dc03b0d9208c201dc007000a16849a79699000e00142d0897a800b001401d862f0e7226d40754005807626d4003800502a6167c8f08039800e06240c6805b0b7e18bc2dc820700721b2439a80b680b71c149d8814c800b0014b4c403994123a241ed8e3b1b6638446bb8e6706a2395a002ce8907b601c475e803b0c5e1ce458d86c90e0e001c218861904aa59140038071007626d42c286c90e0e10c48a882550c5e1ce420c85b90b7e01ec10280051d1200e405b916f213e39bc7348dcd1c2239c402d8237099a24c203dc007007626d403886c90e0e10c430c82550c5e1ce40c28e8907b63af436781510c6e1b5432086c906864ba405b82b31cda38ec7148d95116a0ac41478b0a80e31b243838007086201ec8a986c9007618bc39a80070b0a06244da818d000b02dc002403b800e00ec0a9803f00e2168c6cb40718d9201c43848071000e18dc31793b10d5a062c04682512c8901c601d80071d120f6c382889d01de010c75e8187031626ac03882ef1dca134c6e0403ba192001c01d86c90ff21c2a01dc6c90e16001c0c3803b000e1b2407281510a3a519c976858511ed00ee01d90c88087063c003403b807617c400393a3031e061c74483db1d7a001c2dc804300e20bbc0228c6916a62a0c3b280af0a4205d45d58bf525622bfa038ce8907b63af47268e5d1c3e3a6c6bf8d931b7901163c28e888087062c003403b84aa001c218862f02ea061c0c7963706ee0c7c19340139d120f6c74f8e951b06340444f8da2800f00ec003801d294a03349e186c900261c247fa803b00e23a241ed8db111fe011448780a911f63af474483db0c7e18bc238804301d902a606686c900261c247fa84871d3d011601d800711fe16ec48c80530a124734484403b819a1b2400987091fea01c401d80451d120f6c75e862f0d921cd458d4045819a1b2400987091fea3994038862f0e6a001c74483db0c7e01149c58471055e4cfc0a480a9030224e2022c0cd278600ec36480130e123fd4038862f0e6a001c2dd85bf0b7a036c287814f0ab630642f2804481b7033401d86c900261c241298007086e3994038862f0e6a18dc1688ef701c605f48b783d68077033436480130e12094c7fa8007086e3994038862f0e6a18dc2dd85bd0b0a14242898c1905a23bdc0bc89b5016d004e06680070d9205543828251276203dc21980e9002600ec4d38e8907b616e42dd8e7301b503de08b80070e0a03dc0bf80070e0a4ec403886c902aa033408380070c5e1c1431b86ad019a0944b4f417f9c0e18dc31786ad1d623a7c756859713fd041e77b814c81ef001c2888117020e055406680710d925294aed80f71dee067a08bc107000e01c438293b103260532083c0710c5e001c06682510e0a055474483db0c7e045c0bf938b1d7a10cc00981fd04a205549e19225020e0b720bfc117019a01c44c4414d9d1216e473c8eb11b062b3c7114117822e03340038155244a4f0c038862f04a21c1474483db0c7e4e2c0a684710866))) (q (q (ReplayFast.packedGroup 6 0xba48e787c723b612b43d28821110a1f3c2b88c77235e31fc4d18c7b058219dc32789db08ae343414c93f30d3e0ce409e80c50bfd15c65d68b0128e62fda140c3a7160214748d295d718f65a1c63e8bf705022d5228ecc550af231ca287d2ef18c513ee0e894d0890f3a0cab88c1d090e2a7415d8b1083474cac0d144778cba1c9a218cabf00022b0a1c8c371249a0b2441141a38bde0e420c0c18102ae00f428985090b3a152c0cf8431254e5a1c23b81a309f60dbc5c18575171913ee81781ab036240149518fd4834715ec0d144778e42060c16a847688635a1c24f419f82ae00f427d85090aaa152c0cf800106a310c468785791965067e1d78351033e397c3f590d303061fac1ebc3d72011067e29685810af6067c61044fb82ae00f428481810a960e9c11444e39faa12e60d8902e88ef067415786ff1db90d462be85b68303152c0ab803d0a12138c000859d09ee14b493684770aaa0d440c08ce91a2631fc9fd819c830312e408d85750a5a322c67a86e12bba0674439818109f50d462bd835088ef11dc5eb857517b911de2bd847689f7200450f84d489c7055c01e854b0a122ef42aa849f249e479c38984311a1e31ec5908d2318ba196c3ee8ab4893f127c687857b1a4d127e2c0849e886315d4218449f8aea3512241c38d07b511de2c08bcc87b740d40d88fd687ab196c32a8c96876b167425284a312821c3a1cdd25114250e3e5848b5f193651d4547415782ae0dae284854b056b4694114c2b507a2068a0abd1a5032616b425284a312821c3c4a885ad0e1e1aac0cb84a3094a152c1148dd7032a055c08f82b4845316b438786ab032e128c252854b0af6375c0ca8157023e068a10ec36f06e2295a0c9c03d234a005e2ab80170326152ca458d46832715ec0c941af8d8a4ab20c9c5570a96005c1c741078cb6195464140178a9615542968017020e0e6c0d781930dc20e34392886d224612b410e91890cfe2ed460492731529087635f86f5174a01cc53341af99ea2f745618ed51869041e00b803d0a9615542ab852d0af641a415a89f1149e041c6d4860904da35f4387814727f9041e3ed81af106a09ec3968579096e21cc66c92771781005e01e854b0aaa16b425284a307b6041c10e8265045236a4304826d01b61b3438787bf002e0aac056422987aa00140d1410787b600f42a583b1020e0ec42d684a304520dac0d190150832051ca6183b487b700f42d684a3094a152c1ed84771b52182406d870f002e35f41e8447784ca00141e8c57b0569001624b90150832051c387943726de001210ec6610e220f4410e43db87620f6c083cda904da1b34083928087b715ec2d691bd0762128c2a582b5202a10640a394c31bae060c04243d5991627dc67a439b8cba196c543436baa5630bc84642d18b661e020d4c9d71425067e0cf86f306d5067e339886483272f0c1108c1482570e5cafa86bd231500f62a585550aae06a4095803d1a8632240c99283074e30cc6608b2901620b4414c875310ae46ea0c9c5570a9615541ed8d110afe330201ec12b03520e6c0c985550a96321c32d852d25060e9c6188b27072a00f45c44193874e4a0c2a585550a5a064c0cf83d5182a11d63958b1487ab1b8433a848908ea278c1b2919315ba2c941ea8e4488eb278c579439b825606a41cd854b0aaa0f6c238cd0f086315fc65f439b835204ac2aa83db0a96479c21886e10a5a11c46398baf1606046c37d839b2bba21cc3dd831516ad11c6370847113c6122433a86e128722912238cbb5195e2c341c4811b0df656dc43987bb062a2d92218cce10afe329a095c1a9025610c221bc57918bd10c623885550aae10c421b44718aaa0f6c2ab84378aea15e465a412b825606a21a1c575184d04ae2aa812b25060d0c218c5ad249e1d14b0183210e161c3ca1b86ed2d4a4582215c86d0af21b0c5f94343868610ac8ba815b0aea15e4603412b87b60d0c095842b8af215d462a412ba49e1c748ba81590e8a04ac0ce43d58be20f5220cc92f084e50cc88d901487b7493c2d696032c1e048c497802b28650d0e2ba8579194906a62ab854b03520d0c6a3838f8b0633021b5c72b163d0d461b5887f0e9e5774370835086d71ef41c74343868606a42a5836b0773160c65f436b868606a42a5852d0ce60dac1ed838d0772577443a88210c9e19cc6b985830b5a121434c85f1197a4c540c943db8d721b844328c14877336741c7436b8c9e19cc2a5852d06d61b84aee8d9d10ea20841c792a70b5a1214193869e871f160c5da436b8a5a0e341a892a7162a0dac5b8435197861ef443f874f107e2a921a1c1a90686152c61a837f19ea155464595b710da12b45c6935115850d0e2a581a919ea155464595b710ea20846a28343254e2cac5c6838906a24fca1a1c54b035235145ee838519ea1b845c6833726a62b0a0d4c57b068615542ab852d071e06a46858ca318a21f2c5d141a987723284601864f03510ee61dc865b087e106432d843f07b6196c21f8b4f06de4c5c8ba887510f205640d581c30fe21f540ce9045078a40d4190916f114239021dccc710cb60ee220ccc4f07b7056c1b2801487af06ac81a43b98352307a1a1c57b0aaa155c2968343071e4a9c1dc8ca319422c24370864f2bba21d441096092a9d0ee61c792a70686155c296948b0b5a0ee41dec57919b9) (ReplayFast.packedGroup 6 0x2b0a00bc509002e2564041870f02a20014366968513e2136405586910b0a35f41f6810722de1ad42d28d7904a2489441e8309064606340bb818f06b2051c143937f016e1db486e8157030208ec300883b0ff61e3440788cd21123e0c2688060830329e483141578eda39f42e18a78828f142400b870f020e1ad4b408082820f142400b870f010605444ac86cb1a5a128c2528941126e09b420c409b96e204645e140838a12005c4ac86cb1a5a16a42d683b503250016284801712b21b2c6968005032a055c2d440058a12005c4ac86cb1a5a1c3c00280830d6a128c25289410325020e0028509002e25643658d2d0e1e0944041814712e608aa041c01712b21b2c28484f12a660ae40028d2d0e1e02ac24b810704da182c201808322be0604252809912820a74106809b03890606284801712b21b2c696870f066a5a144f880ab0b5e1adc0cf8c0119322d744778a8c8107005c4ac86cb0a1213c4a998d2d0d9a1c3cb4280ab092e020c2d78181043d020e12884a501060bc404d844f06ba009427f4107802e2564365850909e254cc3878251000a1b74b4289f10156125c083824726de020a123c01712b21b2c2848d2d0457055c2d7421f886e3222041c4a5059d0016284801712b21b2c696870f2d0a27c4055800501ca054491282510dba1b344b9808314a2182c8b3810705e2514410f400796a60dbc003421f86ba05d41ab4107820e15ec6444107939208ac10f8c85020e3aa2115c38d000d087e29b842b0e51001628480170e1e054435a96830946129449b828b04da00120cac509002e1c3c0a891a5015626340ca826d0c16091c42489730d69065600b91a501562634284870f043e300c0ca8017234a02ac5af89f1193614243878335057223bc547421fa34a02aca7d8c8b0af231820cac6b52d06128c25280059282001200bc61b051218646fd8609234a142423985ad094a14246fd80170106250408f81970a1608ac49d832f032a087c4258dd688e7142430c861b0c121b442d4896520290a26284828a81571554055849d0b4902ae2948473093a199428985bd2cae02ac14445bda34a1424114452988e6184c2aa88bc88e7174caf4849d14a2155423986650d5a1a248e080e1297a16f40b98a490a1214a411445d3893a15542d545bf97a61e9a2dec70f2d0216ba2ddc3892c7916e601f870c8b6f1a3c3a344fd899e13f22cdc03f22964484129924f2d1d165e8718591205d143679c830d1e211246102917a88ef1424000437d909e1a720c9c1930b510cee7f882ae859b064c2d342998cba11dca2e827e8517013c82f413fa8121f8c28684f281a30df44bc87008127024c60b80d12b3a33ac2bc8ca881a32a9c67e80d119f60a6416a8b17088e33fc0498c17027e0de41d18bc52c722dca09fc299162e0e2414c8b170cee0dc415d844719fe26e44de909900822dcc50890a30516518ca1c8391084604fc19d91f481a3111c06842998126305c1668cfd053233fc132885515ad0b3614c8cff0126305c67b8a11059a2f14911821306be3aa467c42cd853233fc08c8b728533024c40e8c1684730adc11c40d1a34a33fa049cb73154e024c67d8361068a0b240688cff053233f41bb8a11213e544416a83a71789034612e809319f60d8467b83810ce60adc3e08c67245233f2049c71919ee024c14c866319fe2a9cae6825d23b658dc5068cf90b6619e491485510c56319c21f8cea812733f4508869106c20b8c67b934910e621b443c87b1095a1f5438080d1178a0dec19b9511228649bc978830501260f02068c2e306c212b43808b17074e1242049c23701a20b343d48092853332a42cb87c70e3233dc9148c67087a0a6467d8a0d19f2539c8f38261162d0a662cb87c70f4a479c58b80b10531165e1bf9351154d097e1b0871904ba0b2412f45958c0634e412193108b0f0b241608a3d0afa479c547457d8592160c540451d89b20f4a264ca83047319cc329836304ba03b4164925f11560f0434f83c50472108409e85d287a7160403dc4c916aa2fdc17183d318fe031463e83810dd60ba42ab923500f62a12264c0c518fa1e8c17443d385d2031463e95d70a3903161cf8c7f05021c8c8f380c485030e7c63f8281234a31ea140c39f18fe0ba45aa8281103a2eb45688b00873f160c62a41f785d607663888a1320de0f4ca6a4119873e1bd438986e305c20dbc19b857d0b0e493441687270e52187c31091891252220444281190f621eec42e87d525e20c144f09143046e07640fb84c90eee4cb22c3c39f0dea21cc43c87bb0faa0c540d891428afb0cdc1b786e3224a0f0430f93710fa1143e01e85a680f701ec63b445786c613ea174cc7505d231f422b8c7f16aa0dbc2be8bad066e55243e8874f0a1d15f60e88b550dc62a141d38b010ae30e24b2d44578ade31d21fdc6730592194c1c0825d24224bf442694d10b2e1a7a174cb5518ea25dc1fd8bf7133e0ba21fdc37f06c20b8c2b18c730aa22a142a6807318f612b43e784fa85d3158c63940c597ee2c041be8c7d06ca03141748c770caa246c416885b10f231fc3ea8281078a074463a42e998fa2fdc580891b07f60ba419a944316a90fee1b285f10c26312463d43398f861d3c4f9870085d31bb438682e918fe0fec54242e992ee268c0008c7a818b2fdc1b28b0104c225d44bb8971175a)) (q (ReplayFast.packedGroup 6 0x4a3c23b80010082166c6eb419589761c7c509419185aa525c005417d981a2c820a7c14f2166162c80f417b8ca2123459193de81cf152c073416f8dd254d2088d5b30a4d039e927947b2b6a10343a0863b0d1e149c90c868702de31346088af900020b0448b85a90222039c8c8416f816e1d0431d852702b2148c3a2837902de12b43e787c50e321a3c90c84b3249e51ecada840d02f60b8c0be80011a0e358c37494dd1a4905f62d4905d039a4af20bdd24f173e2db45cd8ae11702000448b83f705820b5c856416f86924ad41a58b3f074e2b820a0c3752c0104de339865305920974908836301da213459b400f882e177c00783fc82630e341bf8c0280eb01d4399411d863a13ba089c673070208e48cb410fa5e21ec4a9f40fd8576096414c40f38cb60fd2077c0fd24c5017602e8f51009e3c4405d8175033d02ee02780ac812b292c005405d812a3cbc02e81851e06014479c804f1e22007c03580bb044e05ba05dc0951e5e01740c28f0306be03bc7a4806900ce007c035806d142e385c79a919b05fe0dc4490405dabb63c0c75f804f1e22014479c80bb1e6a017479440bb84f2089a02ec04f1e22007c03585c100ba05ba04ac01f00d605bc0278f110262014c7b080511e7201a40358037045e02ec7ae80f32bb63c0c04a87750c8622447b240f380a23ce40278f111d7e09e411381368177014479c822f006e013c788813100a63d8402a841101e63afc798827901761d5c113845f1cea3c0c7b493c702fa3c7a079c13700a23ce41178037009e3c4409880531ec201a4033806b00da02543ba8e17112211447b2846b0f0e3da2077c051009e3c442868141032a03bc0898f0281df064475f80330282014c7b08021035e3cbc07780f3082e10447b58f5d0b96047479a40f3828201440278f391e2204cc08780f307763c7c0bd8f50835f013c7888171033f06f478f4191830a064479783bb1ea1065600f806b2bb63c0c17e816f84023cd20a0c0531ec2013c2728f10823b01440278f110a1a047409bd5db1e0504b616d800a823b0bf4089c77d0239043e119830d0ef5025617f810e80bb09e417f805c80170254811800b022205bc7e54111812a408c00581af1f95031e06f92b6818352e46eb405f8e1644aca1b400ba2de3e2401a81450016395471880551e8e031c905941f269a030406f883d21623ba484b813902223ffc0bb8e63216e0caca1081b30ece017c12090b503c642e2088c00b1c620762063c00b1c62255a02fc0c300662374a10402795d254aa005c1b51f96002c02f90b502763e2407a8141212e009ca12844480bf009c222800b036a3f2c284814325b63e2409c9096804f002c09681b51f96009c81181711f12398c09c90970642509c4ab4027826e002e063800b216a168c85881b51f96009c27490ad08f2104c02581c5216e16140888fff02e24f4c7c48035284e366c4ab94b9065606cc02f949c822306d47e5800b216a009c27490ad09b2168c85881c5216e16140e08f4700124bfc7744027836a3f2c71c8fff26f2008c0e095b91e8d002e00581951f11002e0638027038a42dc26784f7036a3f2c02785850b4a26ec85c8423022613649ea84fd1ffe204440580fd29721e4c3b8922b113242941849081046a0444005821105260a1cad88f46822742e421181c5216e06d47e585851c723ffc9ea84dd215a109c9bc802b0809009e0e290b7099e425c01392dd1ffe031c08982fb02ea427a02fc45d033d009e0639097004e3ba40e290b7099e16143bc88130a0a42e43ba8789036a3f2c0a280df00be083421a8965049208b4127908120b2012417e81f9279a17048558469283508360e284f70b49017e84b80271dd206d47e581c5216e133c2c2877910261f3402f84fd09b238e47ff81c5216e16142a1845125d207660e08f46804f071485b84cf0b0a1de440985050f9a1dd43c4876903b2083402f80c309fa3d1c26c802709ba42b2106d0b9086a071485b809f036a3f2c2c28095204605140738965041a09241278fff2102146482c8543278a151417e81f908be09e4562420d886a051407389650492093c840905905fa4b440ba827283b31de440987750ed213dc0e290b7036a3f2c2c290b10b5e107c22e814509fa286426c8e20838b06d47e58555012a408c2d0859f02ee06340c4818f216242d47ff8ee91f12427c043813b088a07143ba87790ed2204ca0290ab281250f485641c5a9ee234417f9097138e41620dac0c702de06bea1381c71e8d067e0b98ee8832b06548b78fca832b0254811817102df06f47ff40c7a046025604a81b11f9502560e68095035606dc7ff90a501fa509406380fd284a42d42c781cd1f12375c0c190b70b52133c0494095836e42940ca8149036a06ac7a38fff01fa4a8c98684e725fe42b426c81b51e8e06ac7ff8095039a3ba46eb81d106a605bc0c1959f216e441c00490b0832b06dc85294b903563ffa09bc13d026204dc84b8fcb1f1203d4a34418184aa24ca0abc20f0576096418941478a821cba083c66100321bb4055849710d607647ba924880c34694030801707a103162ba80c480c3469403040838df606ba030c6e10e26005c05584971a2654f4b0f8c8b171a196c1b7872d10ea21cc6da880100c23504a6e82df03b234ec1f084d72571018664589f9171a1a144d08d3b106e) (ReplayFast.packedGroup 6 0x33c4552867504be2dc20bdc09302f60e9c5e1809b182a2dc44e28aa482f7026c60a837f0dd62c541458093154a48a45b88c6505e605ec676821919e10a2e0e2835f013630542a98c65194e2a94068c43d01621a0c13087190576197c95080d10f421b0489641c5838a33cc149942c838b026c60a828b053a2a940e282db1786197404d8c1504ba0d9438c83a7162a329c15d868301624a8406887a101561aec360874f0f2e44b4632936511cd0b6e04d8c1504ba1c6471287c70f8a1eec00b80ab19c231941868ced0b62329c18b94bf041619ec16d430d8136305410c81c599ea0714653429d99e2026c60a8aa50592188c67a91e705110a2e1458cf1234a0a72145c09b182a0c4c18687d10f861d3c145431381360dfc60a430d861a0b24552430d8136305404983652ab10bf61b2833885b709b4677429385b60a4a178c09b182a0adc17842db8a5a0b6c049830d05fa33ca186c09b182a1a6c8cd8cf118ca2a94164848d06c6067c84f908321c50b6e16d852d05fb026c60a91a523ce11d467842fb86fe115a178c55918c90b6e2ab8cf285af0b54193800a8137026c149c29319e9026e8d2809a859f0b04144409b81362c5455282ad85760a2214ec0930ade33d204dc81d19ea0a74911856f01261e8c04d8cf2853b2a941ba8cf316e21b8c14e835f0cba084c6778ea919ea1a3c1d08746853b0dd46798b710dc62a945e1833701360e1467a9353074a3a8467842998dc6196c46f42938b06329a148c56f01250a2e1a38aa485130b5400540e381c6175a00dc01b0ff109ae00d8d80849f006c57e424980360f9a08bc01b022d091e00d8dfa8483006c4d0423d803626ea119c01b1ba5011600d804482db006c0b6422f80362272115c01b0521089e00d8950843f006c11e42198036268a107c01b04d5083600d899a8403006c4cb41f98036264a0ecc01b097906b600d898e82af006c4c2414f8036260a096c01b12f902ee00d897280db006c4b0406b80364f82034c01b0bc9019e00d895c80bb006c4a6405380362502028c01b1269013e00d893e809b006c424402f80362182010c01b005d007e7f18fc30b323f8200dc05100d2006c0d6804d009e017402989b313ca007c2d0886700421504a2b812c80a701340d680690036014c02784f30b4632da02ec0bb00d1007e026804f196d00762a6818f0d35006e00f815700ba006c4aa8947003a14b40d6806700d601b42a686eb0962256c8dc9499113605d4164814e82af007c02e801d0a5a06b4033806d2ace153433584b0803f007402e801f02d2203200fc01b00ba00744a7895e803701740d6806700da12bc00f801b0702017400e815902ae07644598c4b088d07662b7801a82af0e040298a07117e0d8c92f83fb23b628a444291a903f101760d6804d009e017414585a3015904b600d8289073d0176673801a80a3160400d402193aa08044f2401f8a9a060c34d401d809a013c00f9267003a013c00d8053004213cc5bc4021809e0134933801b035a16742bd856f13d5007e00d81ad00a6013cb5c84f319cd00760d6806700da152c2a784a88037076402e91a50036007410691d900d6019c16d8241143a24f448e88e90df20e0c19b82e10cfa055c45d401d874a086200dc0bb234a04b41af8067003a006c00f8021009a01ac16e8051074e0904474821f2cf10146033806b05ba01445148249117d0146033806b05ba4764028804d041e287449e895b117638943e387a5177623a48ad82ac841f0144026864f0016223c1648e8b113622a444b825728e104b609680bb051226a42bf89e4825b02ec8d2822723ce4764028812d143a24f4474895b041e0d94845412d825a233c469837b06ca0ea48694227874e089c1158365046508ae514812d11d9089e026804f2ac504462a5811081770f1c0d6806700da48a4255405d80ba013405d405d83b206b42d1828b13d2014c027805d09ba13847ee405d809a01740ec81ad009e168c0e38fe283b306b4033806d0fea469425741ad835a0764123806700d60b7400582c9044e228a0d6c1d90456091c033806b035a0b74127800b059215f44518577115e152c010806d07d6340467385ab02e6458a0d6c1d9048e019c010806b00da15540d682dd0016223c164822f2aca22fa0d6c1d90456091c0d6824f80ce01ac16e88c704930b24005422f80ce01ac71f94b10eb506b611781ad132215dc4db422f97aa339a0d6c1d9048e013402e857b0dc22664117838d035a0e444574247848e2692115c1d9045501a60348067009a013c0eb80ac844f19b4113422b8e8a08ac00e801b003e0084123967922b60e9c09688d8848f014c026891684571d1412391d9074a092450e88e9041e007400d801f004208acb3c424980ce01ac1d282db0481091e106893d0e8a0e9409688ce841b0e8c1064241911e002a11cc3790e89086668f83ab043108ce469812d12b508be026805d00a6013cb218fdc83b3014c0268917234a26bc11781d9133908be8d289af002e339a115c04d00ba014c028908f08f64242113c04d00a648ec02e804f1c0a06b423d8fdc843f02c402e42118a82024a106c2eb1dfd0816908884d1b59080629b89b283f320e451041d98ace15844ca948d133104b6348806700d60a1c160812c838b19fc2a341b58642081491541af8cea57fa0cfc69119c6)))) (q (q (q (ReplayFast.packedGroup 6 0x56404f87f3100a1e743da846111c251d4978810901ae2cec9588bf081af0dd499781a1040e155c53c8be5241e0ac2008c01103b631c406b8c0303de328c3d1805683df14dc0fa40d7815e2a3a008c57503b600440f78717096e236c29a8d750dce10fc06b80cf091a107c4388827102a52d4417880511c20a741f0810b010e12244e685b10a06202440587e51cea028c162878305ca09bc1ff83cd135a1d22137c871104e193413742c590e2140c40888270c9a1d9437e826f8ce250c4137882483df07bc0ed425b8ac6024a0f7c5170b82050412d401183b6004402181ef04b7342c29c85c7155907be00885c10a2e05060bd827a802307bc0088ca103b6145c0a0806119450506650866302822a3c0578c0283eb171c54741ef8022015e2b18c94802312dc0ed86e70b621c5c21f83e10a6a195c46d88711aea035c413882f083e163440a8805296a238414e80870216015c5058011101e07d202bc1db10e220bc40288db0a6a12dc373829d103e21cc6ba843f01ae1634242841f09ee033c019805703de49e491c8a350af218e20f7c87111b6209c40a94b50a6a12dc3738d75087e035c2c6841f019e4f143b587fd05b5015e38b85b1096e10fc1f0865711b6076c373853501ae21c4413882f1aea107c2c68805102a52d404388e10216015c008880f053a07d2008c0cf00661fa43b48495014611f423c8841079a096c00841db8b822d7c493892316f610fc1f0853515ca12dc149858503b6236c4388d7501ae033c413882f09ee107c2428815100a52d4470829d010e53dc3ba87e90ed2470c051822d03de082416282db8af21252162c22d0d220b14287964520ae4d6482841db96be0a4c2c28b7b096e1704572853507c2076c401881911c2135414e94b5084653dc3bc881303eb15d428141db8be22dec32b853507c210fc6da87f125721184957823b019e10840fa808904e24c140ed41f596f60f8432b87f1255e10fc29a8461019e12146da92b90b0a17045728923124e16c441586930cde11f45d084950c7207d43fb8ba31cea0a743ff8801102a21cca4d872d04f24f1214ec4b70a6a0f84470813b09a907d633186ac83b7076c13881f485272e542af8b6e8517097417183e11b12281441988270766565a144c4b704ba0b8c45b834d0f8e1f246da881b2262134c28d417b82f61e8c049417b8ac605ea140c9df1861097e29885350125081634882c9051104f609e8afb0b062bba09ecaef027a15e4579413d827a2bc42bf8aee827b2bbc2b6961d15e904de37291d709a90456328864d1905044e2b180931a9e235464a40f98b0a28046a2855d1a4d032e07c81148117156409b4043800e010c57f82c10d220a22021c113011631bc00380cb18e219cc426804322462fd4b1d813c8227022c63780cb18e2044cace825e8227032c6388205110a1f5443f87c311061e6c003896d17ea044c5414205800e032c63886732c762eac140820517e90a0600380cb008631c2102c08b2aae31ba045c007019631c4339864f01162fd45a9931706de1b8c43a886d1042448cb1d8bab040a2bfc13283a123a63aa46354205800e2d4c98b88790faa21b4891887510420dbc32780cb18e21a44160838b2a9e56541e284850de607342c8807b0126142428740cb8196318c2bf8c5283ef05a4107417f8e8218b45fe40cb8196024c00386910a12479c57f82c10016569434a80e50a1d04f6aab8baa81db338c821405d86ea0172003c13d000d032e2b68c52800f032c63580ed15fe19f46368c710de20e2c0bf8c6f011646245fa88810e421eec5a98007125a07dc5d5417f98da03b457f8c71019631ac378869b06be198c28e807b01ee0cd442f8a8281db03b40bf820518de2d4c6368ea104322074375837918d22fd41798a82840b2d4c0768c63019631ac636836f0dc608145d58a830cba0a046388679070e16fa140c68905022fd41d28ea0850317643a08c70840b03b463183a718e2022c5fa958d0ae6026a0bfc3d318e103b60768c71027b469463640ed98da001414840cb98da032c8d28c708197032c09e884715fe03b45fa826d04162834637800505021bcc0bc8a82827b28346378839175650243888c690dbe2a0c37a95a318a503b65068c6f01170e04045887f235231ac1788c6d051603b4634408b87021f0c3a782928087010c0458a828197024c2b58c52811719cc1024043870225b40218c6b0de2022c63680cb2315022e541828b18d20b6c1c082f316a5010e0218c69011631b45068c6f01db23cc32a8895053a2eaa045c04318d217ec32685fd0be20e044b6808b15fe4c545d583930197220c43f88850f3620843e187d50991022e16082610ce60e044b4896d15060d8c07692fd078a0f040bf80cb011604f498040438be20e044b6828b0dda31b41868c6f0cce484c8d19409262a17b457f820b00861e843d287530f861e5c3e9885709910c361458c6d05e3188c54142db8dd62d4c36e828b18d20e046378007098e19545d5892b053b211c57f428b851621fc1c091a918d61bb4456428b8f860a2a149c34715050a2e5a995cd1505097e2bd809b813605ec1bb81c482f7026c60a817b19ea0e045b88aa526a2476c44291a919de283467882b718ca19ac0bd8cf501363054178813682f748a4375809b182a31940bd8557194e48d4ad3843d19da) (ReplayFast.packedGroup 6 0x434c80280870066437421290df0286136444c8385001e422a019c7692809000e77890e3009a00cc0018a17005251a2019c7e10ed2438c77880cf009a103c86f8033085e437422d83cb07ca17042628f9308aa500c08690e88067437c2f88e7b009a10e40198f93053e173c2624033a1ce438c77880cf006604ec6c5908b03be13fc869806508ba43a4037810d82ee4012037c1bf2c963d42032c7690fd2438c0679403200a0194a8f81770b25019623d94271ea1000e3f080cf1f26103c214842521ce4374abf813b08b60fa403785c100064f341018235211501263f080cf009a103c072823b0216439c09d93d7120a01942ea8fd51ea2012486f908b05461002085c40f085210bc86f90dd0796116ca974109882a106c86f83cf21b903e61e5841107c5013e125804e81e710cc2d18886819b10cc98740c58a32026a057c245009d029691a82948083338ca16804108a5028e1c0825d06c6566200acc45246a3142008c005002202ac28b86308023064400a80112ad20012008c005002a00442a98c3f0abe304a00ac011002a15e46094015a916028c05280c502b2005456c80af154100560ac85370caa0dcc93c801510ea18a4220879b20d60b2466e40c5814a522c29b86550146170457292b106de1cb443987b12a2e07cc2bc92f1178102be29b94d3103621dc98b40a38526028c0088b4f014a00142a98ba30a6e1704572855317462e842aa8a61015e084c5ce85f32d4102be5a08ba317420dc4164838521d2002c1c890f324ba073415281a6814729841028ba08023029400280cd0022028c1648adb0aa60b240f740a3800a029406680a3174602bc2a98b94815f028c5308005014a0044297836329c61f3c17d40a3800a0294008864d019a0d840518adb0aa62b2c057884d035e2a82057c52f29c5028e00280a5002202261bf9478802303342e08ae508a2145c5d08ad91c56359c5178a2b015e19ac2ac85f1002223bc19a85530dd61ce46ac85b901f10046057967104ba0d8417184b70b621c5c16182c701e620cc26583df07ba1ecc3d680c50f3612b43c1810d1a0638941a680a3011205743b3878f00221d2a079c2c7058602bc32c83b3067a4d4406287c707be50a206bc3b304fd033629b83451cbe170457286552a0d02962e085170072029460f8b7b06d2195417186e702b64962052cb7b000a02945e5851702f6342c556837303e61b9c08740a58a2e05ec6858aad014a342406685f31a0a084ca358b1c819b342c55683731c4d0296556851702f6342c1b98cad0882029458e825911f9029614288c904ca4ac434483a108920584adf802081430b8c1b4887a807305046854011819a1d7a002c01103b61b9c2e085b10e2e001413d84b70072262c4c38a8f180619640f982e306ce097405080d720d650fc141823f018a0224052810d0ece0c1c45b878f0f661eb40ae8db5095a1e0c2e4935107ba1d2c3af8311051a033206bc36705c607cc32c85f10dce1e643cd881f0f6221d42e483070606134c19a92792242328a062c25d06ce0b8c0f98659096e1b9c322874d0ece1e34051810b018a0a0c3cc8795103e1ec438a84ad06060d349a8815f061659c406685c903ba0f743a440cd8bba0852062c0890149028e12e836705c607cc32c86e7116e272c0af80a4814312dc211841d0bea17ec09b8c9d194214dc5068ca281130d9c0438443051100e62e0800504f612dc00881db0dce10fc32b83e10a6a02242c280a303e620dc6c488d7007220bc01980a109ee1fcc4028461053a03142429238818b5b146288a3505c6053441984df0a01028e0028a7f03b617043e5827a811307bc32b81f300b630fc1b3828a800b0224002409f83e614d46c488d5105e05643f98805019900160ed8a8f03e6196437385c106da001465183750f4632543b18ca10592027c5d992f10f6620840d78c60813f2a3c9118b09071e0e243cd87d309f5001654781db06da07cc63880110be21b9c2e0853724f221d4439879b0f620e3c9788bb325624c540ac8c9d0be6031408980051941022600885f103b61b9c2e0851701122ab40bd8d0b03e60dcc29c927910ea21cc3cd87b128ea4bc458e8bcb25624c540ac8d050aea17cc0898ce9002e3422044c6570022076c06b88c1118a03cc56d83750112056404f80a300b62b2c2ab8736814714d41f08657087e0bfc47088030fe211843b187a31465022646288c10a6a0f8432b843f0dce1704a5a88d51546206440b81f108461fc4400846308c20a7406787571cea028c04487630d2638aa04fc0d703b6004446088c501e62b6c1ba85350cae17040ac932f040e027c02d88a520c9027e46088c501e62b6c1ba853507c212dc32b843f0be21b9c2e085b10e2e027c23187ef1002238426a82f709b62adc1f6968521b23bb4565818d0b1e40aa04fc159118223140798adb06ea14d41f08657087e027c0f684610fde200447081090342155c0f7c563159507b604381f103da05641f084b70cae10fc37385b10e2e108406780a30ece1f5c322833d021a0a743ff88070f6a0c1416f82e706b61d2c12b85b50aea15e442085db07fd03ce29a83e10cae10fc373836f0e5a03cc43a88731b6a1fc440092b908c6510414e81f1010e1084067921681af14d41f08657087e076c37385c1106e07cc6c4836d00b6235446b882f1062)) (q (ReplayFast.packedGroup 6 0x1c6c5308ab705c64ad425a87c70f8a020c6da816f14de21c456a85f1015104862a4854d2c4238acb1b863310fa18b4375811d2b3a09ec1f085b102ce0564572871b03e6497c5c187c7096a36d4445887126962d042f88b9d01534c5489085e90bd6183c16a80bf235602a2045c5492b3a588413d8c4517320a5438c82e304ba01cc3e387c50f361eec2a696371abe18cc31a88ab10fa07ac690816f255a3574045947d029d0476b10811d2452326a08ec11d24522d7a08ed59d0a9204742a68553194204c4a3c8c02823b48a45474115851651e464340c3ab260fcca2680c28227458c0818230821f06d419d8eb90565043614a8c2d06fe4d448ed84ad110a1f3c0868d2b05f634dc5068d352352469469d410d985a0434164810e821b0434087c3c71a6d04361bf85531906045414a9351056e1f1c69d882108ee4aac1778cba807b1d0431e859f03a6063c0bb835b04d61b3401e41038db20bb40818200821354cc00b810881b30364a138ec0821707240db8fc28213152c5ea916301de4f4c4f68e62820b479c09e410196320aec55440ff8a66072c0db8f2281f30b541ce83270aea01e207ac1771c79016e0f9805a81e712345f7408b81e62f7c0458be7234a15bc5f540f381162f9c07a91a517d503b63758f7d01d9022e0798bdf01162fac23b91e703262bac0ea82c10d2a002a079c08b091e2faa045c0f3052a03e45d382b7176219ac04540f981f215bc5ef40f98f4603ce0798be881eb005c2c08bd081e703cc2bd8bd881e719cc07982950a8e2e9a079c56f17be53ec5dc8bd1052a03cc33f894a81e71b845e34035825e00d200fc11b003d00d6023803512c503c611386b481cf0e6c1f940df8db20472068c61d0b5503266ac89df014d026603d857f18c102460648fa0800b001464d404b84a251449124045808a144402580910b46091c30d86b4812301142968099012216aa04cc04b008a14b46eb849701561c1435a84a501322522025c017056a012c02285130a22092429680ab234a21a4a7c80d1075e26248b7890a81a314442d1804f045e02bc0268055035a06940f4404b808a144c288852d0a9a469404880170b56012c026822914920412064c4cf1f35011629685a50b521294251804501a2148c06485a5094616a411e804d2bdd03468d2801704510326387861b048d02461b585130156005c25280bb234a02441148513044e5a0caf7836b0a22148c36c8a49049a24dc0f481ac81331c0c14b409181e6153424b86a90d46026404880c9033645bc65b40c9a7c63cdc1bb40c7949214aa04ac2d5012903161bb80b70005030e9ac955f0d6903062d886e305c61c6425a8783014102ce366870880bf054402f408786c60342040c6f52b4501e6165817c80df575c073405b8cae016a035c64f07a9019e129822705b901969488b3880c71994236405f82a6309202ac1970d9a08bc384404b845e019c2d240499fae06f4804403d824604a425f80ff04e9008e01f870a8007008c0018fd52ac606f4a1390048057000c7ea84b927fe000cab1400f804605c4001800f1fa9008e00184e280131c0c13b84908007000c8179583036e06ac8699005146e0302001c00921ce008c01e90e30b1a000c0b8802b08f211fc86f8f5109d6036496490850a5649f41d3962f2b1100ae0018171200a0024873803d21c6107c2c68189030a43a4778845d019e3acca0140038012439c7c9813b007a438c20f858d00461364281880b1cea000c8028173284e05dc7788f51284243a2001d0e71f2604ec26c90e3083e1634281880b1cea203c0ac80f1005648740c6957f1de2017c0678a1900064f14228827326c602042e685d080573e4c80290e7005643a201ec0130046136400490e7028a1684874803d200a05c47c98173006a04ec2678ef10092010c22f90dd085a4d8a024c5a121d216142288157093208b4a1380551ea2507406187670c920ca486e8423082a04241f790eb21be181c203403d8012439c01185a121d200ac8b78f92805705648b184cf0189002601e859f21d2002471c90050a324de40a1802b01fe04047c985251cf607142698f3b21b9002601e85a321c6167c2c2814509b2141c27490df082611e4024804d0016035400480df00d624dc12a908b21d61a5c2ef849524960ffa024c03d0b0a167c2d190e309b213a486f80090092434c0b981c32009012685f84e921be00f428384d90b3e43a42d190e30b0a05148b78f93027200240b9806b00924012004d0e900123bc2024c22d00f245bc7c9803508f2363c00490dd1de2012406a80c9213e250c7a840498826012c3a6949d0fca11441e494d4807b5ae401184e921be438c23c8413007a012c27384d91cf645ec248927d005603fc7c98a0f0016035479d90dd07f21fb401a8e7b03f61c0c50190bf0272018a01ec0c7007a40140e093ff1ea100f601e817721d100f6778916f0a5a06848b78f930046048427490df09ce39eca138f510902072c869942506560acc50790bf2116002c0d98139051e02cc20b86ff21d5008e0a281251c72401401195b92ae500ce01e85a8801f06f48024003a1c63bc40a880e50fc2000c8758181046608bc86f90dd21ce116c3b080f91f2613340c490e880071f843f3879121c63bc4067804d04a2000c833823b021601248738f9327ae3f5407a883d02e2) (ReplayFast.packedGroup 6 0x14b41bc809b00722fe454382f3190500e625a84f90dd6021c38c82e3011a0bcc01c408d896a13e40208295157a1bdc3ec401f8e36010403986eb00fa02a467184d9000a0234218928f05ae0e9c19d8a6713fa007a046c6eb008200e4090808d186259c41798b2706f216da046c04106ea207416a832727d101f60398041171a010469d8c8b158600140f9807d1a8a1234164800b23a2449c83c407d80822b0c1b68d3b0ec630d4145827a80e701042e080a3068a01f40398ac3023a008a039c041014601f4a29809b05c61c6437785c109b201cc08e811508622af455f8a870e0e05bc2f88a1a80fb1bbc5ed84d901460d1433380410e36295c5c6811d171217440f0807d011a039a051c0a306ea452a051c041186a08648f382d68113159c04140878082021c3b18abf063e34da043c04114ea0c7c61640118082001469980111a9d020e02080050aea15fc65c407d874e0812020d1bf008101662b68aa0808315442a6959d000a010403e805917222d1c5ac8a59056e2e5202cc07d008256740028059158e32446ac8c3b0146332202cc07d024a567402c8041000a020c61f8c95159633349a8962d2c7d020eace80050ce6020c8c3884d2422160c6054083800a160c54b407d824a56742a880590082001425381d1010601f41d6903121de507cb2290a10592161c29d856f1559020e020959d01062e845b58a5d1696028c5ad408383a20494ace805900820014253808300fb0494ace805900820014253807d075e0b54850856f292d020e00283ad177a40c419b90c100ee454a03ec1d1024a154402c86eb000a129c38d807d2062048ca0f85272c8a05d4a1381e50e7101f62a880410dd6001438d807d0cce179cb1981370976238c01f821f05664e341e784f080fb1bac38d8083040e08249bf8b4312d601f410b8131055d020e2a89485029d010602c8005094e1544ace81250e361baca16835f2c6e56d419d92350c96021c0008041255617c40448719023629640528ab115122a5c17185b10dce0414aae83a714d2020c25a8092820b19d4082869d04c2214452387bb074e4ab4534411b84ba0b2408d81051919046e5b382f31989041638c8675087a189c1be4089968e30dc53b85210209021e91a8ce30dd600142538089010e479c61d813d14f60b540e882bb2039021e91a8005010e2b1c2b68a9c810f338c002813916d62e445bf808703a22b7c7df83a702362cf209cc6eb000a0bcc01c8d4a80b31544ace8125000a2d4456680f302720b8c9a884ad0dd6016491a8a6b0072316c6a54059800a1bacace813b046212ec2a8871b029e51ec0128029043e458c2918059075a079c319863b292a1cec90c82d5090e05d407f413b800a04da09ccacd06c603ce46180f31502122c545413794b623e2098c6eb0461049609283792b3a08e408787eb0aa2053c39c80250436098c3169494824b0de438d86eb0e8a0dd43f5810f0246567c25d838d000a0dfc52d8c3e8247191c31d844d089656fc1068ab3098606ea087c385071a1b1a045c2d51472002a042cb950b022df2003c53f0a7a001a018c3650f861d3c38086bb0e51008e3758023077e46e2011c039000a02140879235229615440c780310592002c8e8802301161234992408b8ac6322a011c2c90dd60adc04583d3066a008a018c00508160e04ae691db110a46a42b0913700620b5a087c039021e002c164856f1abd043e04282e306da0ae41bf81d1069d021601c836d02460b24001800b010a15bc6224085a22e1bac38d9235031e060c0928cb7010a043c1124125a946310c8c24123989e310491a8551057d00e60398039234a04148f382ac80730db401c4073868a01cc1df919a80e7469403981218592081400583a7222e48940cf40738242158c2a88c870cbe097417187190aa234dc08a8d3d00e61f1caa38cbe8243153491a81210ada3342090c54d000a010416491d1001502a6054896a822b199c08a94091ac904762a685590059045630285ed04864612016c0050d36184c388906f007e4c74217802c81a30b8c1cc834881231a4417a853b061d022e1c09354800b05fc002408996b62ffc64b82f3151500e61ba8002802b02447d088b1220500160448553002a58842bd8004802b0224b1087230072022c0088b990aae1e8c3e58014811715ec04440398112588428b87230af600e2044c08b0f3e155c0448229007e1692044c5570a9a022cb1087a3021a03445c68ac3186a02246a240d1871a0342086c10d170d03462ab942d06be154c3d1854d011658840688abf171234dc61881150135034606880db8b062a52068c673090a0814164918700162134a4c91232422036cb14408b811632c40ba88588117022c2a485a90a261524ace85a910b2053c38d86eb2c6e1424157863309060344acf83ad067e085a054d37f26b62922045ccb10a9250b42a496370c6621f42a686eb023a0d7c045865702ea1144ace962104f602a453f8c4f169e30a46c482c903e6209c418881f140a1edc3ce88510c4a0964956827d027a2ea489e812115ee17cc34e84852be104866c4881f10a2195c3079119262a06e42f88d8d08ba1a72054c5490a9a022c0ac811d2b3a588413d837f01520a2c12e925f02421d545d040a986fe1c642a496370c6621f4316854d0dd616c40b38159023a5884ace827b15ca))) (q (q (ReplayFast.packedGroup 6 0x1a0407b886510da1ae4394403d8a1200f401940a9a27221d4439886d0f361ec425680a926a103de13083970d021cfa078c57901d900761d3801c817f0bd4080401d87460b54071946102da4a6c0ba8165017e03fc00e957081c7038c40e806b05aa0b5c2bc8df10015038e07180d7ad0e035a071c06b08e201ac0ad815c81af142406b40cf819e03da06bc03d0325033e2bf80ec81970e241c28ae6817b02f460180cf019600b41e940cf97f202f42bd8c02819702f4601856f17f502f605e91a517fd02f6348848f17f611dc8f38033027a0b0400580e5232102be30b81ff261501b65c6806d158502a612e865d06de035c475406d81e221b4256806d29d630d2036c0a906de03c443987b110ea1e6c0578bdd05c20cdc2658d3b00da032a057c0f110ea1e6c0578b2b28ea34ec0368190815f2e3456180f110ea1e6c911835f171a2b0c1098d41015e02a437192b102ea0e8495382eb0e42033c121806d1a8a0b2433880bd090a0cb419988630446169c2298d32819f084c6a08b8d019e02be5618d3b015e52846a240cf81522e343718ac3042635040368d452d421bb42f881fd01c61c1a065c0a91a8a2b0c3718bdd066e53f2036cac300da2cac3448240815f2b0c07888730f6202bc5ee886d095a21d43cd80a91a7603e406580cf186903e60f9836f04ba4d443ef88ea81e344e405440cf90ea21cc6da879b0f6201b40578b2b17ba5214958816502c2008404d88c91b12322a065cac31a7607cc054836f0dc608241218b4306020de40658c35074203f459540cb81521b8ca9d40af81520dbc37182e1066e4bc426581eb198501b6054865d06de0aeca3a82591a76102413f404f88ce0c6a006cfdf123e3f6a002c00503aa4512002c185029603ec0a580050d9a1b4c0654005a56e167c0b885250a22168c0068045009e1c7400091e70e82284c26083f301f20012027c59f001f1494114400da56e167c0b88525030e14442d1814b01e2003c0068173093d003600091e70efe4b24006815e801f4adc2d1859f0a22061c117804f015e01b40a1800f1df23f94888911520fe424c86680cf0266108413c82f881e3089c07891a5034a09241ad80b7075e1fac86841739db63abc0e7416f82a23254108811a82cf33242bf8d1882bf32fc0aec5751965056e2bf85791a1d006e385801b0e0d055e1d68285076105062c08078813b099c04e4135800e0502039c07314ee0dc408a407386ca01ca002c00502690546002886e829b001464940b7800a02da0a0c0052bf504ee0029580827300146984131800a292a095c0051a9904960028d56824700145f14121800a2e4a08ec0051aa5046e0028d5a822b001461e4113800a346a086c005199504160028b3081ef001469240ed800a336a073c00519bd03460028ca2818b00146b340c3800a2b6a054c0051a8d02960028d42814700141bb409f800a2e8a04ac005171502360028a5e811700142ad4089800a2b02043c0051591020e176959f2b82053c28f81f880fb0f5c0db81c31fe501d62b6856f178101ce002956e807b0104284924f2d0e074c01e84190b4901763d2820b12fd016e02d8a6f00ba29a40398a65021215ec533407380b61604537405ba3ce016a035c1690221016e8d2805a80bb15b4531405b94da0b3c51d4041800a031201cc1d10ae100b62c18017000a1c7c25d810917aa53ec2a59163020602dc8b3843b02b2044c36e802d28f61424509953307e201ac8b7872710da12b401c80d1153e2da201cc015180900b6002838d18222db462f8cab01a21f1c8ed8db5110a005c5098cdb19a6532409591a907c21714589950b19ad007e002801f1ab615a4694401f800a15bc2c08d1a803b158c1934011812a001600f80110082007455f8005158e157c54e401fa45200440208005003e2ae4011c579152d007e348802300220014079805c803b469401140118022010404d800504b500469148011003e0104002805b00721a6c1af802d003a32046158b85051634aa00ec0410cc600b4061801d0d361bac38d81d1021a01cc0f9807517f20f84054901280eb0d7c002837f0516288c01f82e880e70104331802d021a0744061801d16ae0f8481d405d83a203b201cc0110072479c011405b80221d8c011881d0073010416b40238082001431840118082001400880230dd600e41d18a4113f601d201cc0230ec60044375857b05d6001401c801f0ac634746ac83752aae01745998b9502b2096433b836d1cee210a011c5630072008c002945f0af630fa011c03900460014a2f85791815008e0088039074e4694045805b004500462b180390cbe001412f843f096e1c5c375807300fa0db4374857b00222f94333811d022a0b846ac8d550b6619c496086f905a249ac3f781eb252e09c203ec0050af62e52039c0050072007c671945f00e6308c5be83752296027c68a4073a8be001467186eb0cbe0104039807d0cce572c91a914b055203dc1ba922b00ee456c8f38e8c80fb00145c78c37198a0db41ba881d1cee22e45964073800a338c2bc95ab16ce0dd404f40398ac600142bc8c58803f020c044855d245201f403984d90082469404d84f9003e34dc6718001264d007e020807d003e469404d8b5709b2010427c84b50a7635d42f892ab00022e2200fc07d00e60104375801f0d2228343b1854d1d42) (ReplayFast.packedGroup 6 0x1a01ec691007900463488010808b011400340d986d6001a06bd06f000d03560d2800681a716540034017802e001a030c061000d033e5288006819736a400340c9960a001a062c69118850306348948e8033006400340bf844e001a055c0ab000d02ee05d80068163469400340a7908e001a052c711000d028e8258006813709b40034099892e001a04ac613000d024634480068107198400340798d22445a03bc4a1000d01c624d800680df1acc003406d8d6a001a027c003001600fc027406b903a0b54005800702620b24010405f843a0252023c0ff1d5100de07f8dda8063168c00d402d81fe39fa011c103022d001e01680070046342401880e304b500c6011802d1a1256ac0118031005b15ec003401d8de20a62003c023005a00740038ce50046011c01b809301c62ddc08c8d08806f011c0118b77255a556c14d402d803a00b41848037050e04ca01bc02d0046479c58c402d806e001e011809b003a011c01183090212024c5bb800700d50076011805f00da2ef400e8d09005a0a4200ec02316ee0e9c58c806f003a306a003c52d2b7a001a037c0472b6a14b4069406d8046026a02fc023179254dc01180319a12008c1d382d500d9008e0188467008e00c429e86e101fe1ca443c87d503a2277c1bf83c500be21b42568585004657849a88bbd074e28e202fc0310ada15bc66e403180de00c403880e3050201dc02f91e70afe2c4202fc03100e20a1c02f815902220b5a02fc05f0e8a0de40238c4b029501de01880e300e21d141bc805f1a1e309c08891e702b2493c5908d23196619f405880770f8e1e9403c92d480ef011c4228ab480e3011c018805f2a1e038c1a1406f806e017e018804700be03fc037807117aa2e84650814710da12b4a7d8c4f06fe586c95a407180de017c1de8d4480df00c42bd802d0771019607f92d70041017e01e803180ca30ec023806f165e017c1ca80ff00624a443e8886d095a0d2c0d591c7158d01be023806f01fe019461d805f252221b425683a717c253b40d582a7172101be0328c3b00be011c6ac82d901fe088407c929117c22cbc436912323523544a1793151a9617c454f8de902b23244a2b80a680cb124c18d405f8a5a011c29b8d2f0a823244ade8166809b07cc0604047808e03c40524047808e03144ef834500de04942b680ec808f033c2b7802d024900ae015902903963c92015c1b71e95009e36c8082801b017c0064005805600141268026806f54dc03240358b020262002c02b0a1200d400280370056054c28881d5126e168c382804d0d6a167c0718269029e08a201bd5ab07590016002803580560cfc013c511048d0016015800501ca09440284005804e0a1c01580050b4601dc8368f95001608dc01b90f101aa3a0419a87030e0a0af41a090f51fae1084023812f006a4b6403887ab06da0bdc41940778e8a043c0b68228804f5a0401587450b3e009c00590f3008a05040c84027ad0200ac3a285a3034605b406580270e8a1c1435a8573032101b605f800a80573a5c0a981d7005601dc381803f008207641ab405f8d4e117c22c8ec68057017c015803f1d2d017e1af92b700ee1c0c18c80b728c23a5c1188630809f451407d403382160f6a00ac04f00661bb4365805f011604e488891130aca163427783ed012645bc00a405f8d96017c486818f02ea149202fc0330d96567c36e80a305aa445c1a2816d02d205ac152922520321c3c1aa814d01e617c406495d926ed00ce019818f0b49013e3a0863b0122479c92786ed009e00f41a884770066017c0ea806c809f013c24782d52aba002a048c6cb2b3d01b60eb80e301450196693857f19b90166376870a80430194010806d00b201b4032802101fe2b2c001809129f6028a048c06500425484036c0650b0616042b78a97005a2a4a032c09100ca036c0364065812215eca8b402380ca008c2b18064812301948d291e701220b3c2bc8a3e812315e454e406b81fe050c93a406581ae0086010815b00d603fc0e8806509760e9c9c08091027a29c429f92a510f21f542dd91a514f502460e880ff06fe057444487d1078a02440698a908123024409a406580d615a42b68a928043016c1c2806b03a200840ad80ff0146456c814402180b6056c035858502c20ea40af84bb2b820364032816301de03d401092e709ea10a470980eb080d019625d938101fe458c296806510f21f5414d815c82bf073402d815b00d615a40af416180b60e140358585283e05842b491a50e8e2ad48d396450d1e2a4c24582cb2141058687281772b8d057e53982a714a9056e035815b02bb15b4529415bad0e1b8c03580ff00b60e140e8829b26321f443a792ef15560864554414390f21f5414d406ba3ce050c0358a47152e01ac0b4815b0afe458c558415b80d62964371852d0a9e2a244f191a5158d050e8f381430a964694ada815b147e15fc521415b859e052e54e857f1569050e8f38a77152e469452382612ae22b1ca7f82fd0f4104ce1d4874481af035c1d391a505ad035e02d8a57066e1b8c07f813310e621e43dd87d501ae552455c40d794ae010495680d7155d04ce07f96631556086455f4101800603fe080813b01fe0dbc1b8856314ad04065278101234a038a080c0ff06de0dc452b857b14c103fe527835f03ed03f60b4808a81f74c7416940f986ca)) (q (ReplayFast.packedGroup 6 0x56f4073865502d202dc01c80250005006e03c800d0ada18c409b856f00ea56f407381d1070a2dbc0a880ec80331c7c36584bb055d005600a885324cd00560ba818f10cd003603c800d0016006c00a80a7003200741c6802d006d007603c801900360054020958d172a30fc049802103e653ac25680a0803301e400d800b002a0104ac68021003a2e5461f8d4f003207ac054401d8042197400d800b002a010400e958d014e0e3400f823105be024c50895d1008e2bda00fc0210cba002c00d8015014e1b7437680471a91007603c80150016010400d801d2b1a2e5461f801f1a9e00640f580a90041007e03c801d172a006c00580150082563461f8d1d014e355437b8093009a008200ec0ff003a21fc3a78043004100761c6800b0036005405385811a2d005603c801d007a01e400f80ff003a01145ca8d1d0dc64ab43dc87af002a0082022c079003e007408c8084803f01e400e801e807b2f942c08bce806701e409b401d80f2007401080ff00662f945ca86e3002a1ec49f2401580f20cdc170800b0996005497840338066160c5db4033803a008426c80410a2e04640198a110101007603c800d801a046a00dc079003600746aa80378b06331a00ec00b006e01e40208045003a00f40258c3f0042353cb388b94809701e401e800b01fe562c0108039172a096415d80371a9e2814049403d8712002c3408021006e2a64926887500ba026a01bc6ed01a5007603c8b330b062c3a00dc079008a03fc020801b16660e348d4887f0e9e007409e958b004200e402f92ca803b01e400d804516661624523401b807a19f42d9804500820e2400d9345004200e412c82bb003a49c421e89010f41006e0208045007a0e2400d9343007200dc049401d80f2333400e8b66806f01e432d85b301fe1b840a3803710da30fcae98ccc803701e41d78041008a03fc1c49219005612ec9c080390036017c1929032803701e401c801b21a100ae0c18177005500f61c48079008a03fc020800b0096562c0108039012619740a386e110ea00dc6da879b172a362400a803c809701e433e85b3008a03fc0258d1d187e1bdc04984b515da2e52025c6f1231221fc3a780650125001604a86ed01ae06540028708808b01e408d8105071601040228115009604748d488850faa220c3cd808704b20aec09d8121078241ac19a812b009e0162025c07902360e2c340800b0136082c0438259057605e44bf86f50de61e8409181130f2e0bac09d8121032a41ac095404580f204141a2811b0082002c039808701ee1e54022854f007200f40f58019025651d40904045808a0b8c090404580f2010408d8105068a01cc34080510046021c15d826107161c041d794da80874b5c0494041ab0e01e4ac2400582aa002c0218705000a0354036804501b24514020804b06ba0bac912404580161c14002806d00f2094406780570e06010c03180391a02038412785270ac90016005804302aa001421980cd0a2a01141db40438016055400280430866033428a80bb008a0cfc093846e8087015c00580790086036409b40578016055421785150156036caa9404380161c1403680cf00c600e468080e1011d00f632f8b74806b002c0588228802306a4052400f85424bb47098a0f1275002e01a800b001e00f40208011001600f401a857b0112152c2b780868023016c3de88810f76023437a838d062a0cdc44287d503620f0c1af94f90085003e01e804101d6002c01e80430069002e01e80410022002c1af9223001d01460778086808715ec0444035806a0102012c15902ea010c5ca8c3f0dc60092021c1d10a7e411a01ac035007b03fc0058020806b01ac06180350017002c0014039807200f403c80d08073010c0008079007a2d7c02880bd008605a464a803925622ecc14d8751151d00e603c803d192a2d7c3718b0900722a3a021c04300f203fc01e800300162a3a021c03d00ae0184021405780f200f46458079007a015a028c079007a01446458001192a15b46304051aa1e010a01ec03d000215ec2c18c56807b15bcad0403581fe027c1b680c2806301bc036808326b500a606780c680371144049854102de00362c1810c800301ec2a5800d016200f40008c4700361692012c37f24850036006812d016e000c006c07b035a0094adc80290a9605d40c59385248a149429393790d9618cc01880b300a2483c01a800d038e06f475a8d6b1e3501460ea80af048e014430a952680f701ec2a585090b5101ee0d680250a9602b405c80dd0b5500d601a807a815b02b42a581ad0052527c2d440b3800a169203cc0b100d60102033c0bf0e1d017e29f8210809301240e18abb2011015605b800280672d8c5b2810916cd001e1d783ad0656001a00ac1eb0032353a005c04105920814005800f07420bac9588175002a0944060888c802b0cb4151888c801f0814164800b008201ac03c800f1cc6005492e81750065005602082050592002c007816900d60404001836d00be15ec04f400f8082099403c92250e4201541ae874306b601ac00a870f149200fc0948cb7031e003a00ac0790456019c0728cb703c60894166801528ae18c202ac0790d9a02cc02a8225018a32da077d17d024503b607f92bf24e903aeac68010800f57cc003406b8d2201aa00ac6910029018e031800681c7055c00340db820e) (q (ReplayFast.packedGroup 4 0x18c403c800b041e0eb41d78091001e00c406494850a5600bc365809d016a35a2003c009000a000c0068019000e01240b68012800f000c00c854f00120014296800d002200540038cb68023000c00c854f001a00144868009001638540368705002203f40ce401180f20eb41d782ab0662009c008401980f218c2004c0790006006c0028003001600240bb8a0f028a032404580190a550026001808b001a0014001800902da01f4009c183002302dc2cb4009801a243400580990292006400481e30052060c003c0130b2d001603c800300160264019801108665ae401f8d9f012e00748b784e709d206649e9801f2c4e022c07e800501d2147c05b955307b200ac03483af04c6001a00fc0790036000a00ec079001602640088433012e000c019803f2d7232dc78480130037153c318401381fa02da008c0330016004c01d80108027004c03f80330006002c04c801d0d9613b421384a901d2006a00ec70b044a037c118808a8037002c36584ed003618cc05190ec8037000c04585f90a5603f402a40138066000c005809900ee01c423280970022004c00d811f00a6019a00dc0790016038c44640119afa032c80a400380f2000c31840058132020c05280950dda004409f831d0e11000e005801b0046001403c800d0ada04dc2b78cd522c6) (ReplayFast.packedGroup 0 0xc000800b0006005c01a400380f2000c0038177000a063c0c680090092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30776 : (runProg 6 (evenMask 217) (s30776,get4 s30776 0) p30776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h86 h90 h96 h103 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30776 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,Z7353,(R u1 Z4 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z4658,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1799,Z5530,Z1799,Z1799⟩,⟨(R Z2692 u60 60),Z6330,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u68 Z173 68),Z3883,(R (R Z7577 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1100,(R (R Z5127 u86 86) u103 103),Z1100,Z1100⟩,⟨(R u47 Z1995 47),Z5680,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2821 53),(R (R Z6600 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4274 u90 90) u106 106),Z7810,(R u65 Z428 65)⟩,⟨Z1308,Z5249,Z1308,Z1308⟩,⟨(R Z2266 u60 60),(R Z5778 u106 106),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3093 124),Z6889,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4496,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1557 32),(R Z5388 u90 90),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6022,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3477,Z7093,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,Z7430,(R u65 Z27 65)⟩,⟨Z961,Z4704,Z961,Z961⟩,⟨(R u4 Z1837 4),Z5551,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z6394,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z244,(R (R Z4147 u86 86) u103 103),Z7654,Z244⟩,⟨Z1160,(R (R Z5147 u86 86) u103 103),Z1160,Z1160⟩,⟨Z2072,Z5704,Z2072,Z2072⟩,⟨Z2891,(R (R Z6672 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z535,(R Z4308 u90 90),Z535,Z535⟩,⟨Z1373,Z5281,Z1373,Z1373⟩,⟨Z2339,Z5806,Z2339,Z2339⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6932,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4534 u103 103),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1590,(R Z5414 u90 90),Z1590,Z1590⟩,⟨Z2495,Z6086,Z2495,Z2495⟩,⟨Z3538,(R (R Z7169 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3801,Z7474,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5063 u86 86) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),Z5573,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),Z6463,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,(R Z4185 u86 86),Z7699,Z334⟩,⟨(R u32 Z1191 32),(R Z5170 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2126 121),(R Z5730 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),Z6740,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4366,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1430 124),(R Z5326 u90 90),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2365,Z5831,Z2365,Z2365⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z6974,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4566 u106 106),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5463 u103 103),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2560,(R (R Z6166 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3589,Z7198,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3841,Z7523,(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),(R (R Z5087 u86 86) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1945,(R Z5662 u103 103),Z1945,Z1945⟩,⟨(R u117 Z2780 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4226,Z7757,(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),(R Z5206 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2196 47),(R Z5753 u106 106),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2952 57),Z6812,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4418,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1501 32),(R (R (R Z5363 u90 90) u103 103) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u47 Z2404 47),Z5862,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3359,(R (R Z7021 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),Z4608,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,Z5490,Z1729,Z1729⟩,⟨Z2635,Z6246,Z2635,Z2635⟩,⟨Z3637,(R (R Z7282 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R (R Z7369 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R (R Z916 u86 86) u90 90),Z4670,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1815,(R Z5534 u103 103),Z1815,Z1815⟩,⟨(R u124 Z2697 124),(R (R Z6348 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u1 Z181 1),(R Z3935 u106 106),Z7592,(R u1 Z181 1)⟩,⟨Z1130,(R Z5131 u86 86),Z1130,Z1130⟩,⟨Z2033,Z5685,Z2033,Z2033⟩,⟨(R u117 Z2836 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z440,(R Z4280 u90 90),Z7819,Z440⟩,⟨Z1341,Z5257,Z1341,Z1341⟩,⟨(R u124 Z2274 124),(R Z5785 u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),Z6907,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z691 78),Z4510,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5393 u90 90),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u47 Z2456 47),Z6034,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3493,(R (R Z7117 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,Z7444,(R u65 Z31 65)⟩,⟨Z968,Z4716,Z968,Z968⟩,⟨(R u68 Z1853 68),Z5558,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),Z6410,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4152 u86 86) u106 106),Z7663,(R u78 Z263 78)⟩,⟨Z1165,(R (R Z5153 u86 86) u106 106),Z1165,Z1165⟩,⟨(R Z2078 u103 103),(R (R Z5710 u103 103) u106 106),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2901,(R (R Z6688 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R Z544 u79 79),(R Z4312 u90 90),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1381,Z5290,Z1381,Z1381⟩,⟨Z2346,Z5816,Z2346,Z2346⟩,⟨(R Z3181 u64 64),Z6938,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4548 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5430,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6110,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3547,Z7178,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3809,(R (R Z7488 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5067 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),Z5579,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),Z6471,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4190 u90 90),(R (R Z7711 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u32 Z1197 32),(R Z5176 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2143,(R Z5734 u103 103),Z2143,Z2143⟩,⟨(R u121 Z2932 121),Z6760,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4378 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1470,(R Z5334 u90 90),Z1470,Z1470⟩,⟨Z2377,Z5838,Z2377,Z2377⟩,⟨Z3317,(R (R Z6991 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z4582 u106 106),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1659,(R Z5469 u106 106),Z1659,Z1659⟩,⟨Z2585,Z6178,Z2585,Z2585⟩,⟨Z3595,Z7234,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3866,Z7531,(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R Z5095 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,(R Z5666 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2785 117),Z6542,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4240,(R (R Z7765 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),Z5214,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,(R Z5760 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2956 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4473 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1507,(R (R Z5367 u90 90) u103 103),Z1507,Z1507⟩,⟨(R u47 (R u15 Z2408 15) 47),Z5954,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3376,(R (R Z7033 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z859,Z4620,Z859,Z859⟩,⟨Z1738,Z5497,Z1738,Z1738⟩,⟨(R Z2660 u123 123),Z6286,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3647,Z7295,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3730,Z7402,(R u1 Z18 1)⟩,⟨Z938,Z4676,Z938,Z938⟩,⟨(R u4 Z1822 4),(R Z5540 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2701 124),Z6362,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4126 u86 86) u90 90),(R (R Z7622 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1137,(R (R (R Z5138 u86 86) u103 103) u106 106),Z1137,Z1137⟩,⟨Z2050,Z5689,Z2050,Z2050⟩,⟨Z2859,Z6638,Z2859,Z2859⟩⟩,⟨⟨(R Z462 u14 14),(R Z4290 u90 90),(R (R Z7839 u64 64) u128 128),(R Z462 u14 14)⟩,⟨Z1359,(R Z5264 u103 103),Z1359,Z1359⟩,⟨(R u124 Z2285 124),Z5794,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3105,(R (R Z6916 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4516 u103 103) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u15 Z1565 15),(R Z5399 u90 90),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u47 Z2463 47),Z6050,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3503,Z7133,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3783,Z7455,Z35⟩,⟨(R u4 Z976 4),Z4720,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z5562,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),Z6425,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4162 u86 86),(R (R Z7677 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1178,(R Z5158 u86 86),Z1178,Z1178⟩,⟨Z2082,(R Z5718 u103 103),Z2082,Z2082⟩,⟨Z2908,(R (R Z6710 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z551 4),(R Z4330 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1391 u123 123),Z5296,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2350,Z5821,Z2350,Z2350⟩,⟨Z3204,Z6947,Z3204,Z3204⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4554 u106 106),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5448,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6126,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3566,Z7182,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3828,Z7504,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5076 u86 86) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,Z5586,Z1924,Z1924⟩,⟨(R u53 Z2756 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4198,Z7737,(R u4 Z351 4)⟩,⟨Z1218,(R Z5181 u86 86),Z1218,Z1218⟩,⟨Z2151,(R Z5739 u103 103),Z2151,Z2151⟩,⟨(R u121 Z2940 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4388,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1475,(R (R Z5352 u90 90) u103 103),Z1475,Z1475⟩,⟨(R u78 Z2384 78),Z5843,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3337,(R (R Z7000 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4588 u106 106),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u65 Z1692 65),Z5475,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,Z6210,Z2607,Z2607⟩,⟨Z3615,Z7248,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3875,Z7540,(R u68 Z165 68)⟩,⟨Z1082,(R Z5103 u86 86),Z1082,Z1082⟩,⟨Z1973,(R Z5671 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2807 53),Z6554,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4252,(R (R Z7786 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5226,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2239 u123 123),(R Z5764 u106 106),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3010 57),(R (R Z6847 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4477,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1515 32),(R (R Z5374 u90 90) u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u47 Z2412 47),Z5974,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3413,Z7056,Z3413,Z3413⟩⟩,⟨⟨Z879,Z4634,Z879,Z879⟩,⟨(R Z1763 u106 106),Z5508,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,Z6298,Z2666,Z2666⟩,⟨Z3675,Z7303,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R (R Z7422 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z950,Z4692,Z950,Z950⟩,⟨(R u4 Z1831 4),(R Z5546 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2709 124),Z6377,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4134 u86 86),Z7643,(R u65 Z214 65)⟩,⟨Z1153,(R (R Z5142 u86 86) u103 103),Z1153,Z1153⟩,⟨Z2067,Z5696,Z2067,Z2067⟩,⟨(R Z2880 u64 64),Z6654,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4296 u90 90),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1368,(R Z5273 u106 106),Z1368,Z1368⟩,⟨(R u47 Z2299 47),Z5798,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6924,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4524 u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u15 Z1569 15),(R Z5407 u90 90),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2472,Z6074,Z2472,Z2472⟩,⟨Z3530,Z7148,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3792,Z7466,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5057 u86 86) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1865,Z5567,Z1865,Z1865⟩,⟨(R u117 Z2743 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4174 u86 86),(R (R Z7687 u64 64) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨Z1182,(R Z5165 u86 86),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z5725 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),Z6717,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4350,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1399 32),Z5309,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2356,Z5826,Z2356,Z2356⟩,⟨(R Z3208 u128 128),(R (R Z6970 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4561 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1617 32),(R Z5458 u103 103),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6145,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3574,Z7192,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3833,(R (R Z7511 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u53 Z1027 53),(R (R Z5081 u86 86) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1935,(R Z5656 u103 103),Z1935,Z1935⟩,⟨(R u53 Z2760 53),Z6498,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4212 u103 103),Z7744,(R u68 Z365 68)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5189 u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2189,(R Z5746 u103 103),Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z6797,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z599,Z4404,Z599,Z599⟩,⟨Z1496,(R Z5356 u90 90),Z1496,Z1496⟩,⟨(R u78 Z2394 78),Z5849,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3352,(R (R Z7008 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),Z4596,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,Z5482,Z1706,Z1706⟩,⟨Z2611,(R (R Z6230 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3621,Z7266,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3879,(R (R Z7556 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1093,(R Z5109 u86 86),Z1093,Z1093⟩,⟨(R u47 Z1982 47),Z5675,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2817 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4266 u90 90),(R (R Z7802 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1299,Z5233,Z1299,Z1299⟩,⟨Z2243,(R Z5769 u106 106),Z2243,Z2243⟩,⟨(R u57 Z3014 57),(R (R Z6880 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4482,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1553,(R (R Z5380 u90 90) u106 106),Z1553,Z1553⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6000,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3420,Z7084,Z3420,Z3420⟩⟩,⟨⟨Z888,Z4648,Z888,Z888⟩,⟨Z1787,Z5524,Z1787,Z1787⟩,⟨Z2673,Z6314,Z2673,Z2673⟩,⟨Z3691,Z7333,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3712,Z7360,(R u1 Z11 1)⟩,⟨(R Z913 u86 86),Z4660,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1805,Z5531,Z1805,Z1805⟩,⟨Z2693,Z6334,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z174 68),Z3884,Z7580,(R u68 Z174 68)⟩,⟨Z1101,(R (R Z5128 u86 86) u106 106),Z1101,Z1101⟩,⟨Z2000,Z5681,Z2000,Z2000⟩,⟨(R u53 Z2822 53),Z6602,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4275 u90 90) u106 106),(R (R Z7811 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1310,Z5250,Z1310,Z1310⟩,⟨(R Z2267 u60 60),(R Z5781 u106 106),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3094 124),(R (R Z6900 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z688 78),Z4498,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1558 32),(R Z5389 u90 90),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u47 (R u15 Z2421 15) 47),(R (R Z6026 u64 64) u128 128),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3481,Z7097,Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R (R Z7433 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z964,Z4706,Z964,Z964⟩,⟨(R u4 Z1838 4),Z5552,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4148 u86 86) u103 103),Z7655,(R Z249 u14 14)⟩,⟨Z1161,(R (R Z5148 u86 86) u106 106),Z1161,Z1161⟩,⟨Z2073,Z5707,Z2073,Z2073⟩,⟨Z2895,Z6674,Z2895,Z2895⟩⟩,⟨⟨(R Z540 u79 79),(R Z4309 u90 90),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1375,Z5285,Z1375,Z1375⟩,⟨(R Z2342 u111 111),Z5807,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3158,Z6934,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z704 78),(R Z4538 u103 103),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1592,(R Z5417 u90 90),Z1592,Z1592⟩,⟨Z2498,(R (R Z6098 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3539,(R (R Z7172 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z88,Z3803,(R (R Z7478 u64 64) u128 128),Z88⟩,⟨(R u68 Z999 68),(R Z5064 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),Z5575,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2749 117),Z6466,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4186 u86 86),(R (R Z7704 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u32 Z1193 32),(R Z5171 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2128 121),(R Z5731 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),Z6742,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4368,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5328 u90 90),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R Z2370 u14 14),Z5833,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R (R Z3259 u123 123) u128 128),Z6976,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z4567 u106 106),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5465 u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2576,(R (R Z6168 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3591,(R (R Z7201 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,Z7525,(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),(R (R Z5091 u86 86) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1949,(R Z5663 u106 106),Z1949,Z1949⟩,⟨(R u117 Z2781 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4230,(R (R Z7758 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R Z5207 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z5755 u106 106),Z2198,Z2198⟩,⟨(R u57 Z2953 57),Z6821,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4420,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1502 32),(R (R Z5364 u90 90) u103 103),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z5864,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3372,Z7023,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),Z4614,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,Z5492,Z1734,Z1734⟩,⟨Z2639,Z6254,Z2639,Z2639⟩,⟨Z3641,(R (R Z7286 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3726,(R (R Z7387 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z917,Z4671,Z917,Z917⟩,⟨(R Z1816 u103 103),(R Z5535 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2698,Z6350,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z182 1),Z3967,(R (R Z7596 u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1132,(R Z5134 u86 86),Z1132,Z1132⟩,⟨Z2038,Z5686,Z2038,Z2038⟩,⟨(R u117 Z2843 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z450,(R Z4282 u90 90),(R (R Z7822 u64 64) u128 128),Z450⟩,⟨Z1348,(R (R Z5258 u103 103) u106 106),Z1348,Z1348⟩,⟨Z2275,(R Z5788 u106 106),Z2275,Z2275⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),Z6908,(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z692 78),Z4511,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1562 32),(R Z5395 u90 90),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u47 Z2458 47),Z6038,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3495,(R (R Z7127 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,Z7445,(R u65 Z32 65)⟩,⟨Z969,Z4717,Z969,Z969⟩,⟨(R u68 Z1854 68),Z5559,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),Z6412,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4154 u86 86),(R (R Z7666 u64 64) u128 128),(R u78 Z269 78)⟩,⟨Z1172,(R (R Z5155 u86 86) u106 106),Z1172,Z1172⟩,⟨(R Z2079 u103 103),(R (R Z5715 u103 103) u106 106),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2904,Z6694,Z2904,Z2904⟩⟩,⟨⟨(R Z545 u79 79),Z4322,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1384,Z5291,Z1384,Z1384⟩,⟨(R Z2347 u111 111),Z5817,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3182 u64 64),Z6940,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4550 u103 103),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R Z1601 u96 96),(R Z5444 u106 106),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6114,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3550,Z7179,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,Z7490,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5071 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),Z5580,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,Z6474,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),(R Z4192 u90 90),Z7721,(R u4 Z345 4)⟩,⟨(R u32 Z1202 32),(R Z5177 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2145,(R Z5736 u103 103),Z2145,Z2145⟩,⟨(R u121 Z2933 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4380 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1471,(R Z5336 u90 90),Z1471,Z1471⟩,⟨(R u78 Z2378 78),Z5839,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3321,Z6992,Z3321,Z3321⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z4584 u106 106),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u1 Z1663 1),(R Z5472 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6186,Z2602,Z2602⟩,⟨Z3596,(R (R Z7237 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,Z7535,(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R Z5096 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1965,(R Z5667 u106 106),Z1965,Z1965⟩,⟨(R u117 Z2787 117),Z6544,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z384,Z4246,(R (R Z7768 u64 64) u128 128),Z384⟩,⟨(R u121 Z1274 121),Z5216,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2230,(R Z5761 u106 106),Z2230,Z2230⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6833,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z644,(R Z4474 u106 106),Z644,Z644⟩,⟨Z1509,(R (R Z5369 u90 90) u103 103),Z1509,Z1509⟩,⟨(R u47 Z2409 47),Z5962,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3380,(R (R Z7036 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z864,Z4624,Z864,Z864⟩,⟨(R Z1760 u106 106),Z5498,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2661 u123 123),(R (R Z6290 u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3649,Z7297,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,Z7403,(R u65 Z20 65)⟩,⟨Z941,Z4678,Z941,Z941⟩,⟨(R u4 Z1825 4),(R Z5541 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2703 124),Z6370,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4128 u86 86) u90 90),(R (R Z7629 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1146,(R (R Z5139 u86 86) u103 103),Z1146,Z1146⟩,⟨Z2052,Z5691,Z2052,Z2052⟩,⟨Z2865,Z6646,Z2865,Z2865⟩⟩,⟨⟨(R Z466 u14 14),(R Z4291 u90 90),(R (R Z7845 u64 64) u128 128),(R Z466 u14 14)⟩,⟨Z1363,(R Z5266 u103 103),Z1363,Z1363⟩,⟨(R u124 Z2287 124),Z5795,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6917,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4518 u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1566,(R Z5401 u90 90),Z1566,Z1566⟩,⟨Z2465,Z6054,Z2465,Z2465⟩,⟨Z3505,(R (R Z7136 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,Z7457,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),Z4730,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z5564,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),Z6430,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z304,(R Z4164 u86 86),Z7678,Z304⟩,⟨Z1179,(R Z5159 u86 86),Z1179,Z1179⟩,⟨Z2083,(R Z5721 u103 103),Z2083,Z2083⟩,⟨(R Z2909 u128 128),(R (R Z6712 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4338,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1393 u123 123),Z5297,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2351,Z5822,Z2351,Z2351⟩,⟨(R Z3205 u128 128),Z6953,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4556 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 Z1611 32),Z5453,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6130,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3568,Z7184,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,Z7506,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z5077 u86 86) u90 90) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1928,(R (R Z5653 u103 103) u106 106),Z1928,Z1928⟩,⟨(R u53 Z2757 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4200,(R (R Z7740 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5182 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2154,(R Z5741 u103 103),Z2154,Z2154⟩,⟨(R u121 Z2941 121),Z6793,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4392,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,(R (R Z5353 u90 90) u106 106),Z1476,Z1476⟩,⟨Z2388,Z5845,Z2388,Z2388⟩,⟨Z3339,Z7001,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z797 78),Z4590,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1694 65),Z5476,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,Z6214,Z2608,Z2608⟩,⟨Z3617,Z7251,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3876,Z7542,(R u68 Z166 68)⟩,⟨Z1087,(R Z5106 u86 86),Z1087,Z1087⟩,⟨Z1974,Z5672,Z1974,Z1974⟩,⟨(R u53 Z2808 53),Z6562,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4254 u90 90),(R (R Z7793 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5227,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z5766 u106 106),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z3011 57),Z6850,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4478,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1518,(R (R Z5375 u90 90) u106 106),Z1518,Z1518⟩,⟨(R u47 Z2413 47),Z5978,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3415,(R (R Z7081 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z882,Z4642,Z882,Z882⟩,⟨(R Z1764 u106 106),(R Z5521 u103 103),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2667,Z6302,Z2667,Z2667⟩,⟨Z3677,(R (R Z7306 u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,Z7425,(R u65 Z24 65)⟩,⟨Z954,Z4694,Z954,Z954⟩,⟨(R u4 Z1833 4),(R Z5547 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2710 124),Z6378,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4136 u86 86),Z7644,(R u65 Z219 65)⟩,⟨Z1154,(R (R Z5143 u86 86) u103 103),Z1154,Z1154⟩,⟨Z2068,Z5697,Z2068,Z2068⟩,⟨(R Z2881 u64 64),Z6658,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4298 u90 90),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1369,(R Z5275 u106 106),Z1369,Z1369⟩,⟨Z2320,Z5800,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6926,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4526 u103 103),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u15 Z1570 15),(R Z5410 u90 90),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2480 u64 64),Z6077,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3531,(R (R Z7151 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3793,(R (R Z7467 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R Z5058 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,Z5568,Z1871,Z1871⟩,⟨(R u117 Z2744 117),Z6454,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4176 u86 86),Z7691,(R Z330 u103 103)⟩,⟨(R u32 Z1184 32),(R Z5166 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2121 121),(R Z5726 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),Z6719,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4354,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1405 32),Z5312,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2359,Z5827,Z2359,Z2359⟩,⟨Z3209,Z6971,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z717 15),(R Z4562 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1618 32),(R Z5459 u103 103),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6150,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,Z7193,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3835,Z7514,(R u4 Z152 4)⟩,⟨(R u53 Z1030 53),(R (R Z5082 u86 86) u90 90),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1937,(R Z5657 u103 103),Z1937,Z1937⟩,⟨(R u53 Z2761 53),Z6509,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4214 u106 106),Z7746,(R u68 Z366 68)⟩,⟨(R Z1233 u96 96),(R Z5192 u86 86),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u47 Z2190 47),(R Z5748 u103 103),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6798,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u15 Z615 15),Z4408,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1498,(R Z5359 u90 90),Z1498,Z1498⟩,⟨(R Z2395 u106 106),Z5852,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3353,Z7012,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),Z4598,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z5484,Z1712,Z1712⟩,⟨Z2619,(R (R Z6232 u64 64) u128 128),Z2619,Z2619⟩,⟨Z3629,Z7268,Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3880,Z7557,(R u68 Z170 68)⟩,⟨Z1095,(R Z5111 u86 86),Z1095,Z1095⟩,⟨Z1984,Z5676,Z1984,Z1984⟩,⟨(R u53 Z2818 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4268 u90 90),Z7803,(R u65 Z422 65)⟩,⟨Z1300,Z5234,Z1300,Z1300⟩,⟨(R Z2263 u60 60),(R Z5770 u106 106),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u57 Z3015 57),(R (R Z6883 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4488,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1554 32),(R (R Z5381 u90 90) u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6002,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3422,Z7087,Z3422,Z3422⟩⟩,⟨⟨Z889,Z4650,Z889,Z889⟩,⟨Z1788,Z5525,Z1788,Z1788⟩,⟨Z2678,Z6318,Z2678,Z2678⟩,⟨Z3692,Z7335,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R (R Z7361 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z914 u90 90),Z4666,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1813 u103 103),(R (R Z5532 u103 103) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2694 124),Z6342,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3886,Z7586,(R u1 Z176 1)⟩,⟨Z1102,(R Z5129 u86 86),Z1102,Z1102⟩,⟨Z2030,Z5682,Z2030,Z2030⟩,⟨(R u117 Z2833 117),Z6606,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4276 u90 90) u106 106),(R (R Z7814 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1311,Z5251,Z1311,Z1311⟩,⟨(R Z2268 u60 60),(R Z5782 u106 106),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3098 124),Z6901,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4506,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5390 u90 90),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2454,(R (R Z6028 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3489,Z7108,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,Z7438,(R u65 Z29 65)⟩,⟨Z966,Z4708,Z966,Z966⟩,⟨(R u68 Z1848 68),Z5554,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4150 u86 86) u106 106),(R (R Z7659 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1163,(R (R Z5149 u86 86) u106 106),Z1163,Z1163⟩,⟨Z2076,(R (R Z5708 u103 103) u106 106),Z2076,Z2076⟩,⟨Z2897,Z6682,Z2897,Z2897⟩⟩,⟨⟨(R Z541 u79 79),(R Z4310 u90 90),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1378,Z5286,Z1378,Z1378⟩,⟨(R Z2344 u111 111),Z5812,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3179 u64 64),Z6936,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4540 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1594,Z5423,Z1594,Z1594⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6100 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3540,Z7173,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3805,(R (R Z7482 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5065 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),Z5576,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),Z6469,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4187 u86 86),Z7706,(R u4 Z339 4)⟩,⟨Z1195,(R Z5172 u86 86),Z1195,Z1195⟩,⟨(R Z2131 u106 106),(R Z5732 u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2929 57),Z6756,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4374,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,(R (R Z5330 u90 90) u106 106),Z1447,Z1447⟩,⟨(R Z2371 u14 14),Z5834,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z6978,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4570 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5466 u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2581,Z6170,Z2581,Z2581⟩,⟨Z3593,Z7230,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3856,Z7527,(R u68 Z159 68)⟩,⟨(R u117 Z1064 117),(R Z5093 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1952,(R Z5664 u106 106),Z1952,Z1952⟩,⟨(R u117 Z2782 117),Z6534,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4234,Z7759,(R u68 Z377 68)⟩,⟨(R u57 Z1244 57),Z5208,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u47 Z2207 47),(R Z5757 u106 106),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2954 57),Z6823,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4470 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1504 32),(R (R Z5365 u90 90) u103 103),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u47 Z2406 47),Z5865,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3373,(R (R Z7026 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),Z4616,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z5493,Z1735,Z1735⟩,⟨Z2649,Z6270,Z2649,Z2649⟩,⟨Z3642,(R (R Z7289 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R (R Z7394 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z930,Z4672,Z930,Z930⟩,⟨(R Z1817 u103 103),(R Z5537 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2699,Z6354,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z202 65),(R Z4122 u86 86),(R (R Z7604 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1134,(R Z5136 u86 86),Z1134,Z1134⟩,⟨Z2044,Z5687,Z2044,Z2044⟩,⟨(R u117 Z2845 117),Z6630,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z456,(R Z4286 u90 90),Z7835,Z456⟩,⟨Z1349,(R Z5260 u103 103),Z1349,Z1349⟩,⟨(R u124 Z2276 124),Z5789,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z6909,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u78 Z693 78),Z4512,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5396 u90 90),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u47 Z2459 47),Z6042,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3498,Z7129,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,Z7447,(R u65 Z33 65)⟩,⟨Z970,Z4718,Z970,Z970⟩,⟨(R u68 Z1857 68),Z5560,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),Z6414,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4158 u86 86),(R (R Z7672 u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1176,(R (R Z5156 u86 86) u106 106),Z1176,Z1176⟩,⟨(R Z2080 u103 103),(R (R Z5716 u103 103) u106 106),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2906 u128 128),(R (R Z6698 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z546,(R Z4326 u103 103),Z546,Z546⟩,⟨(R Z1389 u123 123),Z5292,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2348,Z5818,Z2348,Z2348⟩,⟨Z3183,Z6942,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z710 15),(R Z4551 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5445,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6118,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3563,Z7180,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,Z7493,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5072 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1917 117),Z5582,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2754 53),Z6478,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4194,(R (R Z7729 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1205,(R Z5178 u86 86),Z1205,Z1205⟩,⟨Z2147,(R Z5737 u103 103),Z2147,Z2147⟩,⟨(R u121 Z2934 121),Z6779,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4382 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1472,(R Z5338 u90 90),Z1472,Z1472⟩,⟨Z2382,Z5841,Z2382,Z2382⟩,⟨Z3323,Z6995,Z3323,Z3323⟩⟩,⟨⟨Z758,(R Z4586 u106 106),Z758,Z758⟩,⟨Z1680,Z5473,Z1680,Z1680⟩,⟨Z2605,Z6194,Z2605,Z2605⟩,⟨Z3613,Z7242,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3873,(R (R Z7538 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R Z1070 u86 86),(R Z5098 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1971,(R Z5668 u106 106),Z1971,Z1971⟩,⟨(R Z2805 u86 86),Z6546,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z387,Z4248,(R (R Z7775 u64 64) u128 128),Z387⟩,⟨(R u121 Z1276 121),Z5221,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z5762 u106 106),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6840,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z645,(R Z4475 u106 106),Z645,Z645⟩,⟨(R u32 Z1511 32),(R (R Z5371 u90 90) u103 103),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u47 (R u15 Z2410 15) 47),Z5966,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3382,Z7037,Z3382,Z3382⟩⟩,⟨⟨Z873,Z4626,Z873,Z873⟩,⟨Z1761,Z5502,Z1761,Z1761⟩,⟨(R Z2663 u123 123),(R (R Z6292 u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3651,Z7298,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R (R Z7410 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z942,Z4686,Z942,Z942⟩,⟨(R u4 Z1827 4),(R Z5543 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2706 124),Z6372,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4130 u86 86),Z7637,(R u65 Z212 65)⟩,⟨Z1150,(R (R Z5140 u86 86) u103 103),Z1150,Z1150⟩,⟨Z2055,Z5692,Z2055,Z2055⟩,⟨Z2875,(R (R Z6650 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4292 u90 90),(R (R Z7851 u64 64) u128 128),(R (R Z490 u90 90) u106 106)⟩,⟨Z1364,(R Z5269 u106 106),Z1364,Z1364⟩,⟨(R Z2290 u106 106),Z5796,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6920,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4520 u103 103),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u15 Z1567 15),(R Z5402 u90 90),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2467,Z6062,Z2467,Z2467⟩,⟨Z3527,(R (R Z7144 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3787,(R (R Z7460 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),Z4731,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z5565,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),Z6442,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z310,(R Z4166 u86 86),(R (R Z7681 u64 64) u128 128),Z310⟩,⟨Z1180,(R Z5161 u86 86),Z1180,Z1180⟩,⟨(R u57 Z2086 57),(R Z5723 u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2910 u128 128),Z6715,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4340,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,Z5302,Z1394,Z1394⟩,⟨Z2353,Z5823,Z2353,Z2353⟩,⟨(R Z3206 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4558 u106 106),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u32 Z1612 32),(R Z5456 u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6140,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3570,Z7186,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3830,Z7508,(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),(R (R Z5079 u86 86) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1931,(R Z5654 u103 103),Z1931,Z1931⟩,⟨(R u53 Z2758 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4206,Z7742,(R u4 Z353 4)⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5186 u86 86),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2157,(R Z5742 u103 103),Z2157,Z2157⟩,⟨(R u121 Z2942 121),Z6794,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4396,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1479,(R Z5354 u90 90),Z1479,Z1479⟩,⟨(R u78 Z2389 78),Z5846,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3341,Z7003,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z799 78),Z4592,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1698 65),Z5477,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2609,Z6218,Z2609,Z2609⟩,⟨Z3619,(R (R Z7256 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3877,Z7544,(R u68 Z167 68)⟩,⟨Z1088,(R Z5107 u86 86),Z1088,Z1088⟩,⟨Z1975,Z5673,Z1975,Z1975⟩,⟨(R u53 Z2809 53),Z6564,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4256 u90 90),(R (R Z7796 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R Z1282 u90 90),Z5228,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z5767 u106 106),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 Z3012 57),(R (R Z6862 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4479,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1536 78),(R (R Z5376 u90 90) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z5982,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3417,Z7082,Z3417,Z3417⟩⟩,⟨⟨Z885,Z4644,Z885,Z885⟩,⟨Z1765,(R Z5522 u106 106),Z1765,Z1765⟩,⟨Z2669,Z6306,Z2669,Z2669⟩,⟨Z3684,(R (R Z7331 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,Z7428,(R u65 Z25 65)⟩,⟨Z956,Z4696,Z956,Z956⟩,⟨(R u4 Z1834 4),(R Z5549 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2715,Z6382,Z2715,Z2715⟩⟩,⟨⟨Z225,(R Z4142 u86 86),Z7646,Z225⟩,⟨Z1156,(R (R Z5144 u86 86) u103 103),Z1156,Z1156⟩,⟨Z2070,Z5701,Z2070,Z2070⟩,⟨Z2882,Z6666,Z2882,Z2882⟩⟩,⟨⟨Z517,(R Z4300 u90 90),Z517,Z517⟩,⟨Z1370,(R Z5276 u106 106),Z1370,Z1370⟩,⟨Z2328,Z5801,Z2328,Z2328⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6928,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4528 u103 103),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1571,(R Z5411 u90 90),Z1571,Z1571⟩,⟨Z2491,Z6078,Z2491,Z2491⟩,⟨Z3534,(R (R Z7162 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3797,Z7472,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R Z5061 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),Z5570,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),Z6458,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4182 u86 86),Z7695,(R (R Z332 u79 79) u103 103)⟩,⟨Z1185,(R Z5167 u86 86),Z1185,Z1185⟩,⟨(R u121 Z2123 121),(R Z5727 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),Z6725,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4356,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1406 32),(R Z5323 u90 90),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2360,Z5828,Z2360,Z2360⟩,⟨Z3211,Z6972,Z3211,Z3211⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z4563 u106 106),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u32 Z1620 32),(R Z5460 u103 103),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6154,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3577,Z7194,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3837,Z7520,(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R (R Z5084 u86 86) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1939,(R Z5659 u103 103),Z1939,Z1939⟩,⟨(R u53 Z2762 53),Z6518,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4220,(R (R Z7747 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5200 u90 90),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u47 Z2194 47),(R Z5749 u103 103),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z2946,Z6800,Z2946,Z2946⟩⟩,⟨⟨Z618,Z4414,Z618,Z618⟩,⟨Z1499,(R Z5361 u90 90),Z1499,Z1499⟩,⟨(R u47 Z2402 47),Z5856,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3355,(R (R Z7015 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z833,Z4600,Z833,Z833⟩,⟨Z1720,Z5487,Z1720,Z1720⟩,⟨Z2622,Z6234,Z2622,Z2622⟩,⟨Z3633,(R (R Z7277 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3881,Z7559,(R u68 Z171 68)⟩,⟨Z1097,(R Z5113 u86 86),Z1097,Z1097⟩,⟨(R u47 Z1985 47),Z5678,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u53 Z2819 53),Z6577,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4270 u90 90) u103 103),Z7806,(R u65 Z424 65)⟩,⟨Z1302,(R Z5247 u103 103),Z1302,Z1302⟩,⟨Z2264,(R Z5772 u106 106),Z2264,Z2264⟩,⟨(R Z3024 u60 60),Z6885,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u78 Z685 78),Z4490,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1555 32),(R Z5383 u90 90),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u47 Z2418 47),Z6006,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3424,Z7088,Z3424,Z3424⟩⟩,⟨⟨Z890,Z4652,Z890,Z890⟩,⟨Z1789,Z5527,Z1789,Z1789⟩,⟨Z2679,Z6322,Z2679,Z2679⟩,⟨Z3696,Z7339,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3715,Z7364,(R u1 Z13 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4668,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1814 u103 103),(R Z5533 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2696,(R (R Z6346 u64 64) u128 128),Z2696,Z2696⟩⟩,⟨⟨(R u1 Z180 1),Z3907,(R (R Z7587 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1129,(R Z5130 u86 86),Z1129,Z1129⟩,⟨Z2032,Z5683,Z2032,Z2032⟩,⟨(R u117 Z2834 117),Z6622,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z436,(R Z4278 u90 90),(R (R Z7817 u64 64) u128 128),Z436⟩,⟨Z1313,Z5254,Z1313,Z1313⟩,⟨Z2273,(R Z5784 u106 106),Z2273,Z2273⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),Z6902,(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z690 78),Z4509,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1560 32),(R Z5391 u90 90),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u47 Z2455 47),Z6030,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3491,Z7112,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R (R Z7443 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z967,Z4714,Z967,Z967⟩,⟨(R u68 Z1851 68),Z5555,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),Z6406,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4151 u86 86) u106 106),Z7661,(R Z254 u14 14)⟩,⟨Z1164,(R (R Z5150 u86 86) u106 106),Z1164,Z1164⟩,⟨(R Z2077 u103 103),(R (R Z5709 u103 103) u106 106),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2898,(R (R Z6686 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z543,(R Z4311 u90 90),Z543,Z543⟩,⟨Z1379,Z5288,Z1379,Z1379⟩,⟨(R Z2345 u111 111),Z5813,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3180 u64 64),Z6937,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4546 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1597,Z5425,Z1597,Z1597⟩,⟨(R Z2502 u111 111),Z6102,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3543,Z7176,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,(R (R Z7485 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5066 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1905 117),Z5577,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2751 117),Z6470,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4188 u86 86),Z7708,(R u4 Z340 4)⟩,⟨(R u32 Z1196 32),(R Z5174 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2141,(R Z5733 u103 103),Z2141,Z2141⟩,⟨(R u121 Z2931 121),Z6758,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4376,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1469,(R Z5333 u90 90),Z1469,Z1469⟩,⟨Z2376,Z5837,Z2376,Z2376⟩,⟨(R (R Z3263 u111 111) u123 123),(R (R Z6981 u64 64) u128 128),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4574 u106 106),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5467 u106 106),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2582,Z6174,Z2582,Z2582⟩,⟨Z3594,Z7232,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,(R (R Z7530 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R Z5094 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1961,(R Z5665 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2784 117),Z6538,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4238,(R (R Z7762 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u57 Z1245 57),Z5213,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2219,(R Z5759 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2955 57),Z6825,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4472 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1505,(R (R Z5366 u90 90) u103 103),Z1505,Z1505⟩,⟨(R u47 Z2407 47),Z5871,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3375,(R (R Z7030 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),Z4618,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1736,Z5495,Z1736,Z1736⟩,⟨Z2658,Z6278,Z2658,Z2658⟩,⟨Z3645,(R (R Z7292 u64 64) u128 128),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R (R Z7397 u64 64) u128 128),(R u1 Z17 1)⟩,⟨Z935,Z4674,Z935,Z935⟩,⟨Z1818,(R Z5538 u103 103),Z1818,Z1818⟩,⟨(R u124 Z2700 124),Z6358,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4124 u86 86),(R (R Z7617 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1135,(R Z5137 u86 86),Z1135,Z1135⟩,⟨Z2047,Z5688,Z2047,Z2047⟩,⟨(R u117 Z2847 117),Z6634,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4288 u90 90),(R (R Z7836 u64 64) u128 128),(R Z461 u14 14)⟩,⟨Z1358,(R Z5261 u103 103),Z1358,Z1358⟩,⟨(R u124 Z2278 124),Z5792,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z6913,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4514 u103 103) u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1564,(R Z5397 u90 90),Z1564,Z1564⟩,⟨(R u47 Z2461 47),Z6046,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3501,Z7132,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R (R Z7452 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),Z4719,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z5561,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),Z6422,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z297,(R Z4160 u86 86),Z7674,Z297⟩,⟨Z1177,(R Z5157 u86 86),Z1177,Z1177⟩,⟨(R Z2081 u103 103),(R Z5717 u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2907 u128 128),(R (R Z6700 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4328 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1390 u123 123),Z5294,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2349,Z5819,Z2349,Z2349⟩,⟨(R Z3184 u64 64),(R (R Z6945 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4552 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5446,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2506 u128 128),Z6122,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3564,Z7181,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,Z7502,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5074 u86 86) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1919 u103 103),Z5583,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2755 53),Z6486,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4196,(R (R Z7732 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1215,(R Z5179 u86 86),Z1215,Z1215⟩,⟨Z2149,(R Z5738 u103 103),Z2149,Z2149⟩,⟨(R u121 Z2939 121),Z6787,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4384 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1474,(R Z5339 u90 90),Z1474,Z1474⟩,⟨(R u78 Z2383 78),Z5842,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3331,Z6999,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z765 15),(R Z4587 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u65 Z1689 65),Z5474,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2606,Z6206,Z2606,Z2606⟩,⟨Z3614,(R (R Z7247 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3874,Z7539,(R u68 Z164 68)⟩,⟨Z1079,(R Z5101 u86 86),Z1079,Z1079⟩,⟨Z1972,(R Z5670 u106 106),Z1972,Z1972⟩,⟨Z2806,Z6550,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),Z4250,Z7783,(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5224 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z5763 u106 106),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u121 Z2977 121),Z6846,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4476 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1513 32),(R (R Z5372 u90 90) u103 103),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z5970,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3412,Z7053,Z3412,Z3412⟩⟩,⟨⟨Z877,Z4628,Z877,Z877⟩,⟨(R Z1762 u106 106),Z5505,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2665 u123 123),Z6294,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3674,Z7299,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,Z7416,(R u65 Z22 65)⟩,⟨Z945,Z4690,Z945,Z945⟩,⟨(R u4 Z1828 4),(R Z5544 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2707 124),Z6374,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4132 u86 86),(R (R Z7642 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1151,(R (R Z5141 u86 86) u103 103),Z1151,Z1151⟩,⟨Z2056,Z5694,Z2056,Z2056⟩,⟨Z2878,(R (R Z6652 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z493,(R Z4294 u90 90),Z493,Z493⟩,⟨Z1367,(R Z5270 u106 106),Z1367,Z1367⟩,⟨Z2295,Z5797,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6923,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4522 u103 103),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1568,(R Z5406 u90 90),Z1568,Z1568⟩,⟨Z2469,Z6066,Z2469,Z2469⟩,⟨Z3528,Z7146,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3789,Z7461,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),Z4732,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z5566,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4170 u86 86),(R (R Z7684 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1181,(R Z5164 u86 86),Z1181,Z1181⟩,⟨(R u57 Z2089 57),(R Z5724 u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2911 u128 128),Z6716,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4346,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1395 32),Z5308,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2354,Z5824,Z2354,Z2354⟩,⟨(R Z3207 u128 128),Z6965,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z4560 u106 106),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u32 Z1614 32),(R Z5457 u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6142,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3572,(R (R Z7187 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3832,Z7510,(R u4 Z146 4)⟩,⟨Z1023,(R (R Z5080 u86 86) u90 90),Z1023,Z1023⟩,⟨Z1933,(R Z5655 u103 103),Z1933,Z1933⟩,⟨(R u53 Z2759 53),Z6494,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4210 u103 103),Z7743,(R u68 Z361 68)⟩,⟨(R Z1231 u86 86),(R Z5188 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2161,(R Z5745 u103 103),Z2161,Z2161⟩,⟨(R u121 Z2943 121),Z6796,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z595,Z4398,Z595,Z595⟩,⟨Z1495,(R Z5355 u90 90),Z1495,Z1495⟩,⟨(R u78 Z2390 78),Z5848,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3351,Z7005,Z3351,Z3351⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4594,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1700 65),Z5480,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z6226,Z2610,Z2610⟩,⟨Z3620,(R (R Z7264 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3878,(R (R Z7545 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1090,(R Z5108 u86 86),Z1090,Z1090⟩,⟨Z1976,Z5674,Z1976,Z1976⟩,⟨(R u53 Z2810 53),(R (R Z6565 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4258 u90 90),Z7801,(R u65 Z418 65)⟩,⟨Z1296,Z5230,Z1296,Z1296⟩,⟨Z2242,(R Z5768 u106 106),Z2242,Z2242⟩,⟨(R u57 Z3013 57),(R (R Z6873 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4480,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5378 u90 90) u106 106),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u47 Z2415 47),Z5990,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3418,Z7083,Z3418,Z3418⟩⟩,⟨⟨Z887,Z4646,Z887,Z887⟩,⟨Z1782,Z5523,Z1782,Z1782⟩,⟨Z2670,Z6310,Z2670,Z2670⟩,⟨Z3690,Z7332,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3749,Z7429,(R u65 Z26 65)⟩,⟨Z958,Z4702,Z958,Z958⟩,⟨(R u4 Z1836 4),(R Z5550 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z6386,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z228,(R (R Z4146 u86 86) u103 103),(R (R Z7651 u64 64) u128 128),Z228⟩,⟨Z1158,(R (R Z5146 u86 86) u103 103),Z1158,Z1158⟩,⟨Z2071,Z5703,Z2071,Z2071⟩,⟨(R Z2883 u64 64),(R (R Z6670 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z529,(R Z4306 u90 90),Z529,Z529⟩,⟨Z1372,Z5277,Z1372,Z1372⟩,⟨Z2330,Z5802,Z2330,Z2330⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6931 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4530 u103 103),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u15 Z1572 15),(R Z5413 u90 90),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2493,Z6082,Z2493,Z2493⟩,⟨Z3536,(R (R Z7166 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R (R Z7473 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z5062 u86 86) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),Z5571,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),Z6462,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4184 u86 86),(R (R Z7696 u64 64) u128 128),(R (R Z333 u79 79) u103 103)⟩,⟨Z1186,(R Z5168 u86 86),Z1186,Z1186⟩,⟨(R u121 Z2125 121),(R Z5728 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4362,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1429 124),(R Z5325 u90 90),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2362,Z5830,Z2362,Z2362⟩,⟨(R Z3233 u64 64),Z6973,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4564 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 Z1623 32),(R Z5462 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6162,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3579,Z7196,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3840,(R (R Z7521 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u53 Z1033 53),(R (R Z5086 u86 86) u90 90),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1942,(R Z5661 u103 103),Z1942,Z1942⟩,⟨(R u53 Z2763 53),Z6526,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4222,(R (R Z7753 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1235,(R Z5204 u90 90),Z1235,Z1235⟩,⟨(R u47 Z2195 47),(R Z5752 u103 103),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u57 Z2951 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z619,Z4416,Z619,Z619⟩,⟨Z1500,(R Z5362 u90 90),Z1500,Z1500⟩,⟨(R u47 Z2403 47),Z5859,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3357,Z7018,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),Z4606,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,Z5488,Z1726,Z1726⟩,⟨Z2623,Z6238,Z2623,Z2623⟩,⟨Z3635,Z7279,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3882,(R (R Z7563 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1098,(R Z5114 u86 86),Z1098,Z1098⟩,⟨(R u47 Z1986 47),Z5679,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2820 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4272 u90 90) u103 103),(R (R Z7807 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1305,(R Z5248 u106 106),Z1305,Z1305⟩,⟨(R Z2265 u60 60),(R Z5773 u106 106),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3092 124),Z6887,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4494,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5386 u90 90),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6014,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3430,Z7091,Z3430,Z3430⟩⟩,⟨⟨Z894,Z4656,Z894,Z894⟩,⟨Z1790,Z5528,Z1790,Z1790⟩,⟨(R Z2690 u60 60),Z6326,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3707,(R (R Z7342 u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30776 ok30776)
