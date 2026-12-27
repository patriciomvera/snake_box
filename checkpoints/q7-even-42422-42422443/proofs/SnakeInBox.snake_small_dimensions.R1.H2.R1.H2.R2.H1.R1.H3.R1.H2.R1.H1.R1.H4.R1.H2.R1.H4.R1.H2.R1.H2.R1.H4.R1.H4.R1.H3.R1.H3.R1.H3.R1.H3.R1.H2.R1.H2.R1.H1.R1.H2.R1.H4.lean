import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s19675 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 139646433132549) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651596) (lf 1022401787338113038) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1794139) (lf 8191291198819703324692) (lf 1794139) (lf 1794139)) (lf 8523604031)) (node (node (lf 13624270987) (lf 1144008871808499756) (lf 13624270987) (lf 13624270987)) (node (lf 1405154423310975000) (lf 124809334456380) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1144037465621479638) (lf 8117540254620284813338) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3408207)) (node (node (lf 5972893717) (lf 8265105214304626065460) (lf 5972893717) (lf 5972893717)) (node (lf 5436416071) (lf 990868890009960460) (lf 5436416071) (lf 5436416071)) (node (lf 16175145191) (lf 972886377069330492) (lf 16175145191) (lf 16175145191)) (lf 126452897726469)) (node (node (lf 6375530511) (lf 8412724216084984234060) (lf 6375530511) (lf 6375530511)) (node (lf 62128917192783) (lf 1044913185855340558) (lf 62128917192783) (lf 62128917192783)) (lf 17114734831) (lf 102260219002885))) (node (node (node (lf 7158066364012550996100) (lf 1080983764853276677) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 1130511268542185492) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956382669815962) (lf 7305631311597431685142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260681)) (node (node (lf 9597698182) (lf 102259816349742) (lf 9597698182) (lf 9597698182)) (node (lf 33539064504365) (lf 1130525567025397852) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510223393) (lf 8117450185926272122912) (lf 6510223393) (lf 6510223393)) (lf 3391835)) (node (node (lf 120409073868947) (lf 8486421110491804434490) (lf 120409073868947) (lf 120409073868947)) (node (lf 5302231115) (lf 7010429358823966933006) (lf 5302231115) (lf 5302231115)) (node (lf 909387) (lf 8191246189211708604484) (lf 909387) (lf 909387)) (lf 1035922479140667397)) (node (node (lf 29140078338083) (lf 1026943867054456910) (lf 29140078338083) (lf 29140078338083)) (node (lf 5839167571) (lf 7674521155976508391444) (lf 5839167571) (lf 5839167571)) (lf 1085497268139327664) (lf 1144016568860000314))) (node (node (node (lf 1368199) (lf 1080989262411497477) (lf 1368199) (lf 1368199)) (node (lf 1482931) (lf 137999044542490) (lf 1482931) (lf 1482931)) (node (lf 761933) (lf 8117459187627968741398) (lf 761933) (lf 761933)) (lf 3457325)) (node (node (lf 11879456909) (lf 131948912214062) (lf 11879456909) (lf 11879456909)) (node (lf 17114325179) (lf 7305577262904345001996) (lf 17114325179) (lf 17114325179)) (node (lf 1859683) (lf 8191210142822503530532) (lf 1859683) (lf 1859683)) (lf 3506535)) (node (node (lf 6241345549) (lf 8265123232001670463546) (lf 6241345549) (lf 6241345549)) (node (lf 100344827939109294114947140) (lf 8191029986742780477454) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2056395) (lf 119852807602181)) (node (node (lf 15503532199) (lf 1080987063388209236) (lf 15503532199) (lf 15503532199)) (node (lf 102762974726246480931749908) (lf 8117288049742616723476) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056371) (lf 1144026463994478597))) (node (node (node (lf 1384581) (lf 8264952087519248678956) (lf 1384581) (lf 1384581)) (node (lf 93091568025196665124454420) (lf 137999715631140) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510338127) (lf 8117360110635189665818) (lf 6510338127) (lf 6510338127)) (lf 3309881)) (node (node (lf 46732801155093) (lf 8043618184630142189620) (lf 46732801155093) (lf 46732801155093)) (node (lf 55531042086981) (lf 7969714092754625363980) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 8117459201921619902512) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375485)) (node (node (lf 2214813711) (lf 963882476215320652) (lf 2214813711) (lf 2214813711)) (node (lf 8707800064226900869260) (lf 8191075022739054264334) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175177933) (lf 981883680853491717)) (node (node (lf 1400875) (lf 8855464095949909688410) (lf 1400875) (lf 1400875)) (node (lf 999917878962176198) (lf 990873288056438804) (lf 999917878962176198) (lf 999917878962176198)) (lf 8523800663) (lf 131950455947342)))) (node (node (node (node (lf 1335429) (lf 1008923973335646294) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 1022438071222370318) (lf 97318390243469) (lf 97318390243469)) (node (lf 12765570287955624935450) (lf 8560280123490093989908) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 140204511707326)) (node (node (lf 1155085) (lf 9371927868729675431980) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 990896378270679102) (lf 1531963) (lf 1531963)) (node (lf 139653010940118) (lf 738678303577374752) (lf 139653010940118) (lf 139653010940118)) (lf 3375445)) (node (node (lf 10268893333) (lf 9371927873127721943092) (lf 10268893333) (lf 10268893333)) (node (lf 5973352521) (lf 8117459182130410602508) (lf 5973352521) (lf 5973352521)) (node (lf 15638257833) (lf 990906273405468732) (lf 15638257833) (lf 15638257833)) (lf 810742499852582956)) (node (node (lf 1318945) (lf 119852807913550) (lf 1318945) (lf 1318945)) (node (lf 101553901350691461164236816) (lf 7305793436785970806798) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7584161873) (lf 963872583764852794))) (node (node (node (lf 303109) (lf 1144034160575987719) (lf 303109) (lf 303109)) (node (lf 11216124826914660876304) (lf 1022439171136667668) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6241869909) (lf 738672806019235862) (lf 6241869909) (lf 6241869909)) (lf 3375389)) (node (node (lf 3288473615) (lf 1008908577555300398) (lf 3288473615) (lf 3288473615)) (node (lf 4094124077) (lf 639588116927201292) (lf 4094124077) (lf 4094124077)) (node (lf 123710025179345) (lf 8117504229121800667168) (lf 123710025179345) (lf 123710025179345)) (lf 3539291)) (node (node (lf 119859250946194) (lf 1008908577555464250) (lf 119859250946194) (lf 119859250946194)) (node (lf 14698520779) (lf 8117234003248553295886) (lf 14698520779) (lf 14698520779)) (node (lf 13355938164704931299370) (lf 8191291226307494019142) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 98964972404782)) (node (node (lf 99517413499043) (lf 1144046255204073550) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430134467) (lf 693635710233821204) (lf 14430134467) (lf 14430134467)) (lf 974947) (lf 112155823800325))) (node (node (node (lf 335877) (lf 1144039658738401380) (lf 335877) (lf 335877)) (node (lf 1532083) (lf 1022439171539320858) (lf 1532083) (lf 1532083)) (node (lf 123160135155916) (lf 8191345243114743496726) (lf 123160135155916) (lf 123160135155916)) (lf 3408175)) (node (node (lf 14027202705) (lf 1008926169741606958) (lf 14027202705) (lf 14027202705)) (node (lf 1556656) (lf 8117243009348296425484) (lf 1556656) (lf 1556656)) (node (lf 1892579) (lf 8117504231320823922724) (lf 1892579) (lf 1892579)) (lf 3391851)) (node (node (lf 6241394709) (lf 9371927876426256826426) (lf 6241394709) (lf 6241394709)) (node (lf 100344827939109294114897932) (lf 7010456380421731205134) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1941613) (lf 126452763508782)) (node (node (lf 3825541159) (lf 8265123247394833252438) (lf 3825541159) (lf 3825541159)) (node (lf 52232775720983) (lf 6493992585651732906004) (lf 52232775720983) (lf 52232775720983)) (lf 1126034062429536434) (lf 8926167118))) (node (node (node (lf 1646737) (lf 8264979109117012951084) (lf 1646737) (lf 1646737)) (node (lf 134152566751380) (lf 124806381371440) (lf 134152566751380) (lf 134152566751380)) (node (lf 6376087639) (lf 855768595756974106) (lf 6376087639) (lf 6376087639)) (lf 3473723)) (node (node (lf 83572884127876) (lf 9371783757939645825076) (lf 83572884127876) (lf 83572884127876)) (node (lf 918844288368394372) (lf 7231862344203410636812) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 114354578489400) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473789)) (node (node (lf 4228128791) (lf 1008918473160163404) (lf 4228128791) (lf 4228128791)) (node (lf 52232238784583) (lf 8560027918612425900046) (lf 52232238784583) (lf 52232238784583)) (lf 15906480301) (lf 1026919680013271092)) (node (node (lf 11611234467) (lf 9371972933313251541088) (lf 11611234467) (lf 11611234467)) (node (lf 999917328870719638) (lf 972858889278554132) (lf 999917328870719638) (lf 999917328870719638)) (lf 1999080) (lf 117653516222469)))) (node (node (node (node (lf 1335431) (lf 1080981565829988357) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907620) (lf 1022401787740766228) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610379350171) (lf 7010456384819777716246) (lf 122610379350171) (lf 122610379350171)) (lf 1040481)) (node (node (lf 918813498284261508) (lf 8855464070661142249516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11584825526706189451290) (lf 1022439174357893188) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332690018385) (lf 972865486348288032) (lf 53332690018385) (lf 53332690018385)) (lf 3490133)) (node (node (lf 14563877013) (lf 9371954894725486215220) (lf 14563877013) (lf 14563877013)) (node (lf 15638012103) (lf 8560226075896518934540) (lf 15638012103) (lf 15638012103)) (node (lf 15638241449) (lf 999917870841004092) (lf 15638241449) (lf 15638241449)) (lf 94563234840581)) (node (node (lf 15100813465) (lf 981902372551442510) (lf 15100813465) (lf 15100813465)) (node (lf 123709085556881) (lf 8191246159524894654478) (lf 123709085556881) (lf 123709085556881)) (lf 132507192074417) (lf 1008908580172857402))) (node (node (node (lf 1351813) (lf 1035951066443415557) (lf 1351813) (lf 1351813)) (node (lf 132503030833297) (lf 1130493676490096662) (lf 132503030833297) (lf 132503030833297)) (node (lf 761947) (lf 8117360108436166410262) (lf 761947) (lf 761947)) (lf 3522845)) (node (node (lf 5435957261) (lf 112155823800366) (lf 5435957261) (lf 5435957261)) (node (lf 499765) (lf 8117206980551277395980) (lf 499765) (lf 499765)) (node (lf 123709890961569) (lf 8191345248612301635616) (lf 123709890961569) (lf 123709890961569)) (lf 3424613)) (node (node (lf 2214813717) (lf 981886979388637242) (lf 2214813717) (lf 2214813717)) (node (lf 1679437) (lf 5903633721598635327502) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 8117540284307098763344) (lf 1941707) (lf 1941707)) (lf 112159112134702)) (node (node (lf 125906229469349) (lf 1144031961552699476) (lf 125906229469349) (lf 125906229469349)) (node (lf 51133264076869) (lf 8191048004439824875540) (lf 51133264076869) (lf 51133264076869)) (lf 811059) (lf 963882479503720524))) (node (node (node (lf 79791760605869320014184452) (lf 1144040758115811430) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550824083) (lf 137999447195680) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034775) (lf 7010483408616565243930) (lf 53332690034775) (lf 53332690034775)) (lf 3375413)) (node (node (lf 12013707411) (lf 1026943867054456878) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 693631312455745548) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 8117504232420335550502) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457393)) (node (node (lf 4093812749) (lf 9371954898024021098554) (lf 4093812749) (lf 4093812749)) (node (lf 114912724033677) (lf 8117261024846317568014) (lf 114912724033677) (lf 114912724033677)) (lf 7584194605) (lf 139646903238702)) (node (node (lf 7046832169) (lf 9371954913417183887446) (lf 7046832169) (lf 7046832169)) (node (lf 103367511432038939215151126) (lf 792714902304587796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 958517) (lf 119855827861582))) (node (node (node (lf 7379454317793767374980) (lf 9371783753541599313964) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12819259559) (lf 15234203704) (lf 12819259559) (lf 12819259559)) (node (lf 69825364418639) (lf 990876586591354906) (lf 69825364418639) (lf 69825364418639)) (lf 3547567)) (node (node (lf 1237015) (lf 9371864822732938641460) (lf 1237015) (lf 1237015)) (node (lf 56630687948871) (lf 7674638245168773726220) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071984270166999238) (lf 990906273405468728) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3383707)) (node (node (lf 6375858209) (lf 1144026463994544204) (lf 6375858209) (lf 6375858209)) (node (lf 52232104501263) (lf 8117360104038119899150) (lf 52232104501263) (lf 52232104501263)) (lf 7584210991) (lf 1144013270325116980)) (node (node (lf 12550758539) (lf 1022398488668962828) (lf 12550758539) (lf 12550758539)) (node (lf 12691792317210438467608) (lf 7305766418486741418004) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2089211) (lf 123154362794068)))) (node (node (node (node (lf 1597579) (lf 1144031962157006934) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 124804502323220) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9224371956933029675210) (lf 8191048005539336503318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3449251)) (node (node (lf 5301985295) (lf 1008905279020367918) (lf 5301985295) (lf 5301985295)) (node (lf 1126004372998078634) (lf 1130524466708447312) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321753) (lf 999887084515196960) (lf 6510321753) (lf 6510321753)) (lf 3490135)) (node (node (lf 483355) (lf 918836584202731578) (lf 483355) (lf 483355)) (node (lf 14564335817) (lf 5903624714399380570126) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 8191246185913173721150) (lf 909421) (lf 909421)) (lf 1008900880973791239)) (node (node (lf 11208532131) (lf 1144031961552699470) (lf 11208532131) (lf 11208532131)) (node (lf 1080978823225868432) (lf 8117540248023215046670) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1085498367919587536) (lf 1035930177802911802))) (node (node (node (lf 319495) (lf 1144037459580928096) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 1022439171270885398) (lf 1466419) (lf 1466419)) (node (lf 794717) (lf 972859988790181910) (lf 794717) (lf 794717)) (lf 3260709)) (node (node (lf 10805715087) (lf 123151745400878) (lf 10805715087) (lf 10805715087)) (node (lf 69823216705583) (lf 6051198665889813790732) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976714764448) (lf 936838887815708708) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3359079)) (node (node (lf 1812111373) (lf 1144016568389894202) (lf 1812111373) (lf 1812111373)) (node (lf 51132727140421) (lf 7010438366023221690382) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958091) (lf 8191345279398627213400) (lf 1958091) (lf 1958091)) (lf 8926167086)) (node (node (lf 8412526037914533249156) (lf 1080983764853276756) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 102762974726248130400632900) (lf 720657308266528788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007267) (lf 1035940071326973957))) (node (node (node (lf 1384583) (lf 810742494416715820) (lf 1384583) (lf 1384583)) (node (lf 33538930286613) (lf 1022439171941974048) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332690001999) (lf 8117288053041151606810) (lf 53332690001999) (lf 53332690001999)) (lf 3522869)) (node (node (lf 14161207443) (lf 1080990361923141678) (lf 14161207443) (lf 14161207443)) (node (lf 14161600707) (lf 720652909951582220) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 990888681219260464) (lf 128108474179749) (lf 128108474179749)) (lf 3252619)) (node (node (lf 10478164982626674442252) (lf 8855473085556978401338) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 130305886822541) (lf 7010483402019495477262) (lf 130305886822541) (lf 130305886822541)) (lf 893005) (lf 98964972617780)) (node (node (lf 15637749927) (lf 8412724223781565628506) (lf 15637749927) (lf 15637749927)) (node (lf 122610110881943) (lf 8560081965106489327636) (lf 122610110881943) (lf 122610110881943)) (lf 2007269) (lf 126450682937349))) (node (node (node (lf 11476770955) (lf 1026915279751987244) (lf 11476770955) (lf 11476770955)) (node (lf 12752142486) (lf 138003473989688) (lf 12752142486) (lf 12752142486)) (node (lf 123710025195735) (lf 8117459189826991996954) (lf 123710025195735) (lf 123710025195735)) (lf 3375437)) (node (node (lf 1253401) (lf 1008905279020630068) (lf 1253401) (lf 1253401)) (node (lf 1035937878814244998) (lf 882782497342455820) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 936856480001851452) (lf 1908841) (lf 1908841)) (lf 3506559)) (node (node (lf 4228079631) (lf 8855401037858544992332) (lf 4228079631) (lf 4228079631)) (node (lf 100949364644899552838074382) (lf 936826793187835918) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523735119) (lf 918836587625283642)) (node (node (lf 33538393350157) (lf 1022424876948422668) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564384921) (lf 8560172037099036901396) (lf 14564384921) (lf 14564384921)) (lf 892989) (lf 126450682986501))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139646903238740) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238057828838834188) (lf 1022405085873045518) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52233044189211) (lf 8560226080294565445652) (lf 52233044189211) (lf 52233044189211)) (lf 14093884494345342271550)) (node (node (lf 11476885643) (lf 8412679162496524402732) (lf 11476885643) (lf 11476885643)) (node (lf 1405154423310975000) (lf 138003473989692) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123160269373654) (lf 8191327230915257237530) (lf 123160269373654) (lf 123160269373654)) (lf 3457359)) (node (node (lf 3825475609) (lf 8855401024664405458996) (lf 3825475609) (lf 3825475609)) (node (lf 5973286983) (lf 999876089398919180) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404873) (lf 990900775847247932) (lf 132506789404873) (lf 132506789404873)) (lf 131950321729543)) (node (node (lf 6375858191) (lf 8855464088253328293964) (lf 6375858191) (lf 6375858191)) (node (lf 62128917192781) (lf 7231979438893234110478) (lf 62128917192781) (lf 62128917192781)) (lf 17114718439) (lf 102263507550266))) (node (node (node (lf 1089541) (lf 1080983766262743130) (lf 1089541) (lf 1089541)) (node (lf 91277957943849737030778894) (lf 1130512368053829652) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1810525) (lf 7674566193072293806102) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 1187857) (lf 102260219002926) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 5460875833932270125068) (lf 4094124085) (lf 4094124085)) (node (lf 123710025212121) (lf 8117459193125526880288) (lf 123710025212121) (lf 123710025212121)) (lf 3440987)) (node (node (lf 120409073868939) (lf 8855355991966666555450) (lf 120409073868939) (lf 120409073868939)) (node (lf 6107537483) (lf 7305577264003856629774) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 8191291225207982391364) (lf 909355) (lf 909355)) (lf 1080958477495304236)) (node (node (lf 55528894341157) (lf 1080987063388209230) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107603027) (lf 8117243013746342936596) (lf 6107603027) (lf 6107603027)) (lf 958563) (lf 1144016568994218042))) (node (node (node (lf 1630343) (lf 1080989263820882020) (lf 1630343) (lf 1630343)) (node (lf 12550840499) (lf 1022424877887946778) (lf 12550840499) (lf 12550840499)) (node (lf 123709890977997) (lf 8191246163922941165590) (lf 123709890977997) (lf 123709890977997)) (lf 3506477)) (node (node (lf 14026940557) (lf 139646433132590) (lf 14026940557) (lf 14026940557)) (node (lf 2089151) (lf 8117234002149041668108) (lf 2089151) (lf 2089151)) (node (lf 827491) (lf 7674728330355460833316) (lf 827491) (lf 827491)) (lf 3178857)) (node (node (lf 6241624091) (lf 8412697184591615311930) (lf 6241624091) (lf 6241624091)) (node (lf 100344827885064449117683724) (lf 5903651735997144842254) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2056363) (lf 123154228576302)) (node (node (lf 15503515811) (lf 1144037459110920276) (lf 15503515811) (lf 15503515811)) (node (lf 102762974726248130400518164) (lf 8191075026037589147668) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1859795) (lf 1144026464464650316))) (node (node (node (lf 1646725) (lf 8412526040109193527340) (lf 1646725) (lf 1646725)) (node (lf 134702322458773) (lf 1130511269615927332) (lf 134702322458773) (lf 134702322458773)) (node (lf 8523620447) (lf 8191147086930162090010) (lf 8523620447) (lf 8523620447)) (lf 3359035)) (node (node (lf 5704687637) (lf 8264979113515059462196) (lf 5704687637) (lf 5704687637)) (node (lf 97926090784102505085681668) (lf 8117288045344570212364) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 8117504237917893689392) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391869)) (node (node (lf 4228128795) (lf 1080976068271784012) (lf 4228128795) (lf 4228128795)) (node (lf 8707854109071898132620) (lf 738668408241160206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175177901) (lf 981883683739484212)) (node (node (lf 3154485291) (lf 9371972930014716657754) (lf 3154485291) (lf 3154485291)) (node (lf 999917878962176150) (lf 855765297222090772) (lf 999917878962176150) (lf 999917878962176150)) (lf 7986798679) (lf 139646433083397)))) (node (node (node (node (lf 1597573) (lf 1026938369496236037) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 1130524462279262222) (lf 130304007577741) (lf 130304007577741)) (node (lf 12765561280206010400794) (lf 5903651740395191353366) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 140204511576254)) (node (node (lf 5167751181) (lf 8412724198492798189612) (lf 5167751181) (lf 5167751181)) (node (lf 11584834534455804051498) (lf 1022425980218163268) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 139652943790294) (lf 738678303845810208) (lf 139652943790294) (lf 139652943790294)) (lf 3391829)) (node (node (lf 10805780631) (lf 8412724202890844700724) (lf 10805780631) (lf 10805780631)) (node (lf 13490512069) (lf 8191246158425383026700) (lf 13490512069) (lf 13490512069)) (node (lf 16175145189) (lf 999913472794427452) (lf 16175145189) (lf 16175145189)) (lf 837764097616855084)) (node (node (lf 270361) (lf 123151745450062) (lf 270361) (lf 270361)) (node (lf 123709085556937) (lf 7674728318260832927758) (lf 123709085556937) (lf 123709085556937)) (lf 7584161841) (lf 963872583899070522))) (node (node (node (lf 565253) (lf 1144034161180262490) (lf 565253) (lf 565253)) (node (lf 11879686313) (lf 1022401787874983958) (lf 11879686313) (lf 11879686313)) (node (lf 6241869909) (lf 738672806287671318) (lf 6241869909) (lf 6241869909)) (lf 3391773)) (node (node (lf 5435957263) (lf 1035930175722176558) (lf 5435957263) (lf 5435957263)) (node (lf 499771) (lf 7010402336126691033100) (lf 499771) (lf 499771)) (node (lf 123710025179297) (lf 8191291205416773091360) (lf 123710025179297) (lf 123710025179297)) (lf 3318163)) (node (node (lf 119859250946186) (lf 1035930175722340410) (lf 119859250946186) (lf 119859250946186)) (node (lf 13758980235) (lf 8191020979543525720078) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 8117540278809540624454) (lf 1958125) (lf 1958125)) (lf 102263507337262)) (node (node (lf 125906229436579) (lf 981902372551442516) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430134419) (lf 693635710502256660) (lf 14430134419) (lf 14430134419)) (lf 974931) (lf 112159112200268))) (node (node (node (lf 598021) (lf 1080990361923141637) (lf 598021) (lf 598021)) (node (lf 1466531) (lf 1130493677161185312) (lf 1466531) (lf 1466531)) (node (lf 14832845004) (lf 6493974574551758274586) (lf 14832845004) (lf 14832845004)) (lf 3440943)) (node (node (lf 1543675923) (lf 1035947767908483118) (lf 1543675923) (lf 1543675923)) (node (lf 1556640) (lf 8191029985643268849676) (lf 1556640) (lf 1556640)) (node (lf 1859779) (lf 8191345250811324891172) (lf 1859779) (lf 1859779)) (lf 3457387)) (node (node (lf 4093911053) (lf 8412724206189379584058) (lf 4093911053) (lf 4093911053)) (node (lf 114912724082829) (lf 7305604285601620901902) (lf 114912724082829) (lf 114912724082829)) (lf 7584194661) (lf 131948911902725)) (node (node (lf 3288670245) (lf 8855419057754612645974) (lf 3288670245) (lf 3288670245)) (node (lf 48934106488855) (lf 738671706776043540) (lf 48934106488855) (lf 48934106488855)) (lf 2007157) (lf 117653516173317))) (node (node (node (lf 1384601) (lf 8412553061706957799468) (lf 1384601) (lf 1384601)) (node (lf 1098977826827436180) (lf 1022431476434206768) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825364451407) (lf 882790193923850266) (lf 69825364451407) (lf 69825364451407)) (lf 3506491)) (node (node (lf 810731505810817156) (lf 918833285667848244) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1026930679425286276) (lf 7674584201973245181964) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563297027211302) (lf 120952453562424) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506557)) (node (node (lf 6375612439) (lf 1026932871938080844) (lf 6375612439) (lf 6375612439)) (node (lf 44535523106831) (lf 747675607495917582) (lf 44535523106831) (lf 44535523106831)) (lf 1957999) (lf 1035926877187244037)) (node (node (lf 12550774955) (lf 9372026976508780085344) (lf 12550774955) (lf 12550774955)) (node (lf 1777753) (lf 990873288056471572) (lf 1777753) (lf 1777753)) (lf 1999064) (lf 119852807913477)))) (node (node (node (node (lf 1597575) (lf 1080981567239487574) (lf 1597575) (lf 1597575)) (node (lf 8707655931444491223180) (lf 1022405086275698708) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510733439131) (lf 7305604289999667413014) (lf 121510733439131) (lf 121510733439131)) (lf 925793)) (node (node (lf 918828891447050372) (lf 9371972904725949218860) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11584834533905444192282) (lf 1022438074980466758) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510338137) (lf 936836688792485920) (lf 6510338137) (lf 6510338137)) (lf 3408215)) (node (node (lf 14563942553) (lf 9371972909123995729972) (lf 14563942553) (lf 14563942553)) (node (lf 14027399365) (lf 8117540246923703418892) (lf 14027399365) (lf 14027399365)) (node (lf 16175145161) (lf 999920069864292412) (lf 16175145161) (lf 16175145161)) (lf 94563637493765)) (node (node (lf 15100813457) (lf 1008923970718318670) (lf 15100813457) (lf 15100813457)) (node (lf 132505178579089) (lf 8560181040999756775438) (lf 132505178579089) (lf 132505178579089)) (lf 132507057856721) (lf 1026922976333217797))) (node (node (node (lf 1613957) (lf 1035951068523839584) (lf 1613957) (lf 1613957)) (node (lf 16174686377) (lf 1022424877619511318) (lf 16174686377) (lf 16174686377)) (node (lf 6510321749) (lf 82467399073814) (lf 6510321749) (lf 6510321749)) (lf 3408159)) (node (node (lf 5436088337) (lf 963882476215304238) (lf 5436088337) (lf 5436088337)) (node (lf 499757) (lf 8190993956846249820172) (lf 499757) (lf 499757)) (node (lf 123709890896033) (lf 8560280130087163756576) (lf 123709890896033) (lf 123709890896033)) (lf 3457381)) (node (node (lf 2214813709) (lf 1008908577555513402) (lf 2214813709) (lf 2214813709)) (node (lf 51132458688581) (lf 6124994650483552600078) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941675) (lf 8191327260602071187536) (lf 1941675) (lf 1941675)) (lf 5234868229)) (node (node (lf 125906229502117) (lf 1008926169741606996) (lf 125906229502117) (lf 125906229502117)) (node (lf 51133264076821) (lf 6051252713483388846100) (lf 51133264076821) (lf 51133264076821)) (lf 679987) (lf 981896874993221637))) (node (node (node (lf 1106053) (lf 1144046255204073477) (lf 1106053) (lf 1106053)) (node (lf 1482805) (lf 1022424878290599968) (lf 1482805) (lf 1482805)) (node (lf 53332690034767) (lf 7305631313796454940698) (lf 53332690034767) (lf 53332690034767)) (lf 3391797)) (node (node (lf 14161191059) (lf 1080987063388209198) (lf 14161191059) (lf 14161191059)) (node (lf 13356277955) (lf 7969687071156861091852) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 96761050234928) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3482023)) (node (node (lf 6241296397) (lf 8486529196882861523002) (lf 6241296397) (lf 6241296397)) (node (lf 121510062301325) (lf 8191048001141289992206) (lf 121510062301325) (lf 121510062301325)) (lf 893029) (lf 837768495663366196)) (node (node (lf 7046897705) (lf 8855464093750886432854) (lf 7046897705) (lf 7046897705)) (node (lf 103367511432038389123694614) (lf 7674638249566820237332) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7852564565) (lf 123154362794062))) (node (node (node (lf 5033271307) (lf 7896125292435443646508) (lf 5033271307) (lf 5033271307)) (node (lf 12819259543) (lf 16844816440) (lf 12819259543) (lf 12819259543)) (node (lf 6376054863) (lf 999883785980313626) (lf 6376054863) (lf 6376054863)) (lf 3260741)) (node (node (lf 118207768879251) (lf 1080962874132250676) (lf 118207768879251) (lf 118207768879251)) (node (lf 98530627489893313900199942) (lf 8191147079233580695564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071984270166999206) (lf 999920069864292408) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3408255)) (node (node (lf 1812127759) (lf 8043744298613848326220) (lf 1812127759) (lf 1812127759)) (node (lf 100949364644900102929465414) (lf 78069352562702) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523735143) (lf 1144013269854748679)) (node (node (lf 837764100167843978) (lf 1022401787203895308) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15101272279) (lf 7674701299961603538964) (lf 15101272279) (lf 15101272279)) (lf 2056411) (lf 125351037140997)))) (node (node (node (node (lf 1335443) (lf 1026940568519524357) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 124804502355988) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956933029675162) (lf 6493974572352735019030) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3514795)) (node (node (lf 79174434898054) (lf 1080962874132037678) (lf 79174434898054) (lf 79174434898054)) (node (lf 1126004372998078618) (lf 1130525566220091472) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321697) (lf 1044923081459990560) (lf 6510321697) (lf 6510321697)) (lf 3227993)) (node (node (lf 745499) (lf 7896125300132025040954) (lf 745499) (lf 745499)) (node (lf 15638077641) (lf 6051198666989325418510) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 8117504245614475083838) (lf 893027) (lf 893027)) (lf 1026915279751708677)) (node (node (lf 12013838499) (lf 1008926169741606990) (lf 12013838499) (lf 12013838499)) (node (lf 1080987069898621072) (lf 8191327224318187470862) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 1085498367919587504) (lf 1035930177937129530))) (node (node (node (lf 581639) (lf 1144037459715145824) (lf 581639) (lf 581639)) (node (lf 3959857203) (lf 1022405086678351898) (lf 3959857203) (lf 3959857203)) (node (lf 6241820749) (lf 999881586957058070) (lf 6241820749) (lf 6241820749)) (lf 3260711)) (node (node (lf 11879456911) (lf 131948912164910) (lf 11879456911) (lf 11879456911)) (node (lf 8523341883) (lf 666609714423037964) (lf 8523341883) (lf 8523341883)) (node (lf 1013431976714698912) (lf 855774093315112996) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408231)) (node (node (lf 4093861909) (lf 8486466146488078221370) (lf 4093861909) (lf 4093861909)) (node (lf 44535388872717) (lf 7305586271203111387150) (lf 44535388872717) (lf 44535388872717)) (lf 1958059) (lf 117653515911173)) (node (node (lf 8412526040113757855876) (lf 1144034160575987796) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 102762089264516544363790356) (lf 7305631310497920057364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2007251) (lf 1035940073407561804))) (node (node (node (lf 1646727) (lf 1026915279751725100) (lf 1646727) (lf 1646727)) (node (lf 31339638464533) (lf 1130525562998865952) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825498701911) (lf 8191075029336124031002) (lf 69825498701911) (lf 69825498701911)) (lf 3211577)) (node (node (lf 12013756563) (lf 1144046255204073518) (lf 12013756563) (lf 12013756563)) (node (lf 1613893) (lf 720652910220017676) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 999895880608219184) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3449251)) (node (node (lf 10478164998020239933460) (lf 9371981919621785370682) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 130306960629901) (lf 7305631307199385174030) (lf 130306960629901) (lf 130306960629901)) (lf 892973) (lf 98961684070405)) (node (node (lf 11879653541) (lf 8855446081551400173658) (lf 11879653541) (lf 11879653541)) (node (lf 119311441649815) (lf 81367887446036) (lf 119311441649815) (lf 119311441649815)) (lf 2007221) (lf 126452763508814))) (node (node (node (lf 13624254603) (lf 1080958476085739564) (lf 13624254603) (lf 13624254603)) (node (lf 11946737814) (lf 124807723647036) (lf 11946737814) (lf 11946737814)) (node (lf 140202833862875) (lf 8191246166121964421146) (lf 140202833862875) (lf 140202833862875)) (lf 3440973)) (node (node (lf 3825410071) (lf 1026919677798547508) (lf 3825410071) (lf 3825410071)) (node (lf 8486466154191170060422) (lf 891789696731414540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 972885277557686332) (lf 62129454243941) (lf 62129454243941)) (lf 3539327)) (node (node (lf 6375563279) (lf 9371909871923351961676) (lf 6375563279) (lf 6375563279)) (node (lf 1712209) (lf 972855590743670798) (lf 1712209) (lf 1712209)) (lf 8523735087) (lf 102259816349701)) (node (node (lf 33538124849165) (lf 1130511268005314572) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101272265) (lf 8117459186528457113620) (lf 15101272265) (lf 15101272265)) (lf 761917) (lf 126452763508820))))) (node (node (node (node (node (lf 1138821) (lf 981902372551442437) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 882783598934523918) (lf 97318390292621) (lf 97318390292621)) (node (lf 12765570287955625001034) (lf 8117540251321749930004) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 140203773386943)) (node (node (lf 13624369291) (lf 8855401020266358947884) (lf 13624369291) (lf 13624369291)) (node (lf 171527639466008) (lf 138003608223804) (lf 171527639466008) (lf 171527639466008)) (node (lf 1144037465621479638) (lf 8191345245313766752282) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3490127)) (node (node (lf 5972959257) (lf 8265123228703135580212) (lf 5972959257) (lf 5972959257)) (node (lf 5436416069) (lf 8191237151226128269324) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404841) (lf 999907975236206652) (lf 132506789404841) (lf 132506789404841)) (lf 139647037456389)) (node (node (lf 10551960966120767406094) (lf 9371972922318135263308) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 101553310987325458780586000) (lf 8117423154432903200782) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 139654084813030) (lf 102263641767994))) (node (node (node (lf 106501) (lf 1144034160575987717) (lf 106501) (lf 106501)) (node (lf 1450033) (lf 1130517865612050452) (lf 1450033) (lf 1450033)) (node (lf 6510321755) (lf 8117288050842128351254) (lf 6510321755) (lf 6510321755)) (lf 3326217)) (node (node (lf 1140973581) (lf 963872580610506798) (lf 1140973581) (lf 1140973581)) (node (lf 4094124085) (lf 5903597691702104670220) (lf 4094124085) (lf 4094124085)) (node (lf 123710025212113) (lf 8191246169420499304480) (lf 123710025212113) (lf 123710025212113)) (lf 3473755)) (node (node (lf 102264984453258) (lf 9371864826031473524794) (lf 102264984453258) (lf 102264984453258)) (node (lf 6107553867) (lf 7674512145478718750734) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 8191345268403510935620) (lf 811051) (lf 811051)) (lf 1144008871808172037)) (node (node (lf 88253503491431971867082756) (lf 1144037459110920270) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107619411) (lf 5903651739295679725588) (lf 6107619411) (lf 6107619411)) (lf 958547) (lf 112159112151116))) (node (node (node (lf 139269) (lf 1144039658134208517) (lf 139269) (lf 139269)) (node (lf 12148170915) (lf 1022438072027676698) (lf 12148170915) (lf 12148170915)) (node (lf 123160135155916) (lf 8117504223624242528278) (lf 123160135155916) (lf 123160135155916)) (lf 3522861)) (node (node (lf 11879587985) (lf 1080981565829988398) (lf 11879587985) (lf 11879587985)) (node (lf 17114325179) (lf 8191020978444014092300) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 8560172045895129923620) (lf 843875) (lf 843875)) (lf 3342697)) (node (node (lf 2214764557) (lf 8486484160886587736122) (lf 2214764557) (lf 2214764557)) (node (lf 100344827939109294114947084) (lf 6493947546356924235790) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1663147) (lf 125353251864622)) (node (node (lf 1035920284480454790) (lf 1144039658134208596) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1761367) (lf 8560009907512451268628) (lf 1761367) (lf 1761367)) (lf 1859763) (lf 1144026464598868044))) (node (node (node (lf 1253521) (lf 8855247897879028072492) (lf 1253521) (lf 1253521)) (node (lf 99517749035156) (lf 1130517866685792292) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232909938767) (lf 84666422329370) (lf 52232909938767) (lf 52232909938767)) (lf 3391803)) (node (node (lf 83418980840614172431630340) (lf 8486340042399976734772) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97926681115941660810297348) (lf 8191075021639542636556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 8191345257408394657840) (lf 1892455) (lf 1892455)) (lf 3416479)) (node (node (lf 6375612443) (lf 963882476215369804) (lf 6375612443) (lf 6375612443)) (node (lf 8707854107422429315212) (lf 7010501416418004992014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906676941) (lf 1008905281503756340)) (node (node (lf 3959791659) (lf 9372026973210245202010) (lf 3959791659) (lf 3959791659)) (node (lf 972895731106496662) (lf 882786895388966932) (lf 972895731106496662) (lf 972895731106496662)) (lf 16443580633) (lf 139646903238734)))) (node (node (node (node (lf 1138823) (lf 1026938371710943318) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 1022439170734014478) (lf 130303739076749) (lf 130303739076749)) (node (lf 12765570287405265141786) (lf 6493947550754970746902) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 1148555359906676926)) (node (node (lf 112711552868493) (lf 8855446056262632734764) (lf 112711552868493) (lf 112711552868493)) (node (lf 11584834534455804051482) (lf 1022435875822960708) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1843297) (lf 8117360113933724549152) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 14563877015) (lf 8486511179185817124916) (lf 14563877015) (lf 14563877015)) (node (lf 14027399367) (lf 8117504218126684389388) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 1044949469739221052) (lf 132506789388489) (lf 132506789388489)) (lf 918828887084204037)) (node (node (lf 270353) (lf 131948912214094) (lf 270353) (lf 270353)) (node (lf 132505178579145) (lf 8191237152325639897102) (lf 132505178579145) (lf 132505178579145)) (lf 7583965233) (lf 981886982408585274))) (node (node (node (lf 1155205) (lf 1026943869269082208) (lf 1155205) (lf 1155205)) (node (lf 11879686289) (lf 1022405086409916438) (lf 11879686289) (lf 11879686289)) (node (lf 6241869901) (lf 8191102048734865047574) (lf 6241869901) (lf 6241869901)) (lf 3440925)) (node (node (lf 2214731789) (lf 1080966172666970158) (lf 2214731789) (lf 2214731789)) (node (lf 4094074925) (lf 7305550241306580729868) (lf 4094074925) (lf 4094074925)) (node (lf 123710025113761) (lf 8117540257918819696672) (lf 123710025113761) (lf 123710025113761)) (lf 3514795)) (node (node (lf 981886983751221386) (lf 1080966172667134010) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14698504387) (lf 8559955861018387841038) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 8191327255104513048646) (lf 1941731) (lf 1941731)) (lf 102263641554990)) (node (node (lf 99517413531813) (lf 1008923970718318676) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698569923) (lf 7674539170375017906196) (lf 14698569923) (lf 14698569923)) (lf 974899) (lf 112159246417996))) (node (node (node (lf 335897) (lf 1080990363332509798) (lf 335897) (lf 335897)) (node (lf 1466515) (lf 137999447162912) (lf 1466515) (lf 1466515)) (node (lf 15034196172) (lf 720660606532976666) (lf 15034196172) (lf 15034196172)) (lf 3457327)) (node (node (lf 10134659219) (lf 1080983764853276718) (lf 10134659219) (lf 10134659219)) (node (lf 12752126112) (lf 5903651734897633214476) (lf 12752126112) (lf 12752126112)) (node (lf 1859747) (lf 936839987327369254) (lf 1859747) (lf 1859747)) (lf 3539307)) (node (node (lf 6241394701) (lf 8486511182484352008250) (lf 6241394701) (lf 6241394701)) (node (lf 112713566560397) (lf 7674539167076483022862) (lf 112713566560397) (lf 112713566560397)) (lf 925805) (lf 131950321729582)) (node (node (lf 3825541157) (lf 9371927891819419615318) (lf 3825541157) (lf 3825541157)) (node (lf 52232641372183) (lf 7674584206371291693076) (lf 52232641372183) (lf 52232641372183)) (lf 958565) (lf 117656804573262))) (node (node (node (lf 1646745) (lf 8486340038001930223660) (lf 1646745) (lf 1646745)) (node (lf 1098977826827436180) (lf 1022438073504071728) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376087631) (lf 936833390257602586) (lf 6376087631) (lf 6376087631)) (lf 3522875)) (node (node (lf 98966046916740) (lf 7896125296833490157620) (lf 98966046916740) (lf 98966046916740)) (node (lf 1026932878649892996) (lf 8191093036038052151308) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407277777095) (lf 999903577189630008) (lf 131407277777095) (lf 131407277777095)) (lf 3539325)) (node (node (lf 4228128783) (lf 1035940071327039564) (lf 4228128783) (lf 4228128783)) (node (lf 52232238784527) (lf 792711603769704462) (lf 52232238784527) (lf 52232238784527)) (lf 7584211047) (lf 1035926879268028468)) (node (node (lf 11611234443) (lf 9372026978707803340900) (lf 11611234443) (lf 11611234443)) (node (lf 53332287348821) (lf 999880487445430292) (lf 53332287348821) (lf 53332287348821)) (lf 16376463576) (lf 119855693643860)))) (node (node (node (node (lf 1204363) (lf 1080981567373705302) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907596) (lf 1130491477332590612) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510733373595) (lf 7674539171474529533974) (lf 121510733373595) (lf 121510733373595)) (lf 3162371)) (node (node (lf 918828891648401540) (lf 9372026947921477763116) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015911276699) (lf 1130525565549002822) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338129) (lf 972865486348320800) (lf 6510338129) (lf 6510338129)) (lf 3424599)) (node (node (lf 972865490711134356) (lf 9372026952319524274228) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14564270277) (lf 8191345237617185357836) (lf 14564270277) (lf 14564270277)) (node (lf 16175145129) (lf 1044956066809086012) (lf 16175145129) (lf 16175145129)) (lf 94566926155820)) (node (node (lf 123156108083344) (lf 1026938369496236110) (lf 123156108083344) (lf 123156108083344)) (node (lf 132506252353737) (lf 8117504219226196017166) (lf 132506252353737) (lf 132506252353737)) (lf 132507057856689) (lf 1026922978548154426))) (node (node (node (lf 122887) (lf 1080987064797626464) (lf 122887) (lf 122887)) (node (lf 16174686353) (lf 1130517865746268182) (lf 16174686353) (lf 16174686353)) (node (lf 6510321749) (lf 891795194289553430) (lf 6510321749) (lf 6510321749)) (lf 3490079)) (node (node (lf 5436219409) (lf 1080976068271767598) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 5682263784414951669772) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 792723698397610020) (lf 123709622460577) (lf 123709622460577)) (lf 3506533)) (node (node (lf 4093911067) (lf 1035930175722389562) (lf 4093911067) (lf 4093911067)) (node (lf 42336231399437) (lf 6493929531958414721038) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958115) (lf 8191345275000580702288) (lf 1958115) (lf 1958115)) (lf 9060335662)) (node (node (lf 6641602578041397330052) (lf 1026940568519524436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933972254741) (lf 6493974571253223391252) (lf 48933972254741) (lf 48933972254741)) (lf 13651122103079349665842) (lf 981896877879017548))) (node (node (node (lf 1187975) (lf 1144046255673950320) (lf 1187975) (lf 1187975)) (node (lf 31339638579237) (lf 1022438072430329888) (lf 31339638579237) (lf 31339638579237)) (node (lf 69825498701915) (lf 7674566195271317061658) (lf 69825498701915) (lf 69825498701915)) (lf 3424565)) (node (node (lf 10403111059) (lf 1144037459110920238) (lf 10403111059) (lf 10403111059)) (node (lf 14161584323) (lf 8117261023746805940236) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 936845484885508144) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359091)) (node (node (lf 6241624085) (lf 8855464078357723643962) (lf 6241624085) (lf 6241624085)) (node (lf 130306155323533) (lf 6493974567954688507918) (lf 130306155323533) (lf 130306155323533)) (lf 7315693645) (lf 918833285130780677)) (node (node (lf 11342766245) (lf 8855473100950141190230) (lf 11342766245) (lf 11342766245)) (node (lf 119311441748119) (lf 8117360107336654782484) (lf 119311441748119) (lf 119311441748119)) (lf 7852564533) (lf 125351037091845))) (node (node (node (lf 9597722763) (lf 8412634126500250615852) (lf 9597722763) (lf 9597722763)) (node (lf 12819161239) (lf 124808529051704) (lf 12819161239) (lf 12819161239)) (node (lf 8523604055) (lf 8191210137324945391642) (lf 8523604055) (lf 8523604055)) (lf 3227975)) (node (node (lf 14429659287) (lf 1144013269854961716) (lf 14429659287) (lf 14429659287)) (node (lf 127008023060679) (lf 8560081960708442816524) (lf 127008023060679) (lf 127008023060679)) (node (lf 1044962122311188646) (lf 891817184522125372) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3441023)) (node (node (lf 4228079639) (lf 8265105227498765598796) (lf 4228079639) (lf 4228079639)) (node (lf 100949364644900102929465358) (lf 855761998687207438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7449927759) (lf 918836583665713157)) (node (node (lf 33538393350181) (lf 1022405085738827788) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709622509721) (lf 8191210134026410508308) (lf 123709622509721) (lf 123709622509721)) (lf 2056379) (lf 125353251864660)))) (node (node (node (node (lf 1597587) (lf 1026940570734198874) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 137998641889300) (lf 34637770711055) (lf 34637770711055)) (node (lf 9224371956933029609626) (lf 720658407778156566) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3383707)) (node (node (lf 79174434898054) (lf 1144013269854748718) (lf 79174434898054) (lf 79174434898054)) (node (lf 1126002723126591642) (lf 1044959922079203408) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288977) (lf 8117423164328507850784) (lf 6510288977) (lf 6510288977)) (lf 3277145)) (node (node (lf 6107389979) (lf 8043699252721969889338) (lf 6107389979) (lf 6107389979)) (node (lf 15638143177) (lf 6493920524759159963662) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 8191327250706466537534) (lf 893003) (lf 893003)) (lf 1026915281966759980)) (node (node (lf 11476983971) (lf 1080983764853276750) (lf 11476983971) (lf 11476983971)) (node (lf 8855446076609772716176) (lf 8191345238716696985614) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1085498367919390896) (lf 1080966174076698682))) (node (node (node (lf 1171591) (lf 1035953265466703877) (lf 1171591) (lf 1171591)) (node (lf 3557187619) (lf 124804904976410) (lf 3557187619) (lf 3557187619)) (node (lf 6241820749) (lf 8117423158830949711894) (lf 6241820749) (lf 6241820749)) (lf 3375405)) (node (node (lf 14026940559) (lf 119852807913518) (lf 14026940559) (lf 14026940559)) (node (lf 8523341871) (lf 666609714691473420) (lf 8523341871) (lf 8523341871)) (node (lf 1013431976446263456) (lf 936838887815741476) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3424615)) (node (node (lf 6241345557) (lf 8855401027962940342330) (lf 6241345557) (lf 6241345557)) (node (lf 51132727140365) (lf 7674521152677973508110) (lf 51132727140365) (lf 51132727140365)) (lf 1859787) (lf 117656670355502)) (node (node (lf 1368103) (lf 1026943867054456916) (lf 1368103) (lf 1368103)) (node (lf 102762974726248130400632852) (lf 7674566191972782178324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007219) (lf 1080976069681348684))) (node (node (node (lf 1187973) (lf 1144008871808188460) (lf 1187973) (lf 1187973)) (node (lf 33538661720085) (lf 124805576065060) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510338135) (lf 738675005310926874) (lf 6510338135) (lf 6510338135)) (lf 3227961)) (node (node (lf 14161240211) (lf 7527109350565335220276) (lf 14161240211) (lf 14161240211)) (node (lf 55531042021443) (lf 7305631306099873546252) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229092) (lf 1044931877553012784) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3187075)) (node (node (lf 10478164998019837231116) (lf 9372026955618059157562) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 8707854109071898132676) (lf 7674566188674247294990) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7315497005) (lf 98964972666932)) (node (node (lf 15637749925) (lf 9371954915616207143002) (lf 15637749925) (lf 15637749925)) (node (lf 122609976631447) (lf 936830091722686484) (lf 122609976631447) (lf 122609976631447)) (lf 16443547829) (lf 131948912164869))) (node (node (node (lf 10403045515) (lf 1008900880974118956) (lf 10403045515) (lf 10403045515)) (node (lf 12752044182) (lf 124808529051708) (lf 12752044182) (lf 12752044182)) (node (lf 140202833862871) (lf 8117504225823265783834) (lf 140202833862871) (lf 140202833862871)) (lf 3457357)) (node (node (lf 2214797333) (lf 1080962874132299828) (lf 2214797333) (lf 2214797333)) (node (lf 1035945575462789254) (lf 936825693676208140) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13282160193960348811304) (lf 990899676335603772) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 9060384773)) (node (node (lf 6375858203) (lf 8265123241897275113548) (lf 6375858203) (lf 6375858203)) (node (lf 53331750412365) (lf 990869989521588238) (lf 53331750412365) (lf 53331750412365)) (lf 7449731119) (lf 102263507501114)) (node (node (lf 90673421238059478307651620) (lf 1022438071088152588) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101272217) (lf 8191246162823429537812) (lf 15101272217) (lf 15101272217)) (lf 1711431637323710524) (lf 131948912214021))))) (node (node (node (node (node (lf 1204357) (lf 981902375571374166) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 1022424877082640398) (lf 95119232770189) (lf 95119232770189)) (node (lf 12765570287955625000986) (lf 8191345242015231868948) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 140204511707358)) (node (node (lf 7453250302387237781643) (lf 8412697176895033917484) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1405154423310975000) (lf 127558583386172) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 139653010940122) (lf 8560280126788628873242) (lf 139653010940122) (lf 139653010940122)) (lf 3244369)) (node (node (lf 5973155865) (lf 8855419039062914973748) (lf 5973155865) (lf 5973155865)) (node (lf 5973286981) (lf 7674737324360576057356) (lf 5973286981) (lf 5973286981)) (node (lf 15638257865) (lf 972891874627551292) (lf 15638257865) (lf 15638257865)) (lf 94566925844524)) (node (node (lf 10551960982613844508686) (lf 9372026965513663807564) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 101553901350691461298454544) (lf 8191210130727875624974) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1974385) (lf 963872580610506757))) (node (node (node (lf 172037) (lf 1144034161046044762) (lf 172037) (lf 172037)) (node (lf 62125695688749) (lf 1022438071625023508) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510321755) (lf 8191075027137100775446) (lf 6510321755) (lf 6510321755)) (lf 3195157)) (node (node (lf 2214731791) (lf 981886979388424238) (lf 2214731791) (lf 2214731791)) (node (lf 4094124077) (lf 6493893502061884063756) (lf 4094124077) (lf 4094124077)) (node (lf 123710025212065) (lf 7969930276531855818784) (lf 123710025212065) (lf 123710025212065)) (lf 3490139)) (node (node (lf 119857170497674) (lf 102260219166778) (lf 119857170497674) (lf 119857170497674)) (node (lf 13758980291) (lf 7969660050658608447502) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 8117504250012521594950) (lf 614443) (lf 614443)) (lf 1144008872278605868)) (node (node (lf 99517145063587) (lf 1080989262411497550) (lf 99517145063587) (lf 99517145063587)) (node (lf 14698602707) (lf 6493947549655459119124) (lf 14698602707) (lf 14698602707)) (lf 958515) (lf 112159246368844))) (node (node (node (lf 204805) (lf 1144039658604183652) (lf 204805) (lf 204805)) (node (lf 12148170899) (lf 1130524463084568602) (lf 12148170899) (lf 12148170899)) (node (lf 15034196186) (lf 8191291199919214952470) (lf 15034196186) (lf 15034196186)) (lf 3359023)) (node (node (lf 14027071633) (lf 1144031961552699438) (lf 14027071633) (lf 14027071633)) (node (lf 12819243169) (lf 7674521151578461880332) (lf 12819243169) (lf 12819243169)) (node (lf 1876195) (lf 7674737337554715590692) (lf 1876195) (lf 1876195)) (lf 3359083)) (node (node (lf 4093911061) (lf 8855419042361449857082) (lf 4093911061) (lf 4093911061)) (node (lf 100344827939107644646129676) (lf 693632411967373326) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 9224444023323630321834) (lf 126450682675205)) (node (node (lf 1384489) (lf 1144046255204073556) (lf 1384489) (lf 1384489)) (node (lf 52232775721031) (lf 6125057704176870785044) (lf 52232775721031) (lf 52232775721031)) (lf 1728691) (lf 5637783557))) (node (node (node (lf 1384593) (lf 9371756731943835041836) (lf 1384593) (lf 1384593)) (node (lf 134152566751396) (lf 1130525563267301412) (lf 134152566751396) (lf 134152566751396)) (node (lf 69825364451415) (lf 990876586591322138) (lf 69825364451415) (lf 69825364451415)) (lf 3440955)) (node (node (lf 810731505810817156) (lf 8855274923874838855732) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 125907840344261) (lf 738667308729532428) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 8560280138883256778800) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441021)) (node (node (lf 2214780943) (lf 981896874993287244) (lf 2214780943) (lf 2214780943)) (node (lf 8707854109071898083468) (lf 7674584203072756809742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906676909) (lf 1026919677798285317)) (node (node (lf 3959808043) (lf 8855464099248444571744) (lf 3959808043) (lf 3959808043)) (node (lf 999917878962077846) (lf 936830091722719252) (lf 999917878962077846) (lf 999917878962077846)) (lf 16376463576) (lf 139647037456462)))) (node (node (node (node (lf 1204359) (lf 1026938371845161046) (lf 1204359) (lf 1204359)) (node (lf 792728653582860428) (lf 1130525561790906382) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610379350227) (lf 693636810013884438) (lf 122610379350227) (lf 122610379350227)) (lf 1040497)) (node (node (lf 774698310208405636) (lf 8486529189186280128556) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11584834534455803985946) (lf 1022438074846249028) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510338141) (lf 87964957212704) (lf 6510338141) (lf 6510338141)) (lf 3473749)) (node (node (lf 10805780629) (lf 8855446060660679245876) (lf 10805780629) (lf 10805780629)) (node (lf 14564270279) (lf 8191291194421656813580) (lf 14564270279) (lf 14564270279)) (node (lf 15638241481) (lf 990910671452045372) (lf 15638241481) (lf 15638241481)) (lf 918828890909671468)) (node (node (lf 794657) (lf 139646433132622) (lf 794657) (lf 794657)) (node (lf 132506252353741) (lf 8117459183229922230286) (lf 132506252353741) (lf 132506252353741)) (lf 111225344864161882050265136) (lf 1008908580038639674))) (node (node (node (lf 1220741) (lf 1026943869403299936) (lf 1220741) (lf 1220741)) (node (lf 16174686381) (lf 1130491477466808342) (lf 16174686381) (lf 16174686381)) (node (lf 6241869901) (lf 792716001816215574) (lf 6241869901) (lf 6241869901)) (lf 3490077)) (node (node (lf 3288473613) (lf 1144016568389681198) (lf 3288473613) (lf 3288473613)) (node (lf 4094074925) (lf 7674485122781442850828) (lf 4094074925) (lf 4094074925)) (node (lf 123709890961617) (lf 8191327234213792120864) (lf 123709890961617) (lf 123709890961617)) (lf 3375461)) (node (node (lf 981886983751221386) (lf 1144016568389845050) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14698504331) (lf 5682272792713718054926) (lf 14698504331) (lf 14698504331)) (node (lf 2056429) (lf 8191345269503022563398) (lf 2056429) (lf 2056429)) (lf 112155286683653)) (node (node (lf 125905692598437) (lf 1080981565829988436) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698569875) (lf 8117261028144852451348) (lf 14698569875) (lf 14698569875)) (lf 811091) (lf 963882476215304197))) (node (node (node (lf 598057) (lf 1144040757645852677) (lf 598057) (lf 598057)) (node (lf 12550824099) (lf 124805307662368) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 720660606801412122) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 10403094675) (lf 1144034160575987758) (lf 10403094675) (lf 10403094675)) (node (lf 1441952) (lf 693631312187310092) (lf 1441952) (lf 1441952)) (node (lf 1876069) (lf 990883183661121574) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 6241624097) (lf 8855446063959214129210) (lf 6241624097) (lf 6241624097)) (node (lf 121509793849485) (lf 7969687072256372719630) (lf 121509793849485) (lf 121509793849485)) (lf 7584194637) (lf 139646432821253)) (node (node (lf 3825606697) (lf 8855446079352376918102) (lf 3825606697) (lf 3825606697)) (node (lf 103367511432038939215151174) (lf 8117306064141126238228) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 958549) (lf 119852807864325))) (node (node (node (lf 1646761) (lf 8855274919476792344620) (lf 1646761) (lf 1646761)) (node (lf 134152566636692) (lf 1044959919931719728) (lf 134152566636692) (lf 134152566636692)) (node (lf 8523604059) (lf 972862187813437466) (lf 8523604059) (lf 8523604059)) (lf 3350935)) (node (node (lf 98966248267908) (lf 8855355988668131672116) (lf 98966248267908) (lf 98966248267908)) (node (lf 1630279) (lf 792710504258076684) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 990900775847247928) (lf 128108608413863) (lf 128108608413863)) (lf 3359103)) (node (node (lf 6375612431) (lf 1080976068271833164) (lf 6375612431) (lf 6375612431)) (node (lf 52232104534087) (lf 7674638246268285353998) (lf 52232104534087) (lf 52232104534087)) (lf 7584211023) (lf 1080962875541815348)) (node (node (lf 12550758563) (lf 9372026979807314968678) (lf 12550758563) (lf 12550758563)) (node (lf 103971162662587912732344344) (lf 1044916484390223892) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1900760) (lf 123154228576340)))) (node (node (node (node (lf 1335435) (lf 1144031961552699397) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 1022407285298987028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610245066907) (lf 8117261029244364079126) (lf 122610245066907) (lf 122610245066907)) (lf 3416479)) (node (node (lf 1171471) (lf 837768490630152238) (lf 1171471) (lf 1171471)) (node (lf 105015911211163) (lf 1022438075651555408) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338081) (lf 990879885126238240) (lf 6510338081) (lf 6510338081)) (lf 3473751)) (node (node (lf 1269787) (lf 918836583800078394) (lf 1269787) (lf 1269787)) (node (lf 15638012101) (lf 5534689832924518449166) (lf 15638012101) (lf 15638012101)) (node (lf 8855486620552901755048) (lf 8117459209618201296958) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 1008900883457245228)) (node (node (lf 2617548835) (lf 1080981565829988430) (lf 2617548835) (lf 2617548835)) (node (lf 132506252353681) (lf 8191291195521168441358) (lf 132506252353681) (lf 132506252353681)) (lf 132506789224625) (lf 1026922978682372154))) (node (node (node (lf 188423) (lf 1080987064931844192) (lf 188423) (lf 188423)) (node (lf 1080961228892078224) (lf 1022438071759241238) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6510321741) (lf 936831191234347030) (lf 6510321741) (lf 6510321741)) (lf 3522847)) (node (node (lf 9731956877) (lf 1144026463994478638) (lf 9731956877) (lf 9731956877)) (node (lf 4228341807) (lf 5903624713299868942348) (lf 4228341807) (lf 4228341807)) (node (lf 1013431976714764496) (lf 8191147092427720228900) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3539301)) (node (node (lf 6241394715) (lf 1080966172667183162) (lf 6241394715) (lf 6241394715)) (node (lf 51132458688525) (lf 675618013457858574) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056431) (lf 8560280156475442823248) (lf 2056431) (lf 2056431)) (lf 5637521413)) (node (node (lf 8412490009117514285188) (lf 1035947767908483156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 51132995510293) (lf 720657307998093332) (lf 51132995510293) (lf 51132995510293)) (lf 2056437) (lf 1026932874152804428))) (node (node (node (lf 1253511) (lf 1144046255808168048) (lf 1253511) (lf 1253511)) (node (lf 33538930286629) (lf 1130524463487221792) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510338139) (lf 7969714100451206758426) (lf 6510338139) (lf 6510338139)) (lf 3473717)) (node (node (lf 12013723795) (lf 1144039658134208558) (lf 12013723795) (lf 12013723795)) (node (lf 13624729795) (lf 8191048000041778364428) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644005) (lf 972874282441343024) (lf 134705812644005) (lf 134705812644005)) (lf 3424627)) (node (node (lf 6241624077) (lf 9371972912422530613306) (lf 6241624077) (lf 6241624077)) (node (lf 121509793800333) (lf 720654009731645454) (lf 121509793800333) (lf 121509793800333)) (lf 7315693613) (lf 918833288956182580)) (node (node (lf 11879653543) (lf 9372026971011221946454) (lf 11879653543) (lf 11879653543)) (node (lf 122610110881991) (lf 8191147083631627206676) (lf 122610110881991) (lf 122610110881991)) (lf 7852433461) (lf 125353251864654))) (node (node (node (lf 10403029131) (lf 8855355984270085161004) (lf 10403029131) (lf 10403029131)) (node (lf 12752142502) (lf 124809334456376) (lf 12752142502) (lf 12752142502)) (node (lf 8523604047) (lf 8117450182627737239578) (lf 8523604047) (lf 8523604047)) (lf 3260743)) (node (node (lf 963853893275631750) (lf 981883680853753908) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 963880284776317062) (lf 76969840934924) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1071983720075411622) (lf 990896377800671292) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473791)) (node (node (lf 6375563287) (lf 8412679180088710447180) (lf 6375563287) (lf 6375563287)) (node (lf 100949364644900102929432590) (lf 891790796243042318) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7449927727) (lf 918836587491065914)) (node (node (lf 26941055082509) (lf 124803965485068) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564384969) (lf 7674728321559367811092) (lf 14564384969) (lf 14564384969)) (lf 893021) (lf 125353386082388)))) (node (node (node (node (lf 1597603) (lf 1026940570868416602) (lf 1597603) (lf 1597603)) (node (lf 91277957880799342247591950) (lf 1022424877485293588) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 9224362949183415074970) (lf 7010483406417541988374) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227913)) (node (node (lf 9664848006) (lf 918836583665713198) (lf 9664848006) (lf 9664848006)) (node (lf 9224227823600260169882) (lf 1022439175968505948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288929) (lf 8191210140623480274976) (lf 6510288929) (lf 6510288929)) (lf 3359067)) (node (node (lf 6107389979) (lf 8265060181606887161914) (lf 6107389979) (lf 6107389979)) (node (lf 1663051) (lf 666610814203101198) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 7674737355146901635140) (lf 892971) (lf 892971)) (lf 1026915282100977708)) (node (node (lf 1351717) (lf 1144034160575987790) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 675621311992741908) (lf 1728595) (lf 1728595)) (lf 1085498367650955440) (lf 1080966174210916410))) (node (node (node (lf 1237127) (lf 1035953267547095140) (lf 1237127) (lf 1237127)) (node (lf 3557187603) (lf 124804905009178) (lf 3557187603) (lf 3557187603)) (node (lf 761941) (lf 8191210135125922136086) (lf 761941) (lf 761941)) (lf 3440941)) (node (node (lf 10805715085) (lf 123151745450030) (lf 10805715085) (lf 10805715085)) (node (lf 1564859) (lf 7010429357724455305228) (lf 1564859) (lf 1564859)) (node (lf 1013430876934635680) (lf 999889283538452516) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3457383)) (node (node (lf 4093861901) (lf 9371909862027747311674) (lf 4093861901) (lf 4093861901)) (node (lf 51132458639373) (lf 8117243010447808053262) (lf 51132458639373) (lf 51132458639373)) (lf 1859755) (lf 117656804573230)) (node (node (lf 10846892702916925472774) (lf 1035951066443415636) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 102762974708232082422267924) (lf 7969714097152671875092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2056403) (lf 1080976069815566412))) (node (node (node (lf 1253509) (lf 6862999537914772619308) (lf 1253509) (lf 1253509)) (node (lf 93091568025198314593337364) (lf 124805576097828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825498701903) (lf 792718200839471130) (lf 69825498701903) (lf 69825498701903)) (lf 3277113)) (node (node (lf 1220629) (lf 837768491972378676) (lf 1220629) (lf 1220629)) (node (lf 55531042054213) (lf 7674566187574735667212) (lf 55531042054213) (lf 55531042054213)) (node (lf 8707908163813707907236) (lf 7674737344151785357360) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3219847)) (node (node (lf 2214813719) (lf 112155823816780) (lf 2214813719) (lf 2214813719)) (node (lf 8117504253868195217548) (lf 8117288046444081840142) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175177957) (lf 963869285229969460)) (node (node (lf 15637815465) (lf 8486529214475047567450) (lf 15637815465) (lf 15637815465)) (node (lf 122609976533143) (lf 972858889278521364) (lf 122609976533143) (lf 122609976533143)) (lf 8523800679) (lf 131950321729614))) (node (node (node (lf 11476787339) (lf 1026915279752036396) (lf 11476787339) (lf 11476787339)) (node (lf 104465551376534) (lf 138002668585020) (lf 104465551376534) (lf 104465551376534)) (node (lf 140202699612375) (lf 8191291202118238208026) (lf 140202699612375) (lf 140202699612375)) (lf 3490125)) (node (node (lf 3825410069) (lf 1144013269855010868) (lf 3825410069) (lf 3825410069)) (node (lf 1035945575395639430) (lf 972854491232043020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257893) (lf 999906875724562492) (lf 15638257893) (lf 15638257893)) (lf 119855827861509)) (node (node (lf 4228046863) (lf 9371927886321861476428) (lf 4228046863) (lf 4228046863)) (node (lf 62127843434573) (lf 999877188910546958) (lf 62127843434573) (lf 62127843434573)) (lf 16175194343) (lf 102263641718842)) (node (node (lf 90673421184014633310388236) (lf 1022399588314824718) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1008925627905540248) (lf 8117504222524730900500) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2089087) (lf 131950321729620))))))
set_option maxRecDepth 524288 in
private def p19675 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140428a84f9101e16dc2c3822f1bba03e42f583eb07f204341fe8111090211542f9844714e617ec53c4481899e17042db8269037511562f985c10b6e09ac22a8a35144a2994065802704b60734143865b0dbe189c072843f14b511562f985f1094202cc22a8a3102d612145334455899e130c2f985f108aa0c04182848104b624044888905121a0e942b984670d2d12065108a2305a60baa22ac1cd00520e1c34386d90cba187c143805103461c62222c6b10db61b9a04ec7f712160e5c50e85370b3a1404267880f0be617c42a085b7046a37742f583f907fa0bf42408455103e2a6c1b58a0f013a006403a82eb06c211144bf4a61905e17aa52dc447153129461fe8070903f17cc2f8881e943b010401f85c104f527a61e587cc872f16dc407890b072e17aa4d0c3210685207e24084551529116e1528868872f17cc22d80c7072e02f41c98445134225fc40f8a0b02de295a4d0c5f30be2121a4bfcaa1103f25fc212c425103d116e2cb851508b525fe2f9897f12fb26cc21d897c92ff17cc2f884370c2225fa4cac2df1b29207e216842912d1116e2e0845b007e010413d445b903e01c222ac5f108b611464ca845108a611544cc4995932a269423289d0932b119c235899288b717cc2f8845b13ba1aae4cd84711391116e2f985f108b6273422c899e88b7116c22f89908c9f1aac327498187fa1b5e1cb80708b6b1b6c36b85b48ca71b9432946978bc60f3c34b84e6905f044c0628070903b0aa415287088fef16dc3fb850b0bd1203e29b85b70a26166418c85e6901b031c03847f7930220bc2db85e90a2a144c2f5881d0be617c411a8de3109218446f283f30fee10a454184a3150a119c407880d00e120764c0882f0a6e167440e8189059d260641785b70bd2145428982ab0a6e17d43cb87951bc201c42ce80c7059d20be485850b105d242e2db85e8905f14dc417859d0b6e17ac1fe8113022208bc2f885c10b6e09a4485805f00d617d40dd8981054a0abc435490b9226184448549818b8216dc1348a7314a2287453f8a610942096c485494b8b2e0b3a417c5b70bd217ac2cb881f82260b3a40ec5b70bd2144c28a85eb0be617c42cb881d018e0e5c1c982cd103e278c4f48425088a295a40fc611105d20762f985f1109220743088de507e612d4254894b14b5207640f881d00e1252e233846b132920be15a85f30bea252c416882f13b201c41c989a1130211ac1928559085a047c6ba4de5905a20bc0384de3903e20746ee47f78fee1fd46ee4de18f2e1e546ee462180a2188434e4ddf9bbe187a1c4c3890d371a6c6efc6d90d0d2126423884900e104ae2f985f5025304ac00a81289bbb08d4119807085b30e9c16c82f69bb719b433886a88d2b17c42c186088d031b6c34a43738ade0dfc294868106e51a1635686849bb303240384dd78ce219b26eac6d30d7d374e22085fc9b4714a46d186689ba335a43704da5898a36926e7c0bb0135373629e85c3083d372e17884e69b9317d412482bf053d371e18b80709b6717d415f8249053535062fa86c9053a350412782511b6534fe31080508d9317d42a281ef03e234fa355c6d90cb91a0636486e50d01198635586609b8b0e8c214811b080d187630e863c9b8707ac6cfc5f5057e367a6e0c6cb0a5136fe2c086069b6317d42e3824f04a236c421046e38bea106c2e3829e8c2f185c371469f8de21a7a6dec0691b7701b40ca44eb898a13aa6dcc4c9099a0712363c69f0d8e10142d785289b6f187436385288d4f17f429486e10de21b1a30dc61b0d4d36d637286a09b670cbc6d8c32d0041359e6b386a09b5f00740934dad89961334010467d8da619f26d5c4c70ace35fa6cccd990ddd1af636d86bc9b5314ec29582109b4f14ec29b82989b4b0bc427546978d7e1b4c34b4da38da61b2a6d0c3a1079d0d161a2869f0de219e26cfc2490531367611282c89b371a7c6ccc6f10dc11936369864c9b2f219430788669b2b0a14028865f0c431b3c3104d9385a60be2137c03103aa06640dc426584ca16f41374d91874e106a6c7c0d301a217226c6c2430531362e12082789b1300bc2ed80ee9b0f12b42ce4d85833206dc0da85dd04d1360e0cc81b69b0301040f481c483e70a5c0ce81f29a7734ec17e830b061a0d726bfc5f503d6151a073c0cf01cd35f619485469af7010c18880709af3023c04885690421023e016808e9aef0e2c03846658cca1b943194d759ae21024146869f0b4e35ce30e86e10bf935c6331866b0c3a186c37086a7080e10242d2851d0bf935be15b8099030d10f60d182ad0879354618d80708dab173c2f083a10a37146c2fe86e10c3a198c36a828b0a4a16d228dc51b0a3e16d414586d70db6199a30cc0cd01d910f621e82e10ba6022c26184d50d62186431f867b1aa2149c1a34d6d80ca0ffa6b5c3a70be6108419682f89ad31bc43314d678c2e1bca69ecd3d084135462ae8d509a9b130c2ea85571a99359607183bc9ac7131c26d4d618be60ca420f4d5f864214a26aec2bb0232356e15381e5051d356615681a301c62f2a6abc11f052535563798d538dca19926a8c08b0405353e11d828a9a9b068c26a4d4b823e079c20385b3052535261d184290809351e169830b0bb20baa6a2c11f051d350e37886ee9a83107c2e3829c9a7f107c69ec3ad075e008269dc2d705fd) (ReplayFast.packedGroup 6 0xa3fbc0b5060211523dac41102510eae29f81f103de17241d4c3a9075600823c7c78f1926127464a478f8942127c68340878a7e14f40438dac8f0715cc274477d8b72179a3bbc5d90a16179a3a9c557034607f22bbc5770e57177c301471981ea09ea377c3e30d9716ec2f546b3897e1a9e1fd8a508cdb04c40a28ad48cc704342f5465d87f20f9213fc397003603540e2827e8ca32c845f9836b17e119066008b2b06d62ff21cbc03f008209fa1b7cb53165604e4559421398b230940b98b5e83c30034007812680a700bc0188265013a283c01980cb072e0dbc26d80530e521da43a987710986154c2e681e70af612040f0870904261b8437886631ab9084e01980cb0ed217342a98a1c83c300b4018822f042614ec2ce838f0eb21d5c22083210d4d014e04e836f09b6283c1cb80330196014c0f087450f2a211c15c865083c30274507839706de014c0d184db03c21cac3a882bb144507860d1855b013a136c1cb81e30c82078411d82b90cba36740fe465d8986174431f86450db619c435886550dda1fda320c1a3072e288a029c4db005a00c403080530e0e1d441178213103e14ec6c082cd0b3a09dc2de85eb096a18443a14053941e014c15b84db03c30af43d0405389b6283c32e805303c10dbe04e8a0f06de0e5e01680310c8e20743a982af0e150dbe507803301960dbc2ad83970ed21d4c2e682c30ee2357433186f10dc228721cbc2b50066032c16183970c821d143ca8651920a198c37886e11059190615a81a30c821cac11d81e50516198c37886510e7119060d184c30066032c15a82c3072e17442ad857b03c619b437785fd0dd21b8436986f10d661904365866309a613540fe82030a52241427c83350eee0e3c11285a08ddf078c0d184c30ba2156c211890d0dde08ec48286630de21abc31e865109aa080c19f87aa8ddf1ddc21d87828cdb068c01980cb056a0b0c1cb86110f1e1c6411d86630de219443f7461d8c3a198a1cbc84703461fea1b7c2b5141e00cc065802d006221441cb87290ed21c243a985530b9a08bc0f382130a76167430881190eca0a3c1c786630eae1bc41b743978bfe0ad450781e1056a014a0f0c03301961c1c385871d120a198c37886e11429014e2e88a0f0066032c016803100c208bc1cb8213103e078429d853f0a8a36042ce80530e8a1cac2a9861104760a2c3a18663071e1bc4398836f8dc2374a029c033019615ec0298795107e24142ef866d0ce21bec3eb84770c05014e2bd84c30aa6014c3cc89050c2219a441986d3071e1b2c3dd8d5f0fb5014e2a9857b000e001409284f90ba2017c029800b00c6177c1b7827b01ee1afc2e487b50bca0e3c17c83e1089e180c51286f30c2e17f235fc5bb07aa17aa1b7c5df0aa6130c2bd85d10b8e1ed41c78a250bfa1ba437086d30de21afc36586630dde139c29489050c060dbc3be4a25887e11043d547b58ba21ed437086f10cc6184438c47b5805a00cc2fe842306ca107c21884410f69214642882c30ee1214615a82c30cbb00cc06588470e4e08bc1cb881f09f219744284a0f80a6018400480630016283a511c031197520b63fa855b0ba217f43088423087620b448687b6943b1d742fe8481084610ec48687568ca317342a984c30d5e194437084d504c20edc2fe4a158e2a17342a985fd0a36108c21d890d0e1d24062648900941f092415f84f304f236e40e285010afe17bc27883db05ed27ee369864092ff16f42f4490d805a00cc1c7836692170c946a4490583ce353a480c50101c9207e280857f0b35203e16284da8ff7154c26185d10ea21e840f3823b0516198c37886af0ca21b843fbc4d504c217f41db88028fdb0e9423384068d071b4c34147198e3208ec3c747198f1e1d0c38bc1e705151b7e3638adb0272313a363c131028a2b4232ec5530986174401680330f4219743a881e704760a2c18f86630de21abc37084d10bfa108c19983650f8519763d0875103ce08ec14585771b45150e2ed85428cb712d40ca46578d661b4c32b4647845e08622e0c53b0b39150e0178031048209aa29bc6f10c8d13ce15f827689b716043044397805a00c42cd853b042503962bf84f28197131c2ec850b09b5027604e802d006200cc48584f90fee150c2a080e50b2e084c065838f06ca108c2f8851b0aa600bc01885c10b6e09ac32d40cb8a0217cc2f885f50a6e155427c84c30be617c42fa85cd01960e5a32dc5cd098617c424082af034617f422284d28c4f1b4c359453789861f0c3dd87770e1e1ed42b981e50aa6173415487a5072e11ac19284291ae61b1a072c09d005a00cc485850109f21fdc26185f30be2150429b85f50b3a0d842a985cd045e03941cb451b8e4e184438b44818ee218443b243978f061c543d588030ff61fb415481e50ae60c8c21686a681cb173401780310be617c42e085f50b6e032c3e187bb0eee1c3c3da87310bbe0aa421483a30572146c11d826b0ead032e2e68553005e00b40188033098617042db82e1087613444fd8a2114c61ac436d86e70bfa07ec12e826d0e11027648585150fee203c2f985370b6e0e5c2ce8a1d14c202741178ddd01f217ac526810d07fa04445178a150902009c0658a4b039a096c143865b0dbe189c072843f088e295a30fc57309cd11561c38ddf00a1027604e87f712160e5c50e85370b3a)) (q (ReplayFast.packedGroup 6 0x399c2f783fb07fa16866ee859f8b4214ac2cf4e67895217ba732c561071e1662368c4c50da1398e08580f69cc3171c20784170d920a7a306c47f0c1936c6210832f1b6134ee1d383e087a334ec1e84e5f8a0217a272ec1c504ed396e23c8a789cb311ec3034e5783ba06ea72ac31705d9394e12085c89ca311e41f04e4f8486099a726c1b30ace08426e0c5671b810eae2fa83aa9c93392408680f707aa09cc1d44e4b8a2a014c0384e4981ae03641d4465b818e196a1d4c5e50b9103ce00d801501e60ea2723c0d901ae1722722c52b0a720d821b3c4f70a2d0d6e1b3853106bd0d3e1ad834f0a8d390e12781ef0539390608780e89c7f12bc2ce4e3d862213bc17c4e3b8b06183271cc52b0a720d8a1aac24104ed0d2e1a583550a8d38de1a880c30032024271ac0db0b91066e0cd81b884c7077400d8d8f04c6135e26b81b89c67033c0744e3189b20baa717c077012138b62cb82cc9c5701d405b809a9c53171413d4e2783b606e26e3c0331b8d2886013802b14410f8e1d383e287530ea41f14e25856e079c6b78665051d37f62fa8dfc9c4704444864e218dea384a11ec11307fe01a40ca41a1847a06841304e1f84a20a72705ce0b082236ca342c3ed0d0938761d083bc9c3702fc04a4e198172027a70bc077024d385603e81269c17382c2234e13857a38462bd86029c1f06f42794e0d82e62d62705c4a71be5373e2e78dce9c130acc595c5cf16550a6e12482c50535381e06a80f684ff09fc0e28017024d38160f18db89c070b143044e0183ce35126ffc08b02b937f612485c89bf7068c2ea84d29bf318444e04df7854a24126fac24104d137ce15f82ca8497092c0e24d57856e079c6ab4df18a3e0a426f7c51f0bf937b612082669bd7047c1484de9858a182429d8de784920a626f1c11b1bc30e8c20343ab84860eac50a4bf38bba2fca6dfc3f31b991a4e2e8855b1b7d1a2e34586929a7b174469e4ddf8556374e6b886a09b9f15642fe4dcd8bb617aa6e5c243053937060d984dc9b7f0abc2fe47f78afa1fda6dcc0990afa08826d3c5450429368e1d283a3135d367619280990afa0dd26c9c0bf06c1364615882ab11cd3636033806b032921962de8da70c11193e15882b310c908a632782289b0b04641464d83836635e62b384e29abf0b046af4d738aca0baa6b5c23b05210ee61d083b89acb07ac14c4d5f83d628526aec079011d29e61948a789a9f10bc20446878b06181a338c6710d0d352e17784f69a93046454a4d479bb61a8269ec2b10bf934ee30b869285cf15941738d629a0f0c742f54685874235921e9c325074a1aec3608db50d0a1a64206837902e60f4a65dc23b05192ff603e80a0946315545184bf38366099a5f8cd9b0bf92cae2ad85fc84d3176c1344a2f80fa28ba37bc07d01351a0606a8124879f178c37b86f51baa1a0430f83cf09f20fac2f74a9b84760a4a54cc4d107721a4435a4a9583ce0aac2fe8dd1051d2a1605e809e94e70c945398d4895071a0c3524a7f874a10b4191840494f3110c20c4a738d4a1a0c1ba4a67839e3652532c1df0a2d298e1d18a5b864a1012528c22d045601c2526c68d0d45292e23c83a7083128d60ef85d90a2d28c617084d09303154c2fe481f818a0652407c0bb013d1fde0f186c48f0700ec3fb437386420dca378c2b71a951b960f2881e84ff093413f4697898a1a5a36ec39513011b6e2f98d3c8db300c46c246d3805a35e2368c5e31b951b3e0218d3a8d9b010c6b546c7898a1e0a35cc5f1101d19b60a4866c8d5b051c363461f898a187a323c5630c8d13ce12484f281df00b407744d189861342273c4c509cd069601481a485c700ac17142e580560b920dfc039037d0bce01d82f289d31314274462b8dca18aa345c6e50d1519de37886b88ce71b3c339463b8d9e18ea31cc6cf0c7119d636786768ce31b6433a46598ce21962322c6710c8918de33886368c6319c431846998d5a1a62348c6ad0d2119fe356867e8c6b1ab431a462f8d5a18ba362c6d31b811ac636986d08cab1b6c32a468d8db61a32337c6db0d61189633786c480071b7400145298d9a14a2028c62500a1188e31180508d4311bc15d811f051a16cc14785270b5a148c30186f30dca1a8420644d38986134a26ac4c309a910f62ae843c89b717c426d4a2f807a373a072c4c901c90b6602182d8944b17c46df4a238086364a50ec5f31b2128562fa8d8c941f07546c141f3810607ca073c02f01cd071602081c485f7010c17d42ff80860bfa17cc04305f10bde02182f685fb010c17e460b8be2182a304c5f10c11181e2f886068c1b17c430641b7806206da20ec5f30839106e2f9841a853f17d414f44218be6108220cc5f30831107e2f9841e812700b40494091805a0242076c02f01d903a601780e8814300f405044f7899213da30cc02f0c3103de01f80f6813f00f404f409b807a026a04ac02d012903ae01780ea921b00bc07744dd898e1372270c4c709c113d626484f489e3132427841b5806206d20ddc031037506e601881b885d300cc17442eb80660baa176c03305d90a662fa8298853717d414d429d8bea0a7226fc4c709bd138e26384e28197157c06548518be6373241fc0411b7120ce0198d46903f0aa440f482d88d2207e08f8d711a891fee16081288c2b10fc2fe4577857a11d42bb40038c2a) (q (ReplayFast.packedGroup 6 0x15d417883d309d53b9e0f88db1053d358e2718d630369024e03b80929dcb08bc2b1859c80ff2ff4050807f05393b8e112859e89a7154c2e684d2875b0eb419684189aef0e446bb421183d6084276dc1e30ea5379e0f58de68c6b15ec23b80990c6a180a72dc3a71cb5389e2b48e771c4e085276bc0170036049a75ec52b0c110ab604582ad15cd1b5e1ca86d69a971a0c3268571013236e4111858d037a352c1bb4ebb84760a8c6c24e4b8a26392a171c30705c5000601d800087a711b41e943738a9e0dca1dcc5cf07713a962968ea481e7017c07946d983aa1b621f0c03f07c139f61968ed6969f07745a744d783ba135a084c1091d7928fe2968a3e8da315d43684e09887e3822363c5df0d8d187e2ef861e81df043c0774e31821e38ca185c30b1cf9360e18a8e8c8bbb17746c1409d8a5e0272511c30b1445283e0188a0e9b3b0b146f3450d88da3672173c50d05cd36ee2a689c10aa62dec4de4d7f9ace180a6a8c24117e52dee2858b778bb217a237bc0c3012913762ec84dc817b02f437b4b7587e60f9a5a7c4d903712c9e074890d002a3aec0d6808e964703047694b21818e065258bc1130329196e089865a9333161c1cc480d836e007c71847ef82de2cda31bc1df1aa117ee04280830a8d0fbe06481df0b2e08da1f0c10b10190b8e1f782e2877310ec1dc434186420d021afc3e70d7e0f8216cc30d05f10a6614c899908da273214cc47308d2267a110c5710441061e2118431087210fc4d989690652034c14c89c3117e0af40c3898b05b22ff404c8b2102aa2dd20c3c29912d20ca40c489c3057a108c4c582d908ee026408b81870c6618dc6a986fb1c2616b42fd828d057e24ca16cc41d083e0e9c244429992d20ca421182d9083e22fc211898b06523b6476d823d135a034c6de809917fa0d7c14c8b1707962c8c161869505f90a66211832901a63b6411e8edb1dc6113c4c58bfd06be026408b87ef0fe206240a981551c4a24cc09181211b5a0a6473985610b0235fc0478aa885330b044c58099135a1fbc3f88dbb15522cdc14c80bf0796008476782d316ed0d7e04c8b2702aa2dea16cc42312d23b8c4c583291db208f406987f1075a105c1af806505b23b9445f809f01322c9c09e8b4e85b3108c4b483290fe20eb41af80651b7a3b8c16c84171316034c45f8099013e2d2c09e8b229dcb108c19487f1075a0d7c0328ee3082e262c76c8edb135a034c1e588bf013e026458b813d165d3b8e1948ed91db608f44d687f11b7a107420c83ad06be22fc03286f713160b64239809916822e6e5cd83cb17212c8615e809916413b8612182689dbf14042f74ecf9d9e0d72432c2c110c90d7e6de8d8d032a25f4063835e9db7042c76d80f7075e10621afc35f1ae735cc1b14edd84920afc13c46358c6a061a76dc10b01b2381c20f4ed9874e11fc20c46358c6a1be2069c10f01d238cc069841e9daf006400e83ad024a107a76ac5bd04f13b4e03b808e9b77031c6dd839a9da310fc4d94969888210fc4b44d2d973634cc1b58d2c9d9f15a4047835a8bcf16ec2f34d3f9a7e1a741f84ecd80de01ac1ff4e3581ba38d2103c2070a8d3b2e01583051a7d3b2618780709d3b030c74e428784b60a1a339c0150135086618e82e4841f083c299821885cb044c4be404f8822111a026c04f009a0b921f7c67307dd3b1e18882f89d8b0c5c1754ec3817e0242179c30105e53b0672380f69d7f01d405b80909d7b033407b4d6d819e35b275dc007001e01c275cc005001a01c275bcd8f01d13ad67238eaa9d6703ac6c48d8e80f301e403d85469c630c5c7184e7b83aa39ea118c56304613ac60868e0692fb00b405f8070884b10944be8437886610dc4b34eaf887e10c422089669d5b129c0ca4eab821a0f6407b40d987ba036407b4d6d822203a233ac0691ad9000633a8d3f00020bca754c56106c935460648d5093ef071400b809a8d5b1ab455a8135157927ce4fb814b026a27ca753c211042e03040484ea58a7e131c2668a3f0122019c06081b904213a8e03e8dac947f14fc51f4a5d807e01047144a1b94362974538825d143128fe10b8ea3042927de51f813313ed3a8e26384cd1c4d3a8618a82ea9d3f042406680e894373a7c50d8257142d3a7e12c825b14bd3a761a9809094233a740a3813514213a7650d8131147d27c64f889f7028a286a4f8c14713e13a6e0068055012127c60a589f09d170c3c74549a7934e258c170898c9d33043c4864e97851a056c74ac62f0cd53a4e06780ec9d23131c2668e8f83ba06e254cc55505c22a62118c2310b393a3626384cb05d53a2e26484cb07ae0bea742c02f1d093a2618982ea953b1bcc6a9828c94df29bc4fe8145144d29be0a4814d13e1264e54e858d14dd1aae23b899288a317fc22886aa9d0f075c0e2478386d61e0a742c0cf00ee36b2741c06d00d6145a740c6a91bae0a3273fc0c9073537062ee8dc08c4318841f74e7d85a60baa172c3ef05ca19ce339869c9cf706640da4e798182023a14cc24f03de0a626b1c4e303ba358a5e5cc5d15ce04e45e54e778ad2085a73ac11101cd32fe5818cbf03ee336a6c9c0c71b2539ce2b08393017e0d8a738c0b90ded39be1948443083936c62e38db083e315140f781f10db539b625e8191032639ac28985ee9cd701c428a85ee9cd315fc28085989ccf) (ReplayFast.packedGroup 6 0x299400d806d01ed1e661a089590c1e256c309894d072a1764217c2c30bd6128c305434186822dec4a943419e7e256c6f18f3f12b618444a6839508461e643cd886d0682129c2518e671b9a13e4472842f0cde1b9c3498f74885f18444a68395084624d4518892108862514531892a86833cfc4ad8611129a154c1ca8423126a1e643cd88ab1cda17bc1c7834109f22484217867a915718444a683950f321e6c455486d9e7e256c308894d0aa60e5421187990f361a9433e834110da39b4455c4b107f60ff46ee82ce90db0e5435286271e7e256c308894d0f321e6c25384a31cce0b3c6e684f9045e23946fd886c872b0e544a686110c26256c79f8958885f19bc5184395926a10fc6e288e51b7e24ec1ca89590c1e3dec4ad88ab125602642398bb508f62e74542842e976b24ac4558099126a10fc4a28129023629cc5a8858d101e2ed2217cb9d1c3212ea1cacdc511ca36fc49d87990f3639e4512895b08ea0e5425d8e6d0322064c35383fb0a2a16821cac935087e0e3c1ca89211eee10bc6928e7d05d139e67b98dc511ca36fc49d87990f36399c27c850b12a63c6c73c84a91b993c6e49a85610ac624844368a31088a382273cc9351cf21abc3378d430dce3824436822f1dca0b242c0892b056a38144ad4e79926a173c2688a3105b624841ad835d0a720cac73c4dc5926a10fc3cc879b1b8a3c6c4ac8f731a7a1ba433e83411e6e3df21a0c93506f60e3c49589211eee0d027bec4bb1cda06440c983fb1c96168279bc935087e3c6c4ac8f731a7a1b846a18f3f12b6113c79b84791276178470988aa9ee715642ad8553124221b44a98f71871e08bc285859e9e6f24d40718253087e2514094811b1e5a2ebc30d8e230dd61ddc69e855312a53c6e49a80e304a610fc2a6860f1a7a256c370869f12563c6c4a28f371cb211ec49d853908e610747498c069b8b24d421f852b0a9234f4370869f1ee62564307895b1ee2181c4a2844f1b893dce49a85610abe158c4908f7312a5378e23b892a861f115c6f142fb861e0bea7bdc57111553d1e1178f469ef30b0c7a8442f928a04a4217811b19093dde16d82e10196254a7bac50310d93dce21e886c81cf043c0734a5b874a119452d4f6d8ac23db277bc1451ded15762f9855c81e7015c0794e058bc238121f1c47907c528c62e98a309bf7155c6fd4f718a56396279bcf370a72292a7b7c4730d2d39961c7836306b638e41938ec51cc93db61c7859c9cf316747728e789ed701b403283989ed311f45124f258ab23c92702c57908e2180a6a4caf7191e04cc632461d871e167a281c22f059d0bd6281857f05ea13c22a8c2271c090a9e21f8d488517079c153808b044e0a2c30e85509ecf079c7b045dd83c6089c0ff4357836617741ab820e9ecb35a475d425f81c60a8c12f4f638ac6166a7b0c28b1ebf37442fe4b4f83d22d3a7a2c4291c12046c7a286e084ab09542da4f5d80ca08da7adc01b02493d661d38421143a0ca42264f5788de101a7aac10f03293cee0cc8f3a9ea7283c13d4ee385863ce2761c0771d852a7611d82608db30afc36c4657834637ec32b8260869315e408c82bb08ee2a74301420181160b842ab86270cfa27ec5188349040213e474ac37b1dc5057674a815c8bf717ec0924405877a29342024ed99ad21aba306c60d0a723b627a7c57d064236da6a2c11f085235143358dd70c361bb47a74f21864a3c827a8c4830c153d3e2fe851d1dd53d3629d82149e97038c373868d07793d260b8815a9e8f158c10a46d99b8609246c582771d3e1b627a2c69f1bc1380608f8d711c0137ae6b48dea9e8703147a0c1d7046d3cfe16184da9c030adc7004d5b9ba2356a79ec13117d109b6018802f04d93cee0ea81c48d5711d4355499b9e7611dc237899a9e77277423689a49b5b048c0908dac9e7311fc3054e258232389279bc47f0c0d32765c28c3d02ce32726bec5fb1af93cd60a88acc85db0c541764f33806600c42714f31898a15d419286c49e030d8c78083649e5f14f42e4440b823a102a292c5cf074214921f1c3f307c53cb62148de09dd710a47754f2b81ee09e26b1c5d91ac53ca609c8ae29e4f0b841a04d3f860e34fa2f6c5bd0bd93c9619086c49e4705cc5ce4f218afa1b1278fc041008613da78ec4291e3711b45314f19804e00ac1e04f17823e0d62292c4c50a493c561bf83409bdb176c6f64f1381be0ef2788c3b519591b6636c82649e1f0e9c2e44d3b88f234ea1fac3f502293c3603b812c9e170bac1ad4f09802a03a2783c63102b514962f185b485271a8c35485b51bae149414943d385e20f4c3684f058a62151410b4f03803200740924f0187160baa77fc5dd1b820c5c1744d7d9c6a04ba2aec5611af90806045855d04013bf619083469df72fac5808145192d3be65ab8c1d0302326277bc15102a6325a3f7cef70fde30ea77bc16b02ce2dfa6e5c13b189936c60f58dca86b30e8c2368325081907c60f88db105390d361a683590a8d01e603c80909deb396c0934ea79d4e01dc10b4c8d818202525eac52b0a720d725d3cbd5174e05246464daf803236ba779c01d01d932365d3813d18952ed6215811b18c12e9e5d3813717692f566468bd502623182778c0c31da53bbe08680f69ddb38d40934eeb8746102a371c6e30a8a1072774c0e3122915462a8820089d7)))) (q (q (ReplayFast.packedGroup 6 0x80a396c0c10d473ae404744f18aa61112140ca2b1402059c51d40ef81de0a0427885c506ce0b1c13b44f18502297407785350a5a16742cd80c70d46042c72544c1892e266a1b3c4c9099a0d9a1d5c1d903890d9e11981c4850313c407785c50b72099c16783ab045e0a041b388668503171416783ab0a7e367c2dc84f104ce0d9c2dc84f10b8a099c26080ef098e244c3b988e9113a156c2e682a9150e297c5278a710b2e07340818a7d050202cc32f8ecb1ab63b642684409864a1022278c4f101de16e42f4803114ba14d4263852d099a16e428985151e4208c42ce80710cc60eaa278c03114ba03bc2dc84f709e2031c08983bd0bd113de2dc85ea89e303bc2dc894b0bd113062dc84f90bd10eae26484cd1d0e38a21b3c6191435095618e836681df1de439684f10d4603bc26384c90b7217ac27b831d09e6145c53281dd0b7217ac2a685c51d3e09ac12a8a1914d20eac2c683f314ea3ac42578a3d027a29da12ac5c50b723a7c13585eb0b9a1dfc26084c906822544474893907e60ac421f80e3127e17f450b85e307420954373477f8b8a16e474f826b0b9a286c47f82a711391de630980ee8e5b131c27880ef0a9a13dc4e284f30b9e255c15388d68d4718ac714465786c2112a315c1d9107d01a626384c900d2019c28b40ef89e203bc26484c70b720b3c2eac5eb063a29922abc0d51d4513de26384c90b72076427b42a1863a145a077c4c70a7e171426485b91b3e257427882a101de099c0d684f79a0e145a077ce91122a28fc0778a1a854313e426389ed099a225479085571bda24542ea8a1b04760a8406f865689e316e42f4446586320e6a22fc2c51efd114e77489c68757114c4e1426d8bb609b41d544598c56056a229c0e31221070e00f81c305f10ef6289851500e104b6229879107e604b2097cd35173a0dac697412d88b21e3427b812f0efe11643c6878b14b61a8c34683a508ca01041f587850b9e0ef409682f106821a1c48089630f4504b62298791025e010c007800d1a5e12c4652812d026231ea22cc78b08be00f4021812f08a61e4422c877f08861e1454c84f106820bc46978b8f06da349a22fc45908a61e441c7879f025e183c70e87a288b311643cf877908a61e4409780550086016c30787a30c020fcc1a0878b0efe0e64178837f08e634a222cc77908a61e4409780430082004c02d877f144a1e8c1f989010f0a0ba43c58341019611c4178879705c23482229cb990efe114c246812f00aa00f402d8a250f3e0e6c1c08b9701321cb2229c45308be1e343d1848d025e0154021805b0c0228941a0879f0efe0e6c1c08abf0f1611641788d28957f0e9c479412f957e3cfc0978791173318443d14abf825e1e44309879e825f04bc54cc43f0f09258e307879e8c03160c78f44f788521e12097c77f0952128c27b84ab0086003c006803d07d618045c78b9902be2d4409784790f160bc41a084f10f0918060b38ca306d632a227bc043007a00fc6208c4506d62cfa278c78b0086010400983eb074213d427b84f909fe14ac3cb8ec51b8a174c54c877888c31404278408b9f063b242308f851f0e180436c808a91e700fc02183e88fc31f843ef80208117396c23b844f11e6263407189630fbe1f846e182bf10f63b9c0458e9301262afa7c3c46108c611dc4d14f859d923e0c2308dff88ea11dc4cb446188c237f64eb8473135111866fe89eb08c226a26fec85510ae113c72d8987088237f42ed8915056239e44e386eb01c618bc15f8dc31dce225408b8dfe9bfb215442b844f074e0afc6fe8dad1dcd3e0e764895d08ee24b2764c2c3089e182a31ac2bd0c69343e0218ec881b3036420f4cfd99fa2fac1da8d0e9a9f0c8c6a74df19be234f27c0c55b056617f27bfc47d0c153df61928a5b15060de27bdc161170d3dde29186029eeb08ec2e88f609e5f178c6d244218be63cbc2104d6b854604746b5440988da102266cc1e719b13dce34a81c483cb0aa42ad81e50cd61bac218811d0bfa169c1484f378bc211d43014f2183ba06da127c24f03de0a7a727c5db1c9d3c6e5cf8167163d2dce5b98167186536962ba8da49e1f175c07182609c3f03b47498e1e9cf311042ac8d3c9cdb01dc0104e518be63c3a70ec2c30c1533ee1618d8a876f2fa41db8cfa861f10d41874d579e7e2702206c46d023e0c944ad86690d4a355c2d9840c8fef130c3fb4d5b83c604646ad4def856a09da6f1c561071e3716194844306b908060f182009b5315141ae4b9996be12ac5cc41fd88c2267a057c203015e07f2269c1cd09a51fde2ab87f69aff16ec7284d758af6079c15c86030de6354c08c828e87db0fb470e4d5b8552336615b828e840310ec70482010dd125662368958999f33645be821b199d2ed621084a7083d298e22584b684030acc1004a3185760a3a4a9c11f12a5256e0f38f2092b3242c2148bf085270a4c206495388620aac6ba494d8ac636a42ce46398c72197a4a2c4fb0da10f4e2f183d2927703241cc42a7856e0a9a222c43b146211142fe49359aa6185c6f7828e9257382408c8d5a92431a7c6b486f091cb0ca421048ab86f63b92436c2c30d291e6e013802b07851e661618608885f160472c439588ce35fc3f64341872a0d044ac86130c1e25344ad8799058610bc30585bd08fa129c251827704f20b342f781d9038a) (ReplayFast.packedGroup 6 0x17442be800500ba026c01980070f3a08ec15281e71bee3d843348339140a3c92057c37f00a60df441a857d00060ad404c8695015e2134227847d08f6204c41182f1085a3df2057c05d00c6014c19883990006001404d802d001600cc71d82f9015e0cec55983691559001e001800500ba026c160802d00662e0c19d8aaa8007014c0018855000e032a02fc54506c1001e001880300be10ec00387c280bf000c02988550fca038437488030d6219f42a687510ae200c401980070f860dfc793884712c6176439384e1044e13e42c740078006014c42a80e10dd227ec3f2875100e6017c02e802d0066018403185651092001c413832908860d94295856904021c9c1138eda800f130c00188550a9a1d44192895b0fee1e84003872681c3000c039805310aa200c07087a10342370c39341a1887e1a4a070c54d0ba20a9430a40cb8c2620e2039c72900a61dbc2b880030ee20174002800b00c6184c3b2809b0eb20264436876d05f201cc3ae863b0ebe11cc1788b931722162423d8a730ec501ce39480530ede1d6404c800500ba026c03080630a2e258c2b2823700e61d5c1cc837f16dd014e00180e100a6158401980cb03410806001881d055e1c2c7018726834300b4018864700063cfc3938847055a1f0a070cf3f0ee102be3158b8b171a0da45c440738ede089c384405184ba096c57b40038c1e000a003c02d006207ac73b400380061ffc2a180070ab2000c01987390eba15ec06580530fea158c261871503c60abc0d180731a9a02bc34986e913f6014436240af86660cfc3b9852880e70abc2ac86af0d6e19bc6db86450dce080c19b869280a30cd410140238afe1182003c0030ffe014c2b087aa8007150c308800300a6158c01980cb00be0174004806100c6008c21d80510e3a1d143b48de50d261b846b48a2d0f2a09242798007038a0fcc76f405180a6158c01185cf0bfe01cc02882e10876014c2b185490b9e10f438382b10bfa111437386e109f21a346b485e90bde16f41f583f30772001c5168788800f017c00382bf1e5501ce240843d0a35014610087288047014c2b185610066032c38787b680070c7c3708d690dce195437489fb0c4e1d342bd87030b9e008c00480610a861dbc516879d1b861c8c2ad81e3055e210c26181a31bf635343a986c5040602bc0e882df05ba01cc27981c509ca13f4361862500a2038413081a1047e000a421c5430ede28ac18f86e11ad21d34516879d1b861c8c21e8843001200c4019806109e607142ec84ff09c128b615c8df6863f173c2a1876f063e10ec2ac86930bfa1c8c1528dc30f390c7e2a1876f14561ef42618553063e3824391431f8e9a15ec01680331b8615a43ce81e7057237dc1528f750cd2108c362831f06c92076017803104ca2072100c2010e1128ae42185650f791c3e01780310eae35643874a1f8bb617a24b1c0310066258a156c1a30559286e0fc8cb6943305ec0b98c26942f2d840bb8b30940f128c3034a03991209746474a0198a2383460f49ff9d02101a4fccbc11e5231624e4cca11e222f024b1c5d91af1244e55e8bb902662eaa472c10317bd15962b285d91e651e8e11d85d7087615643d148d78bb60904728483f82323d2475d47a3854a3d7c146479f88ea11dc3e6479788de11dc3e847919c7a13bc00f81c48f1702ec7a0478583b20c4427785168efb388c2ed8eb68cbf08146ae463b85863dfa31cc44d11ca111a315c62b1a460dac690462b86e20db468f459b887210c4768455794aa28ec0a18a4e85b30c6c16c44cd948a04c451344cb8b12264a1e0c10b03290b6626384c90b2e2992141c3a10781034e0c08a36819b042c7034087807e035431c407d942629540a989f480eb01d46c180751d1a0c5c3be407580ea2a3c1418a1f00fa033c521814314f501f61418a1f1d3e28cc720807d14a501d61418a1f1d3e021c521807505b2294c2538a9102ee28ca043c2d914a60a0c7188a1e80eb0a0c50f82d914a6043c03a80cd01a610445218195017e02e40438a0702e628ca201c0bf0329034e1418a1f05b2294c066853d01a50b661418a1f1d3e0b621f4c35308990b66519807d8506287c0af8167148601f450340cd85b210c406642fb9e12023a0dfc0fb037e0a1431d865e819b033416cc447151d033621c8ed080eb155c547859b148601d40a089f880eb2a442ab8a8f0b36290c201853d0b8610641418a1f005e14b426484cd099618ac01e80751d7e00841ae80cd14660bec3c282d907d11e1621c89c88c57166c5218a9102f6281a2cdc53d0b86155c20c8283143e166c4fc81e11d09166e2ab8a8f0506287c718814d14a501f601e807c8aaf0a0c50f855714a6166c7188a428b37170c2e285b9022e10842234087821e00bc01f80cd010e02e40ca45579522155c0b28a428aaf0a0c50f802f02d605bc5198a07007e155a141c62b050616e43c28a8f02aa29ea141c28313f202fc6c68195107e166a3c2c4b10bd518e626684cb005a39b2315ca53028e29ea17dc3c50992132c1e483cd151a0bec545428382a229ea0d2c2830c7206922cdc10b1c5106fe0e481be86cf14d429683670c56166a3bfc77f02be05844ff45d5898e13242dc85d50bd11dfe5168173140501f601784cd099601f406780208ef315342a989ec8ba70ac415588e889e3174c27847738c8a)) (q (ReplayFast.packedGroup 6 0xfcc6df80458bde1d6c27c821f09d2383c3c04001808a011c0258049004a00ac21d83470aea1e6c29083eb07e217bc34e84f90002139a170c5ab0bbe178c112880108763c62112c02b1e7e18ec3e588110fd210ec170415982ba00ac01385530b9a135435786b51a861a440ac8225040613841f583f3077e0e7c1d0880514f211ec227854489c3154c2e684d50d6a1a4433786e70a6e080c35786771a860574015802709c20e2c25b844f0a2e396c23d8545087e0a0a2a2c73b102e177c7094517840600ac013843f0a2d14de101802b004e108c22185178bfa0a0c15888051b7e1d82270c4cf02ba13842f78a650a2e07640ee85370e961d0472d873b128a1cca29bc0250052009c6e685eb0b7a09ec30c8ab9178e2f24715821b163513861c784bf0326064427080130dfe0bac6f142258a6e154c2e684d50d5e1a7c33786e7044a1adc32c86450cee350c267815d0e6e15143fe855f0e26370c3c0821f0eb6176c6e68ded0bd20fec0d685168a8b0e3c21887eb1cb61fa42a284b708f615dc4004545871e1bf41fe83fb0a3613e436887c68a6f154c26a866f0dce17342fe82ab1f021e046e18712844b108c22185fd0fd60aac7c08d3d0f021c4c3ad8db103d636fc50a81170fd20b043f6880082b3154c26a866f0dce1ad434885cd02b21ea4211802b004e0a0c3d78dbf1a7a1d520acc55309aa1ad434885cd02b21ecc3d482038852080a0acc72f0aa6135433786e70d6a1a4431785cd0f52056421f8224877b0aac13342258056009c3cd828307d61ebc23c84b882b3009401381890f5210fc70482a702b234f43868775022e36c43aa421f8052009c1528a9c84070e8c78c415d82ba20c430986110ac6212a0aec7d90406212c2a68747043e0574390421f813215bc0f182270abe18f429b8551043e0adc0de84f306810576101884b0c1e213c2b88747044a1514012802702320574133422585620aac3b58d5f0681080e2c782030aca153c3ec85a5044a20f41598721077a3b922bac02500563bf2112c701004a00a428585a10bae1c843a3822503c607fa2b2c58f0afa19ea2a7c58f0c7e19bc26a883d040615d429d854f0ac915d62c787d90c8619fc2d282031dca15922b1cf3f109d080e2c785750bba009401485630e42080c0f187468bbb18fc2bec66f0af9158e21187d90e02158c11785a1107a135435a867f0bae14542d28ee50a7211043dc8363011a000c0c884c28b4b0094015837b071e16922ebc0250056167c30e837b0b4b26843dc45a1845e00bc28581af0b3e11142f7458f8aa6156c2ac883d0e423dc43dc45758aea1ba4313857d89aa2dec41e45758bfa173c3fc4571887e1fe226ac0290056173426a456585661c822afc025005217722a7c22f1c9a0ac43b543bd805200ac2a985cd09aa1adc32283bd0e420aac2a2cdc306810ef62bf8747004a00a40f182b30405000e00183bc8a87000c687452980063b9a28dc0030b4107c600181f089fb000c6bb44fb80061b5a1f0c00307c11396001863689c3000c73544df8006398226bc0031ccd132e0018a508987000c359448180061a9a230c00314c1111600186dc887b000c364443580063772216c0031a810f4e00186da8787000c6bd402180060082038c00300e10eee2bd838281c3198407041f983f207d457543b98b9a2602136c5830389072600183191bb1002e11d800a837f07240df4243848609b21d3c2a51ee90e562e78958870717841ca42a78b9e0a9a156c43505590df62df807286f30dec265437782163ab21acc57507a5097e2eb825e866f176c26b4335822217ba199c5611cc90c7e2e78d4484bf08ec12f42e18a9e3c5216fc003063a077c41742dd84122c8a156c5d70d0909ae0018dad10a1099e08c8cd884c3058459f424b808600fc1d383e4847f310c1b58c468403010c01e8cab16c20dac65241b18bb609aa0d0c0990ae20de41bb85270b1a36e2070c0250162188a037c0e9003a019c03781b1164e3c2a065c27d049609e2057cd17170a0dac68d407382221df2031c5db04cd018603b8ef51c5d01761c1837f1251014e1e185a5077500ce001807103be17a2018c0030c6e17a2017c55f0a161372016ce8704f500262e7842917e23baa003c50d15060d62002ce8906c9000e2a180070006032c0048031005e00140168730806300c40198ebd09bd0016004805d0009002600180cb0d2a014c004803300c2018c28b89630c1214ac6b1405d805a001c04c87a4805f000c0658695015e001c017802d8196000c029802c805f1eec27d87b6800b001402e809b00e600bc0188b69165a09745c0400b8ba2002a065c2c3000502be00182c300a6000c00387bd005b0174016803300c6182c304852b0a7239141b284a50735002e1528f66800f000c43680070006258c00480331ac614ac3cc4007800e1f6c02987df0ab201cc2e8802f006200cc03080630a2e1f5c27d87c905c21114662825d17f1001e02e806300a60cc41cc8003005a002c0188061000e1d341bf80af046e1c1c30987430c7621b417b873d0e920bc45838cc703ee337a057c05d00c6014c1988399000e1d341bf80af12c61d141708738815f01cc01780310066330c5fb825d19f1001e02e806300a60cc41cc8005013601cc0178031000e02645b38b2504ba2de2003c099015e014c1bf855900e6) (q (ReplayFast.packedGroup 6 0x16ae77d8149029a2af22bec1551dee2b8a2b7cadb1dee2ee212ec56906c508360a281491561081e106820684af15f45d98bb704ae2ee212cc25904ba2f9c12d8cbc8a6f096c678425984ba096412b8bcc84bb32e45ee825d19d100a601d856e804b009c0148025157102c605885368aef15dc5ae45a58a6636a22cbc0370b2d16860b78b2e8a6f280429b8b4302fe302a2cbc039006a2cca2c7c04103ae01c22a2c54518520974619457d9406096412d8c8a8a8b096412d8c2a86cf125c1b340b3820a2392058c5370a8a05b40b48b2e815b2bd42c48af0814f029c05680b101562a92056cadf014a2d72053c0ad0166029c557457798460604655457597b216245e94573969a15c60b38c148adf00d459d456d8b1a2c422b3c58d180507f622b81fc8acb2b8409f8c56850f073414345638a9e052c356455f96ae313c0b98c1c8aa304ec09f8ab68a9f1b7c4894545982231440b38b488a6f14dc0bc816302ea2cc229bca0102c2057c59c44dd8a2e13740af81651681145e28b84dd142d145e5a18c0b0302316a282cb71154e054c58e42e185c2111411982cc874b0e94234840689ff131c2b38546820b04040828107176d13ae064859709d30c6c1cc44e79c8e398a270c11307fd13760b08a1889ab01ac7ae44d3968a312c0b38c0c899f2e845de81671649128675d8d551e6d117e07181a3179d1146078821302be059c5a84415826e04c460343bf8232046c4a04321864211444e8846913b90e7e1cf8b15158a04f456b439f873e32140a98bb0873f04e40a08c0684fb00fc020827c83b301040ec80708703063c187811b1e0e1aa21a1ce0b17d907e60fc834286e705440a58bc283f732fc1b981f503f62bca1b9ca1b15d90d9e250849f1a650d6613280731b990d465818bed028a32621a3ccff17da0ed4688405d80ba247c1c08916868732f40fb8afc8643118c22e845713990bf60158029004a2ba2111c4630d5507be60c816716a5057615583b88093012443582bf02b90126111889300921844445404983de1c7c1768049054a218c1678235046612046e640498e3e088c44981ef05da057415a887f10b615ec0f3831f110e01242ed8863145a375c37d8f3711060f8c1f9847901ea17bc25e851509f50126111889310fe397c2f485eb111e13e41f583f311060e84024887883df2244111860f11250576111889303de21ac0ae8887057604641558611111621fc190843f10c633dc3d182fc8643362c74f832083df17d411188930e3e1844307888b112213cc1768367059a075c11a84811dbe17bc17081c50b2216542618017003607bc1278547082a049a190c355141e0992122c245036d0bb60c9819105da000c1fd84b50a350bf6221887485db064c0c880030bdd0b8671685ee8447088c170886a84470b0c30485351c3a17c411181bd04ee09f42de8eb50bd5088e161860910f215ac34a888f10b6079c70e82b70132088c32586490d7a36d4797888308fe221c78b887e85cf11bc1558431023a374a0aec87f0576046c237842b1bc2186c155815c85c30b04170888b0c1611ec44382c105c2222c34a888f08be220c2f188791c1e13aa170c61309b6224216ac1dd03610a3e18b82d505d50a0e1a882e8844b13141788372843f131c2ec85c883a7074c26942038ace13720ffc2b91c21078e27f8b7682bb047437c866b051a16cc0ae41c18ae61caa0aec9ff051e16b47bb40e583821414072415987e61dda025c077024901262b982f108e21a5a023c0c1046d000600080470092012c5bb8844809705745bb863b0faa1fcc40585cf0bc60bc4239804b0bdd0126024815d09f20564422863b10161fcc2e787d50bc60bc4368835908e6012c35d881b1b9a194c23d87670c16087c160879282b313e40ae856d0bb205643f188010bd60fac1f9881705e20e847b741598a9a05742b6863b1c3a113c23d81590e661f3c3e385cf040610a4347868913f61a7c6b4855f0de21c446e1877a82b317642f5847b089e13e41f584ab02b20b041654159898a05640f182f106b21a5c1d087ea83c71e1c206880482b31cec1ac874080930574262804902b213e40f1850f0a161f743a580990c761f740ae802505fa2044178847306b2208423d8b0b1c562e420f1c7d510823da4217880b06b2206a0accb771e7e2102024c025005200ac422870510a6142c2d081590e4a1f8c3a787c10ab6078c1908f4f0c7a19e40ff8e950685011e000804700921f520acc5d90a161874173843507fa17ba024c60f16f61f72023c00102ba01243f985cf08ee056417782f110160fcc69d8047103505663f985cf0ae6177c02585ef1b9a13e43b384e70d76185c329821f0f26370c704871a809700ac01383eb07e6202c1d08da10d160efa024c60f02ba012423882f10bb2177c5bb84f90a161b4436086990bd60fac6d087fc809301243078b7b102101262ec83f30bd5011e1018a4d1215011623d8e1c800305640ae855509aa1ad433f86af0cee1a7c0008f3f05860894305844f08f629fc3e78945104100062e6855509aa1ad433f869105c21adc32c86af0cee0cc401580270002011421d8282808b0f142e684cf100215cc02282ed008e06f46d287c6808f00ac03a84f30f02087c3ad85db04820d542f4827b1c92042451040459b9a0112000c2e1091a000440087e90ae6) (ReplayFast.packedGroup 6 0xecc5f2469193861a3e30789c08d17030c37b8d5d06951a1619d8147180d17b63098d9083af03241f782370bda075c13b4643818638ba31bc6430c6d17462ed8e528b9b173c2e685d111f5127e4a585ee89330acc42f448f8912123a24bc2411ea637b2247c48f092d0e4e08480fc871b0e4c1c68070892f127c2498497195907a60f48020891f123c24c449f9a72127c658449b9962052c09b8ed31629126624c849b195d19fe5fa8ced04b6330233ec5171c8a35f2106c20d16bd19e633c8bc315ca04e462d46438576190a33dcb0f180204e463f46798cf22ec40998ac48cf305140988ad6862b31247918c8482d30c540b4816717090c5661e816d167d036618a80d88cef11fc512440587461012337cf45112919b62a983948cd714c429c859c8cc337e44e34049887e38241dc804883ff35540ff46598aa60a9a329cd990381192e00b8f5a8c8f191c1dc46298476056c31486311ad21bb46f846479eca1b82321c2bd115918f62a9800a8c6f257415b88da8c0b20dc3088856864f0d8c1938f0a8b4305ec5ac45178a5e15041b044dd89ba2d6c610817318a5137626e8b4b02ce304a26ec16102be2cea0f7c4dd0a2e07bc0b585a08bc73d6422345d581aa385a07ec7ef1df102ce07e80b289bb045c26e428781fe0a1a288c1df0f210c4e087840285070c4c141426d87e634ea0d7c511035d07560ea826c834b07340d245b39c56080a260c4871542130452b41fd9336118c0fe45898c26183c46a4577807600d45c74551818e0e6a21bc427086d151e552815316310cfe307861310750cf621f843113110cee64c8cb102aa2f0a0a7cbed029e301a19cc3391a6a2c5419d8d24848b178c1224339867a2c1419c8b0e867b0cf419f8d22826f04dc2a38c5b029e32122a3c135028632c209bcc9918e604dc68942558a8e09542a88bc1026a2eba2a8c64302862e9212ac54704aa051c31e45478a8e2ee43218bea8a8f095464b813118e110562a3841518b604f45e14415882a05245d84547990a301c0988cb08a872a0409a8a4489c72c8c2b74245958205345fd42038aa2191c1018acd02a62e92101c141027a2ada0d7c1af040506ee12281ba89a72ca4558813916a1133e09e8636833b005c0ce86d288cb033c70b43198632349a04fc09f1c390dc6056856702a6182218cc371172909862678577028a098206cc31906b5027e06c8d6d013d09865638167155d036604f80d908f6098409444518b12163466e4261813e036423d84a90946098422880770c5617c423285e51dd9119643285e888a30364228847b04c2027c2f88ee10bca01dc04981271d4a38d2228c09f01b211ec25484a304c238bc75780c10c11098606c84ab094615ba06cc465013e114416087b509a6192c22882c10cea098404f85f10c56012c06c85d91c69134e33a82611c5e027a228c23d05950986130809f047a0812130c09f0ff63d42102c4110add036603b85d71e063a8204fc0d9013e12a425182050be218ac039425582aa190c09e8c4e840b036404f84d307fa0fec25184a9095617c42c382610b121144060858f059618142d985e503be1a8c2a182550ad2081410484e31b060d32269c09f0956153a04fc09f08cb161c33a8464813f08f406c864b09a619d476685f10b0e027c2ea82370ad208142a382ca8c970ca424144d3847a17c42c3809f0baa01cc2a7409f847a3b342698675013d19262238e3885031dfc14046478cda154409b814d156918de0a9815515a115d609c813d02762c022b8c5690429158e2b1857502c215c22bacb4d02be2cf2065c2c30195134e755801b01ae0b0c269439d96da317c0b98c2e81b318dc06c84a308f63abc2b683fb07fa15d416740d9889a17c4241885100e6161c33a839d0c6e15bc1308ebf0122025432380d903da01ec10585478c0a151a31bc4ab0479188e61b8b7902e631b22bace9b09963232228cba70b1a098613084508adb18943118c968067030401940ad815a162c2b644d39ee609da04fc09f09a5159e2ba858b0acd182630486528ae729b42c68a9689a7134c33086490c9615ca130c2610c6e2ef2304c58d0cb10e7618c839c821b161c26484c705420de206cc609016214e408680d884c3098422846618b1a134a32cc58919cd194e671858b1a6d14de664853717fd192e0b0815f0b1a2cf2324c58d0ac5134e269864902c2057c59a464996aa05cc60d456398462d740b98c548aa315444fc445198fa2ffc0988ca884c3052409b8bac8427158c22882610425191e2c68ba68a131424038437993260de42c58a6a8c8b2ffc586813918f9190e0a4814f026e2eaa31fcc2502fe2d7a02fc53300bd18ae6c1826486570d6c00c832b1ae51896312862b160204cc63841578286055c5664625826a053c312420d841a2ca2132c52d0a7a0d72122c269048a099231ec13b18b118de09e8c54805300dc014456388a2305a136c19904d915463368baf02662b0a2a7c5630a9e154479a8ba48c57053409b8ad08c4b052c56a462395c604fc62c461593e6155a2f1c14502922c22137cdf5033609bc13d45dd83b6066c13782768baf3b3c04845c997ce04c463645b38b6617240a3814f1811172668a814917dd16ce64d8bc502aa32ca2d5c5311b4d15f62958f4c8adf16ac2b7857d156e055c5e045ab8b56052c0a3814f1585))))) (q (q (q (ReplayFast.packedGroup 6 0x10641fd83fd0b7212ec32181e109fa00cc2f481290d5a14d429e85c50a5a0b54103433d8a7a170c0678067083213dc1f9807505b602fc25a82650bae3afc757801514122a7c77780d2821b033c1d984150a7a170c06784190a6a181c07784770679019e27b83f307f60ff406785350a7a170c2e2852d0b7212c42578a0701de15cc043806714f204a40f08e2b006638fc36e8379021a01a416a82071da51b762358a59141a08c60b38a3880cf132427b85730a6a12bc26385b91c5e024c03382310daf0a842f4457389ee12c41d8426b9c5607ba067c6d7019e13dc25186dd0c29033e067807505b614d4263852d0b7213dc2518e8b07fa0fec25482651d363afc13580331d5e167454b8a93141215cc1b589a6819f16e406784a30bd51b7e29a853f0a5a167403486d287630ec45088a3b0276284a067c0cf0dbe1b5c03a82db10a213dc25482651d7e3abc1d98a451d3e1dfa067c6df0f6a1ab403a82db019e01dc27b84a904ca17141348ea48dbf1b5c36f8615094613da36fc6d70f6a1b7603e86db8b7235b42f546d78b721b4625585ea8d9314f42e18bb51d5e29144fe8139144d1b1606a804a8d87003c02b80e887bb17441ee8d8a8d77006c074430786120c1a1c6c38d0b81137e58984df19011ab603a82db01263bc4132456d90a215b2338c0c5046d151e2be820f0b5636ac0dc4211842235221c3c9f113ea293c0a88a1280fb29bc03e420d8ce20e1a0a4c20d0292151a34dcb73191d0816102854e8acb1ab45ab44cf981e059c5a340d78216035a20fc119126505062678abd02822eaa122c41f048a2eec0a98adc86173a84185414b831e157a067c0cf009504d634d8565029604d456946af858e153a355c1c504f508561078b4f04291a5608d8119128d162e00a80ec8adb166c1d940d781ee006c06b8e5c86771a5419d4451886231c21f8c4511a1a162c66a438986120e241f84199833207120a3c1470d5d050e2b686ab028605545d444ef838613ba35acbe318d204f467b460583d6357219fc33f0c090f9636583e48d630fcc37745c18a66170203cc0c100f11a5634a813f02a22ea234acabb02762b3a03cc34f00f113be27783aa829b301c0a88b14829305340a48aa284231a541088ad88d2b04d40a58ace828f1ad40a38dca842304fc62642078bea081c1084107820e03fc5f4468581fe1a12103ce91040d1a1607d8b9e862f14f418b462596021a14638456d99d62f8409d8c6682af15b431281570d29172621c89c10856276a1b4c309060234aa18cc31906d20db45c7450986d60cf2082c6b10b9102ce05981050a111ade35d8c9488e30ac4238469b992a1adc6374509992203fc0818bbe860f0c0c1838d1e870b0c241c2869b07e10fde1fc83f700e100de01b8035166d141e28385088d8331bc57f813917d100e601c803516d517262e48c928d773cf463746b782662bfa35acba9026a2eda185c30b07c906766368be702722bf20ccc19903391ace0ee81b489db13b42c246b18d6204d40a38bac8d63315409d8bbc8d5f31945ed8131191d1ab658f8131168d03ce48680ed1c4603ca1f8c30907e11aae6758c65027a2f6a345cd11079630ea32fcc7317da04e4581434f8182197c1a7468582722faa298cbd115de04e462f450f821e3aca26fc1391809126674980ed075e3582238c2ab09310f3615882ab112d0ace15982b110cd0f1e1e383cd187111ae238846b08ce265a238c99d08e2272a266c2391ac9126e1f785ee880b038c20244938756058a247c4cb059d0f266828d01079230d2232cdcd00e637d222dc2a303fd0d7615882ab11bd075615882ab11c106c60ea81b0869b359c0e040958c72106a03dc095011e1a2c1a7834d0ac201ec1ae441f848a328a1d9c4cd14a90ec65088a4e83ff0ae40ff8904875b183c4a74373855615342e785fc86a30d441b98ae5028e2b121b3cc6315e604e45eb433b95ee2f6c09c8c64862f17cc2988539065201e2154cc4f02ee30720d5c22f1ec506a626f841e80a32af40288ae68247048c0d541758352069c0ba8b4082470d9c09141ab86ce32bc24a8ca6835305e40d3cb8718ea05cc61f416d8a020eaa0b1c5eb0b7a09ea0a7c31703b104de09b81631ef504de63a816d16a5048e24e8493195504860b0815f166d0016002848f0d4d00162448137000a12240908cb103523a4c0d381a9019e344c09183ad004238cc0a78065093506a63428d12834f344c23286ac829f06a47274121800a1224154814f0b36048c09083ad0652008472781a7035206ac7708e3300da0194175808f1d5208dc167414f89123a4c355833b02aa053a154c48f12d1001624786a7000a122409b40058252123c35383b3091e0014244863f08b6344c64c814d160506ce1d88cfc800b0aa424483ad091e0ecc22d81b30d4e00120d9cdc103663bfc2878f05041e39fc12e4005875a1abc1948569000a0972357c9691962344c356c14b16290ece24786a7091e122415486991d261a446898d1107662fb2154cdcd091e122428182a90d4e1aae6898c991d2605245f646a78446274423989a48d3b0ac415988608c7f0acc155886882d305a431f8c9c8d330aac15888e28d2f17bc2f585d91ca91a5656d8141189d116e02580db019e09a21dbc9110c1e243a154c2a9055e116a154c8e3055221821d8c3b70762) (ReplayFast.packedGroup 6 0xa203bc4230052129404b807700fe110c1a9839107163734079835f0bde1ac407a850705f236bc33c81030c1e11dc4ce41d78bb217aa03fc02900ee112c136830d12760b3a03bc09700520a6c221842300fe183c4e5899d0af23734483807703ae251a03fc9e50a9a373403f429d84f604540ec429b805217bc27582ce83af0afc16682bf1b86075a019c03307b90a06019834e80f300cc03c426b8066143a03dc03300f50996019846484c700cc33e425f80661742118c0330bf5088e0198ec0842300cc273420b80660df2103c03311ad01ce019807283ab00cc7284183806615720bec0331d6d05e60198e4882d700cc1d4416580660d2a069c0331b1d025e01484a50846060c1c7835302ca025c200812902d63a7c35880d282d711bc33c40d39b9a183c6ff85eb0bb205e204bc1650052060c1a984a508460e3c1c5839106f637340b5860f1bfe046c04b81d50c9d025e6ff8da3080e1a9430d86830df205f4192857906ea025c069417d9bfe265c2f08e13117505960148183071e0e2c1c88423040e0e3c08d8dcd0ba605942f585cb0bb21de42fe86e10d3e35a4236898f125e23d477585271ad505962e9817d02c9081e211816b1b9a100414c817d138e370c33741d586a207ac70f41838802112a0b5c249057e0b3413b827901ea163a024ce0305360b1412485831dae012413b4029805203e616182ca80930eac2f74029805205ac07c80488267046c7ab40f98886108c6df8133097a113c2f781750bd613e42e585d90306158473480f903aa081c10582bb023224d437981c1119619644ef420b9286229c1a083b9057a194a103c8f7126226d445e82bb0c7903e608d81d3068203e479686a50c36375437c86c7038206f46f741d38236377a07cc8a30682249c15e80f8830705e40ea860f120e251c4f082bb0c8d05e608d860f1b2235c4350892d126e19b44aa41598c1e26e2024c02902d6110c21184bd0092040e6df807f0a9a154c4f2815913c501fe4dd890901c60ac42e78829104a34f437486e70c4e19542f786cb02ea17ac27c807f0bb225244f1811904be18a4268810303a606344ca407f933e24242fa821f13c637ec44481eb119e387c03f8099163d01262278dbf0846046c0c1815902f2378430d86eb0a060acc024417982f2154c4e24183889e108c0be8e0b0ba605920bec11b0a9a05e47a28de10c361bac0438d3d11d2370c6cb41798236263c47f81718812366c69e416b8052110c24584bc82cb257408d8d7104ce236a00fc019003e0cb41e9413593ca11a44eb40298d2e00a2099ce0b097903e61a6840881df11d44c840d387260d42016c24104f500a601485030896373425e84110bde14041658175059e32343578e9f01da006c01640d189e60afc2f7824f02d900a601485ee814f0aa40b2816b181d00a6069844b0be612f423d840f08223a7c1f1842302e237340198e9f01da243407c801d00da0bdc00a80650136024401480a701a209e410f8263056a0bf409a8211060e36540e6856301de2b9c645813318b905c674f8edc826f081c09b817d02e2060c5a14137840e04dc62d817916c1081e103820b0b423142105c16502de2d22103c137193d034e06984bd089610442a740d381a60b3c086c20b1919034e01984f9089617cc21184bd089e104423d847901a6081c16582cf191a08241ac858503c60ad4082810d01df36442e9835d06fe03ba103c53b089610440d4c29d02eb16f42f541318b1a193a086c2b50ad616146e681e30bd6172c08681310ab217f43708d6902ea099c75d889c82eb255c27889388263261445b898711e224942a5800a821b03bc2ac860f0bfa1b846a18d690c063cdc2d68d85127903be3078983116a23bc31e892281a700cc03c82ce819f045c0ba40c383521b8a049c2ed05c1021e21f837280df01ac037407d89c6095203bc2bb094101d6213838080cf12c458b403380ce13dc0198113164213dc019811300ce207c29a852d0b3a00cc27b8067098e13242dc8d8d0dad00ce01985b9059e0b642f440338b7200cc2f4406981820b3a019c0690066019c2e185c50b721b6c210863900f900ce1c384f70a6a01a430380ef063a019c2e185c50b7201d447983f9076209a401980771d221b7a03ace2b0446283452c8a2902622924043823080d301a4033807505b614f4296809306c2113436d8614812713dc088831d0a6a1714263852d099216e404986c30066167403181dd0541024e71184f680d30e1c2e2826909ee3a2c03385c301260f6432e83b100d2013c315406989ee0c7429a852d0b723a6c75f80330b3a01a47178091002a3aac14040939d22019c03a82db0a7e14b406182650ada3a9c04940c3890610441d8407d8b36150c2ab406780ea0b6c29e85c30b8a14b42dc80cf00ce01f427b8d6d1d3e108406184b106ca3abc54f8a3702ee2912061c5c50b72170c067807d09ee35b4210806700ea0b6c29e852d0c2a12bc32b407d80ce033c03a82db0a7a170c29680c308320d9403e84f707e63abc3648e71153e03340698a088187019c27b84b1070d019e03a82db0a7a13dc1fe806701d2005408680c3017e12d42eb40c3821a13dc1fe8067019e35b436183fb040e18ac061848f05f5081e74f8ebf03dd043606784f700ce35b474f84b104d5019e03384f7067a043429e85c3019e)) (q (ReplayFast.packedGroup 6 0x15c02a819500590806021803f194a309c657820113d109260748350805b00b4007800d02970494096c249057e0e5a016cdb3007a00fc01681ef00ae003c075800d04aa153c74e81051d3600a479f803d090e1224125812d0556159401e803f05b2052c1b587d28047184401142e1808600fc68c8c3f0796347216ec553081900b6020803f00590b66021803d007e1372097c319025d05be0b78b1e85af15ec79b428b88ae2482140c2dd0add09f606884968213042430c83d504bd098e2f5883306bd08fe18d81d88033006416b85d6847308fc5a041ff893a0e220fdc193032201c20f6c43b1b9d00be1f9802f0bdd01fe07a83e480d317342fe402f87e600bc28985150a020bb46df82c509f603d41f281151de60be2017c3f3007e010c1f2402980fe01a4014802f0a160e3c04e81ff058a0fcc03983330886128c0f6407f80d200a401785130a160e3c2b08a2500fe0b14253832680ff1604014802f0a16281c199406983f6015c0208013007e00a4017850b071e15840da827b06663b141f985e504920904221890d0946098c512807f0cf100a601481b5005201040078013007a00fc0ff802f0a1602740398ea104f6378c1248f0d04aa128c0f74029805e0e3c0ff851500d2130c240802883ff0bb40fdc1fb1eda00bc285838f002606d42588ec517a907ee01785130a2a07ec23082c704f907ee01785e505da06d601f804102c500be2f7838f0ac2166430e83fd07f608bc28d8233002600443968e4505d600bc50f81b483db01fc1a841e9850a12fa0d5c3f3013d068e309800a821b184c45640f981de12e203cc2c704aa1abc03c82810219034633182228067129c07b400b8046270c0058de91265008e347800b1266370c43e88bf057a17fc0058933131611dc04c8b7b057e3b7427989bd0db2186473d88f90cfe068c24483d916ca2ff4068400b8016008c348400b9c3a002c47c85f1058633ec01980b7821237d2011c0231e7e270a011c00b11f2176c0118e5f137d008e15585df013a002c47c85db0bd601cc13482390692262a005c00b1386008c4d684750bc20a940ff88be804703e44df81e913820bd42bf800b13861fc45bd80e50a0224040118edf0356283c45f898b07f20f5c1fb82a510fa11dc04c8b7f086a02dc0fd41e9801607a207cc00b1386177c45f898b08ee116a005cd57117e079c0f68df70cd2002c4df85830d0e113c6a5898a801722fc0f68df70cd236ec005842303ce3874161844f13163cc44d9860d01f107b615b88be83d3183c4e140f98f3206c429d80f9022e372420f40f991f203e44c588bf0f3214ec0c481e91b3a24ca0f4c1e7056e35bc3328a9a80930a2c4bd8049036333ec161879906aa090408481b08093012448d828b12f607a447682a5047607b44bc854d013e258445982b703ce1c5c0058669084608844b98e5908f614e425c84b70832064c27485e683db0a2c79f897a80930a2c4bd81ed03d20a2c4bd82c1013e182c23d8048858b03bc25f428b858a246c14581e90f62370c43984f31dba2dec17689650db2283c74f8977010e10fc22f88ec858b0a2c5bd88b312ca19644bb428b8c1e25e208ec129023907a614581e883db1ae44bc41e991da0ac44ba818f03d225ec0f6891b0c2625e451288b3089e38944b041ed92ea1ae40f6428b92ea0a2c6fa8e9f19f50a2e308897a83db184c4bc41e98c2225d20e9c60f115d0476155811d08a1057e2ed8dcd0bd20fe4001413783da07a209ac1190236252207bc4a301dd029e0538c731876057c64c40c188d604d2043c2a901de0fec1fe84a31c3a0fcc2578423018204dc07b81d3010e26ec49c89b1118611a41558e00810f021c49f894908d23d142478870810f153404381190dc21a7c15388c7054e0e9446741d3855203bc2518e1d07f60ff425783f3018204dc07b854d07d6108c22182cb056a074c49c89711186046454a85a7091e0a2c44041d38a9a38740e983a1127e0a9c46341d38be60b2c15a8e1d0846074c49282d904ca23a20e9c54d12560a9c247885c81ef257431b89c711b60aac15381e70ab20c7c4c3844313c903062fa82bf1dba13cc16682231c0e03dc2c785d90a52372400e80c11d42017c22541378c1e0aa407783fb07fa128c70e83f3095e108c09b84010896074c2fa82bf1dba13cc16682231c0e03dc2c785d91b9200740608ea100bd074e31b82c5080224f423581d2858b119c08d8383077614642908953115904de15480ef07fa0fcc25182c5057e3b746e184f3059a381c3c58136858b0aa407783f305c20b1449b89af05ab0b5446042e1928e272c46682d58556178423a8d74858b0aa407783fb07fa0fcc25183eb084617cc221807305c217841d082d501e2088c2ed85d91b220b146ff83d085c324f44bc88c50ab20a9a16ace1d0c6e0b84491892b05a90b861d085f30846156416c82e10826097c47382a711350b8623a81ef1d7e19e216cc5cf1e9639e216ac48f10ed0b162e685fd054315642a98982853337fc6fe407f85320a8403f42a981de0ff41fd8435059d0a8623782988537183c492422181321934341850d0b1a0882004c11f0b9e08ec15285fd00121b842938dea850b126c16742298476038c74b410387920f1c34540ef8052129470e8076803f3c0c00f4097839e08a4142407f88ee03ba03bc077093e) (q (ReplayFast.packedGroup 6 0x2bc00f83410bbe1b1c35e8e20815f02bc15d86b4815f0f341ae82b90ca2055405741a7826a174c6378c5d168e31ac6368107039a00d40558d3e807f00f4077803e834702c40198012827b17a42f581dd07fa04f402082ce83430adc192846d023e10342d785a30b5216c4149414d896603ba086ce231d32052a04fc39513510026214800881270e8c215840a80af05346894029823610c41d2401f813e228c08688ad005e22941d0801f115e11d40758087114200a41a082f1079e381415a809300ae0b32086c01f03a5024e07580930295027e00f88af0c2222a200fc8a11e7e228c04f86e10d3e007c78e88a6813f027c45488ad0356007c4538dcd112e15342148d3c813f3cfc086401f8586007c23d81a11151007e51288ad003e184c454401f83462894456809f1cb21a1c29c86cb114a22841a082f108e629e420c889f010e0dfc00f84b305fe34a20d1c677115a11fc0d188a9035609b434385ef003e3b1a0d1c6770219068626d810c82ff0a8c65d41598806083a072cd811e76085a068c1ad1bd90126072897101a2012401682c31efe068a068c02d034603440728971005a0f1404f8dcd11d6257c23988b103ce0adc15289050cd2193434182210342008c178847b0d0e25b2072c60f005b0344072802d12da13144b7815912e22dec217896b1162008c16e895e82b303944b7802f12ca00b44b682bb08ea07043798d53077a22c2072c96f00161844072402d92de00b4072cf3f12e1034607b891880af08d4119803c805b184400580eb025a00a6075850101ca17bc02b802d0975008e01189bb1e7e26e40d180231376034407b893105863cfc436863b0f32387445e89b9131226dc4d581b10a56113c0f382b7044a0bc447b8967054a1b3c67a402381ee24c4014802281a3111c06889bb010e03ac0ac40d1810e129c70e4029917a0ae42bd8159005223dc5168dd70df63cdc01789aa8053056414485db1b7e00a46e6809d01a203ac0968eaf00e604a42d9821281ef370c27980f71be60afc7a182c882bf042c1e080cd007a1afc2f785eb043e1e140918d7f04fd03de15f8edd1be603ac1e082350591014e21f80e300a5003600680f681f3003407c414b801a0b1209ec00d03f500ce0068032826f00340af4131801a04da00fc00d003d04b600682a880ef003403b4087801a021a077c00d01dd049e006838c824700342834103801a0fda061c00d0185001600680048127003404940eb801a0bb2074c00d0391033e00682e48197003416f4031801a00c2001c00d000502c600681f080e300344be405b801a086202cc00d09c9015e00684d680ab00341214043801a371a020c00d099500fe00684c2807b0034240402d801a1112010c00d0879004e006842c80230034010400f80e200360968011005a0cfc007800d024a00f402b80550022065401f401180820044007800d036a128c00981250085004e06585f501623a6c02d805700aa01643518569002206d425184a90082004c361825503c2105c14a8dc5043e0baa065c0b100aa016c02b80591bce1a8a058c011036a128c0208057001e03a42b740438d86095201fc03f058602c2020c011095606d2008c043007e032c1f3802d00ae015402d8011032a0e6c02080cf02462022067c47308ba1f4a020c05500b600b4008839b00ae0654021803f01960f9c100818f101204c43e9401180ae0154007800d019e02440758249019e016c0168055073203ac09381310196010401e803f00220b840818b41185a087439a41038196010c01e817f1735004602a812701d6003406780910196010c01e803f0206004409f8acb02e62aca008c12701d60154163801300220034007802d00b6033c1cc81310fc20afc0928c7f0b1a318a098c0cb0086003c006803d007e34b411c83cb172205cc0bf8c7b05c20afc092412781d6016c0168055019e0e64021803f01960f9c01e87b10f9a20541bf8131172d03ae021803f01960f9c70e81a6819f010c01f80cb07ce052c06780eb08d211cc3e840eb8f9a11b440340cf807e00f4006800f0296049c02180cb07ce033c0758c83183231ec5a983cb0f9a04c604c873e81d7046c08c878c819f0034007814b024e015c01f803d03de032c016800f002201646e680eb027a0e7c06784b3058e19ec1b3865f0a8e04c209ec0550c0a06a2065c13d0196015c02d8abf07fd032e065813d0297003c006814b1cdd04f670e800d00aa015c01f803d001e049c0f78195096212d409e87970fce11b4415413d8d8600fc01e800d001e049c0218315027a31ec63f850916a504f6021803d023604f432087d08197015c02a8043007a032c1258195096a12c43d682d90f4d092e01680cb0f7e003402a809100ae003c01e803f03de078455f8049013e1f1423a8248819700fc01e80cb03de078455f800d00aa0244016805700b60e641ff803f007a07bc0f08abf001e00340928289005a1b0c13083510f3e022c0d5837f0fcd032e00680550122015c0218013007e016402d8195096a12c45ba82e906721e7c12586010195092e01e80430fce1104097402d80aa010c0068013007a016c016824b0052024417a81b5095612d4258812f05d21e9c19c824b1e7e00bc0d3c79f0fce11cc40c40cf807a00fc0d380cf06de05fc60c42f5849600a421f84410f590b6621f812e8497) (ReplayFast.packedGroup 6 0x9c02e8c77076a0b4431082e3009a0c8c6a78555068903960728033023610c40aa40e588f2034e07b8128818f043472085db01a5023620e8419075e03b201bc03700bf0b0c03c4037856e00dc3098611091a079c0bc81df1bee199c6eb86ed00be03944e3823b0c2618442198525074e27bc0f1877880bf184c0ef82a50c22271c2198b2b03da0e9c44a89870a921de40d785d903a617a4116808d0ae20b3c10a80c700bd05e601b86130c2237341f581c5040e271c21c89e51bea173c1d1828b02f107166e68a1f063a12341ff81111be9070e15582b703ce10c441641bb84760aec146419b85a2066a0dccd47026506de5fe8170836310c408d8bf10749011e1048046833708341794199836e1aec0dd41838636031c007417f873e10dc26f84910c8905f60bb817b167d05960b2864282f31a24789416d813224b2077c0ef1495018606a80cd021601820a9ccf102a62f720b5cb510302305a0afc2b102b5032e065815502e6057a0accb6d0b1a2de2056c567015a05441f8414f8962021a09bc08b0181049e71882ce81cb275c30889ce819f110421f80488147053c13d40a18856101204ecc610b1a31f202dc43f0045009600b802501d60b3a012c0f7004a007c09b803716f6234403c88990016154c08c82b5087e34f46e8817e806f009409b80370c2203dc00f8f3f087204640c7807301c6230a01bcf3f0c222272012c079002e0b3c07580f716f604dc6c6803712fe05d40cd827100b62c5c10780b908e200940c38cce804b005c167807901d600dc0ba8b17017209c40898b21026e03dc5bd8d8d033625fc02d820f08e2053413985970cd6028c2de8e5f0b8e02741358dbd0b0e138422685611b260c2c5118f03004a2f2c19d853103961a146ca8097060207dc57d4037802e0b3c04e813704d603ac6c68dbd01ee2dec79f80371dbe1b2c067844d088e158419480e50c7212241e280a102c61aac0e183e4814301e4167844d1c320cc46c68dbd0b0e042c13a837707c2028409380a31e8e11c40a6833b0d82041c0ff414d999a335410d8b7881cb17bc6c68f030c963b140e28d930782058a067c017059e03ac0c38edf1b1a03dc5bd8137019e39c432581b9038a058c667810b02b211c2067c5ef1dbe005c167809d04d603ac6c68dbd01ee033c2c980c707c2058c0cc80e50299033e00b82cf01d63b7c04e826b1b1a03dc5bd85c10cd6033c032810b02c609bc0cc894d029b11c40a040cf9b1a36f40ca80711ce63d1c0d84037802e0b3c04e826b01d601e46c68dbd01ee2dec2c38113162e033c59080a3017217042cf8f470a0205ac0bc8e5708e209ec01b81c50c9600945e5833b033a14c40e586851b2a025c182828f03ee2be209bc09d04c9040e1518228802f3cfc00b40ed825608c2065c17109a503162dd817c809f00cc027408f8a9a0a8203dc4af029901e606282c880ef17c42604073854618a200bc233046a005c0e981030b7a17bc001807f0a221c6200bc235045e031406580f7013a01ec039801704f616f412685e90b2216541188078802f08d411780c5019601ec03980f7000208cc03b8017038a15fc047812903e6060c226807c811f08d411780c5019601ec0398233000203dc03b8017038a15fc04e8078802f005c325809b091207ba039c09d121a03b40398335003605b40b1407b846a08bc0658619000201ec7588eef002a023c2a7407b800208d4117823300ee03dc0658471013a17bc14285910f1e122403d86a706a101de01e807703d1032e5bd809d0bb604dc13e40c58596000600080c5058e032c0ec41df8c2224520ecc195021609e20e9c1030bd503a602c80e90bdd07262f68698819705d42de80cb0bd106f609185ef07b613d20dac60f0ba501ee6ae807a836311c470d814080030b1c07580010ce23d0c0ef897f04ed05060a08624835b193c30782b2826b05c45238a0b026a058452b4135941604d40d8817b154104d62fa85f30be206b409a41b18b6e1b420d6c611077d0066169801882e338ac0ab8171035302e43398e40834f0c740ec417182aa18942ba813f1585057e5d18139159105565d78ad502a21892050c0bf06ed018605f80610805018e12380628103077426c880c80bb38dc141405589662c82003cee300ba01542cd86b9144a113c5bd8581077e002c040894112523d1400388ab10d10206040865913b102066f086a91bae0ef202ec05d0236057c4ed405d82aa153402a800b054e111c0af843101ee04a44948099072a001c5a8863f06f601740508e2b010209720afc54d00aa002c15380f7128105562e489db00aa268c20486a91bae0ef4057c0f7129d015602a8f3f11a501560aa854d015e232400f811b08620b0402a88b902e222620aac0af003e0b0479c40af8a9a0aac70e847f119222e41ca800a800308b4115803d02ea17bc1178001007e0c6c07785eb0bb21b2c6e680f7015e39f41cc83290ad2126406bcd611e021b1414e40af845e08b4115803d0bd617642f78001007e0164741886d02ea03bc25c80af0e32122a057c22d045600f42f7822f000200fc02c80ef097217ac2ec8e8310da1e1403f848a800308b4115803d0bde13e42f585d90b6e05d46e6822f01ee12340c88e99058e048c02183c300b23b542ee82770002035c0de89f702be0f1431d826d06be113c0198143034e)))) (q (q (ReplayFast.packedGroup 6 0x28547708db1000a049a01bc01703d610fc4878e1f0562038c1a18bea802f234c446855b054e02ba002c017000900c601b800a800b010401e80050bb6000426a8df51bda17ac2f48241007e00ec01881d50102011c08485170892109403b40478482125c036827a808300146df803d007f02dc6f6806f00da125a01ec0051b9a00146fa8005008e287a006c05b012d0016000803d000a00fc02080c3014e38ac0068156808300fc00280010c32021c12a403f800a00f400b82c3000202f401f86190a9e051c71585650076095c02b816104b62eaa01fc005007a000406180bb1c56026c2c586ae800b012401e8017058600045178041009e03f42428411000a39d401f404f808204ac0248017058600041398eb11c0e035415f86cb000a01ac03282370c963c0c362821f089a04c47134041809200f400b800100823ac470382bf0bde052c1f7807102510106517800101fa0034749804f07fa0fec020807c809f17bc08a80590295012601e801705860004028807f145e3a4c07e804f007e0fcc0a583f50bde03240918048807f02f4140803e80ff203c0614051807a005c16180010c321afc028808307e6052c07c85ef07be01fc02c4083878a153c12a8e2b07d2113431c8565020a0cc41ec80ab01661adc3c7838501320252028c6bf0c3200f400b82c3000228bc09582bf01ea09cc325868102521b1410f8083010a027405e856f040a11341a880511c4e076c0cc405184ae01440a2816e813b0fcc07740958b12234a036c1e31e75015e5b1816118b900fe12b869b1e36096c2a2816716c500f615f801703920b0c02b822d0456005c000803f007a03a407c81750bde01c403680c7091501c603d8f6b0ad2126404e4057802e0b0c0d64047863a0444020403b83b6011a010c07900760084365809500ae3de41904057814a00ec36580950c723a7c6e68dbd1b1a042c03883e104c60d6c068814102fe1a6201dc021014a042c0ca80b91b7a363403883e11d3e061c01d827307b6178c50e8269025e07f41608607000e0d7406b4021814a36f46c6810b00e23a7c0c380570076178c01040578d9618e402b40a5814a18e42f185bb007617aa052c18702e2029204bc9510c26257202dc611075900ee11e800f89560fcc075803b019e0fcc02d84b101ca064c01e81dd01b200ec00784ab096a34d46798c07199602d407f809703ea344a072c03b01d6016c25880f707e612ac50f8d911c3a0a6468940d9800212c402d83f30956339401d80eb019f387414c403b832600f402d84b107e600bc00784ab096a0004304803b0bca077410880cf19ca30c40bb818118c239c45b840cf8b1a31146648cd119e214dc07d8197037e089c0d2405b81ee12c425584b500b603641fd80cf14f20374092804b0655036673780ce80b710c402d40d78c9210942248d13092a3422068c2c11c86363400085470282004c159869d08c6121c1cf40bd817a0eda065c189010d031e38c84ef00fd030e2af8121099d02f630981de814b0c540be816a813b0ca473e85eb0bde052c36581750bb20c6c1c880d68113176c6f68dcd07f604f2037c241016e09ea031c9470476241a024c5ef0bd60c6c51a4045808a009449140458c26247c024829b0a9a06ac48b8dcd11ba011448e82b10729010e0a785ea801f003c0c986748043344c642813f1629003e7aa810f004212c425a80430112003c7208e9900de018a044c2fb01b1010e01e80d11d31008658b80670956196c105810f1c66106c7578135018d0046010824f01860a7c196832f04a2004201dc113034d00be0958134803300bc00c83f3029637340198089086206dc01d847d08f2010a00cc193032212ac2568033011200ec23c84311b9a3a641f285ef0622048c00c82f8811300ec019847907e60224256819103260f942f785eb0622048c6c4802305f210fc00ccdaf0032032a044c47908fa00cc1f980891b9a00ec0a58023087e010e0b482130252010c1f284ed0bdd02265428e19097d01360b88212808717d414b8e9302ca15ba01dce9f008600ec23c805a807700cc01d811702e20134594813b16f9013601d8117008601341ef83d9006611e404484ad0406008c02e8161139102260448bfb0276340a044c36b01d900ee1ef83d9006611e401d8c791a562fec2ea80d5004e04041228e15095a15dc5c78cef1a4e0004055836914ce338201dc3d9006611e401d8089013a02f425f8c7d1a622ffc2ea8303004e04040008b0d19c602945338152817b11e41ec8043006612b405e820319022ebc011805d076a31da05ec4ad006611e42ea856e813b00cc04e84ad017a2d442ea8148817b02f40b8409d897e31f47388b948113010c02683d9006611e41bd836b097e0004044809d0b1a17547388504811300cc1ec84bf0312010c0788479089e00bc0118dbf030a241c31982b101c61162026c47d08f2267c307802f1339010e1ef83d9006611e424680e51c561754218804d095a042c05f80010112046c6408b5118f22ebc63e8c61013a009c0808783038e07440218c8681db2ffc09d8d088113013400084ad086211e407285d51c560f7c1ec8033078a123408d8c8116a231e463e809d18ee0c0c055836b0335013601980e51c560f7c218857708f2175404483d9089e0f14246814b06f6046c62c8c8118f22ebc0c5818d0606) (ReplayFast.packedGroup 6 0xeac005858d17a22bbc66b8cd3196a03fc18481cd01c20a1a005ccd5029a09640fc88588013083c2be802b015a0cdc2f54007800a00040018e7101ce04a423883cd000e110c03d8ec3005215f4015835d01320dfc5928151155d001e23880050002003c001864b025600242d5800b0a66001c2f7400b800a000c0948471000200242d58a4b019a15f407381930322003c325808d095a004c1b8812309250026238800503260644007800302523b0c030804b062e15a406d80dd083212b46e280a30bdd001e2be820f09fe3a3a001c005000200fc0038017000600d40bd818118ca317c60781cf015218640858bab00aa009c07f8c6d06da12542c68455061200746374003807e001c0058017168e05dc59b861902162c7c02a813902b22aa400480bf0005001e00a803f18e6002c00b8015007e2dfc0b98c3b0c32042c32f800100aa02fc66d8d0b032a1634003400b8036005c05c80670bde0044001800b021627dc0b1401b802e38ac00a803f004212cc00081a9008d005e70c8015003a1b2c20d80150036000400e85ef002a00fc01d848d096e064c0c1823f038e00e474c81410286017408381b30046046c6398c6f168e317c63584690152005a00ec015001e008200dc1910041005601d803f0066005474c8140802b006401984ad095638ac2f585b70326000401686cb0bde05d42f5821f0082398c00e801b002a3b1419b80910b4a1b4a01dc025000200fc02185f104d600ec0228047833a16342984045800202fc71583c1008100ee6de803a808700fc012800d007a162408c8a4104d62eac071803080830e742c68622807f009402f81b480530aac022400d8b0e0032003c029000d00960128006807b161c05e403b8b0e1542016c0eb000d000e001800680573b9400340139b0e001a008c501000d002e28a80068013167c003c009000e002c2368011002606842fc85f71c0100466f48010805303ac096401f8b7e0312003c0071319005e0158d3e8023004400482e701ee004e0038936800b001403c4011800e271a005c007118100260048011000e002c07b89368017001c10388fd0026002c70e89c68017046415886110376002c6eb8e5b0dda39e40164013800e11e423f86608023001c0114009800e03dc4d7893700be0b544e3400780220464003818f0012037c6fa80128013004415580130012017c00384330b9e01d40ad89e50c5a1a341f6820713ad004e004801100be001c219891508a6063c08c80728023001c02f84330022370c36c8009122a225415786930dce1b84375868d0d3e18bc48a80070866114c0c7830f055a056c4f289d7022e004a002c005059d004e003848d1eb2382c009401180be001c246800c80131844003c0090022017c0148007087e005c48382b101ee251c03182bb0da9005e008843f000e017c01480090742005c06085cf01ee36440d881b90a3a154c47380a112aa0fac0eb40078db2176c0088017000e3734021843f0252003c1fe802f04460132004c05f002e00440608029000e272c21480f7127a0aec00486e512060224442401181ee004400f805f0052173c15d803b087e0aac08c89350de63cdc29185191ebe28c201dc017118a004602f8029057a004401d82d70de6354c1de403b80be005c14c801100be00a415e80170b9e10fc15382ab023224d42a986f313a607040f189d48023005c00880f71279004602f8029057a0b5c3798617000e00ec019803d0dea17841d0803f00222ff40208099087e2e12020c5cf087e3e04544887b099a16d201fc05f00520af416b86f30c2e001c01d8033057e00f62f980070b9e05b421f8f81036e21bc044803d11ce248c0718499165100f60f6826501ee364201dc05f0052178401d811717fa03dc02f8017026e00a4003892d087e026431a80cb173900ee02f8029057a0b5c3798617000e39bc01d80b1124500ee2f9800703da068c1328d90805300ec014803d0db2279408e895c807b00ec01e89e4805300ec4f28429002e03044eb8007006601ec04384b114c6062408d8f4500522254354861b0c621bac01f891508a6057a01fc00106ae370c4f6815d12b900ee07b895d006e2454229843f000e04640398189007500de2f98264802f005c2148037074611bc20080070032046c09986a91bae00fc12980e301e6034c5d8403f802e00dc00380f71b7e364435088e6806f005c21480370b9e00f412086d912ba0aac01f861b0126149c31b831e807f0aac37581e50bfa22545f98778807b2454158800912ba370c44a855b013d005e01b8007002e279421f8019040e396c079891508a6261c1588e790dc21bac6b4862f17da0ac441f808a802f00f400380f707e617ac2f78d910bb213e400b8e5b08f209b41f1843f0d2e023c07980f905de0c443c280f500d20d1c0c981bd0dd21b8404586cd1baa35a408b861f19b2236200bc00701ee241c21f894701c6005a01ecdbf000d002608f8009054a08ec28f851d0522376c775403b859e010403c40378c76001a00bc3f300321ac407c85ef06be03d40c48193062201cc09181170d9a1a52003c017087e00dc4ed83a313b6001c6e1894e800f0aac0dc89eb000e273c0e188d2806f00dc155801711a60a9c13385530cce279c34686550bb235442f5890f07d608ec0298f0f05b6067c6bc4037802e253c0f5808b006e)) (q (ReplayFast.packedGroup 2 0x1e4161800500f2000415a81890006045c2c4803d001a061c08180308003001400780030c9604a40c881930002001c36585ef02460eac00484b7003203340b14009895a0c6c53c8998800f00b40024001800a001c0c981910002000c738800f01ce192c094844300f63b0c004802d015a05643598123006a) (q (ReplayFast.packedGroup 1 0xc1898b210012007c12f852f0a82001c2238362801300dc000400380060012000c0f70001000e0078002800f1124212802e800703dc6e68001804a) (ReplayFast.packedGroup 0 0x40028df5021e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19675 : (runProg 6 (evenMask 217) (s19675,get4 s19675 0) p19675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h79 h87 h91 h94 h96 h103 h106 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19675 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4585 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1100,Z6038,Z1100,Z1100⟩,⟨Z2295,Z7160,Z2295,Z2295⟩,(R u64 Z3221 64)⟩,⟨⟨(R u65 Z214 65),(R Z5156 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6554 u94 94),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2448 u103 103),Z7388,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3682⟩,⟨⟨(R u4 Z561 4),Z5383,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1825 4),(R Z6844 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2697 124),(R Z7749 u94 94),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3954⟩,⟨⟨(R u15 Z723 15),Z5687,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z2038,(R Z6999 u94 94),Z2038,Z2038⟩,(R u117 Z2834 117),(R Z4381 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4633,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1153,Z6140,Z1153,Z1153⟩,⟨Z2347,Z7195,Z2347,Z2347⟩,Z3355⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z5224 u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1505,Z6692,Z1505,Z1505⟩,⟨(R u64 Z2474 64),Z7464,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3735⟩,⟨⟨Z644,Z5527,Z644,Z644⟩,⟨(R u53 Z1874 53),Z6892,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2728 53),Z7800,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z4169⟩,⟨⟨Z869,(R Z5732 u103 103),Z869,Z869⟩,⟨(R u57 Z2086 57),Z7047,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2911 u128 128),Z4418⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4677,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6256 u94 94),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z7274,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3531⟩,⟨⟨(R u68 Z372 68),(R (R Z5273 u87 87) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1583 96),Z6741,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2507,Z7536,Z2507,Z2507⟩,Z3791⟩,⟨⟨(R u14 Z661 14),Z5559,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1945,Z6914,Z1945,Z1945⟩,(R u117 Z2749 117),(R Z4221 u87 87)⟩,⟨⟨(R u91 Z952 91),(R Z5770 u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2161,Z7078,Z2161,Z2161⟩,(R u121 Z2941 121),Z4509⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5081,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1313,(R Z6364 u94 94),Z1313,Z1313⟩,⟨(R u15 Z2410 15),Z7339,(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3586⟩,⟨⟨Z456,Z5332,Z456,Z456⟩,⟨Z1729,Z6788,Z1729,Z1729⟩,⟨Z2610,Z7669,Z2610,Z2610⟩,Z3873⟩,⟨⟨(R u15 Z707 15),(R Z5654 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1973,Z6943,Z1973,Z1973⟩,(R u117 Z2782 117),Z4281⟩,⟨⟨Z1023,Z5824,Z1023,Z1023⟩,⟨(R Z2236 u123 123),(R Z7124 u92 92),(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R u57 Z3011 57),(R Z4540 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z6086,Z1114,Z1114⟩,⟨(R Z2319 u61 61),Z7168,(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z228,Z5171,Z228,Z228⟩,⟨Z1447,Z6585,Z1447,Z1447⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7400 u92 92),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3707⟩,⟨⟨(R u68 Z574 68),Z5396,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1836 4),Z6865,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2701 124),(R Z7755 u94 94),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z4126⟩,⟨⟨Z758,(R (R Z5709 u103 103) u106 106),Z758,Z758⟩,⟨Z2056,Z7009,Z2056,Z2056⟩,(R u64 Z2876 64),Z4386⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4647,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1208 u32 32),Z6158,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u62 Z2354 62),(R Z7204 u92 92),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3451⟩,⟨⟨(R u4 Z340 4),(R Z5228 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u62 Z1509 62),(R Z6721 u94 94),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2485,Z7475,Z2485,Z2485⟩,Z3741⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5535 u103 103),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u117 Z1905 117),Z6897,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7820,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,(R Z4190 u87 87)⟩,⟨⟨Z895,(R Z5749 u103 103),Z895,Z895⟩,⟨(R u121 Z2123 121),(R Z7057 u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2920 57),(R Z4473 u106 106)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4692,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6282,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2398 u78 78) u126 126),Z7287,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,Z3538⟩,⟨⟨(R u68 Z379 68),(R Z5285 u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z6760,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7553,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3803⟩,⟨⟨(R u14 Z665 14),Z5565,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1950,Z6923,Z1950,Z1950⟩,Z2753,(R Z4234 u87 87)⟩,⟨⟨(R u4 Z978 4),Z5789,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2196,Z7083,Z2196,Z2196⟩,(R (R u121 Z2945 121) u123 123),(R (R Z4514 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5108,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6450 u92 92),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u15 Z2414 15),(R Z7353 u94 94),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3594⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5339,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1760 u106 106),Z6798,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2635,(R (R Z7691 u92 92) u94 94),Z2635,Z2635⟩,Z3877⟩,⟨⟨(R u15 Z711 15),(R Z5665 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1982,Z6957,Z1982,Z1982⟩,(R u117 Z2789 117),Z4290⟩,⟨⟨(R u117 Z1056 117),Z5842,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2241 u123 123),(R Z7132 u94 94),(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128),(R Z4553 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4605,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1124 u94 94),Z6106,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2325,Z7179,Z2325,Z2325⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R Z276 u78 78),Z5179,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1472 u61 61),Z6618,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2459,(R Z7439 u92 92),Z2459,Z2459⟩,Z3713⟩,⟨⟨(R u68 Z587 68),Z5402,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u68 Z1854 68),Z6872,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2707 124),(R Z7760 u94 94),(R u124 Z2707 124),(R u124 Z2707 124)⟩,(R Z4145 u103 103)⟩,⟨⟨(R u96 Z803 96),(R Z5717 u103 103),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2071,Z7019,Z2071,Z2071⟩,Z2892,Z4396⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4653,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1224,Z6180,Z1224,Z1224⟩,⟨(R u62 (R u14 Z2358 14) 62),Z7234,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3458⟩,⟨⟨(R u4 Z347 4),(R (R Z5248 u87 87) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u62 (R u14 Z1519 14) 62),Z6727,(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨Z2493,Z7483,Z2493,Z2493⟩,Z3778⟩,⟨⟨(R u14 Z653 14),(R Z5543 u106 106),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1924,Z6902,Z1924,Z1924⟩,⟨(R u117 Z2740 117),Z7833,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4206 u87 87)⟩,⟨⟨Z905,(R Z5760 u106 106),Z905,Z905⟩,⟨Z2147,Z7065,Z2147,Z2147⟩,(R u57 Z2927 57),Z4480⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4706,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1280 121),(R Z6312 u94 94),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2402,Z7298,Z2402,Z2402⟩,Z3563⟩,⟨⟨(R u65 Z421 65),(R Z5292 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),(R Z6769 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z7619,Z2581,Z2581⟩,Z3829⟩,⟨⟨(R u14 Z669 14),Z5571,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1963,Z6928,Z1963,Z1963⟩,(R u53 Z2757 53),(R Z4250 u87 87)⟩,⟨⟨(R u4 Z989 4),Z5801,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2212,(R Z7108 u94 94),Z2212,Z2212⟩,(R u62 (R u57 Z2953 57) 62),(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5114,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u91 Z1378 91),(R (R Z6494 u92 92) u94 94),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2418,(R Z7358 u94 94),Z2418,Z2418⟩,Z3620⟩,⟨⟨Z493,Z5362,Z493,Z493⟩,⟨Z1782,Z6823,Z1782,Z1782⟩,⟨(R Z2660 u123 123),(R Z7719 u92 92),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3881⟩,⟨⟨(R u15 Z715 15),(R Z5671 u106 106),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1995,Z6978,Z1995,Z1995⟩,(R u53 Z2810 53),Z4310⟩,⟨⟨(R u117 Z1069 117),Z5958,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2267 u60 60),Z7138,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4564 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1128 u94 94),(R Z6126 u92 92),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2342,Z7185,Z2342,Z2342⟩,Z3333⟩,⟨⟨(R u15 Z301 15),(R Z5201 u87 87),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1495 u94 94),Z6660,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u64 Z2466 64),(R Z7450 u94 94),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3722⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z5522 u106 106),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u68 Z1862 68),Z6886,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z7779,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z4163⟩,⟨⟨(R u65 Z840 65),(R Z5724 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2079 u103 103),Z7027,(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R Z2906 u128 128),Z4402⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4670,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1235,Z6222,Z1235,Z1235⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7252 u94 94),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3493⟩,⟨⟨(R u68 Z365 68),(R (R Z5261 u87 87) u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1568,Z6734,Z1568,Z1568⟩,⟨(R Z2503 u128 128),(R Z7516 u92 92),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3784⟩,⟨⟨(R u14 Z657 14),(R Z5550 u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1935,Z6908,Z1935,Z1935⟩,⟨(R u117 Z2744 117),Z7843,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R Z4214 u87 87) u106 106)⟩,⟨⟨Z914,(R Z5764 u106 106),Z914,Z914⟩,⟨Z2157,(R Z7072 u94 94),Z2157,Z2157⟩,(R u121 Z2932 121),Z4493⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5057 u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1300,Z6338,Z1300,Z1300⟩,⟨Z2406,Z7303,Z2406,Z2406⟩,Z3570⟩,⟨⟨(R u65 Z428 65),(R Z5303 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1700 65),(R Z6782 u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,(R Z7648 u94 94),Z2602,Z2602⟩,Z3854⟩,⟨⟨(R u14 Z674 14),Z5577,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1969,Z6937,Z1969,Z1969⟩,(R u62 (R u53 Z2761 53) 62),(R Z4270 u103 103)⟩,⟨⟨(R u68 Z1006 68),Z5817,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2222,Z7116,Z2222,Z2222⟩,(R u124 (R u121 Z2974 121) 124),(R Z4533 u103 103)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5142 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z6520 u92 92),(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨Z2428,Z7379,Z2428,Z2428⟩,Z3671⟩,⟨⟨Z546,(R Z5375 u106 106),Z546,Z546⟩,⟨(R Z1814 u103 103),(R Z6840 u94 94),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2666,(R Z7742 u94 94),Z2666,Z2666⟩,Z3885⟩,⟨⟨(R u15 Z719 15),Z5676,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z2003,(R Z6995 u94 94),Z2003,Z2003⟩,(R u53 Z2820 53),Z4376⟩,⟨⟨Z1090,Z5998,Z1090,Z1090⟩,⟨(R u124 Z2278 124),Z7150,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u64 (R u62 Z3173 62) 64),(R Z4569 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4586 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,Z6042,Z1101,Z1101⟩,⟨Z2299,Z7161,Z2299,Z2299⟩,(R Z3237 u61 61)⟩,⟨⟨(R u65 Z218 65),Z5159,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z6556 u94 94),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7389,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3684⟩,⟨⟨(R u4 Z563 4),Z5386,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1827 4),(R Z6845 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2698,(R Z7750 u94 94),Z2698,Z2698⟩,Z3959⟩,⟨⟨(R u15 Z725 15),Z5694,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z2044,Z7001,Z2044,Z2044⟩,(R u117 Z2843 117),(R Z4382 u106 106)⟩⟩,⟨⟨⟨Z35,Z4634,Z35,Z35⟩,⟨Z1155,Z6144,Z1155,Z1155⟩,⟨Z2348,Z7196,Z2348,Z2348⟩,Z3357⟩,⟨⟨Z334,(R (R Z5225 u87 87) u106 106),Z334,Z334⟩,⟨(R u14 Z1506 14),Z6713,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2481,Z7470,Z2481,Z2481⟩,Z3737⟩,⟨⟨Z645,Z5528,Z645,Z645⟩,⟨(R u53 Z1879 53),Z6894,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),Z7805,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z4174⟩,⟨⟨Z882,(R Z5734 u103 103),Z882,Z882⟩,⟨(R u57 Z2089 57),Z7049,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2916 57),Z4420⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4678,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1268 121),Z6262,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2376,Z7275,Z2376,Z2376⟩,Z3533⟩,⟨⟨(R u68 Z373 68),(R (R Z5276 u87 87) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6744,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7540,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3793⟩,⟨⟨(R u14 Z662 14),Z5560,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1947,Z6917,Z1947,Z1947⟩,(R u117 Z2750 117),(R Z4226 u87 87)⟩,⟨⟨(R u91 Z958 91),(R Z5773 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2162,Z7079,Z2162,Z2162⟩,(R u121 Z2942 121),Z4510⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5082,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1334,Z6372,Z1334,Z1334⟩,⟨(R u15 Z2411 15),Z7340,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3589⟩,⟨⟨(R u14 Z459 14),Z5333,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1734,Z6789,Z1734,Z1734⟩,⟨Z2611,Z7674,Z2611,Z2611⟩,Z3874⟩,⟨⟨(R u15 Z708 15),(R Z5659 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1974,(R Z6949 u94 94),Z1974,Z1974⟩,(R u117 Z2783 117),Z4282⟩,⟨⟨(R u53 Z1027 53),Z5827,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2238 u123 123),(R Z7128 u94 94),(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u57 Z3013 57),(R Z4549 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4597,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,Z6088,Z1118,Z1118⟩,⟨(R Z2320 u61 61),Z7173,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u14 Z248 14),Z5172,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R Z1469 u61 61),Z6602,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7401 u94 94),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3708⟩,⟨⟨(R u68 Z577 68),Z5397,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u68 Z1848 68),Z6866,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2703 124),(R Z7756 u94 94),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z4134⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R (R Z5710 u103 103) u106 106),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z2067,Z7010,Z2067,Z2067⟩,(R u64 Z2877 64),Z4388⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4648,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1219 96),Z6170,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u14 Z2355 14),(R Z7205 u94 94),(R u14 Z2355 14),(R u14 Z2355 14)⟩,Z3452⟩,⟨⟨(R u4 Z341 4),(R Z5230 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z6722,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2487,Z7476,Z2487,Z2487⟩,Z3756⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5537 u103 103),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u117 Z1907 117),Z6898,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),Z7823,(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4198 u87 87)⟩,⟨⟨Z899,(R Z5753 u106 106),Z899,Z899⟩,⟨(R u121 Z2125 121),(R Z7058 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2921 57),(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4693,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6296,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z7295,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3539⟩,⟨⟨(R u1 Z389 1),(R Z5287 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z6761,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7561,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3806⟩,⟨⟨(R u14 Z666 14),Z5566,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1954,Z6925,Z1954,Z1954⟩,(R u53 Z2754 53),(R Z4237 u87 87)⟩,⟨⟨(R u4 Z982 4),Z5792,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2198,(R Z7085 u94 94),Z2198,Z2198⟩,Z2946,(R Z4517 u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5109,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1338 u92 92),Z6470,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2415,(R Z7354 u94 94),Z2415,Z2415⟩,Z3595⟩,⟨⟨(R Z490 u106 106),(R Z5353 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1762 u106 106),Z6800,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2639,(R (R Z7693 u92 92) u94 94),Z2639,Z2639⟩,Z3878⟩,⟨⟨(R u15 Z712 15),(R Z5666 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1984,(R Z6961 u94 94),Z1984,Z1984⟩,Z2806,Z4293⟩,⟨⟨(R u117 Z1058 117),Z5849,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2242,(R Z7133 u94 94),Z2242,Z2242⟩,(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128),(R Z4557 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4606,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1125,Z6110,Z1125,Z1125⟩,⟨Z2328,Z7181,Z2328,Z2328⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R Z279 u78 78),Z5182,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1473 u61 61),Z6638,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u64 Z2460 64),(R Z7447 u94 94),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3718⟩,⟨⟨(R u68 Z590 68),Z5407,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1857 68),Z6874,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2709 124),(R Z7763 u94 94),(R u124 Z2709 124),(R u124 Z2709 124)⟩,(R Z4149 u106 106)⟩,⟨⟨(R u96 Z804 96),(R Z5718 u103 103),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2072,Z7020,Z2072,Z2072⟩,Z2897,Z4397⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4654,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1226 96),Z6202,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u62 Z2360 62),(R (R Z7238 u92 92) u94 94),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3462⟩,⟨⟨(R u4 Z352 4),(R Z5249 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z6728,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2495,Z7484,Z2495,Z2495⟩,Z3780⟩,⟨⟨(R u14 Z654 14),(R Z5544 u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1929,Z6904,Z1929,Z1929⟩,⟨(R u117 Z2741 117),Z7834,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4209 u87 87) u103 103)⟩,⟨⟨Z908,(R Z5761 u106 106),Z908,Z908⟩,⟨Z2149,Z7068,Z2149,Z2149⟩,(R u57 Z2928 57),Z4481⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4717,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1288,Z6318,Z1288,Z1288⟩,⟨Z2403,Z7300,Z2403,Z2403⟩,Z3564⟩,⟨⟨(R u65 Z422 65),(R Z5294 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1689 65),Z6774,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,(R (R Z7633 u92 92) u94 94),Z2582,Z2582⟩,Z3830⟩,⟨⟨(R u14 Z670 14),Z5572,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1965,Z6929,Z1965,Z1965⟩,(R u62 (R u53 Z2758 53) 62),Z4258⟩,⟨⟨(R u4 Z990 4),Z5803,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2215,Z7112,Z2215,Z2215⟩,(R u57 Z2954 57),(R Z4528 u103 103)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z5129,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u91 Z1379 91),(R (R Z6496 u92 92) u94 94),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u15 Z2419 15),(R Z7359 u94 94),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3637⟩,⟨⟨Z523,(R Z5369 u103 103),Z523,Z523⟩,⟨Z1787,Z6826,Z1787,Z1787⟩,⟨(R Z2661 u123 123),(R Z7727 u92 92),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3882⟩,⟨⟨(R u15 Z716 15),Z5672,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1998,(R (R Z6982 u92 92) u94 94),Z1998,Z1998⟩,(R u53 Z2817 53),Z4311⟩,⟨⟨(R Z1070 u87 87),Z5966,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u124 Z2274 124),Z7139,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u121 (R u117 Z3148 117) 121),(R Z4565 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4625,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,(R Z6130 u94 94),Z1135,Z1135⟩,⟨Z2344,Z7190,Z2344,Z2344⟩,Z3337⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z5204 u87 87),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1496 u94 94),Z6664,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u64 Z2470 64),(R Z7451 u94 94),(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3727⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z5523,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u68 Z1863 68),Z6887,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),Z7783,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z4165⟩,⟨⟨(R u65 Z845 65),(R Z5725 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2081 u103 103),Z7028,(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R Z2907 u128 128),Z4404⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4672,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1242 57),Z6234,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2365 62),(R Z7254 u94 94),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3503⟩,⟨⟨(R u68 Z366 68),(R (R Z5264 u87 87) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u15 Z1569 15),(R Z6737 u92 92),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2504 u128 128),(R Z7522 u94 94),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3786⟩,⟨⟨(R u14 Z658 14),Z5554,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1937,Z6910,Z1937,Z1937⟩,(R u117 Z2745 117),(R Z4217 u87 87)⟩,⟨⟨Z916,(R Z5767 u106 106),Z916,Z916⟩,⟨Z2158,Z7075,Z2158,Z2158⟩,(R u121 Z2933 121),Z4494⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5067 u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1302,Z6340,Z1302,Z1302⟩,⟨Z2407,Z7304,Z2407,Z2407⟩,Z3582⟩,⟨⟨(R u65 Z430 65),(R Z5309 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1712,(R Z6783 u94 94),Z1712,Z1712⟩,⟨Z2607,(R Z7649 u94 94),Z2607,Z2607⟩,Z3861⟩,⟨⟨(R u14 Z675 14),Z5580,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1970,Z6939,Z1970,Z1970⟩,(R u62 (R u53 Z2762 53) 62),(R Z4273 u106 106)⟩,⟨⟨(R u68 Z1008 68),Z5819,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2224,(R (R Z7118 u92 92) u94 94),Z2224,Z2224⟩,(R u124 (R u121 Z2976 121) 124),(R Z4534 u103 103)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5144 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z6538 u94 94),(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨Z2430,Z7380,Z2430,Z2430⟩,Z3674⟩,⟨⟨(R u4 Z554 4),(R Z5376 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1815,(R Z6841 u94 94),Z1815,Z1815⟩,⟨Z2667,(R Z7743 u94 94),Z2667,Z2667⟩,Z3886⟩,⟨⟨(R u15 Z720 15),Z5679,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z2030,(R Z6996 u94 94),Z2030,Z2030⟩,(R u53 Z2821 53),(R Z4377 u103 103)⟩,⟨⟨Z1093,Z6000,Z1093,Z1093⟩,⟨(R u124 Z2285 124),Z7154,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u64 (R u62 Z3174 62) 64),(R Z4570 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,Z6069,Z1105,Z1105⟩,⟨(R Z2316 u61 61),Z7163,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3257⟩,⟨⟨(R u65 Z219 65),Z5161,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R Z6560 u94 94),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨(R Z2450 u79 79),Z7392,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3686⟩,⟨⟨(R u4 Z564 4),Z5390,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1831 4),Z6860,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2699,(R Z7751 u94 94),Z2699,Z2699⟩,Z3970⟩,⟨⟨(R u15 Z727 15),Z5697,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2052,Z7005,Z2052,Z2052⟩,(R (R Z2857 u87 87) u103 103),(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4645,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1182,Z6148,Z1182,Z1182⟩,⟨(R u62 Z2351 62),Z7198,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3359⟩,⟨⟨(R u4 Z335 4),(R Z5226 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u62 Z1507 62),Z6716,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2482,Z7471,Z2482,Z2482⟩,Z3738⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5531,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u53 Z1885 53),Z6895,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),Z7812,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z4185⟩,⟨⟨Z885,(R Z5737 u103 103),Z885,Z885⟩,⟨(R u57 Z2095 57),Z7053,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2917 57),(R Z4470 u103 103)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4689,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u121 Z1270 121),Z6278,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2395 u106 106) u126 126),Z7279,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3534⟩,⟨⟨(R u68 Z377 68),(R Z5281 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1592 91),Z6745,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7544,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3800⟩,⟨⟨(R u14 Z663 14),Z5561,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1948,Z6920,Z1948,Z1948⟩,(R u117 Z2751 117),(R Z4230 u87 87)⟩,⟨⟨(R Z966 u87 87),(R Z5778 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2189,Z7080,Z2189,Z2189⟩,(R u121 Z2943 121),Z4512⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5084,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1335 u92 92) u94 94),Z6380,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2412,(R (R Z7343 u92 92) u94 94),Z2412,Z2412⟩,Z3591⟩,⟨⟨Z464,Z5335,Z464,Z464⟩,⟨Z1736,Z6790,Z1736,Z1736⟩,⟨Z2613,Z7682,Z2613,Z2613⟩,Z3875⟩,⟨⟨(R u15 Z709 15),(R Z5663 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1975,Z6950,Z1975,Z1975⟩,(R u117 Z2785 117),Z4286⟩,⟨⟨(R u53 Z1032 53),Z5834,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2239 u123 123),(R Z7129 u94 94),(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u124 Z3092 124),(R Z4550 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4598,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1121,Z6090,Z1121,Z1121⟩,⟨(R Z2321 u61 61),Z7176,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R Z3263 u123 123)⟩,⟨⟨Z270,Z5174,Z270,Z270⟩,⟨(R Z1470 u61 61),Z6610,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2454,Z7430,Z2454,Z2454⟩,Z3710⟩,⟨⟨(R u68 Z581 68),Z5398,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1851 68),Z6870,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2704,(R Z7757 u94 94),Z2704,Z2704⟩,Z4141⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R (R Z5713 u103 103) u106 106),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z2068,Z7013,Z2068,Z2068⟩,(R u64 Z2879 64),Z4392⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4650,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1222 96),Z6174,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u62 Z2356 62),Z7224,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3454⟩,⟨⟨(R u4 Z345 4),(R Z5231 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u14 Z1517 14),Z6724,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2489,Z7479,Z2489,Z2489⟩,Z3763⟩,⟨⟨(R Z650 u78 78),(R Z5538 u103 103),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u117 Z1914 117),Z6899,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),Z7824,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z4200 u87 87)⟩,⟨⟨Z901,(R Z5754 u106 106),Z901,Z901⟩,⟨(R u121 Z2126 121),Z7062,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2922 57),(R Z4476 u106 106)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4694,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6308 u92 92),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z7296 u92 92),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3540⟩,⟨⟨(R u65 Z415 65),(R Z5288 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z6764,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7591 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3809⟩,⟨⟨(R u14 Z667 14),Z5567,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1957,Z6926,Z1957,Z1957⟩,(R u62 (R u53 Z2755 53) 62),(R Z4238 u87 87)⟩,⟨⟨(R u4 Z984 4),Z5795,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2207,Z7089,Z2207,Z2207⟩,(R u62 (R u57 Z2951 57) 62),(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5110,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1339 u94 94),Z6478,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u15 Z2416 15),(R Z7356 u94 94),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3596⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5354,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1764 u106 106),Z6803,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2645,(R Z7702 u92 92),Z2645,Z2645⟩,Z3879⟩,⟨⟨(R u15 Z713 15),(R Z5667 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1986,(R Z6972 u94 94),Z1986,Z1986⟩,(R u53 Z2807 53),Z4294⟩,⟨⟨(R u117 Z1059 117),Z5859,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2243,(R Z7134 u94 94),Z2243,Z2243⟩,(R u124 (R (R Z3102 u92 92) u123 123) 124),(R Z4558 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4608,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),Z6112,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2330,Z7182,Z2330,Z2330⟩,Z3317⟩,⟨⟨(R Z280 u78 78),Z5189,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1485,Z6644,Z1485,Z1485⟩,⟨(R u64 Z2462 64),(R Z7448 u94 94),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3719⟩,⟨⟨(R Z595 u92 92),Z5414,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u68 Z1859 68),Z6878,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2710 124),(R Z7764 u94 94),(R u124 Z2710 124),(R u124 Z2710 124)⟩,(R Z4150 u106 106)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5719 u103 103),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z2073,Z7023,Z2073,Z2073⟩,Z2898,Z4398⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4658,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1228 96),Z6212,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u14 Z2361 14),(R Z7250 u94 94),(R u14 Z2361 14),(R u14 Z2361 14)⟩,Z3465⟩,⟨⟨(R u4 Z353 4),(R Z5254 u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1553,Z6732,Z1553,Z1553⟩,⟨Z2498,(R Z7502 u94 94),Z2498,Z2498⟩,Z3782⟩,⟨⟨(R u14 Z655 14),(R Z5546 u106 106),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1931,Z6905,Z1931,Z1931⟩,⟨(R u117 Z2742 117),Z7837,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z4212 u87 87) u103 103)⟩,⟨⟨Z911,(R Z5762 u106 106),Z911,Z911⟩,⟨Z2151,Z7070,Z2151,Z2151⟩,(R (R u57 Z2929 57) u61 61),Z4482⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4718,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1290,Z6334,Z1290,Z1290⟩,⟨Z2404,Z7301,Z2404,Z2404⟩,Z3566⟩,⟨⟨(R u65 Z424 65),(R Z5297 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1694 65),Z6775,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z7646 u94 94),Z2585,Z2585⟩,Z3833⟩,⟨⟨(R u14 Z671 14),Z5573,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1966,Z6934,Z1966,Z1966⟩,(R u53 Z2759 53),Z4265⟩,⟨⟨(R u68 Z999 68),Z5807,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2219,Z7114,Z2219,Z2219⟩,(R u57 Z2955 57),(R Z4529 u103 103)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5132,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1384 91),(R Z6510 u92 92),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u15 Z2420 15),Z7367,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3645⟩,⟨⟨(R u91 Z529 91),(R Z5372 u103 103),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1799,Z6827,Z1799,Z1799⟩,⟨(R Z2663 u123 123),(R Z7734 u94 94),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3883⟩,⟨⟨(R u15 Z717 15),Z5673,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z2001,(R Z6992 u94 94),Z2001,Z2001⟩,(R u53 Z2818 53),Z4373⟩,⟨⟨Z1087,Z5970,Z1087,Z1087⟩,⟨Z2275,Z7142,Z2275,Z2275⟩,(R u121 (R u117 Z3149 117) 121),(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4626,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,(R Z6132 u94 94),Z1146,Z1146⟩,⟨Z2345,(R Z7192 u94 94),Z2345,Z2345⟩,Z3341⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z5207 u87 87),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R Z1498 u94 94),Z6666,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u64 Z2471 64),Z7457,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3729⟩,⟨⟨(R u14 Z609 14),Z5524,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u68 Z1864 68),Z6889,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z7788,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z4166⟩,⟨⟨(R u65 Z849 65),(R Z5728 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2082,Z7031,Z2082,Z2082⟩,(R Z2909 u128 128),Z4406⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4673,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1244 57),(R Z6250 u92 92),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u14 Z2366 14),Z7261,(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3527⟩,⟨⟨(R u68 Z367 68),(R (R Z5269 u87 87) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u15 Z1573 15),(R Z6738 u94 94),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2505 u128 128),(R Z7525 u94 94),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3787⟩,⟨⟨(R u14 Z659 14),Z5555,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1939,Z6911,Z1939,Z1939⟩,(R u117 Z2747 117),(R Z4218 u87 87)⟩,⟨⟨Z917,(R Z5768 u106 106),Z917,Z917⟩,⟨Z2159,Z7076,Z2159,Z2159⟩,(R u121 Z2934 121),Z4498⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5072 u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1305,(R Z6358 u92 92),Z1305,Z1305⟩,⟨(R u15 Z2408 15),(R Z7310 u94 94),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3583⟩,⟨⟨(R u65 Z431 65),Z5328,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1720,Z6786,Z1720,Z1720⟩,⟨Z2608,(R Z7650 u94 94),Z2608,Z2608⟩,Z3866⟩,⟨⟨(R u14 Z677 14),Z5583,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1971,Z6940,Z1971,Z1971⟩,(R u53 Z2763 53),(R Z4274 u106 106)⟩,⟨⟨(R u68 Z1012 68),Z5822,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2228,(R Z7122 u92 92),Z2228,Z2228⟩,(R u121 Z2981 121),(R Z4537 u103 103)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5150 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z6546 u94 94),(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨Z2433,Z7384,Z2433,Z2433⟩,Z3675⟩,⟨⟨(R u4 Z557 4),(R Z5378 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1816 u103 103),(R Z6842 u94 94),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2691 u60 60),(R Z7744 u94 94),(R Z2691 u60 60),(R Z2691 u60 60)⟩,(R Z3934 u106 106)⟩,⟨⟨(R u15 Z721 15),Z5680,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z2032,(R Z6997 u94 94),Z2032,Z2032⟩,(R u53 Z2822 53),(R Z4378 u103 103)⟩,⟨⟨Z1098,Z6014,Z1098,Z1098⟩,⟨(R u124 Z2287 124),Z7155,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u62 (R Z3183 u61 61) 62),(R Z4573 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4592,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z6070,Z1108,Z1108⟩,⟨(R Z2318 u61 61),Z7167,(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z225,Z5166,Z225,Z225⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z6562 u94 94),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R Z2451 u79 79) u103 103),Z7393,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3691⟩,⟨⟨(R u4 Z566 4),Z5393,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1833 4),Z6863,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2700 124),(R Z7754 u94 94),(R u124 Z2700 124),(R u124 Z2700 124)⟩,(R Z4122 u87 87)⟩,⟨⟨(R u15 Z729 15),Z5704,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z2055,Z7006,Z2055,Z2055⟩,Z2859,Z4385⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4646,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1186,Z6154,Z1186,Z1186⟩,⟨(R u14 Z2352 14),Z7199,(R u14 Z2352 14),(R u14 Z2352 14)⟩,Z3413⟩,⟨⟨(R u4 Z339 4),(R Z5227 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u14 Z1508 14),Z6719,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2484,Z7474,Z2484,Z2484⟩,Z3739⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5532 u103 103) u106 106),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u117 Z1903 117),Z6896,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),Z7819,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z4186⟩,⟨⟨Z892,(R Z5739 u103 103),Z892,Z892⟩,⟨(R u121 Z2121 121),Z7056,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2918 57),(R Z4472 u103 103)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4690,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u121 Z1271 121),Z6280,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z7280,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,Z3536⟩,⟨⟨(R u68 Z378 68),(R Z5284 u87 87),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1640 96),Z6758,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7546,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3801⟩,⟨⟨(R u14 Z664 14),Z5562,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1949,(R Z6922 u94 94),Z1949,Z1949⟩,(R u117 Z2752 117),(R Z4233 u87 87)⟩,⟨⟨Z970,(R Z5785 u106 106),Z970,Z970⟩,⟨Z2194,Z7082,Z2194,Z2194⟩,(R u121 Z2944 121),(R (R Z4513 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5087,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6392,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2413,(R Z7349 u92 92),Z2413,Z2413⟩,Z3593⟩,⟨⟨(R Z487 u78 78),Z5336,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1750,(R Z6796 u94 94),Z1750,Z1750⟩,⟨Z2634,Z7683,Z2634,Z2634⟩,Z3876⟩,⟨⟨(R u15 Z710 15),(R Z5664 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1976,Z6953,Z1976,Z1976⟩,(R u117 Z2786 117),Z4289⟩,⟨⟨(R u53 Z1038 53),Z5839,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2240 u123 123),(R Z7131 u94 94),(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R (R u124 (R Z3099 u123 123) 124) u128 128),(R Z4552 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4600,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1123 u94 94),Z6092,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2322,(R Z7178 u94 94),Z2322,Z2322⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R Z275 u78 78),Z5178,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1471 u61 61),Z6614,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u64 Z2457 64),(R (R Z7434 u92 92) u94 94),(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3712⟩,⟨⟨(R u68 Z583 68),Z5399,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u68 Z1853 68),Z6871,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2706 124),(R Z7759 u94 94),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z4142⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z5716 u103 103) u106 106),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z2070,Z7018,Z2070,Z2070⟩,Z2882,Z4394⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4652,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1223 96),Z6176,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u14 Z2357 14),(R Z7228 u94 94),(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3456⟩,⟨⟨(R u4 Z346 4),(R Z5234 u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u62 Z1518 62),Z6725,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2491,Z7480,Z2491,Z2491⟩,Z3775⟩,⟨⟨(R Z651 u79 79),(R Z5541 u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u117 Z1917 117),Z6901,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2739 117),Z7827,(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R Z4205 u87 87)⟩,⟨⟨Z903,(R Z5757 u106 106),Z903,Z903⟩,⟨(R u121 Z2128 121),Z7064,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2926 57),Z4477⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4705,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1279 121),(R Z6310 u94 94),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,(R Z7297 u94 94),Z2401,Z2401⟩,Z3547⟩,⟨⟨(R u65 Z418 65),(R Z5291 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R Z6768 u92 92),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2560,(R Z7593 u94 94),Z2560,Z2560⟩,Z3823⟩,⟨⟨(R u14 Z668 14),Z5568,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1959,Z6927,Z1959,Z1959⟩,(R u53 Z2756 53),(R Z4249 u87 87)⟩,⟨⟨(R u4 Z987 4),Z5798,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2210,Z7091,Z2210,Z2210⟩,(R u62 (R u57 Z2952 57) 62),(R Z4521 u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5111,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6486,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u15 Z2417 15),(R Z7357 u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3613⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5359,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1765,(R Z6819 u94 94),Z1765,Z1765⟩,⟨Z2649,(R Z7714 u92 92),Z2649,Z2649⟩,Z3880⟩,⟨⟨(R u15 Z714 15),(R Z5668 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1988,Z6976,Z1988,Z1988⟩,(R u53 Z2809 53),Z4298⟩,⟨⟨(R u117 Z1067 117),Z5865,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2264,(R Z7135 u94 94),Z2264,Z2264⟩,(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R Z4562 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4617,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u94 94),Z6114,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2334,Z7184,Z2334,Z2334⟩,Z3331⟩,⟨⟨Z281,(R Z5194 u87 87),Z281,Z281⟩,⟨Z1487,Z6658,Z1487,Z1487⟩,⟨(R u64 Z2464 64),(R Z7449 u94 94),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3721⟩,⟨⟨Z599,(R Z5521 u103 103),Z599,Z599⟩,⟨(R u68 Z1860 68),Z6884,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2715,Z7778,Z2715,Z2715⟩,Z4162⟩,⟨⟨(R u1 Z814 1),(R Z5721 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2076,Z7024,Z2076,Z2076⟩,Z2904,Z4400⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4660,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1231 u87 87),Z6218,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u62 Z2362 62),(R Z7251 u94 94),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3467⟩,⟨⟨(R u68 Z361 68),(R Z5257 u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u15 Z1567 15),Z6733,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2501 u128 128),Z7509,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3783⟩,⟨⟨(R u14 Z656 14),(R Z5547 u106 106),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1933,(R Z6907 u94 94),Z1933,Z1933⟩,⟨(R u117 Z2743 117),Z7838,(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R (R Z4213 u87 87) u106 106)⟩,⟨⟨Z913,(R Z5763 u106 106),Z913,Z913⟩,⟨Z2154,(R Z7071 u92 92),Z2154,Z2154⟩,(R u121 Z2931 121),Z4490⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4720,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1299,Z6336,Z1299,Z1299⟩,⟨(R u15 Z2405 15),Z7302,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3568⟩,⟨⟨(R u65 Z427 65),(R Z5302 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1698 65),Z6776,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2601,(R Z7647 u94 94),Z2601,Z2601⟩,Z3837⟩,⟨⟨(R u14 Z672 14),Z5576,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1968,(R Z6936 u94 94),Z1968,Z1968⟩,(R u53 Z2760 53),Z4266⟩,⟨⟨(R u68 Z1002 68),Z5813,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2220,Z7115,Z2220,Z2220⟩,(R u57 Z2956 57),(R Z4530 u103 103)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5134,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z6518 u92 92),(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨(R u15 Z2421 15),Z7373,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3647⟩,⟨⟨(R Z541 u79 79),(R Z5374 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1813 u103 103),(R (R Z6829 u92 92) u94 94),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2665 u123 123),(R Z7737 u94 94),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3884⟩,⟨⟨(R u15 Z718 15),Z5674,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z2002,(R Z6994 u94 94),Z2002,Z2002⟩,(R u53 Z2819 53),Z4374⟩,⟨⟨Z1088,(R Z5990 u94 94),Z1088,Z1088⟩,⟨(R u124 Z2276 124),Z7146,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u64 (R u62 Z3172 62) 64),(R Z4568 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4628,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1152,Z6138,Z1152,Z1152⟩,⟨Z2346,Z7193,Z2346,Z2346⟩,Z3353⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z5223 u87 87),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1499,Z6690,Z1499,Z1499⟩,⟨(R u64 Z2473 64),Z7458,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3733⟩,⟨⟨(R u15 Z615 15),Z5525,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1871,(R Z6891 u94 94),Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z7797,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z4168⟩,⟨⟨Z864,(R Z5731 u103 103),Z864,Z864⟩,⟨Z2083,(R Z7043 u94 94),Z2083,Z2083⟩,(R Z2910 u128 128),Z4408⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4674,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1245 57),(R Z6254 u94 94),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7262,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3530⟩,⟨⟨(R u68 Z371 68),(R (R Z5270 u87 87) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6739,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R Z2506 u128 128),(R Z7528 u94 94),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3789⟩,⟨⟨(R u14 Z660 14),Z5558,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1942,Z6913,Z1942,Z1942⟩,(R u117 Z2748 117),(R Z4220 u87 87)⟩,⟨⟨(R Z938 u27 27),(R Z5769 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2160,Z7077,Z2160,Z2160⟩,(R u121 Z2940 121),Z4500⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5074,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1311,(R Z6362 u94 94),Z1311,Z1311⟩,⟨Z2409,(R Z7333 u94 94),Z2409,Z2409⟩,Z3585⟩,⟨⟨Z440,(R Z5329 u103 103),Z440,Z440⟩,⟨Z1726,Z6787,Z1726,Z1726⟩,⟨Z2609,Z7667,Z2609,Z2609⟩,Z3868⟩,⟨⟨(R u15 Z706 15),(R (R Z5653 u103 103) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1972,Z6942,Z1972,Z1972⟩,(R u117 Z2780 117),Z4278⟩,⟨⟨(R u68 Z1015 68),Z5823,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2233,(R Z7123 u92 92),Z2233,Z2233⟩,(R u57 Z3010 57),(R Z4538 u103 103)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5151 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z6548 u94 94),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2439,Z7385,Z2439,Z2439⟩,Z3677⟩,⟨⟨(R u4 Z560 4),(R Z5381 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1817 u103 103),(R Z6843 u94 94),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2694 124),(R Z7745 u94 94),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3942⟩,⟨⟨(R u15 Z722 15),Z5686,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z2033,(R Z6998 u94 94),Z2033,Z2033⟩,(R u117 Z2833 117),(R Z4380 u103 103)⟩,⟨⟨Z1099,Z6034,Z1099,Z1099⟩,⟨(R Z2290 u106 106),Z7159,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3211,(R Z4574 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19675 ok19675)
