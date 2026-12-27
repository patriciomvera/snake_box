import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s34144 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490077) (lf 90117) (lf 90117)) (node (lf 88521290481808) (lf 981897977390645326) (lf 88521290481808) (lf 88521290481808)) (node (lf 138551150198956) (lf 8043744288718243676218) (lf 138551150198956) (lf 138551150198956)) (node (lf 811043) (lf 1044916484389945364) (lf 811043) (lf 811043))) (node (node (lf 1253521) (lf 3391829) (lf 1253521) (lf 1253521)) (node (lf 3154485291) (lf 1080977167783411740) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 9371927887421373104206) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 747680007824130070) (lf 2056363) (lf 2056363))) (node (node (lf 10805715087) (lf 3539325) (lf 10805715087) (lf 10805715087)) (node (lf 131404458745999) (lf 9371909846634584522782) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967695) (lf 103360737558588) (lf 131405666967695) (lf 131405666967695)) (node (lf 958515) (lf 990888685782564896) (lf 958515) (lf 958515))) (node (node (lf 12416458905) (lf 11677319173) (lf 12416458905) (lf 12416458905)) (node (lf 134702322458773) (lf 8412697177994545545262) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 882782499087351820) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347516) (lf 990906279847919676) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1144039658604183652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 125358016593996) (lf 17114325151) (lf 17114325151)) (node (lf 1099005867796758692) (lf 6936768486617095995412) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 11476787339) (lf 3440987) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 1135032458745249820) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 9298276031209849946212) (lf 5167996939) (lf 5167996939)) (node (lf 16175177901) (lf 990906277297782806) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 1105948) (lf 10134659219) (lf 10134659219)) (node (lf 97318524526761) (lf 9371783753541599313964) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396716465226540220432) (lf 5903624713299868942348) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007157) (lf 990900780410650656) (lf 2007157) (lf 2007157))) (node (node (lf 15944730714125) (lf 12482723845) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465954128022) (lf 119858847760436) (lf 104465954128022) (lf 104465954128022)) (node (lf 14564384921) (lf 6124994650483552600078) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544365527102) (lf 1044956072983199812) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1220741) (lf 3227961) (lf 1220741) (lf 1220741)) (node (lf 1324080283297005574) (lf 1026916379263352860) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 6778593349) (lf 138552827412566) (lf 6778593349) (lf 6778593349)) (node (lf 66528037642313) (lf 8560172037099036901396) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046280383705464964) (lf 3359083) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 9297969747952281223198) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531386380) (lf 137998775828502) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114734831) (lf 120957285203994) (lf 17114734831) (lf 17114734831))) (node (node (lf 10256524826167014998022) (lf 918821194328277022) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482931) (lf 9150566939844758159404) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 675616916227932172) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748852) (lf 990895283255083046) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 18144022421519) (lf 13825531982) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638710399027) (lf 8412697181293080428596) (lf 34638710399027) (lf 34638710399027)) (node (lf 1126020867820241098) (lf 6936768483318561112078) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3449251))) (node (node (node (lf 335877) (lf 3260743) (lf 335877) (lf 335877)) (node (lf 3825541157) (lf 14630469660) (lf 3825541157) (lf 3825541157)) (node (lf 14430052551) (lf 139654889193596) (lf 14430052551) (lf 14430052551)) (node (lf 893003) (lf 120956345597974) (lf 893003) (lf 893003))) (node (node (lf 7600770206283894702214) (lf 3539315) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941189316623) (lf 8412634118803669221406) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 137999447474208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 120959030247450) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797335) (lf 1134993976442454046) (lf 2214797335) (lf 2214797335)) (node (lf 33538661720085) (lf 139649654702126) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308436063285182484) (lf 7674566187574735667212) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 136905641238745) (lf 990910677089189936) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 105014166282391) (lf 16643981319) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064504349) (lf 136351925076026) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364353055) (lf 6789077440436839301140) (lf 69825364353055) (lf 69825364353055)) (lf 3260687)))) (node (node (node (node (lf 90119) (lf 3277089) (lf 90119) (lf 90119)) (node (lf 3422855203) (lf 1144027563976278094) (lf 3422855203) (lf 3422855203)) (node (lf 34638576082975) (lf 9371909862027747311674) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280644) (lf 6789122476433113088020) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1646745) (lf 3359063) (lf 1646745) (lf 1646745)) (node (lf 11611234467) (lf 981902372551442460) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 9150566962934502342742) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 990893083158052886) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 3441023) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 8855464062964560855070) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 936862535504150670) (lf 104460249186366) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 974899) (lf 990893083829141536) (lf 974899) (lf 974899))) (node (node (lf 32437673631771) (lf 837768495663366196) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002839869819446395028) (lf 9371927869829187059758) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118761685926038) (lf 990910674673270796) (lf 118761685926038) (lf 118761685926038)) (node (lf 1711436585663037500) (lf 882809986878046270) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1204363) (lf 3522861) (lf 1204363) (lf 1204363)) (node (lf 125905424130211) (lf 918821190502694940) (lf 125905424130211) (lf 125905424130211)) (node (lf 4765294659) (lf 139651667968076) (lf 4765294659) (lf 4765294659)) (node (lf 15637995687) (lf 7969822183543728963604) (lf 15637995687) (lf 15637995687))) (node (node (lf 42333143932939) (lf 3162463) (lf 42333143932939) (lf 42333143932939)) (node (lf 90673421238059478307651620) (lf 1144050653250650140) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698520779) (lf 120955675107340) (lf 14698520779) (lf 14698520779)) (node (lf 16980484301) (lf 1044956069896192022) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161207443) (lf 131948911755271) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 119858310889516) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448525) (lf 6789068428839538032652) (lf 14027448525) (lf 14027448525)) (node (lf 8121131061) (lf 972865486751203360) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477269) (lf 918836587625283642) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515577) (lf 138550545711156) (lf 1515577) (lf 1515577)) (node (lf 1117012018962432152) (lf 720654007852548110) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089213) (lf 120959567380550) (lf 2089213) (lf 2089213)))) (node (node (node (lf 122887) (lf 3391803) (lf 122887) (lf 122887)) (node (lf 11342766243) (lf 981883680853491740) (lf 11342766243) (lf 11342766243)) (node (lf 918844288368394372) (lf 136354072559706) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205353373736) (lf 936830092662407188) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 43433863667727) (lf 3539307) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915460010125) (lf 9371783745845017919518) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 1130517865746268182) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958095) (lf 120958090608666) (lf 1958095) (lf 1958095))) (node (node (lf 10256777031044682629126) (lf 963857187447488519) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1532083) (lf 98967723868206) (lf 1532083) (lf 1532083)) (node (lf 679955) (lf 828739301008424972) (lf 679955) (lf 679955)) (node (lf 2039929) (lf 6936804530807277813808) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165839) (lf 14630821978) (lf 52229017165839) (lf 52229017165839)) (node (lf 94905178124558541550665770) (lf 9371972909123995729972) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053766861) (lf 846754801579950094) (lf 139103053766861) (lf 139103053766861)) (lf 3211529))) (node (node (node (lf 335897) (lf 3440973) (lf 335897) (lf 335897)) (node (lf 7046897705) (lf 16912449564) (lf 7046897705) (lf 7046897705)) (node (lf 14430101703) (lf 9298122895628379537484) (lf 14430101703) (lf 14430101703)) (node (lf 909355) (lf 6789122477532624715798) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122137102) (lf 7896134291938117009438) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 936839988602601510) (lf 1695823) (lf 1695823)) (node (lf 132507057856721) (lf 120959567183898) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825410069) (lf 1144001175831429150) (lf 3825410069) (lf 3825410069)) (node (lf 101716973740197) (lf 8412634127599762243630) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721043) (lf 8560009903114404757516) (lf 52232775721043) (lf 52232775721043)) (node (lf 136904835801273) (lf 882806688343162936) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 104464343359638) (lf 16912539772) (lf 104464343359638) (lf 104464343359638)) (node (lf 68723570860061) (lf 7896125300132025040954) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810649) (lf 675621314274443284) (lf 1810649) (lf 1810649)) (lf 3227925)))) (node (node (node (node (lf 155659) (lf 3227941) (lf 155659) (lf 155659)) (node (lf 801734203301724323) (lf 1135024762902249558) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12819325103) (lf 9371927876426256826426) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132901) (lf 7969714097152671875092) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1006739467) (lf 3178841) (lf 1006739467) (lf 1006739467)) (node (lf 12550791339) (lf 1135024762163740700) (lf 12550791339) (lf 12550791339)) (node (lf 14564335817) (lf 9372026971011221946454) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 990895282181341206) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027202705) (lf 131950321729543) (lf 14027202705) (lf 14027202705)) (node (lf 26941189365777) (lf 9298275992726942973982) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071970524325265550) (lf 120960238510160) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 111830139851395718072385586) (lf 990895282852429856) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50029859659787) (lf 963869285229969460) (lf 50029859659787) (lf 50029859659787)) (node (lf 12416606359) (lf 9372062977818008420398) (lf 12416606359) (lf 12416606359)) (node (lf 1777753) (lf 666610811921399822) (lf 1777753) (lf 1777753)) (node (lf 16980484285) (lf 891820484667686980) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 1026907583170199580) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161584323) (lf 131955220676686) (lf 14161584323) (lf 14161584323)) (node (lf 15570878630) (lf 7674692292762348781588) (lf 15570878630) (lf 15570878630))) (node (node (lf 80999653353768227677749252) (lf 3375461) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 9371720695450234617886) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 137998239514638) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 828750296124751898) (lf 1957999) (lf 1957999))) (node (node (lf 1946361877) (lf 139646432673799) (lf 1946361877) (lf 1946361877)) (node (lf 1080961229026328720) (lf 138550008840236) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027448465) (lf 7969660049559096819724) (lf 14027448465) (lf 14027448465)) (node (lf 958565) (lf 990883188492779556) (lf 958565) (lf 958565))) (node (node (lf 10478020867438799962124) (lf 1080966174076698682) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1405189058262794264) (lf 9371864822732938641460) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12765696389844703002650) (lf 120955808727054) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2072817) (lf 120960238469200) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1171591) (lf 3522875) (lf 1171591) (lf 1171591)) (node (lf 1368227) (lf 12482723868) (lf 1368227) (lf 1368227)) (node (lf 1026932878649892996) (lf 136354743648356) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16175145161) (lf 1044956069761974292) (lf 16175145161) (lf 16175145161))) (node (node (lf 87420906365067) (lf 3457393) (lf 87420906365067) (lf 87420906365067)) (node (lf 6936768500368374268044) (lf 119857371365406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 138001326243866) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040714415) (lf 855787287454646298) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429659287) (lf 1080950779503951877) (lf 14429659287) (lf 14429659287)) (node (lf 12550824083) (lf 112161863598126) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 120955674509324) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164312) (lf 7305757426680649449520) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 52228882915351) (lf 15301910628) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178124557991190806554) (lf 9372062981116543303732) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451415) (lf 990899679691046926) (lf 69825364451415) (lf 69825364451415)) (lf 3326217))) (node (node (node (lf 1187975) (lf 3490127) (lf 1187975) (lf 1187975)) (node (lf 15637749927) (lf 981896874993221660) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 8043744299713359953998) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 7674566193072293806102) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 3187075) (lf 5435957263) (lf 5435957263)) (node (lf 105015240155303) (lf 9150512888952648220702) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784527) (lf 120958091026480) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057660081) (lf 118753564753946) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5973155865) (lf 918828890909671468) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447573) (lf 8043708253324154880046) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 6936768482219049484300) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 7231979464182001549372) (lf 1007707) (lf 1007707))) (node (node (lf 1318945) (lf 17046757502) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 9298077849736501100602) (lf 68723570745373) (lf 68723570745373)) (node (lf 1810593) (lf 828743699054936084) (lf 1810593) (lf 1810593)) (lf 3211543)))) (node (node (node (node (lf 548899) (lf 3162407) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 1117012563281772634) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551866543) (lf 9372080998813587701818) (lf 140200551866543) (lf 140200551866543)) (node (lf 134705543946405) (lf 6936714443421567451156) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 2885902347) (lf 3293529) (lf 2885902347) (lf 2885902347)) (node (lf 1417261) (lf 1117012562409111580) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 9150612001129799385178) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 855766398881218582) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812111379) (lf 98964972404764) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672337) (lf 98967589650476) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418129) (lf 16846127198) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056403) (lf 990896382364074016) (lf 2056403) (lf 2056403))) (node (node (lf 85232590831888008332066826) (lf 1116991672560844852) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819259543) (lf 9371783757939645825076) (lf 12819259543) (lf 12819259543)) (node (lf 8120901657) (lf 990873291411587086) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 8560226106682844512324) (lf 2089087) (lf 2089087)))) (node (node (node (lf 172037) (lf 3375413) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 11543085084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 945866985711370435) (lf 119861129461846) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 62129454227529) (lf 8560136008302017871892) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112711552835723) (lf 3506533) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119232770189) (lf 9150368773764572102686) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 936830092997951508) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 972865486348091418) (lf 8523735119) (lf 8523735119))) (node (node (lf 810731505810817156) (lf 10603446277) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959857203) (lf 9298086849239174463532) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 5903633720499123699724) (lf 14027432081) (lf 14027432081)) (node (lf 16712114357) (lf 990895283120865316) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022454295) (lf 13691297868) (lf 18144022454295) (lf 18144022454295)) (node (lf 16711622825) (lf 8043744285419708792884) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 7010483402019495477262) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 1044956074325377112) (lf 3195139) (lf 3195139)))) (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 3288670247) (lf 1144016568389681180) (lf 3288670247) (lf 3288670247)) (node (lf 12027664485213765386246) (lf 138554572243056) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136905372803301) (lf 855766396733440022) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96217938911371) (lf 3391859) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 138549069316126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 16845094938) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722499121) (lf 103360401735706) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429708439) (lf 1116979577932939294) (lf 14429708439) (lf 14429708439)) (node (lf 29140480991253) (lf 125356003328046) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973368901) (lf 6493974566855176880140) (lf 5973368901) (lf 5973368901)) (node (lf 13872496542763149099064) (lf 846773493277622320) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 52228882882575) (lf 16107044871) (lf 52228882882575) (lf 52228882882575)) (node (lf 1126003273486450858) (lf 117660227125306) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 69825364451359) (lf 990910674807488526) (lf 69825364451359) (lf 69825364451359)) (lf 3326221))) (node (node (node (lf 1187973) (lf 3260753) (lf 1187973) (lf 1187973)) (node (lf 12416589993) (lf 1135019264605519900) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 9371909873022863589454) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 8560009908611962896406) (lf 2056431) (lf 2056431))) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (node (lf 131403519221903) (lf 8412679154799943008286) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 1130517868296405052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8892402629997261095088) (lf 990882088712699936) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14563877015) (lf 1026915279751708679) (lf 14563877015) (lf 14563877015)) (node (lf 134702591025301) (lf 8043744282121173909550) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 990893082486964236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056411) (lf 882808887366418492) (lf 2056411) (lf 2056411))) (node (node (lf 1297054836638023696) (lf 1144026464464650316) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 139100905971885) (lf 8855364999165921312826) (lf 139100905971885) (lf 139100905971885)) (node (lf 1712289) (lf 936830091722440724) (lf 1712289) (lf 1712289)) (lf 3326231))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1026933973664432206) (lf 1335331) (lf 1335331)) (node (lf 1135011022429913260) (lf 8855401027962940342330) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876069) (lf 6051252713483388846100) (lf 1876069) (lf 1876069))) (node (node (lf 1384593) (lf 3424597) (lf 1384593) (lf 1384593)) (node (lf 3959791659) (lf 1117005965339246620) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 9372062995410194464846) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 6936768487716607623190) (lf 1663147) (lf 1663147))) (node (node (lf 11879456911) (lf 3359103) (lf 11879456911) (lf 11879456911)) (node (lf 7010555477762724118670) (lf 8855419026968287068190) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 113813078204559) (lf 138001326522428) (lf 113813078204559) (lf 113813078204559)) (node (lf 1007735) (lf 792721501656055840) (lf 1007735) (lf 1007735))) (node (node (lf 14563942553) (lf 11678031918) (lf 14563942553) (lf 14563942553)) (node (lf 6936804533563976614036) (lf 8855419035764380090414) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 990900779068473356) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756220) (lf 990910677894496316) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1597573) (lf 3375405) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 1144052852743716988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551768223) (lf 131955086458956) (lf 140200551768223) (lf 140200551768223)) (node (lf 1099008066820014244) (lf 990888684977258516) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 13624270987) (lf 3473755) (lf 13624270987) (lf 13624270987)) (node (lf 33538393350157) (lf 1135039055815114780) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107553867) (lf 9372081028500401651824) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 936831192174034966) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 113258623778844) (lf 12013707411) (lf 12013707411)) (node (lf 97318524526737) (lf 112161729380396) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396716465226540187664) (lf 6051198665889813790732) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389599349) (lf 990906277968871456) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025429) (lf 12483338298) (lf 33537051025429) (lf 33537051025429)) (node (lf 101167016493206) (lf 125356405981236) (lf 101167016493206) (lf 101167016493206)) (node (lf 136903762043081) (lf 6936651389728249266190) (lf 136903762043081) (lf 136903762043081)) (node (lf 115457101795695841518534718) (lf 990906280519008326) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1351813) (lf 3277113) (lf 1351813) (lf 1351813)) (node (lf 1324083581899038726) (lf 1135002771930857500) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 6778626117) (lf 139652339056726) (lf 6778626117) (lf 6778626117)) (node (lf 66528037642281) (lf 990900779605344276) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918828891447050372) (lf 3391851) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915728511117) (lf 9371756724247253647390) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124496039062568972) (lf 1130491477466808342) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194319) (lf 120957419438106) (lf 16175194319) (lf 16175194319))) (node (node (lf 84023517438318590189256710) (lf 927828393583034398) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550840499) (lf 9298140892434703007788) (lf 12550840499) (lf 12550840499)) (node (lf 712787) (lf 720652908340920332) (lf 712787) (lf 712787)) (node (lf 8523817079) (lf 990906278371524646) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636831121431) (lf 14362386518) (lf 34636831121431) (lf 34636831121431)) (node (lf 33539064487963) (lf 8855419039062914973748) (lf 33539064487963) (lf 33539064487963)) (node (lf 137453652033738) (lf 990888684574605326) (lf 137453652033738) (lf 137453652033738)) (lf 3514795))) (node (node (node (lf 204817) (lf 3293511) (lf 204817) (lf 204817)) (node (lf 7046766629) (lf 15301640220) (lf 7046766629) (lf 7046766629)) (node (lf 118211393151171) (lf 7896134317226884448332) (lf 118211393151171) (lf 118211393151171)) (node (lf 892971) (lf 82469680529430) (lf 892971) (lf 892971))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 8855355976573503766558) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132620) (lf 936838889090973732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194321) (lf 104459913379866) (lf 16175194321) (lf 16175194321))) (node (node (lf 3825410071) (lf 1134993975837704199) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025198314593337364) (lf 7600977388355065577518) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1531287650483863572) (lf 7969714092754625363980) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 136905641107641) (lf 120958090985520) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 105014166282383) (lf 16912449541) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860085) (lf 138550948364346) (lf 68723570860085) (lf 68723570860085)) (node (lf 12913288357382577569822) (lf 6936651393026784149524) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3326223)))) (node (node (node (node (lf 155655) (lf 3326241) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 1026938371710943318) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 8412697184591615311930) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 6936696429023057936404) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1646761) (lf 3408215) (lf 1646761) (lf 1646761)) (node (lf 12550774955) (lf 1026938369496236060) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 9298140915524447191126) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 828744801116946454) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940557) (lf 3473791) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715618958) (lf 9371972897029367824414) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781587041621250719886) (lf 138001460740158) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811091) (lf 7010609512704666730528) (lf 811091) (lf 811091))) (node (node (lf 50029859676187) (lf 12080685108) (lf 50029859676187) (lf 50029859676187)) (node (lf 9002857884217955877012) (lf 9150611976940543574062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 972895731106496662) (lf 972854491634925580) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980549853) (lf 972881979425620030) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1335435) (lf 3359023) (lf 1335435) (lf 1335435)) (node (lf 99517413499043) (lf 927828389891653660) (lf 99517413499043) (lf 99517413499043)) (node (lf 97322144410151951708749891) (lf 117661569302606) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16040648871) (lf 990893083023835156) (lf 16040648871) (lf 16040648871))) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238059478307651596) (lf 1144052852273938460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 138003474382860) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 1044917583902130198) (lf 16980484269) (lf 16980484269))) (node (node (lf 945853788350218387) (lf 136348368306204) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 797232803100295312) (lf 125355869110316) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178595533) (lf 6936642381429482881036) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389566565) (lf 120957017243680) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477261) (lf 927843786745823290) (lf 33537319477261) (lf 33537319477261)) (node (lf 66524279119897) (lf 139650057355316) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 792711602964217870) (lf 1794139) (lf 1794139)) (node (lf 2089209) (lf 990910679236673616) (lf 2089209) (lf 2089209)))) (node (node (node (lf 188423) (lf 3440955) (lf 188423) (lf 188423)) (node (lf 11745435815) (lf 1080962874132037660) (lf 11745435815) (lf 11745435815)) (node (lf 8412634141899923931268) (lf 138553095848026) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145189) (lf 990910675210141716) (lf 16175145189) (lf 16175145189))) (node (node (lf 81604190059559036492267526) (lf 3285391) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812884133) (lf 112160789856286) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849485) (lf 138003474464790) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958063) (lf 96763331870746) (lf 1958063) (lf 1958063))) (node (node (lf 10268893331) (lf 963857190736281630) (lf 10268893331) (lf 10268893331)) (node (lf 1466531) (lf 9371756733043346669614) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 846753699786342412) (lf 6107619411) (lf 6107619411)) (node (lf 66528440295513) (lf 990893084902883376) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 52231030448159) (lf 14630469639) (lf 52231030448159) (lf 52231030448159)) (node (lf 94905178124558541550665754) (lf 9298239976024551850036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353229) (lf 855762000834707470) (lf 16980353229) (lf 16980353229)) (lf 3227913))) (node (node (node (lf 598041) (lf 3457357) (lf 598041) (lf 598041)) (node (lf 11342766245) (lf 17046683676) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 8855419052257054507084) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811083) (lf 6936696430122569564182) (lf 811083) (lf 811083))) (node (node (lf 1140973581) (lf 3449251) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943849737030778894) (lf 8043708244528061857822) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232238784583) (lf 1130522264866586662) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507057856689) (lf 120960238354458) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972893717) (lf 810742499852582956) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740181) (lf 9298077843139431333934) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 7231862344203410636812) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121530463204868280) (lf 990906279579484216) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 104464343359630) (lf 17046683653) (lf 104464343359630) (lf 104464343359630)) (node (lf 33538661785629) (lf 8043699252721969889338) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832836769) (lf 720657306387431444) (lf 14832836769) (lf 14832836769)) (lf 3277077)))) (node (node (node (node (lf 548875) (lf 3260709) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1144031962022789206) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 9298239979323086733370) (lf 12819325087) (lf 12819325087)) (node (lf 134705812644037) (lf 990879888884105236) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1812045835) (lf 3211609) (lf 1812045835) (lf 1812045835)) (node (lf 11745452171) (lf 1144031961552699420) (lf 11745452171) (lf 11745452171)) (node (lf 15638077641) (lf 9298276023513268551766) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 846759199626461206) (lf 7315693645) (lf 7315693645))) (node (node (lf 7674638256168252850316) (lf 86870344319004) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 62125695688749) (lf 9372080983420424912926) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 138002668699728) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 846764697184600096) (lf 2056437) (lf 2056437))) (node (node (lf 50031738740763) (lf 981883683739484212) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819308711) (lf 102266661453876) (lf 12819308711) (lf 12819308711)) (node (lf 8120901719) (lf 5903624714399380570126) (lf 8120901719) (lf 8120901719)) (node (lf 16980353213) (lf 7969930296323065118788) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 1080950779503951900) (lf 125906229469349) (lf 125906229469349)) (node (lf 13624729795) (lf 136353267253326) (lf 13624729795) (lf 13624729795)) (node (lf 15973531814) (lf 7969840197942238478356) (lf 15973531814) (lf 15973531814))) (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511147) (lf 95668115193886) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 846758100450377748) (lf 14698504387) (lf 14698504387)) (node (lf 8523751535) (lf 846764694902669338) (lf 8523751535) (lf 8523751535))) (node (node (lf 3557007381) (lf 774706006252159006) (lf 3557007381) (lf 3557007381)) (node (lf 1080961229026295952) (lf 139649520484396) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595473) (lf 990873291277369356) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852564533) (lf 6936768495413189017636) (lf 7852564533) (lf 7852564533))) (node (node (lf 10478020865789331144716) (lf 1080966172666970119) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12416622761) (lf 7896134304032744914996) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844702937114) (lf 78071634018318) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2040049) (lf 1044956073788506192) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 1433767) (lf 1026922976333217820) (lf 1433767) (lf 1433767)) (node (lf 1630279) (lf 138553766936676) (lf 1630279) (lf 1630279)) (node (lf 16175145129) (lf 720658405899059222) (lf 16175145129) (lf 16175145129))) (node (node (lf 96216999387275) (lf 3482023) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488486564) (lf 125354929586206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 138001460477978) (lf 121510062301325) (lf 121510062301325)) (node (lf 1974385) (lf 936852081955274778) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 1080950779503951879) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 113261375242286) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 76972122390540) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466164280) (lf 7674692308155511570480) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 34636696870927) (lf 15301927012) (lf 34636696870927) (lf 34636696870927)) (node (lf 105016045559987) (lf 9372080995515052818484) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232909938719) (lf 882783598598979598) (lf 52232909938719) (lf 52232909938719)) (lf 3195149))) (node (node (node (lf 1253511) (lf 3178833) (lf 1253511) (lf 1253511)) (node (lf 11879653541) (lf 1026932871938015260) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 8855401038958056620110) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 7969714098252183502870) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 3219847) (lf 2214731789) (lf 2214731789)) (node (lf 97318524477583) (lf 9298086841542593069086) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104501263) (lf 138003474677808) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175145137) (lf 14764720154) (lf 16175145137) (lf 16175145137))) (node (node (lf 10268893333) (lf 918828887084204039) (lf 10268893333) (lf 10268893333)) (node (lf 134702859493557) (lf 8855364992568851546158) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254295) (lf 7674638245168773726220) (lf 65426915254295) (lf 65426915254295)) (node (lf 1007675) (lf 7969849227131725791292) (lf 1007675) (lf 1007675))) (node (node (lf 10625473221738958618640) (lf 927853682350473292) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 103916399665325) (lf 7896134307331279798330) (lf 103916399665325) (lf 103916399665325)) (node (lf 1777873) (lf 846758097832853524) (lf 1777873) (lf 1777873)) (lf 3227927)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 1144034161046044762) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551866527) (lf 113263388508236) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099008067021611204) (lf 7231862348601457147924) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 9597722763) (lf 3342681) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131685) (lf 1135026961187029020) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 9372026973210245202010) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 990899680227917846) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422724115) (lf 98965106622492) (lf 3422724115) (lf 3422724115)) (node (lf 11215841098488869093392) (lf 8043591158634331406380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396716465226540220488) (lf 6493893502061884063756) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2056371) (lf 855771896439357472) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236565) (lf 1144013269854748677) (lf 18143888236565) (lf 18143888236565)) (node (lf 12013854871) (lf 112162266251316) (lf 12013854871) (lf 12013854871)) (node (lf 12691900403601495359512) (lf 666610816484802574) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529118) (lf 972885277960503364) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 303109) (lf 3424565) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 1144008871808172060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 125358687682646) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 990896381558767636) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 112711552868493) (lf 3211625) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059277) (lf 98966650126366) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 1130517865612050452) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 120957016735770) (lf 8523735087) (lf 8523735087))) (node (node (lf 98966046916740) (lf 10604290078) (lf 98966046916740) (lf 98966046916740)) (node (lf 3959840803) (lf 8855401020266358947884) (lf 3959840803) (lf 3959840803)) (node (lf 16174948553) (lf 6936651388628737638412) (lf 16174948553) (lf 16174948553)) (node (lf 16980549861) (lf 990899681167441956) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454287) (lf 13691314252) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622809) (lf 8412679166894570913844) (lf 16711622809) (lf 16711622809)) (node (lf 1126020867820241098) (lf 990879888481452046) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227907) (lf 127558113624158) (lf 3227907) (lf 3227907)))) (node (node (node (lf 139271) (lf 3162439) (lf 139271) (lf 139271)) (node (lf 3825541159) (lf 13690830876) (lf 3825541159) (lf 3825541159)) (node (lf 12027664488512367419398) (lf 139654083887216) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 9150666052578913616040) (lf 891795194289274902) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113810124955787) (lf 3424627) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709976289488437388) (lf 139648580960286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 1130507970812559392) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129454063665) (lf 1044938474622779418) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7895918115861830975622) (lf 1116979577059786759) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286629) (lf 131953073193006) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973254165) (lf 6789122472035066576908) (lf 5973254165) (lf 5973254165)) (node (lf 16712114409) (lf 8560136023695180660784) (lf 16712114409) (lf 16712114409))) (node (node (lf 52231030431767) (lf 16107233392) (lf 52231030431767) (lf 52231030431767)) (node (lf 1126004372998078634) (lf 119859250413626) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364418639) (lf 972855591146553358) (lf 69825364418639) (lf 69825364418639)) (lf 3162383))) (node (node (node (lf 1253509) (lf 3293521) (lf 1253509) (lf 1253509)) (node (lf 15637815465) (lf 1144026463994478620) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 8412697195586731589710) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 990882088041611286) (lf 1958091) (lf 1958091))) (node (node (lf 5436088337) (lf 3441021) (lf 5436088337) (lf 5436088337)) (node (lf 105015105904783) (lf 8855401012569777553438) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644899552838074382) (lf 972880880249536572) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974965) (lf 990883188224344096) (lf 974965) (lf 974965))) (node (node (lf 10805780629) (lf 1080958476085460999) (lf 10805780629) (lf 10805780629)) (node (lf 103915996881045) (lf 9150548926545760272430) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511405016791359471638) (lf 990895281510252556) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056379) (lf 7969885255928744820796) (lf 2056379) (lf 2056379))) (node (node (lf 1297054836503805968) (lf 963883578881130574) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 103916332548268) (lf 9150512904345811009594) (lf 103916332548268) (lf 103916332548268)) (node (lf 120960776274080) (lf 972858889278275604) (lf 120960776274080) (lf 120960776274080)) (lf 3195163))))) (node (node (node (node (node (lf 286725) (lf 3211553) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 1117005966212005966) (lf 2617548835) (lf 2617548835)) (node (lf 138551150149804) (lf 9150548933142830039098) (lf 138551150149804) (lf 138551150149804)) (node (lf 59930430971941) (lf 6125039689778361270292) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1646737) (lf 3473749) (lf 1646737) (lf 1646737)) (node (lf 3959808043) (lf 1135020364117164060) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 9372081009808703979598) (lf 14027399367) (lf 14027399367)) (node (lf 1126030764565676202) (lf 990888685111476246) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 14026940559) (lf 3383707) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959783715651750) (lf 9298140884738121613342) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532684431) (lf 936853182742134846) (lf 131405532684431) (lf 131405532684431)) (node (lf 974947) (lf 6936804522011184791584) (lf 974947) (lf 974947))) (node (node (lf 14564139161) (lf 11677319175) (lf 14564139161) (lf 14564139161)) (node (lf 9002857885867424759972) (lf 9150566940944269787182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 990906276626694156) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065690684) (lf 972880879913992252) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1138823) (lf 3440941) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044227608580) (lf 810734797835190300) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1144019321196232862) (lf 136353133035596) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16040927431) (lf 792714904586289172) (lf 16040927431) (lf 16040927431))) (node (node (lf 909820592747806859) (lf 3490139) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 33538124849165) (lf 1144046255204073500) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 9372081032898448162936) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 990910675344359446) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 119855693643804) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 113261241024556) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226405969936) (lf 6124985642184786214924) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8121131109) (lf 936836689732173856) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025421) (lf 12482723847) (lf 33537051025421) (lf 33537051025421)) (node (lf 104465954029718) (lf 131953475846196) (lf 104465954029718) (lf 104465954029718)) (node (lf 16711885001) (lf 990874390923231246) (lf 16711885001) (lf 16711885001)) (node (lf 17114718399) (lf 990910678565584966) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1613957) (lf 3309881) (lf 1613957) (lf 1613957)) (node (lf 1324083581831888902) (lf 12080021532) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 97926681079912863791333380) (lf 125358956118106) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757233557544) (lf 891794096388620308) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 918828891648401540) (lf 3457387) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304812916909) (lf 102265185058846) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124497688531337228) (lf 1130506870629826582) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175194287) (lf 846773490995822618) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256777027746147745798) (lf 927828393717252126) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12148170915) (lf 9372062976718496792620) (lf 12148170915) (lf 12148170915)) (node (lf 745555) (lf 747674506507796492) (lf 745555) (lf 745555)) (node (lf 8121147479) (lf 990910676418101286) (lf 8121147479) (lf 8121147479))) (node (node (lf 52229017165847) (lf 14362402902) (lf 52229017165847) (lf 52229017165847)) (node (lf 34638576115755) (lf 9150566944242804670516) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853197) (lf 6936804512115580141582) (lf 14832853197) (lf 14832853197)) (lf 3383707))) (node (node (node (lf 335889) (lf 3342663) (lf 335889) (lf 335889)) (node (lf 3825606697) (lf 16107044892) (lf 3825606697) (lf 3825606697)) (node (lf 13893165251) (lf 8043708269816829296716) (lf 13893165251) (lf 13893165251)) (node (lf 909411) (lf 1044917583901573142) (lf 909411) (lf 909411))) (node (node (lf 7600842271574581174406) (lf 3375481) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 91277957943850287122169894) (lf 9150503881753393463326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 1130500274633703462) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194289) (lf 120959432949786) (lf 16175194289) (lf 16175194289))) (node (node (lf 5972893719) (lf 1134993976576671774) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025196665124454420) (lf 7896125293534955274286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1531287650886516756) (lf 990879888347234316) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 16712016057) (lf 990895284463042616) (lf 16712016057) (lf 16712016057))) (node (node (lf 105014031999119) (lf 16912523388) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064438813) (lf 139650460008506) (lf 33539064438813) (lf 33539064438813)) (node (lf 12913288357382309134366) (lf 7305586274501646270484) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3178773)))) (node (node (node (node (lf 286727) (lf 3178789) (lf 286727) (lf 286727)) (node (lf 12013838499) (lf 1080981565829988359) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705567) (lf 8855419042361449857082) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076771388835266596) (lf 7231844334202947633172) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7379454317793767374980) (lf 3424599) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 1080981565829988380) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 9371927891819419615318) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 7305757412386998288406) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879587985) (lf 3506559) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959233624260750) (lf 9298239963929923944478) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074416656526) (lf 1130517868833275972) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 811059) (lf 7674692299359418548256) (lf 811059) (lf 811059))) (node (node (lf 50029725442067) (lf 918833288956182580) (lf 50029725442067) (lf 50029725442067)) (node (lf 9002857885867424645268) (lf 9371972905825460846638) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118761685827734) (lf 120955675066380) (lf 118761685827734) (lf 118761685827734)) (node (lf 16980549821) (lf 120959030509630) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1597579) (lf 3408175) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 963857187447488540) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 119860592590926) (lf 13356277955) (lf 13356277955)) (node (lf 15973810374) (lf 828743701605318676) (lf 15973810374) (lf 15973810374))) (node (node (lf 42333143965709) (lf 3342687) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238057828838834188) (lf 94568603549726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198019) (lf 137998238957582) (lf 13893198019) (lf 13893198019)) (node (lf 15906480301) (lf 747685501624123418) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 138547391594524) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328744) (lf 131952938975276) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14027448521) (lf 7231790286609372577804) (lf 14027448521) (lf 14027448521)) (node (lf 1024117) (lf 1044956070567280672) (lf 1024117) (lf 1024117))) (node (node (lf 33537050976269) (lf 927843786880041018) (lf 33537050976269) (lf 33537050976269)) (node (lf 1405154423310975000) (lf 8043699249423435006004) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 52232909840411) (lf 846754799297970190) (lf 52232909840411) (lf 52232909840411)) (node (lf 2089201) (lf 972891875030270032) (lf 2089201) (lf 2089201)))) (node (node (node (lf 319495) (lf 3473723) (lf 319495) (lf 319495)) (node (lf 1384615) (lf 1116991671687872540) (lf 1384615) (lf 1384615)) (node (lf 1026930679425286276) (lf 139652607492186) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016101) (lf 972858889681436692) (lf 16712016101) (lf 16712016101))) (node (node (lf 81605370651179753903570950) (lf 3375473) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130303739076749) (lf 113260301500446) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 137998776385558) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718415) (lf 846777889042399258) (lf 17114718415) (lf 17114718415))) (node (node (lf 118207768879251) (lf 981871589111578654) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466515) (lf 102266258800686) (lf 1466515) (lf 1466515)) (node (lf 14698602707) (lf 936825693675929612) (lf 14698602707) (lf 14698602707)) (node (lf 66528440164409) (lf 7010609521500759752752) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 17044242358287) (lf 14630838362) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124558541550600218) (lf 9372026952319524274228) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553297944780) (lf 7305793436785970806798) (lf 138553297944780) (lf 138553297944780)) (lf 3260681))) (node (node (node (lf 598057) (lf 3490125) (lf 598057) (lf 598057)) (node (lf 11879653543) (lf 927853678659469340) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 9150566957436944203852) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 7010483406417541988374) (lf 811051) (lf 811051))) (node (node (lf 2214731791) (lf 3473785) (lf 2214731791) (lf 2214731791)) (node (lf 105015240155307) (lf 8412643126002923978782) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523106831) (lf 1130506872374657072) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177937) (lf 114355518177306) (lf 16175177937) (lf 16175177937))) (node (node (lf 3825475609) (lf 11543814188) (lf 3825475609) (lf 3825475609)) (node (lf 103915996995749) (lf 9371864819434403758126) (lf 103915996995749) (lf 103915996995749)) (node (lf 65427317923927) (lf 990882087370522636) (lf 65427317923927) (lf 65427317923927)) (node (lf 1024123) (lf 990910677626060856) (lf 1024123) (lf 1024123))) (node (node (lf 855771900802154638) (lf 17046741118) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570810925) (lf 8412634134196832010298) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810641) (lf 747678904554307604) (lf 1810641) (lf 1810641)) (lf 3293461)))) (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 1026940570734198874) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114325179) (lf 9372026955618059157562) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644005) (lf 720657310548230164) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 2885787659) (lf 3227993) (lf 2885787659) (lf 2885787659)) (node (lf 12550758563) (lf 1026940568519524380) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 9372062999808240975958) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 7969849206241004863510) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 86863432089607) (lf 1204243) (lf 1204243)) (node (lf 62125695688745) (lf 95669054717996) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434573) (lf 120960775381080) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007251) (lf 8560136014899087638560) (lf 2007251) (lf 2007251))) (node (node (lf 50031738707987) (lf 1026919680013271092) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819308695) (lf 7600896326860307644468) (lf 12819308695) (lf 12819308695)) (node (lf 5973401625) (lf 6493920524759159963662) (lf 5973401625) (lf 5973401625)) (node (lf 139104664395965) (lf 990906280384790596) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 1134993975837704220) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 138552290541646) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 990895282047123476) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 7527055295275178770462) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504331) (lf 1130506870495608852) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 855771894291628058) (lf 7584211023) (lf 7584211023))) (node (node (lf 83417800140907063963435012) (lf 810734803271188510) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961228892078224) (lf 8855355984270085161004) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14027432137) (lf 666609716973174796) (lf 14027432137) (lf 14027432137)) (node (lf 958517) (lf 6936804524210208047140) (lf 958517) (lf 958517))) (node (node (lf 10478020867438799912972) (lf 1080966174210916410) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12416622745) (lf 8855364995867386429492) (lf 12416622745) (lf 12416622745)) (node (lf 12765696388194831515674) (lf 1044913185855062030) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 139654890193136) (lf 1044949469739335760) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 1080966172666970140) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 139653278580836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016073) (lf 792716001010728982) (lf 16712016073) (lf 16712016073))) (node (node (lf 113810124972175) (lf 3539313) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707655931444491223180) (lf 131951999451166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 14764761114) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913489) (lf 972880879511109658) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532435) (lf 1080950781048127518) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638579237) (lf 117659421818926) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569875) (lf 1044912086343434252) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543863466033208) (lf 7969840213335401267248) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 52228882915343) (lf 16107044869) (lf 52228882915343) (lf 52228882915343)) (node (lf 9224227824150620029098) (lf 112162668904506) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451407) (lf 990900779202691086) (lf 69825364451407) (lf 69825364451407)) (lf 3244301))) (node (node (node (lf 1384583) (lf 3211601) (lf 1384583) (lf 1384583)) (node (lf 12416524453) (lf 1080976068271767580) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 9150548944137946316878) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 990879889018322966) (lf 1941707) (lf 1941707))) (node (node (lf 3288473613) (lf 3375485) (lf 3288473613) (lf 3288473613)) (node (lf 105015240155279) (lf 9371873817837565493278) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465414) (lf 936849884207251512) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789224625) (lf 127558113624090) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805780631) (lf 981879285692973100) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 9298086850338686091310) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 990888684440387596) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072827) (lf 855787289602146364) (lf 2072827) (lf 2072827))) (node (node (lf 10625473221738958618640) (lf 1026932871938015239) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100906021045) (lf 8043708259921224646714) (lf 139100906021045) (lf 139100906021045)) (node (lf 14564335777) (lf 855765297221812244) (lf 14564335777) (lf 14564335777)) (lf 3277079)))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 1080989262411497479) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 117661435084876) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611172) (lf 990882087907393556) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 11476770955) (lf 3359067) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 1144034160575987740) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996995) (lf 9372063002007264231514) (lf 5167996995) (lf 5167996995)) (node (lf 16175177957) (lf 882787996645490710) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 1089564) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 9371756731943835041836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396576851988690042896) (lf 990869992742436876) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 990899680899006496) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 1144013270325116980) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819161239) (lf 113261777895476) (lf 12819161239) (lf 12819161239)) (node (lf 14564384969) (lf 675618011176157198) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529086) (lf 8560262135479863541828) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 565253) (lf 3178809) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 11677319196) (lf 1368103) (lf 1368103)) (node (lf 6778560579) (lf 131955757547606) (lf 6778560579) (lf 6778560579)) (node (lf 66527500738633) (lf 855765299369590804) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 774698310208405636) (lf 3260777) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511141) (lf 7600869293167915466782) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531386436) (lf 120956211978260) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449731119) (lf 87967238717466) (lf 7449731119) (lf 7449731119))) (node (node (lf 98966248267908) (lf 10603446279) (lf 98966248267908) (lf 98966248267908)) (node (lf 3959840787) (lf 9298122878036193493036) (lf 3959840787) (lf 3959840787)) (node (lf 16174948497) (lf 7010438364923710062604) (lf 16174948497) (lf 16174948497)) (node (lf 16980549813) (lf 6936768496512700645414) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636831121435) (lf 13825515598) (lf 34636831121435) (lf 34636831121435)) (node (lf 1116994424494424216) (lf 8855401024664405458996) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 137453719216338) (lf 720654012013346830) (lf 137453719216338) (lf 137453719216338)) (lf 3293443))) (node (node (node (lf 204807) (lf 3211591) (lf 204807) (lf 204807)) (node (lf 7046766631) (lf 13825064988) (lf 7046766631) (lf 7046766631)) (node (lf 118211393167559) (lf 138555109113976) (lf 118211393167559) (lf 118211393167559)) (node (lf 909421) (lf 936831191234068502) (lf 909421) (lf 909421))) (node (node (lf 113811198828687) (lf 3473779) (lf 113811198828687) (lf 113811198828687)) (node (lf 1433647) (lf 7600977379558972555294) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1130517866417356832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992464) (lf 882809985133166618) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253401) (lf 1116979578067157022) (lf 1253401) (lf 1253401)) (node (lf 33538930286613) (lf 136351119769646) (lf 33538930286613) (lf 33538930286613)) (node (lf 1531287650886631492) (lf 6936696424625011425292) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 16712114393) (lf 990899681972748336) (lf 16712114393) (lf 16712114393))) (node (node (lf 52231030431759) (lf 16643981317) (lf 52231030431759) (lf 52231030431759)) (node (lf 1548349) (lf 125356808634426) (lf 1548349) (lf 1548349)) (node (lf 52232641437727) (lf 120955809284110) (lf 52232641437727) (lf 52232641437727)) (lf 3211535))) (node (node (node (lf 1384581) (lf 3342673) (lf 1384581) (lf 1384581)) (node (lf 15637881001) (lf 963883575726948380) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 9150566958536455831630) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 738672808569372694) (lf 1958059) (lf 1958059))) (node (node (lf 5436219409) (lf 3473789) (lf 5436219409) (lf 5436219409)) (node (lf 105015105872015) (lf 9150548917749667250206) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 1130522266342981692) (lf 114912858300559) (lf 114912858300559)) (node (lf 958563) (lf 6936768493214165762080) (lf 958563) (lf 958563))) (node (node (lf 12416393365) (lf 1116987274514333740) (lf 12416393365) (lf 12416393365)) (node (lf 134702859460773) (lf 9298122879135705120814) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038389123694614) (lf 846753702068322316) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 990900782289698876) (lf 2072701) (lf 2072701))) (node (node (lf 10805829785) (lf 963883575726948359) (lf 10805829785) (lf 10805829785)) (node (lf 1135011022429913260) (lf 9298086856935755857978) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 120956211380244) (lf 827491) (lf 827491)) (lf 3375389))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 1135020364721520718) (lf 2885984291) (lf 2885984291)) (node (lf 1564735) (lf 9298122885732774887482) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 6493974571253223391252) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1384601) (lf 3490133) (lf 1384601) (lf 1384601)) (node (lf 11745468587) (lf 1144027563506122780) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 8855419057754612645974) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 792716004097916950) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 3408255) (lf 10805715085) (lf 10805715085)) (node (lf 8781442908838841073806) (lf 9371927861033094037534) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074416656582) (lf 138003474792510) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974931) (lf 7969822190140798730272) (lf 974931) (lf 974931))) (node (node (lf 7969822190145161576596) (lf 1080959575597105159) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9002857885867424759956) (lf 9298140893534214635566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118761685926086) (lf 936825694615896076) (lf 118761685926086) (lf 118761685926086)) (node (lf 14020088513050675347516) (lf 120958896291900) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 10603446300) (lf 95119098552483) (lf 95119098552483)) (node (lf 1597507) (lf 138552156323916) (lf 1597507) (lf 1597507)) (node (lf 16040927399) (lf 6936804515414115024916) (lf 16040927399) (lf 16040927399))) (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 1135043453861691420) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980291) (lf 792710506875322380) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 120956346155030) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 125353251864604) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833321) (lf 117659287601196) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858317001) (lf 6493920523659648335884) (lf 114912858317001) (lf 114912858317001)) (node (lf 991349) (lf 990910676015448096) (lf 991349) (lf 991349))) (node (node (lf 18143888187405) (lf 918836587491065914) (lf 18143888187405) (lf 18143888187405)) (node (lf 104465551376534) (lf 136351522422836) (lf 104465551376534) (lf 104465551376534)) (node (lf 16711884953) (lf 675618015739559950) (lf 16711884953) (lf 16711884953)) (node (lf 140204511707326) (lf 972886377472131142) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 11342766243) (lf 927840484519739420) (lf 11342766243) (lf 11342766243)) (node (lf 125907840311491) (lf 131956025983066) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282196226605859799080) (lf 990906277163565076) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 1171471) (lf 3506539) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 9150422816960100646942) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 1130507970141470742) (lf 114912724082829) (lf 114912724082829)) (node (lf 2089199) (lf 936845484885409818) (lf 2089199) (lf 2089199))) (node (node (lf 10256777031044749778950) (lf 963857190602063902) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12148170899) (lf 9372080991117006307372) (lf 12148170899) (lf 12148170899)) (node (lf 680003) (lf 792710503452590092) (lf 680003) (lf 680003)) (node (lf 8523800663) (lf 120957419896870) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636831121423) (lf 14630469637) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638576115739) (lf 8855464075059188760628) (lf 34638576115739) (lf 34638576115739)) (node (lf 16980353243) (lf 990895281644470286) (lf 16980353243) (lf 16980353243)) (lf 3178761))) (node (node (node (lf 598033) (lf 3375437) (lf 598033) (lf 598033)) (node (lf 7046832169) (lf 16643981340) (lf 7046832169) (lf 7046832169)) (node (lf 14430036163) (lf 9298086866831360507980) (lf 14430036163) (lf 14430036163)) (node (lf 909387) (lf 6493974572352735019030) (lf 909387) (lf 909387))) (node (node (lf 7600842271574514024582) (lf 3408249) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91277957943850287122169870) (lf 9298077834343338311710) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 1130506871703568422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177961) (lf 107758448312346) (lf 16175177961) (lf 16175177961))) (node (node (lf 2214797333) (lf 1144001175697211422) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593222676) (lf 8043699246124900122670) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 720652912501719052) (lf 1761367) (lf 1761367)) (node (lf 16711884985) (lf 990899682509619256) (lf 16711884985) (lf 16711884985))) (node (node (lf 87971601760398) (lf 16912449543) (lf 87971601760398) (lf 87971601760398)) (node (lf 68723570860077) (lf 7600977394952135344186) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832836817) (lf 990874391325884436) (lf 14832836817) (lf 14832836817)) (lf 3195157)))) (node (node (node (node (lf 548871) (lf 3195173) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 1117010364258517078) (lf 11476983971) (lf 11476983971)) (node (lf 69823216607263) (lf 9150566947541339553850) (lf 69823216607263) (lf 69823216607263)) (node (lf 130307766132933) (lf 7674566191972782178324) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1138699) (lf 3490135) (lf 1138699) (lf 1138699)) (node (lf 11745452195) (lf 1117010363385823260) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 9371972927815693402198) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 7969840199041750106134) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027071633) (lf 3539327) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 9372026940224896368670) (lf 1450033) (lf 1450033)) (node (lf 1071971074416623758) (lf 1130522267685158992) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 679987) (lf 7969840204539308245024) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 927840488210939956) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819308723) (lf 9298276001523035996206) (lf 12819308723) (lf 12819308723)) (node (lf 118211594469526) (lf 1044956069225103372) (lf 118211594469526) (lf 118211594469526)) (node (lf 16980484317) (lf 7674737355146901635140) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1335443) (lf 3457327) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 981871586225405980) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624713411) (lf 125358150811726) (lf 13624713411) (lf 13624713411)) (node (lf 15973810342) (lf 7010609506107596963860) (lf 15973810342) (lf 15973810342))) (node (node (lf 42334217805837) (lf 3514795) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 9150359766565317345310) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698537163) (lf 1130507969604599822) (lf 14698537163) (lf 14698537163)) (node (lf 9298240007367613317292) (lf 792721498568917018) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1677893651) (lf 139646903238684) (lf 1677893651) (lf 1677893651)) (node (lf 8855234388183685070992) (lf 136350985551916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948559) (lf 7674512144379207122956) (lf 16174948559) (lf 16174948559)) (node (lf 8389566517) (lf 1044923081460269088) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478020867438799962132) (lf 1026922978548154426) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11511308765289616048152) (lf 8855355988668131672116) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696389844703002698) (lf 855761998686928910) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2072825) (lf 8560262142076933308496) (lf 2072825) (lf 2072825)))) (node (node (node (lf 581639) (lf 3506491) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 1144013269854748700) (lf 11745419427) (lf 11745419427)) (node (lf 1026932878448541828) (lf 131956697071716) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241449) (lf 120956211937300) (lf 15638241449) (lf 15638241449))) (node (node (lf 81605370723245044522893318) (lf 3408241) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304812884109) (lf 117658348077086) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 137999446966298) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 120958627545114) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671562903) (lf 1026907585385365534) (lf 10671562903) (lf 10671562903)) (node (lf 12550824099) (lf 9297996778346138517550) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 972854491231764492) (lf 14430134467) (lf 14430134467)) (node (lf 66527500640313) (lf 7231970450385677025328) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 34636696870935) (lf 15301640197) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178115550791936065562) (lf 9298276004821570879540) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909938767) (lf 7674728318260832927758) (lf 52232909938767) (lf 52232909938767)) (lf 3293449))) (node (node (node (lf 79791760605869320014184452) (lf 3457359) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 963882476215304220) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 9298185946023162839116) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 7231844335302459260950) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 3506553) (lf 3288473615) (lf 3288473615)) (node (lf 97318524510351) (lf 8855364983772758523934) (lf 97318524510351) (lf 97318524510351)) (node (lf 61029271347279) (lf 1130522265537675312) (lf 61029271347279) (lf 61029271347279)) (node (lf 16175177905) (lf 120960775290906) (lf 16175177905) (lf 16175177905))) (node (node (lf 5972959257) (lf 11543830572) (lf 5972959257) (lf 5972959257)) (node (lf 103916265447589) (lf 7896134300734210031662) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 990883186882166796) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040507) (lf 120958627856440) (lf 1040507) (lf 1040507))) (node (node (lf 104464276177038) (lf 17046683655) (lf 104464276177038) (lf 104464276177038)) (node (lf 68723570810909) (lf 9150503897146556252218) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832771233) (lf 792714901499101204) (lf 14832771233) (lf 14832771233)) (lf 3162391)))) (node (node (node (node (lf 548883) (lf 3326245) (lf 548883) (lf 548883)) (node (lf 55528357404707) (lf 1080983766262743130) (lf 55528357404707) (lf 55528357404707)) (node (lf 105015911243935) (lf 9372062984415078187066) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108474179749) (lf 8560009907512451268628) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812062219) (lf 3277145) (lf 1812062219) (lf 1812062219)) (node (lf 12550758539) (lf 1080983764853276700) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769540) (lf 9372081014206750490710) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501005) (lf 990896381692985366) (lf 8389501005) (lf 8389501005))) (node (node (lf 1543675923) (lf 94566925828124) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688721) (lf 9371729710346070769708) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843434513) (lf 14764761182) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007219) (lf 7969849211738563002400) (lf 2007219) (lf 2007219))) (node (node (lf 50031738707979) (lf 1080962875541815348) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416508055) (lf 8855274923874838855732) (lf 12416508055) (lf 12416508055)) (node (lf 8120901705) (lf 6936642382528994508814) (lf 8120901705) (lf 8120901705)) (node (lf 9335178535360133824700) (lf 936856480941473860) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 106501) (lf 3309875) (lf 106501) (lf 106501)) (node (lf 6641602578041397330052) (lf 1144001175226662940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161633475) (lf 139651802185806) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 846758100114833428) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000834017453136398098436) (lf 3457381) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915460059301) (lf 7895990176750040891422) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 855765299705135124) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 936836688792256538) (lf 7584210991) (lf 7584210991))) (node (node (lf 83572884127876) (lf 837756401035460638) (lf 83572884127876) (lf 83572884127876)) (node (lf 1466419) (lf 9298077842039919706156) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 8559955859918876213260) (lf 16174948557) (lf 16174948557)) (node (lf 16712114405) (lf 990893084097576996) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302559) (lf 1144016568860000314) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 9371873829932193398836) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825607806998102042) (lf 6936696425724523053070) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162371) (lf 120960775340120) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1630343) (lf 3359043) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 1116994970222805020) (lf 2751782949) (lf 2751782949)) (node (lf 12027628456416746422278) (lf 136355548954736) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16712016041) (lf 846759197344481302) (lf 16712016041) (lf 16712016041))) (node (node (lf 113811198713999) (lf 3359091) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709976289488486540) (lf 136350046027806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 16846127130) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856716849) (lf 120958896013338) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429642899) (lf 1116979577059786757) (lf 14429642899) (lf 14429642899)) (node (lf 31339638579221) (lf 119858445107246) (lf 31339638579221) (lf 31339638579221)) (node (lf 981902380672499858) (lf 6125039685380314759180) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643491687329514818043960) (lf 990895283926171696) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 52231030431771) (lf 16107217008) (lf 52231030431771) (lf 52231030431771)) (node (lf 1126004373065261234) (lf 113262180548666) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 52232909873183) (lf 990906276760911886) (lf 52232909873183) (lf 52232909873183)) (lf 3260685))) (node (node (node (lf 1646727) (lf 3244369) (lf 1646727) (lf 1646727)) (node (lf 15637749925) (lf 1117004865827602460) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 9298122896727891165262) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 720658410059857942) (lf 1941675) (lf 1941675))) (node (node (lf 5435957261) (lf 3391869) (lf 5435957261) (lf 5435957261)) (node (lf 131404458762415) (lf 8043744273325080887326) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364581849158054887438) (lf 138003474743352) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16174948529) (lf 127550328913946) (lf 16174948529) (lf 16174948529))) (node (node (lf 12416393367) (lf 1026915281966759980) (lf 12416393367) (lf 12416393367)) (node (lf 134702591025317) (lf 9371873826633658515502) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 792710506539778060) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089211) (lf 990899682778054716) (lf 2089211) (lf 2089211))) (node (node (lf 1297054836638056472) (lf 1080976068271767559) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 139100906021037) (lf 8412643141396086767674) (lf 139100906021037) (lf 139100906021037)) (node (lf 1777825) (lf 882786895388688404) (lf 1777825) (lf 1777825)) (lf 3293463)))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1117018060839911524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 119860458373196) (lf 17114325167) (lf 17114325167)) (node (lf 1062977070777794724) (lf 990883187419037716) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 13624254603) (lf 3391835) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350181) (lf 1117018059967332380) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107537483) (lf 9372081016405773746266) (lf 6107537483) (lf 6107537483)) (node (lf 16175177933) (lf 891795195900248086) (lf 16175177933) (lf 16175177933))) (node (node (lf 3422740499) (lf 229383) (lf 3422740499) (lf 3422740499)) (node (lf 11216124826914660876304) (lf 102266124582956) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901283135817486237712) (lf 666609712409772044) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 137455329755314) (lf 882793494203629600) (lf 137455329755314) (lf 137455329755314))) (node (node (lf 33537319477275) (lf 1144013269854748679) (lf 33537319477275) (lf 33537319477275)) (node (lf 104465954128038) (lf 117659824472116) (lf 104465954128038) (lf 104465954128038)) (node (lf 16711885015) (lf 5903633721598635327502) (lf 16711885015) (lf 16711885015)) (node (lf 14093884496544902398014) (lf 120959433162820) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1155205) (lf 3211577) (lf 1155205) (lf 1155205)) (node (lf 10846892702916925472774) (lf 963865983540641820) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5167980613) (lf 136353804124246) (lf 5167980613) (lf 5167980613)) (node (lf 66527500738601) (lf 990899680093700116) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918813498284261508) (lf 3309929) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390243469) (lf 8855247890182446678046) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 138003474448404) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1974511) (lf 1044923081459761178) (lf 1974511) (lf 1974511))) (node (node (lf 1237015) (lf 10604306462) (lf 1237015) (lf 1237015)) (node (lf 11289668610479358230546) (lf 9371909854331165917228) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8855378520966094717072) (lf 990874390789013516) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16443547829) (lf 990893084231794726) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165851) (lf 13825064967) (lf 52229017165851) (lf 52229017165851)) (node (lf 1531963) (lf 9150548929844295155764) (lf 1531963) (lf 1531963)) (node (lf 137453719216330) (lf 6936714440123032567822) (lf 137453719216330) (lf 137453719216330)) (lf 3416479))) (node (node (node (lf 335879) (lf 3227975) (lf 335879) (lf 335879)) (node (lf 3288670245) (lf 14362001436) (lf 3288670245) (lf 3288670245)) (node (lf 13893181639) (lf 139654620758136) (lf 13893181639) (lf 13893181639)) (node (lf 893027) (lf 972859988789903382) (lf 893027) (lf 893027))) (node (node (lf 6420178585566483398790) (lf 3506547) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189349391) (lf 7896125284738862252062) (lf 26941189349391) (lf 26941189349391)) (node (lf 8117504253868195217548) (lf 138003474546720) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992432) (lf 972881979022753818) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677910037) (lf 1134993975837704197) (lf 1677910037) (lf 1677910037)) (node (lf 31339638464533) (lf 138550143057966) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531287650886631444) (lf 7231844329804901122060) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 16712114361) (lf 990906279042613296) (lf 16712114361) (lf 16712114361))) (node (node (lf 88521357582479) (lf 16644087928) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 131953878499386) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418591) (lf 5903633724897170210836) (lf 69825364418591) (lf 69825364418591)) (lf 3244303))) (node (node (node (lf 1646725) (lf 3375445) (lf 1646725) (lf 1646725)) (node (lf 1400875) (lf 981897974504865820) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 9298140911126400680014) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 990883187553255446) (lf 2056395) (lf 2056395))) (node (node (lf 9731956877) (lf 3506557) (lf 9731956877) (lf 9731956877)) (node (lf 131403384938639) (lf 9298122870339612098590) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 138003474776124) (lf 114912858267791) (lf 114912858267791)) (node (lf 958547) (lf 7674638256163890004000) (lf 958547) (lf 958547))) (node (node (lf 14563877013) (lf 1135001673023848492) (lf 14563877013) (lf 14563877013)) (node (lf 134702859460757) (lf 9371909855430677545006) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 990899679556829196) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436586065756268) (lf 891816086621175868) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805829777) (lf 963883579015348302) (lf 10805829777) (lf 10805829777)) (node (lf 138551150198964) (lf 9371873833230728282170) (lf 138551150198964) (lf 138551150198964)) (node (lf 811075) (lf 81370168901652) (lf 811075) (lf 811075)) (lf 3391773))))))
set_option maxRecDepth 524288 in
private def p34144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448e020804306820edc1c45109a21201ba890c2ef05ea0f6a88fc07900fa0caa88ec6bf0c5d196639b86590c3522de46988b68fb7012447887db0199446e3bb877b05ea10923e5c8e30f9601ba88cc87d03ea214c40551178a4643be877806ea22b2acc2058ac4a1e301bc878821ea2271cac34885fd07120e1c10983dd0c161e04888c8b511d623ea887c8910fdf23c43f745a78b4e023287bc18121ed236647c88d90e2144360fa90fda1fa1fca3f3c8f30fcd442e03780b122131f4c3e45107822e050a29ec53d011944162058b5ea207014c02a83a6a2031ccc46dc8eb11b61c4287fc8f10fb543f64718806a1d343f48748c8aa1fb17442ed8c7ea1f721d43e9c8f30fa543e60ac83a2a1ef043404650f5821e0232879c87f0abd43c640787c8a1df43bc3e54895912a43be47188769023238c40850ed820a0232875c7190b3e1622874c5d518ed439e0b181710af143967e5872d0cc21dfa871c3cd21b616da870c54d086a11aa86fc7790d9a1e9a86ec351069e422286dc85110aa229a446c8eb111921c64578870a01b1dcc0c7900ca1b3215442850d78cea19cc28385f30b194356234862c9207240c423879d8ede1e7438483c8a1a7400447a50d182060382840c6ff2101433e13c83bca19b02bc22184c28a1714ac28550cb894a1372864c48f0119431e40487cd8f9a01ba7e1c77b0d060a5414b8fc29083201c4718840908b22ac42250c58a9615e23e2c6b30f89430e359879a918b2314338508b8ef61c741a783512116170a47bc77b0b7a1c741ed47bf8f7e23da860c5150dc142fe1a49066a17b0a4434250bb81ba14323e2c7710dfe1f14840509ba136223285cc28b20b922763bd84190d9e1e9a3e2c89d0f361f1437d88f50efd42de482889ca1031dc42d985b10cce42023d0c76f0f4142d63bd829707b142ce2348fbea1631ae43d050af8d86409a37fc76d1206241c3e287bf11ea227c37f4fdb8ef63f6a37fc5b30b62198437f877ea15b0a5c855c41320fd41763bd834920b942a63bd834908260f5a853c77b08361e9a415c15903d10cc6827882a865b0cc4041832ca14b1dec20a87a6a1471dec7e750a182b20e9a84fc1590b1942763618684a13723ac48444ad896212b401a50998d9211a43195071894a41c284bc6970f131cb43c448c18f8a230433847878f0e229633888f5120a23023e1c7c31149425634b90938baa1dbc848877f11ea1f1444e89031fdd42462ea84a30d721dbc37d86ff0f363ffc2d7508f91f2227a846c4b5211712cc01a50898956129c01a50878f363ffe7ff889ea10b0fdc35582d2a1070bc419950818e0e1e6a83fc77b06920f6a83ec7470bb61e6a83dc8fd10d7234c43550798d1e145424d80af098141de36f907591ee23e446750739f8a2332838c6ad204d41be359906d8ede1e72835c73b0d461872834c0dd0522105c184506782b20e82832d04f1205418e14282e4a0c30a0418982e4a0971e8c82582e4a0bf19c445188d31189417620983d49fef3fdc3d1505b8cc619bc37082df09f141662a681590b1d1e6e3b7879aa0ab16bc26090551139415e4819055920a219a829c1850779414644e904f920a23d2417c8d3105d41363b7828508160bac3d1904b905e234c485504981ce0394014808102b5411e1d8806f10861f3646587cca08b0d3438f812907410e36021826b041608ea1c1c3830e2e0e3205ec03f058602f2821c167023204d40fb90418fce23cc402503f8a9a16f281ec12502461c7a030c06500c2024c058503b86860f5281cc341074140de0208739027940d638e8586a06701040be808ca06318ac342502f8e7e0e1a816c20b047140ae02b8433094a11aa814c483090a1372813c77b05161a12812c6c920471294342502180aa09bc046501f84ca0eb280ec2870d5a12a4342501b8302080280cc0570912023280bd015017e1ab41695015807e02f2407c8f3101d216e478885aa02714d404650118f8a23d43c3500f8eda211c42787c50f8623d445285b10b661bfc3308786a01b0f3c38785b48f8308741f587c0a017124c0465009a0121e1c47a87c5108e235c1e4866d0e21402632f86630e220f24803c8db11d6212a802c121027516ee3bc85ba90d31dbc2068fed1fc21e8a3e0c4430e6202bc2fe860d116a1f04412886920070ab433784c2918f21b433887c3118d400648288469fff1efc4834ffd82b207ba7e0cfc10b853fee2318034855b1a6c1564ff98ede102c35d82850f423fde7f083cc9fb317f439986951fb13fd60ac85889fe70d0c1c54ff18ef212a42e04fef8ede1ae4251879b0e0e16ba7f6c76f081a06241f2828307993fae0c983d09fd30d2438f47858f0a198c1e44fe78ef215342ddc4af0b753f463bc8fd09fcb1cbc34c83ed0f013f8e3bd834907a93f7e3b78fdf0f8a23d43c186fb0e021e7c1e58fe1920e212647c88489fbf1dbc423890307961c243cf42ad815e0ab27eec33907913f6e1a4829107a93f6610e860c9faf1dbc44e889f0f8a1efc47a89070efe19743cd4fd583260a142d8870f07a13f4e3ed88f110e53f462578fcf8a9a170a461c76f0d760a043ce8671120e23e44614fcd8e461a5c3c04fcb8ee215142d74fc9885a120c39b844c9f8f1dc40c983cc9f8b24144814fc38b823f062a9855500693efe36582530c653ef604080870669) (ReplayFast.packedGroup 6 0x46ce31a84530c5946c631a85910ea146be8328780a35b083411b51ab82660fbc2b187812353221c47f51a7885a11aa8d2c78121a60f2a8d1c4430aba12f44358884a3430624883519f8e4a152c2c99180a33b1b1c243919b892a18b28ccc6330c5a09c432d51978d22424a8cac8ff0efd464e1b58138a323153422e859d0b0d463e84785aea31b0fbc3c0518b8e5a44aa8c4c5930aed461e46c8906a30b0a44186518387520e128b4c6a322d14606221904ca2ff1efc473478789361e1a8bec51309e945ee41987c890a31034428889ea2f30ce41e55177a07a04e2824c693209141368268fcaa2eb241c8478fcaa2e741443c051718d321e02478d08f0f7e23c28b7c739070d45b60a2916b8fde1ef28b4c73b0c35459e29484a50a0d459630491638aba458644388b8a2571a5c3bf5107850a441a890d0510efd444e25785c70b81441e1f4878121ef434c1e650e5820a0392871c86f114541862a5849f0b5d416e2e285c08f0f1db414283e90f0d411e1329046a0ab128c2d7504d8aba412e44188a0a093110c3045043850a0f4280bc10301c9142633d8508a01b1edc3de50098b261d427e5c49f1f953fbe3b691129fd71dcc8714fd58d7a416a7e0c76f209538163b890549a9710247ea49058eda40223c2c76d0f0923e6028916091e7127c80648f18eda4392475c19b208523a63bc8fc091c700fc80b48e18d76413246fc5d51fdd23763b98fea91af1dec89048d38352352a468c7731c09232e0259106919309e487b48c58ede44aa45ec6b720c122ce0299048879b1dcc1e646098bfa182209ac0390269088601d8220844700ec111421f8076087a222c03d088902d601b80b4816300dc05840b3806e02ca05bc037016d051602581448287012c0a14149809605220a3c04b028d050602581408197012406540cd80920332067c049019d09060268240847f013411f4245809a0912112c03b0449090e026824288af013c22b4459809e116222ac04f08a9116e027845a8f3f1dbc3cf47ff91f21ffa440c8f9110122be47c88b28fa324143e8442b920a10aa444c90511112076465881c9027232c40947d791961f5a43cc8cb11791f8646587e090c3232c43c485f919621823ddc8e30f75206e471881a8fe7238c3f947e991c61fa242ac8e310bd20a642a8828911f22bc4474887915e221a436c8af10d920064578800917f234c46248b591a62342456c8eb11d120ee475883a910723ac44148ab91d622d2429c8531159226e429889a90fb214c43e486590a6219219fc8ab067d22a645588be906722ac419481f9156207a40ac8ab10291f3e47987ce8f7323cc3dc485991e621623fdc8f30ff51ede47887b690af23c4454481991e22062388c8e10e2120de46f8710906b237438847d191ae1c42338c8c90ce110ae42b842a867f20dc19f47cf906a0cfa037c7d100dd1f263e7806e8f8f1f2403747bd8f8e01ba00dc7bd00351eee3dd801a8f731ee400d4ff788861a4c39884c3014e0b64109860c921f102c35d876f031e0a147fb485190a2215448787a2913f1764206819307961c3c3b783cd0cde1c2433487a3120e23e444f85b6a1631dbc85843c98ee60f221e8c77307a10f2e3b983ca879f1dcc1e7477f8eda1dfa7e6c76d1f991e8e3b787a28b671dc42d945b78ee216da2d7c7710b5d16c63b885b08b6b1dc42da460b8bfa182a306c5fd0c191f0634d87c0a2a701448a950d180a243428a3c52b228d438602b90e0817b042405e508585164212834c6d120d141f635c907c9f9f1de47e7503f8ef240fa81dc77b207540b6135902c88d7015c23547a78eee1e9a11cc043047116fe3bc85be8b7b1de42de43db8ef60f6a2e1c7790b8517063bc85c0818700fc06140bf807e02fa09dc041027504de020813681c7014407140e780a2039a802c0412009056e029815a81cb014407240df80a2037a070c05101c1030601f80c0818b00fc0624139808204e209ec041027908de02182368477010c11d444b808a112a224c0450891113e022844e889b01142264451808a11421eac77b07a90f5e3bd83d687b31dec1ec4fe58eda3f923cbc7750f2d45560289154a2971db48a546598d3a1962894c6a122513f260228fc88f6f1edc00d516181be02848afc0a30d09457603781350fce1f228adcd391bbe06847295159852e0a5438f91578a9e154401a44b7886e12dc0148556a2ab041427e9153814603828a8c05100aa0c1a8a7c695043a0aa28a6c349082642828a5c7710ede327a8a1c0570b190eee1dd91428b4f3c743038ef88873121c24684388b4b16942d351498336069c6a851478d864516252850ca2870ee404651419c9e069c6c64e459c92366c2768e44a27f110c772513d9d7639d40e68dba9dcb38fc77281a11afd44ee1dd814f0741211e3b68846a2733f144585137850a102c35d904f8eda413a89ac72b0d221e063b68780904f234c413513389463f2a898c3a907053f767578e0703423562756c6c30a5e143a3c1c76d0f0538161428fdc9aaf3ab46ab81a11c0944be1598684a25b08f418782e4a257152c2e885b0a09f1e04481d04f120521be469886ea02317443cd4d5d9a9635740d08eb29a97066c0d38d4a908f4044423457f8afe1c7a894c03f00860c9414382d4a24f22d44758824a2471ce4891512587fe0b62803d0070e21)) (q (ReplayFast.packedGroup 6 0x4a9e23a87caa54b0d041cf529b8d96094c31752998cea1a0c16944d58d561cf43cb44c7898e1354342529782d6045c2b88144a513018c032874f075d490627f80e2a29714a423550ef8d9218ba864c3410e3d0836106823a870309dc017903d07023fee30a823a9a27185c32d439187221c7a1cdc39b0e3d343e30b844c9a1b13342244cfd8fde051267cc6a70d0a0ae430e4cef869a00d2675c5210fbd339e309844c99cb1fdc66ec81f0485332604d80ff01c11e767e290010f39330e3b98cbb117e2134485879c99771c143868cb5a0da32967f083c8911f12bc2e1481ba2ae4a842c381551ff5202e139823a863b41dc3bf4245895a49e2101c0452191005e3e6806f0fea21940a2801708a9035e36186d30a561a7c25285070a1a4ad437c87650912223c3bd877708ca192c10180d7089a138404d901481af035406b8424840709f41c986810912015c252928904060ed465a901901fe0b5a101c2990ef61ddc3408775072a12e427483bd07fe05740be818105ae0b4c65285fb09ae08ec1018245084a06dc18e851b10ee206c4058ceb19de21ee12c82409017146c43e880b10ee1fcc953814719850c766878cbb0ab63432122c7190b1213a416e80dd048a32ec43d8d0e848b146c18e887719ca206c122487b9a26337466492a5038a06a4516431d8a3603f443d8833063932d613e83b506de406407f82d4994b1a0416b8cc519fa33e46738ced01fe012c0b2847d01fa096481990ef007232d2650c54d0b11324e2e8890e981f22b43a9488f8d8614ac252850d0d3e1a1417d80a10a0e4ad437c848904fa1d9431a805708a64a2423484650c964a5c07f901901be4afc20982fb080e0ea43d687b122960e3c1da87410e3e15044478731192632843a38c0f0ea6239c47287bf1f8a49043cf906d0ba21aec5c34c0f98ba1d1c2fe86912482487447d85d111b62f1419c8c0e9943452c6508ca5182e2e4464e9299155132862fe87450ea6239c3df88d924822f4c19c8c189927324c650929b192d324e6448c0516f62a3c94c8c9299431d0c3a988e711ca1efc7e2924120da1aec5be488f987631543a3888f193232842e891c0911f1d1c39392c10ea6223c47752c38ba2475a960c7470b2615dc2e88c44a57f23a41449014a57b197483652bba00e234295cc7d111c94ade8888608a56b1bcc959c39322394ac608e8140a55f05f41b883bca55b025c06645218fe6050228dc51b00ce1482454c8a910f54aae08182f5223623e2954c7c911521922953d2a508fa146c43b887d0fe6202c661856f02ca050408e8cd8998733046628cc3033e03ec0b781f4a54b344c2b78cc897a31c9c39a8bd0a5471794429c8530ff14a868ab8588a3571cbc8d5529f8e3a162294ec28505cd4a6e5bf8c95152632346478c090e464a660c78691220d4a5e22684e0a52b22b44845293840a087a948c3e514894a3e94783df07c228e2947cb1f07d62942946c2f502060caa945c3ef14714a26022803f09c14a1e229857c9fd31dec7f4528582fe04f2941c71707b149961a49264a5030d441ec527f8202039293ec6c924f7094431952798d921a1293bc0ff018949d635d87a2a4e70d241d0527184c61f32937c7230f0549b61f8926b8e5a45c2911c693244549a63eb87eaa4cf0204199526588220a441ed47cf8f9e1f1a931c49f0985498609985628ffb42dc3fe525f8e861e7a92ec253074d0ba611e82e8a1f743ec05a525b8cce16ba92cc281240145be1db916ea4af0a147e352558e864872923c8a70f8643644869246a4a7020409b4fc18d763f02928c27f07b1435636490d4a49f125432d524d82662a92925c21d0e66182a924c40f0f3d491e20687a10f3e19a438483d0a48b103c91e52438e121e8a920c6910efd48fe1f188d0a47b1aec3d0516f868245ba91dc75b0c5948e63968782a46f0ea41d0523588120a1446e52338cc61e02918c341076e0e12917c28705ad0c261438308a45b1cfc38f522b850e1a12914c193079d2cd634b8b34a44f062c912c5450b61488e221860ca44308d41c5521f8686456481d521d8efe41943cf48819102241a90dd15907b148662949217894a471e36491c6a42b1cfc30d52138cd616ba8c6c72f2319403e1f4900f113d48462c98578a41f164c2ae520d8d2e45ca905c2350c392cd634c8b34a4130d0c1eb52078dfe1e7a902c6350c5d480e1f7872f0f05480606486bd05cd3a560dc81bd1d2947fe32f877ea3fb1f4447a50c7a18e07ca8fdc7cb0fbd304e34182d69797128c06486bd09f12e5e5cb8bcb07c2304a5cbc3ef07d22e5a8fcc6350c3947de2328034a3eb06241e551f386860e1a8f8c2cb0d0946262a19188a3df08d48f6c6a70c4547ae352844ca3d319843bf51e786720f3a8f2c2830799478e3688684a3c316441d48754a3bf150c2ae51dd86861c7a1abc883115a236c2af83570ea9476e23f826921df43bc28f51d98f8624343cf51d78e861c8c8db51d58f7e1dfa8e9c6910e561dfa8e8c0a101cd473e145903aa39b027480a51cb8a8a470282dc4a920b5472625d88ff100206c28e3c4690a0d4716364871508d218b43b08586a38710c422451c18e5a46de4788fd70b5e241c8db51bf9fc21e7a8dec85510ed46ee3bf865d0f3546e67e285af236f199c3cd51b58e62150c2ae888510fe22dc44486090aee) (ReplayFast.packedGroup 6 0x7cc741811502821fbc40187f10fa6019412a8029005e08dc11d82990d4e186c7ab80611dfa066c0fa4061a7f601849fb53fb83424fde9fb8d70a7f335c47ab93f7820e4fd626b80be9ff74fd47fd53f1830a1da49f853f599da0e04710803106d20edc1da85511a1e3d3c2ad8f5527e312542d453ed828a4e7e2b78f589ff733b41c08e2104aa00bc11d86171e9e3fec0c290418ab63d527fdc2550c9a0ef20f9c25519da07cc7a483971e7a097412b8f5b1ff63cca0f9c1f319da096c13082691e7a3ccc8208f5aa68f009c00f848b21e941069cf92de8a3f1d8c96f4383a68e21720f9c25502424fd41c1802f024e0e1c39f8239053200c49f88f5b1a1e3d3c7a4825b1e7a1ce41a98e211d8a01a4032811502960e747a6851f1dfa066c0de8135208207ca28fc25b1e7a18a47a8825527da009c00f808d0cb643ec080810f0da635c46e08f5309da147a9fad3f11eb6095467683971e7a3fec12b8f32a7e7041c80a53f184ba09a479e83971e914fbe0708dc0a7db12542478f5527d7156c7a753e9897212ec05f8d709ff704a401792df06d23fea9f3c1bb1d894f962ad84491e9d48b61a0922ca7c710b42418448a7c3024c05953df88e211529eec161037244340a153db82c609a40a083b1108a1fda9ecc09101d603329ebd2df02b54f561ca8f4ca7a70e6438f53d1890e11aa9e7cced036e070496e8dc0a797026c9e553cd88ee12ec0d38a712232173c53753cb81fe02fa1c7c38f0e3d4f260df8ec492d325a44b3808ca78f09f41de52a7809e4a9a9e2c01f004e0232012c01d004a02321bbd03d026d0da61bb83690e3d4f0e23884eb0a394f0609c903720794efe26b8448a77b07149b053bb8a6216929dcc09d013e1a129dbc6170895343e2478d0ea68b09ac9a253b589da03329d9c1cd25594ec62148456a75f0b1419653ad812212ec05a4a2f945628bc2ea8a36a75703fc80a50fb807e041c046451f88ee03c425d809121f6147a9d4c4fd0a021a129d3c7450a861c9c3aa88e5111215ea26ac3f909a94e96218844e85f3140c282868485df0bbc17c8684a74715c40a153a182320d7c09a42af854202d2153c2a70cc60aba689c48f1a254e7e30a838ca73b01349cdc7c9273321141d64241809a11d43e4881f048149c601d816500961204938539784c20eb29cac257040a088a9c9c27d04ea18729c8c85f0f9a001c22a538f81420bbc071500b86f21d7c1de41118222402a9c6c03d08f21f329c5c48b1a19032e04b80ca9a3f0de49ae48d391a6347c0cf8d2aa7130b4c16c8109017d4e1e081833305ea0bcc1cf5385897603dc05b538382be045c0a04015802a087a9c0c0ff0136037a9bfc043007e0b629bec0f326f7024c05852b582e64ad29bcc4230f4d4dde043823102794dd626980bea1e30814878510982d644229b9c10326e30bd4199430987260c229b1d363026d4dbe04d80e2a6db020c04083bca6d7022404583bca5d71a24975536982ea0784100536782f604f28dec56b23794d968008838a6c700a405f536182c2050a9afc0d50a19459633785b492371a4c22191649233246448d808ca6bb05f409e517b920e21241e5431ba2f60c6a9adc73b0f2d4d66359874320d9482e39f920aa37b11f42758455237a14729abc7c9108a407a9aac6a70c354d4e0bc858326a3121c2d4534f885a11329a6c4af0a194d2e2c2871ea69320149a3c7e702694d161058236a687188c13b861aa6831ab416c52f98e4a4be291dd23b0e3d4cfe084811109c14cf63af871ea677014c02881eea66b422c99a5339a6660f6299bc4a90b8a16fa99ad33307b5422e38e908aa6671a0c14a829711d14b2e13e8181259547062a285d5238148363e1890d20f941869069060a66346bc3cd532f82ea056a996c77f20a24152995c77f22fe1d428cac7c30d164652994c6cd0f4d4c9e47e88b50db9422e2e184b521154c962a68586a64711a42c350118e8e4042990c25107454c7e35382d6a63b428c34183daa63718dc3a85319882a4b1298bc25100694c562578506a6271f54058483181ea0c6c05887d310614bde97b8750a6230d1c81e838aa61f41b433483c8a61b1d3c2ae530b9182208a41ac8bf10694c2694a906ca60f22dc451530589864c0e43688b8a60319343b552ff8eee4322975c6b30e8618dc975906ca19714a486551839216242445b88ad0c161d4c1099182a5fb1a2c97452f3a5e6242a457c8af119d4bee6078908a5f318dc30452f7915e239a97acfc520d9235641488d4a5e722d436f52f1876e40e2977cfc50f354bb639783e30f0141ce839879aa4171a9c905521f8ef6487a975d0730db94ba6396877ea5cf10840ad52e5824e04a4971514ba2961122971c7610e3d05360178029029a4a82970d03d25a54b7e09481270e3d4b7604d80ff202a02fc66480df25b7129436892be90cb21943f152d98d960c1296bc6730cf61382273c4e70cea137a265c4db09961a1288cc0fb2232147296ac34f052a0f62969c17b026d208611f845b10ca2082811c44d08921a9481152d18fde20640a0823f036e0b7406f52cf806e03dc3de52cd8cee1a0c27152cb8eca0ef2964c73f0c45143e43287f88a13142428752c7809e012c74f52c58d8e1e9a933c08724cd45163669144a58319cc33d84e2a57f1ab491552b5824204da18ec68b0639))) (q (q (ReplayFast.packedGroup 6 0x3a0c0bc8ec5278a24546e0804927ce47ec9564d0d807201847ac80fb1a19443607d85831d0634347ac49159dfa03ec710803900c203547ac93c9122a431a686c04b038a431a3aec06d1ea2052c014875d020a13fc94d80e28ebb50040368f510fda052c7ad8efd1b8203b49f38049006200a471081fb090e01847ab875d08f634347a7475d8072431a11dc4f31eb101b603685f31ea507ee0d38d711eae042c9ba40b78eba4b7a036c04f00c2052c7ad84750fda388401c94011dfa03ec3e687eb254e1f54018806d011202040bc81851d063d240fd8f4f0476443405b423b834e08ea05bd4011dfa03ec3f68e21022a00bc018813506a60d7c7998237053202dc11dcd71277e3d5a0fdce210072013c0a58f5b08ea01843f680fb0f8e2164014842927d207ec222406d9c4200e4027814b1eb611d403087ed28023bf407d87c710b21f343f58115005200bc03693c5091a3d3c21493e9088a180c3038f3304760d4c762819b026907ee027806102963d6c23a87ed1c4200e407d87cd0fd61ef43f78115005e180c3038f3304760d4ca07813480db01840a58f5b0fda388401c94011dfa03ec9538807010a07ec0368e8283f7500477e87ed1c4241040fd510d897211223f6ce2102ce05ac7fd8efc8a3f33b424385830a3e16a2249c3971e79052e71080272232052c0b3816b1dfa4c447aa414ba232124ca03814b1e66388401c8061004e007c3f693bd1eaa12549888efd281a02342d480e901fe042c2b38dc11ea64f9c88688cb1d06160c7628f51012e11c48fd93b4a81b009c9888179030a3a0c7a4835f022a04d43f287ef281a3bf29ded1191c4200c497247eda232501c0a58f331c4200c43f68f5525cb156c7a78f57091e4efa3f6c74900c204543f651199ae2124ca038e210072018401891191eaa05ac2ad8f4f1eae123c22484b9099a3d4c07b847d0f8e1f4c05980931d894466a03814b1e6638847ab8495006233b49de8e8325ca3b142f593530bce3bf47a892df1eb23d4c0b38ce709d606fc2388f4f097644629dec061022a057c9de87490fdb1da47a4835f026a1fb442283aea77b057c08a93bd026a0d4c1af80691e914ef624a81150fca1fbca0b85eb1dfa16a42b393bd1eb1501e7109407282635c40d08ec4a82b3d3c22686130e3d504e0148027020e02fc9888f550ab63d3ca05c4d71ead4c4624a9310a80f3bf49e3c19b1d894d262ad93e509ae3d3a87ec061022a0b6e3e687f502810b46168867705b541060138ec50336068477e8d7102ea43ea0a5ce2102963bf40188d0f205f3d3c2ad8ffba8023d52249c04f009a3d443148f3c829700c47fd902f1d06009c00f904121fa3d4c249814b011943f68178e831c4203ec2ad8f5502f2125487e50419c42021404080e926923d4c87e9040a75b06fc7ac50fd9c42059c8178e8319da4b9487e8e21007201849a985a91ea2159c0278f590f7a13ac42d845aa693156c7aa85e71ead43f68178e83006211b4a038f5121fa3d3c23c84771eaa3d4c0bc8583278a14c4235502f9c420184014801f02be4d247a8848921fa3d3c817847908ee3d547a98f59275a3bf49e39019282e1fdc40f940b1b8213fc071862905ba50461218f3ca817057c23c8f55003e11dc7a98f5909124eb477e93c72032505c3fa87e100ce502c27493b31d89502e00f9019091200c4a0853c7838a11dc7a9806702be04140858dc11ae2069c04893c7100a07d29e3c1a700ce1f4c21f80b2a75b060c08793c4a05f4d247a890fd1e9e1224710815f009600e40308027005e502ca09808101d21ef43e587ef0faa4f1ca0a8efd21f6043c0808d711ea637049d68299046e08e41a3902ea827057c025803900c2007c0189019282e1fd4a0987cca82f060c77e9415822a3d640e28140a827060c77e848901f603b47a98dc109fe50462d0846aa817502c7aa540f834e35c4a06d3cf0281502e87e8f4d1e9d502607b8f52a6934d24a03c46f21fa3d3a9a4ce2102be43f47a79349280b15d47ac5349885204549a453c7892a012c0308115030a4f149f880e90ace45b29a4c1450a1e116287ec0311a1d01860308f4904d23d6c1308f3319da0e0487e5311830643ea87ec03100c23d241308f3304d23d6c6878f4f1c42156c7aa85e91ead186615c84cb017d07ce9a481fa80db07ec0fc81a7279e35c2032d0fd03f101860308f3304ae098c79e8f5b0c520192034c185278d01967a880611e66098c7ad834d03e63a0c0368069022a00a4013801f005e00c46768065092a4fc42b39157028a1c7c3fa8ce710be3d3c214845880cb3d447aa811503e63a0c0348571028a1fc43e980611e66098c7ad931100ca3d3c2ad861880cb01940188ced091e11342248613097240f47108ec51eae500e26b8d7127ff06849f0531180c23ccc1318f5b006233b4988873f06f238842ad8f4f27fb123c2264ffb9a1e3d3a30cd35d1c410186676834d1ff6018438f802f04aa0da411d873720a63d540178255047618647a78d1f1e9b156c71040619eb6097479e83931e9a07cc741806904aa04540178715024a15447108ec5039e05043f887e700c23d549fe93ff06a604d40cd8efd280317ac7ab53ff846e4d5411d53fd830a12349fbc7670b51018603481f31d0604540a087f10fce00a403083530ab604d47a7819b1dfa4fec7ab406180d2) (ReplayFast.packedGroup 6 0x125e21493de8487004c041806126de0b741214223803e3bf4009808300c20454111849701ee03c46b88dc119924dbc0db82dd02861fdc40f8845100e5042266c4eb27bd125e02584cd0fea00e403080270f9a3d3c009803108fe3d6c32793fc844700e4025801300c200c42698813092e009c3e68f4f08fe3d6c138827704fa3cf47998f49040a0d7c111860327f9125e76280f11b8203dc6b8806709a6204c42f801f1dfa004c0418115005201b40a187f7108a3d5c9fa8f4f092e201c79e44978026020c0149015053213a467684971e66186428293b11ea1125e009808300c200a4102891504423d243038496922b0d7c94982992029201e009826f04d609c47a48f331eb60d7c9448ffa89a71fd4266c1150289125e13e8f5a803f007c76241f78fea051200fc161009604540dc93610fea1fbc401801f02c207da0fdc205047d02ce26380be804f00f423b87cc803f004c0418061005200c40cd819d1c4235c47ab8123024a343405f8f4f09a600f47a980fb09261f32009c061022a00c400981211d8a3a0c02580b31dfa06e40b084971ea6201c6e080ed03f63d5488c810b1ae200dc00f8f51280a4d843fa87cd08de13347a7401f81663bf40098ec5092e3d4c0fd8f552232042c6b8819d02fe24544038dc102423a0c08a8027003e00c487e85670b524eec23550fd81da4f720fdc91501663bf44038dc101da125c7a9801302423a0c0b08ec50372012c0308115006243f47a88f5727163d3c01e8479271a1ef43fa90ff03f547ee274846aa1fb02cc77e88071b8203b400981211d06058476281b90096018408a93a30fea4e3487e8f4e922b02cc77e88071b8203b424b8f530026048474181611d8a06e40258061022a1214248848b1ea23d547a793a3271a1fd2403c4971ea604144038d71122a4f2a403c01302423a0c0598efd02c23b140dc80f3033a201c0fa5119804e007c0bf84910119201e87e8f4f007a004c0908e8301663bf40b0804b00c2201c40487cb271a11b47aa817f278943f624b8f53006213369c58f56892f02cc77e801302423a0c76281250246018408a80290062124c24b8d7121fa00f47a784cd01fe3432266c01301663bf407d81211d06058476281b9022a370488c8f5119d6133288cd0fd007a3d3c0188483089243f401e8f4f022a01840098ec502423a0c0598efd0062048c0928493092e502c6b850fd8062004c0918125092602cc77e80fb02423a0c0b08ec503721fb602590fc8ebb121c04644cd812e4ed2249c46d08fe124c7ad4497806e03ec0b081b900960b6a249cced08ee50520fdd2ad028613a42b3846a82971d8c81e40b38be23d5a036c1d11eb1004e710806d1eaa004c059817502963d4c9a393ea8297004c059817500da3d54710855b1e9e052c02780491ea2370424181012789052e0148e211d8a02cc0368f550ab63d3c7ab93fb03f6052c7ad84810fda00e403080310f8e1f4c2498085020e4f946b884b927c1124e71081150052004c76280b300da3d542ad8f4f1eae4fec3f6814b1eb6120403081fb00721f343f5813506a61f1c3e987bd103243fc0ba8027003e00bc04693f5090635c47a8809301620a6411b8f3306be08547a493d5092e37040ef80df05ba08fc249449783a64ed2059c1fb02963d6c0368f550fda388477e93eb1d8a066c01c80610166120c7a892a7100e125a059cf571d8a066c01893e5269212e46b8809301661f4c4028497a75a07d20fdc01300da3d5471080310ab63d3c7ab81fb1dfa03ec0798f531ae2122c9a441fb81d200a40ba934727ea07ea22cc55b1e9e3d5c24193e3269213340fdd4091ae1024624284ff08d5004e0368f551c424fac0fd8e8302963d6c0368f550fda38849cf80911dfa120422c939f0096004c24b4459a73e012c01c8061022a122c7a980fb22d9004e7ab84810072018401893e5269212e42668d711ea603cc96792a710b61f54059801308b1125e7ab8481273e012c030811500623d4424193e3269213346b884971ea5024601493f901223a0c0a58f5b00da3d543f68e211ea2120c2408061022a00c49f2875d1ea633f62668f568ebb012c24b409183f63a0c025814b1eb601b47aa84810fda388403080290062024494b87ef1eae4fd46b892cf1ea6122c26693e4812300e40308031010a03a40838101254e35c46e087d527ca024425c80b283f73a0c025814b1eb601b47aa84810fda388401c8061022a1d747a8857103f63bf488c8f4f19fa03a48b6511980da3d347aa4cfd99fa44367a985ef1ead134626880be99fb00a467e90419ae234369fa8f5699fb052c7ad806d1eaa012c24087ed00c2045424bccfd259d07ee7aa8029034e07ec6868d711eae125c04293f48ebb01b47aa8e210eba120c9f5475d80da00a4013801f005e4a843ae4d0d8062069c6b893491ead1d76741875d00da3d543f6811527d91d76018846b0096052c7ad806d1eaa12043f68e21007201840148027003e1fd43fc87cd113603a40468f590ade1d747a984ff1b8203ac6b880bf122b134c7ab475d890203ec77e859b03021d3c7a4406d8fda052c7ad8e210072018408a94011dfa01b47a884870eba3d4c07d847f122a41040d38e831ae2012c9e782da922b052c7ad875d1ea611fca008efd01f601b47a884870fda388401c80610062443423584e91a1a)) (q (ReplayFast.packedGroup 6 0x42c0624ceb8d521e5a673cd1f06ed33762b8811d028907de04d8cc90da2037a00bc04f0ae2005c9c8800303ed2eee045808506652c0639b861c922b1b0c19948bb8206038c9c7915e912f015498b48658d861be4431c6750a1921762cf858c90b31a8437c48219fa61472409c67d0d061442403c2fb0d090b4e339867d05a51fb621784488fcb0414071411184f604423ecc345006908e601982388f971b0c252869f0d091ee634b849f09791d860ba90f48e071dec8ee42ef8d3e12948a382ef0ce3040c47c4645893612f230cd0750dc1147e28f8b0115ea173c583451f8a3e31e42eb8c8c8a3f17742e98c8089bf05ec10044d3a7660474675430ba1fe1fbc066801102810c0e185867d06050b9e35b82e689a31c143818670892f193494d44938e2a1e5a22cc6a326b50de681d873d047719dc3cb406b80d61372112c22d0421088e8f584e28297137c27186a5269d04a62a985c0824f0f841e540ed8e464cc205bc28d014901b66ed8fad09da3e9a035c6ad202a139a033c6bf0c59018e7e2907c80c31f34013c8970b35007e28493e320560066364850c802733b4009808b010e007c74180190ace009c7aa80b70b51009e00c8567004e007c74181211c4200e4762801301160184018806304464f947a984b91eae4d246b880f727fe1f543ec87cb10fa013c28e91fb1ea1018e23980671ea10066009806b1eb609c479e804d00323d440318f5500ce009c00f8e830242388401c8ec501160184018845925ca4f943e38d7109721f4c9ff406b80323d440338027003e3a0c0908e2100723b14009808b00c200c40358f5500da3d3c076826b1e7a013422c93e50f8e12e47ab87d3280503b60368f4f01da01ac7aa80191ea2019c013801f1d06048471080391d8a004c045806100623ccc22c93e509723d5c26b8d7127fe1f543f487cb274201347a4826f1e7903b600f8e83024238847628013010600a40d0904080db01ac7aa801f1d0604847a6406b8c6a00647a8801f1d0604847108013010e022c0188ced0a3e160c7a485a908d61b2496f862f1f921cdc39c826b1e9e3ccc303835f1775019e00f8e83024e04a4009808b0062124c7a980671eb6120423d8f551e9e160c8a540678062007c7418129024e124c7a981211c42018c1118f5480c7007c7418127025233b497193528033007c7418013011600c4676801908de11d47a78f5b19ce4b7a00cc01f1d0604847108ec5005200640cd8efd1eae4fec8174019803e3a0c0908e210026006479e826f1e9209ac79980271d8a4e843f2885b1eb2116c0278013010600a427484f31b82018c07040198032370400980830052013c03180e101be0b74274806108b633744314063804e007c74181211c4200e47628061036e077c77e819b1eae431c77e8013010600a407d80f300da3d4a00cc23b003e3a0c02780270242388401c806100c6006422a885b0f7a03b4078910d1df9018e22d801f1d063b1404b804f004e048471080390026020c03081150052217442d87b90f7a10a407880eb1e9e3d4c2688d70804f007c74181211c423b1400980870106022c030802919da01ac031816b02d23d547a4826f0a3e09d479e8f5125be3ccc10287630b52159c0aa8f59004e37040ea809709e60334432845a804f038406f84e905ba208200fc013010e022c676801f0ace009c0af816302ca38847a48f55029616a2013c3791e92007c2b380130116021c0138f550b521d240418061022a00a4676806704e209dc3b08f3d1e6640f41028e211d8a0d7c1d7883d0fde4b440a081cd1b81019e00f85670026022c0188f5b09a6090c1358f3300ce180c303844d1e9d019e00f8567004e3d541bc8f5b09a6004c018808b048609ac30c80671d8a3ccc7a480870b521d240418061005233b432288bb0fce203c24b903d1c420d7c9d0822503420a6480a8d708c333b1401880130116007c2b384d31eb6186423f847b1ea6452c7a746199eb2074400980310116007c2b384d3048609ac799803b0fd9134e00f94051ea1125e00f85670026022c04380271eaa16a409f87150e2e1ce409e812a86f3007c2b380130116021c01393f71ea9090e877846a804f4e7c00fc027003e17e477e42238026022c018855b27ca33f47a7406da6ea35c2013cf53004e057c71081631e92007c77e82231d8a045403681488447004c13e8f5b04ea3ccc1378f3d011600c43fb881504463d3c303939506a64d9a111d367089211341bc82218d4a1872013c04b0026020c0308115005200c41118e210246049476284930442009c12181430fea1fbc3e692cf007635c480a93771e65090e0098083005206dc0e693ee804f088401882231c42048c09284931d8a012c009808300c204540148ced09d2009c7a7824302861fd43f787e10f9a4e4496793b300763d446b89015017e370479985050a061364222c2b90d09090e0368ec4804f08840258061022a009c0fb42218062088c7108123024a124c009808300c204540148ced01ee03c46b88dc125ba40549e581b7053212e40a187f70fe2205442c82431e7a09ac1388f331eb63d5c9fa8f4f0c0e111400c82208487045467680f11b8203dc6b882231c424b740db81430fea217c3fb8815103e004c0418029202a0a640438061048613a47ab93f51e9e125c7a885050c323ccc94983530279) (q (ReplayFast.packedGroup 6 0x41fa42bc6a50c3d17962f2885710e543d63ea90f49eb30a2c7ac548d8326502aa45d03d02754dbe1a5936ea91312bc2df548785260a3c01a54858a2a1912a41c4af217545868b0860ca7d71cc434693eb2091520622187310bfa127c34688b710d622fc82486d5097948c639c9230a8ff107492e547d883a419aa3dc6950c1151e609d8e20a8ef05640f354758d7e2162981d30324c5436e86d83cca8e7153438f41878b42061aa38d0b727f540263939008a8df423c424946d8b6a19bc1e653b78e4e4edaa35c543241d51a635a9452a8cf19bc1e754658da212bc3425463888643f2a30c44d09cd517e129839ea8bb063c9fd545b84a60e8a9c7d29b271e3efaa2cc4bb1c8d515e21d812d0ac540263a2900891ab235437054558112021c32d47fda7f61ff40d954538a2a1b72457c6b50c6e1a24221851521fa22bc36e4f3d9e7a4feaa28c19b1d9d513e2da866b11b5513611a9429005a4e22a25c18f160d512695a81e8a40b06842b142e5905e22d417286df047a48129a4c3452691511e2a286b7050a1dcc34693fb28321c14386943ca88b1b1c31754438b26157aa20c27f117d50fe3669406a87b1dcc45088a711b6436433683d0a877123422454398a8a128c2da5419893e50629a4c2892691501e2529406a86f10c4a144807894a201ca03543589ce120c0a55433808600fc16854318d9e107c3d3542f8b3201baa13d2c9284e1872916cfd3241648b4a16c431284d48463a29210a85714d422654299fa6482ca13c48f089131be346868918dd50962949423894a138a910c73f2441508638688bea83f4db480d541d815e1a6c155541b810e02041955419a0be4fea900ce351af6069c7884e679e063abc0e88e66905b4804a05908f1059505e34d88bea82b09e419554139b6e39ac0ec8f12a82306b47884dc99b923a4c0e48da29b9307140e08dc8a81f068c758540d85160d0c1f983d8a39f0fcc8e7540b8a8a175ca04c4a30b6d430635a90c0a80f14a42865405a666422c1ec54038d9a4292a00c3db0cfa42929fece231d9206846ba44d98992136434253e98e62110c9f493fb8a8a4fd29fccecf1e1206746bc53f7916e21ac7fb53f5893e16d29f7d3b9017d4fb61fb90b8a7d722bc36f53e9a60e18329f3c4a5217507b606381eca7cb042406253e18ce619ec26e53df885e113a9eec6a921954f5639886890c6e1514221849f0c124c1c2da423b84760f629e7c6b70dbd08be11780349fb710447ed4ec59d8a3bf29d0d343274211229e4c41726ed4efe75781a51ab13b166b8819d1d8901be037887d0a394ef6042808904014eee0c58ec8a76f1d142c98754a76b3c04711819b1d914ece7158ecf034235e29a8c05708ce00d28cdc5a926a2466a9d8cfa7060a0c341399396a75b043410052d984a64b627b3cf6d1c56156c7b353ab8a8a16d29d3c05300a207b29d1c64f04e61872926c4370aad23de47b86830b7d2f369268bcc992b327464185cf1929434618290d106194e869a1808b091e08dc30e539f810e09bc09b8388a72f040c19a53438c464d0c11b4f5d9ec2388c2ad8f5ca72b1a7c36184a5228e141c817902d09c142ee36890baa7230a4420b83daa31f40442a585d1231e241a675c5cb19d54e3e13e84890cb544b635f86f9225a44729c5c25325360e7c31a83a90ea54df631a86dea6ef0a4481d537581aa1422090c12102b54dbe147824f04214d86348872b0c15423625485be868f1c741a3908d0b854d6e2de85bf0aaa12d401a534f84a208429a4c22b04214d1e0ac8469238e163c93e85510959404e29c9012a6834bcc9ac8315062e242c9a0882f009a01241755341a6b2242c45b90fd121222b497986370e864c443a88171271a210c80f50818bb2062c84053178d861432988c63725f64d62985c27d0cb54bce359868926b218dc97952f98502453a7a6c8f50cd23d32972c54d1fe94b8e1458fe2a54f0a1c3508684a54b17640c987a10f3e19a433387071fd54a5e7df929b2527122423550af8d4212bc85752918a9a416a405c6ad2682202c16b528b86260a0498582aaa45f00ac1449388a4374a549ac51af87da0a041898fe5229e20a641489008a7b46bc836453b8a7614f28fdd2ed21a648fa8fac33907c247d28f7c77b2435005e239801684bb09849cc424184ba09028f5c04f272145663bd91589c0b127c7024d4b8ee6352a7a9c73f1ea5477e39691de89a7073426951dd82c24e5a076c74301d9469e2c993a6829b01ec0a64cbb8cca32ea428c5d910a141362a2904ca3031cc48c048eb807223aa66ec16519b91d860298760855f03d41574129896604a2805c17d2015452e1ef92908bff0fb4945442b8bfe10aa68fc1091a3d0de61fa83789a2709dc6895119891e4eda886c257252543f634492f8a1eb06749be5041876e4a9259ac68b1669232e0af88ca83ef03fc0fb502f81364eaa816c483269d40ae07f936e9ff710849944fd38e7e47ba7e4c483234d3e9e021902c9eb71b4406e830c9eb310547f147d9868e1f627a9c23523de135c9a04f51864a48ba5e5c5d717953d3e86c89010f053d3680083c89e934f8c3164f3da1b60f3a799cfff0f453a0e32e86631969370606486bd081e17843d1890b105e21bc175866f09f5347e13982bf0669339e0be8ce69a1b1124110844c99fb11f407e87bc99db) (ReplayFast.packedGroup 6 0x505a80ec7790d964072a88c6bf2a214af647388e50f7e3f1495e54af8dba52bc25f4127831e049aa53c697294d567e2fe86932b1f1dcc35d8285117d205e44d8816a6371c9498d52f58eea4bd28bad1750f454156ac785d520a95676258850ca54b29a40c78c4a913f227c7f092a49917177c645559b877e0ffaaccc2870d8a0c941825597850e0fea9fac18f27e9513e0c7944eab2b0efc1fd559388d2163aac8c5db1871563e35c85d50f45563635c85db0f45562e1438306ab134f2c183525986264962ac2c6a52112561401a531f85164c7aac3c73f29cd22064409442ab0b111c26e54e78e4e539aac1c3eb2b030a04189941ca1ef0fa4aa0818921ed55fe3df91e907861e0aabec18b27f508be39f822eaaf73a0c29e465f8a8a197a97ac6d12455236635f864b0c59199683291d28cbf236432f866525ea1dfaabcc72708864bdaa8ec5d9031654743cd5577815e34aaa21c727288555d6345877eaae717f48fe91d2aa5304cc72745c1895217242e09528a93f527c9ac51b389361b748d984f4a3ab47544735165850a3f1a1e8d16507a14bde31b92f721f9505e24d941691b31db446c88db120e23ec95e55718e86430aab7c8c52adb3ffc808521f8e7a0fd490f556b8d664042909c7710f3624249098906aad3164c2e98ef0a72b14ac9ca542187ca0a0c3479420a9fb1c9c2a194fca29f3f849ac51278d120c4c9259127229d539e2a194e6904b2094156458ba2ae162aab3c40f20d954a63549528a2f71ae40c4840d0bc245ec3d1536586720a0c10e83cf26ca0d922e0c7150b81559635f953ea1e71d14879556386721d0c65ac40b0d760a1465a51bf881a3fb42ef91beaac315347f4555f831210348bd906ca1e71c9c2a185930fa243caaaec3130dbd0d5631b86890e861c9c4858909293e22dc456860b06aa1d4aaadc6bb0bb2421a421c8611085528e2059446a93f18dc2fe87430ede1c9c4858909116e22b4a4f88da9f8f1af424d88c08cd7064c7e3884f21b21f0c480866aa00f128ca51466b8f0219849d543638a8a04cc3938339031e0f841b185b50cde19ac80383ceaab319f416b55578d7603b2aaac69d0c35554e35082d4aaa31c7467784b30b85553e47d88830abd4af695e877eaa9b072c0d743ab8e4e16641d58754aa971ae42f0879aa36343548d89322aa931a8416b51e9a11e1efc8f493aaaa8f102ca9255458192366aaa1d53f11414d5e87b8782906f0a141e7474d84ca4d5a1b1c3390e4e228445387c3110620ec86c855f06c60f3c3a6866d106d55061f48782aa7f1d142c98543111a22b42bb91b3201154f61f3926a9e9f0f8c7a7553b8d1222fa914d001245154e620491faaa6f09b419752578812495a677c34b19dd54d69ef93a50b8508bea7a822eaa67220c47d912aaa630db438f552f833638caa20c04300820e2a0b9c6b90936330a090c1730241203635f880c9fef21ac45b85fd0d2651047fb5087a10e3f2aa2bc6a728ad44e69ac913928c53ff620e8ffc9e9317448cf480d8c963d2430d47b7867a0cec3db880d043d54b60c985d9248e16c2a95c5d5226554a62e48796a427236c84792128e231dbc38855278ba2472aa92c6bb20d9548e359868b0a794bd697a88f4aa43107481c551f8ef21b1480e530f8f26387282acfff20a91c4665d871111b64364484930e997719b465d551d9ffe4892a8dc193248e52327a7cf4f11a1546636290bcaa2f17648e552a78d8a4a9aa8ad02b03cd544e136832aa90f16242c687190aa2153c02b9486a2434484a4a4feb831e3faaa65c8492995538e29594e2a9a7534c1ed540188365002a88c64b0df1543e06485dd1bb5521ea438684a41f10ec907550d8a56542e25284e0aa0b04fca82550988421e9aa83c19327f54b8e1fb92e2aa0b0ea481c5503870a339c1c54d43835a350aa80c43b1fa53d4e1458f52a9ff1b1c31654fd8e8a4ae4804522b8d5648aa898c55f0eb204b489854fb891a1142463c8c70c8953e60c99446a9ef1cec3518622a9eb01140218622845f08bca1354f38e4e110c8b19462a9e3040447c54ef88424b129bcc6cf26f146062a29180a9db084c1b254438a86510a908c543242153ae0ab855102554c368248443261953a6325929aa9cf164c80494af0ab9515e11a92c928ae4882a72c7190f95538e25286c30d3e141c8a3902d09c202e405d80dea9c34ee4061520591ea42dc9fd854511f6220c47e886b240a498a90ac69d2429537e82891d2a857138ca1584e4a9bb4004a6554db88264cd2a6cc48100c1535e29485faa9ab42ac85494d385161012a10d421079d0d1e1a28346a9a3063c2da54cf8d9218b2a66c7d90e3d532e336870d079153260c981891539531e2cf8ca0a98b3c4ca61c5f11f0d53062b688daa97f1ce41db876aa97b0f6c7f18343080952ee38a876aa97306846b254b788861912a5ac133133952ce368850ca963184435754af8c6a10ec30d53e78a524f9aa56c1690abd52ae38b876aa953173c89954a7893622faa52c1cd1bb91e1e34b86bd0f0d528e35e88bea943063ca1c549f8ea2156487e549da00242dc2a2818f28d9526e0cd855ea933015402b8632a92f1a0c16a481d847e20743fa54958bae44caa49c5290a0d5246a4885f10bda3c92a48cfb10bf23caa08cc11902690ba636392c50c5e101c174548f880e))))) (q (q (q (ReplayFast.packedGroup 6 0x3122b00c3f32b1e2f82af9c86b093657cca0b55ff8cde57ca825c4430d22498c9028781034a06b49fd904b260557f620683ccabf3241c3df83d523a60a72accc4692b26471c93e8157095955fe2ea8af0aa4f02bc6bf45038d06140c18648c78886231a803c285200d1b0636087a6aa371eb404c5505a2e644caa1ed43d0b6d538e95a8e14a9bf538c9ca48dd85160fcc82e48698312176491288a70f86436448688dd0e1249223dbc6bb0ede17f43a385430bbe4924434890b121222dcacf88db24464124250849d04c61edaa36c49b0bc2567c4859244a60715142218562a4871c542c752338ede1ae424d88bf109a242c92183c8a3ef110c9819222a3330fa40c4853d0e124692890c519098a03d43705109862e146437040998132429e3cc907b8e721cf43da4ac78e7231223dcc68908861ee48c54817a48a2b5a3c3c7472a4d16b6364873f0e721c5499184690b3a46621e8c40b2b1e41b43d087090b5a0f4220cc5d52a350b9e35987a081331ce440b8c33158e02648fb8787053a0f5439c93290d9a501c063840718ae15148e988fd11ea20bc85b900120f62f848388419165e2d74140831305cd41ee0c990a728d92b1e39c8ac718911e1e3c3873915ad205e3c38739102e2b5a563c09912b71c5482d49578a8a4cb240bc3d5053a1a4404c87390e42448438a8b6885d3175c996429d8e721cf462e40998e7a1ce462e83d50e721c8404c829d102e0ba462448178d223094619844322561ee683d948485d30a741ea869123ee1ce438a86cd265216ec20391d311fa22dc435882f0bda30949a684432092031c31a862f047a0bf45ae86b705d20bac36d866f09790a7639c8c5681331e1c39c8c570a8a0f54348876d0e721c84a6f881712b6255c57284432c0e2b1c8e988fd11f622dc43594811106488c82487b924c602642b1855d0c7618e428c829d221202c2563c18f240a2b1c936940d155d205e40b92270e72205c7e58a76902f0f5439c91d306a61c842e98c2511f6220c47e886b116e1514348876d08865204911904924c6158c2ae82070c7618e414e816b043e205c2cd51f78e72317a8d8d04922221e023c3c73918be4de439c8c5716ba1e1c7fd8c32a14f0fa4533478787aa1a2439e873918ba17f439087150d8e429c5f082851a96312482d8a670f0e30926a5c76d0bfa401c5f6c8fd23a52da682d8c48952b1b24128850d0a0e036c8fb4a7390921efc91983cc87ab1ce439f83d518a1290685b90011a95274e8bf938a87ab290447a8fc511f622b4afe87432bf21cfc1ea86bb0f3641b44e989d1080e102c5ee9335188a47042e88c2f14a630ea1eac3d52bfd294e390871523612906520873f2c1e57e2520c3d52bfa1d0cafc873f0e4229cca06960114a6290454a86bb081655fc32f4a73a81a57e4afe918b07aa1cfc38a905b17da29cc4818b6887ab57f43a195f90e7e5664148960b07aa105c8c587212c1e0a643bf868b15a6545ca82560f94c649b459543d5abf21c8438b83d507ba1e0ab06c4111fb60dcca2f560bab3257f43a187210e2e23ec45684112715582683e85db2a7f54fc4845599abfa1d0cafc873f0e721c8438b8bdd04a658249c5945f11ce4e3c3df95992a7a2caab04d29b0c6a1d0c3908715080e10745699517188a416c6108697257a487480485e118763f446174489891209dc32d55fdac121cfc5ee873f2bf257f4962960b080e1c84569943116b20a1487b8a62ac1753bcafe5609a63257f2b03d3fb20a2462aa2fc71728bd581692e93531f7d240e35d828508160fa44819540aaff41b4abf8906ac0745fc8c555198d3e5462b00d54117b9478683391e11fe957fe39f8b58abfb1cfc62a55059656313c622951f184115e6390888d115a15e4a828754abf71ae42ea879a9e67174479988c4abd3128caf455f98e7a1cfc62952fb8e864becab855f78d6a1adc5bb474d81fa1d32afacc490c6e3112af9c29d098557c61aa9570abdf3f2c9839222abdb1b3428355eb8bc242c2af4c6b9231d579e359918e9c0b1a6c0578e04a1871d1c86155e58e861e6aaf1c7a111e2241aaf0d0652315577e06e8ffcabbb084c83555db8a2a175c77655d988ba1422a76c13329d9575e393868b23aa4022aead009252a4042ae9c54d222543c612b90f0922b0af49a24671820619c448a80e4aba3074474455cf8d3e14dc37c461f8c6a187a85ad0b50185478e14891e2a00702bc34e873f0c96186c30e843b0426400aae6d3612b9744448e955c9864a0b52ac4c6c5050e0c94ac482d6ab8f127c45f489f881a227aa8cc77b2a3155063969540a823069ca0854658ef2519298bc52f262d0536039814caa231a74a88558d8e8e5632ae2c77928e5488e3989222aa1b1a7ca86522b8eea48aa824c731209131be3458c6ea69f0d2c9a7524b8d2a492aae1d019011a014428451838e4a460a1abc72906ad4e7601d939cab83020c32d55bf87c20f9458e5141a2823caa438c871109d56f645088a711b6436433683ceab7714ac28355b98f5a2992adbc7a90f5a3162adac73b29cd56ce027804b0af556c644188ad29cd56be39d95ad8d46539aad5c6a329e9231e24d88c6ab5310ec31a9168a57317f495c931aab4f315431b8c5aa1831a3486055a5850e0c9418355a387d228e2225c42d0895044e06a8112ab431acc36e54178d72) (ReplayFast.packedGroup 6 0x1294a8c41ed8c7e09849b0412f825e0a7c04c874303da279c3cf84070f361aec35c91cb07aa3f0438a905b013222b42bc85af18e24f9c5bc4ac782822a3e9cc87f693cf0f5433281ec9187104c2d74851987216be39087170e2a4782250d0b7237107b639e8099053e07b462083d50b262da462c84a1189604bc39f87130b5e30d49f387cb272a2d7c14586bb17c64a94ab745af8b262da462c87432bf6559448444a192b60a7a0f6c29f0e2a416c0f643979ffe57ea0f6c12f02b20a7c04c83d50e7e1cf438a8ff5248616448168b6918b21a7c0f685e9219507b639e80990e2a04bc7fa81592486114c2d08487189615144f287430e2e30d425186b902b241542d784071146419c850886f204213ec0ff81ec853f04bc04c83d50e7a1c5414f8c27072e312c8c08f490b223fd462043978e7a0a7c1ea812f01321cfc1cb8c35094231042c98b6918b217ae35f96088943309c22181b70ace4b940ac9059205a3a747cf85eb0bce3c7c7cb80fb02c201940a343978e7a0a7c0978715072e106662081592b250e5e39e829f07aa309c221869301321d0c2c98b6918b21b0c8da433f8b223fd214fc33f01320f54348812f072e0a7c07683dd21510a7e35c86bb053d0e5e3908099025e1d0c38b8397083a10644e9918a893b22b49c54419883a1c5ca2f825324ba3efc1d490a1027e114c8d38c1c872f0e5c5a88bd51206296a1cbc72107aa026419f86910e86462c90e88fb11ea101c2bc8fc50f361ae435d8b531fa22d5219fc33f01320f5434887430e421c5c8e58c1f17b6462c90e88fb080e102c456938b16ad0cfe04c8743077e472c60f918b17da23d435d92ee842f1dbc6138b5f1662085c61a429f8e2e1c549c8888f16a5085e1409416825f214439e812f15b1006e19f801a825f04bc10b8907211e489439e8851031629a210bc29f083104be8538419053e085c428873d025e58345c3429f90a202643a1873d0f361aecb068b5e842f026448588b70d7e256c38a83d50e7e085c22190490c6a4474316902d053e3e7c2f48f9b0b121d3c1cb8f68853f026448495650832214439e812f151d085e20c88510e7a04bcb068b6a825f5034484885101321d0c1ea873d15b204bc5a182170c6a559459e8fd1158e2ce210bc909115a242c45b904920122cdc9488b3c825f214439e8c4b07aa17f404c8743081e1a5446182810da62424441890b104e21ac45b88510ede1cf43908a6913c6279c6e0863f053e41c42219223015e505c250849d042e04ba6e0c909115a242c45b904920123702883cdc1189541c6ab28dc08833214420c90278e7a2f8a7fbcb7524322df2563c6bf223a18b411e8ac690a302643a183d50d221c844288407243921461ea88511f8323ec8e94bed97b658345ab48518e2e02643a191cb07aa1c84456857927161edc332879a8f6f1ae435d8b5316aa3f445ab441981321d0c1ea87210e2e10643db8691226a44dc47d88f5115a3f143cf8407081a4e2c55947b78e7a026420c8bed111a0efc3a187990f6e10947df845323123f0456c8c41189642cc42886b918693f0604c87430e7a2fb44468799077e1edc2128fbf08a6462445583d5253618d48248dc1984e4a446204a438e2a161a3dbc0990e861cf4521841917da22b46e087b70f46241c4248ad916be0a141e6818914d1370604c87430e421c5c9c54a438e7a026420c8bed115a1edc3a186690d72497c2bc890710920f345218aff14a62bca521c0990e861cf4390871703124e2c35d8a4297db1edc484925e908321041d64869895e4c5a3a6c49b2b3d106620c874d07ce568a3dbc40d15b11d3639e841916620f94534429f8e8618d435f911d253608f45af92491f82242c187829f116e573c9118c26883302641ea873d06a61c845f684190e862b644f189e718b210345b492f326224bac2cb85990e9915e604c85930a8615e220cc73d17da2b6420689e713c60f741df80990e861e641ea873f06a61c845348419184e110c4348b5f084a1edcaad946d1882312c61a919108a23e22434c4430d261a8438992a7064a0a1c24c929905ae084c05393052445106656c87150e2621a4a8f92db1896106461a486995b210345af828510d2416c6254bed81321d0c1ea87210d220fa490e840d144d2da63a19571252a4c6a563c4531b812a3e94d8b7c91531cf456c46478e8e2a3a262d0650f410aae20483cc81331ce4a8d809918bd0a762eb95048133191c155829d01321cfc39c939518650a764ad8ac707aa465c14e42ab8c8e57e41ea829d0d22026439c82ab186622a420391cf17c2102c5ae951f098922a639c82ab18660f5414e86912b1a30fc94884c5a1263122155c73907aa0a7434880990e421c5438986c325b641c45338b5d17c2102c883818f16d104be26282ab08fe03f4291911710ee1eec2a4812f0ac5191e1ea829d17da1ce4612829d01320f5439c8647115222dc9118213088621ac348876d0bfa30cc59786b909361a84a5384c31fee09fc05395c916b922a645b83d5209218d414e882f0d221db404c87390d8614bc59786a110b20c3c1928b5d1fee12644544ff78d7617f4b008ff691531aec813850d17c2031c205929c8c8f0a7445b83d52446412413184430d221db404c86d30bfa1ce438a95f32c1621ac25e84c308fe03dc32388a90a45582e24c849f0b86)) (q (ReplayFast.packedGroup 6 0x31c04c876d0a861d142c983d50e7e0d4c390871323a655cc47e88fb116e220c44688ad288640249db8169023618d4ad381ed0d7e559441e95cf0c5a1fbc229857b028206dc2ee82ef186d0f060638c29025f04bc3639509159504be1ea83c10d2204bc39092c5080e2f54a188b512342296a1e0c73d184d085e31b86b706260c72097c0c7263230a2063c09907aa1c8438b874307821064063840713a6474a063c5af025e031c38a821720b6178431f8a6d0c7e16bc20c8099078204bc0638715042e416c2f0874307aa1c848e988f51f8a41b433490f72c1a2f9a31fc5af083202641e0812f018e1c5410b905b0bbe1d0c1ea87211fa229bc8e988f51f8a41b433490f72c1a2fa22d7c3c107aa462c47e88b7209218d494d841981320f0409782170bc2031c3a18419095e16bc8c588f51f8a2cdc5a945af818e1064257809907820f540978715042e416c2f0874316722d8a20cc7150b86031a1e0c12f018e085c2f085df0e7a30d47e88c40867b1d0c19e42178782085a1e8c9a31306240c48e43c1818e1c544474217878204bc063871520b602641ea873d042e0f4420c8c2b075a306a20cc0990e7a04bc10b83d107aa031c38a905b23a623d47e288fd116e1d0c35c85db20da270c4e28c1d080e412499a863517b24a6c48d43d1986a176c62042178e7a031c38a905b01321d0c1ea8217184e306c8e986b911f623d44568fc520da101c2d742178ace1cf4063871520b616ac04c874307aa1ce438b83d1042e10648c58b5f10a24b9220cc8fd11ea22dc7e2904920da18d494d87b6842f1a4c3a185fd05ba1aec836890b120e1efc8c58c35042e126ca06958f17c50f4606380990e861ce439e8717080e4c7497285af2c0a239c3df918b220a2f8a1e0c0c701321d0c3b783d50bfa1cf439087170e2a0f4420388a90d220f047e88acd20b62b2c221918b11fa23ec45b88ad24464e2caf98ab3155a102ca068ac487830f0456743d187a202643a18721115210641ea88a901321d0c35c866488334af45298acc87a32b3c063809907aa1cf438a83c1a0b62b2c2c9833b15b1031e09780c7078217542ec85d1127e24ec5668373159d0f06063812f139a272456885df0bc230e41b98c2c875b164c19d43738e2a16b42979598818f0f0420c8373018e0fa453040c786e610641ea86910132031c1e087210e2a05641d68c2d0d7216243a187390e2e44dc29e8b57080e58121e0c0c7013210641ea83730e86474c47d88ad078210742d743c187aa02648e988fb115a1d0c52983d50bfa1a442a291d311fa23d485b8fc520020f4409785d516a5031e09780c7078218fc2ea8c2a87a31aec1e8463f818e30e41e0c12f0ba2176c616433b8886462c8d491de818f031c06e833b0a5e42ec28486d1083a094c281433b818e026420c83d527ce0cec60e8b8718790cee9f384e9013210641b9812f0e860f541a987210b26174419d8c47067b486c98d433b8ede1d0c19d8543078244d447e88fb116e22d444188ad10864edc9868c6a8677150cab940c7813210641b9812f0e861dbc1ea83530e42230c2c985d10a86031c19d8b830d664c6c95c88e711ca1efc7e29135078241b219dc6bb12060a142059341152d031e04c85430b2610641ea869106e61d0c3b785fd06a61c84361852f167a1aec142840b20da242c484882f2b1e223445688db093240249db833d0676141c286863f08a6031c06d80d50af60bac94e816325a220f480f4b3d825e17445ab48c3813210641b983d51186246e2058b549187230c5bc89031511230e59e91d30cce1aec47a90b72756063c51f4851883a58121d6c1590e2a564a1b9c73d075a312c1d688c3025e1cf42ea85d1123621441b98ff716d50dce09785d10baa1cfc39c873d0e2e1c549e4841706e62d3c9f3906718ed2d3e20b829118ce31a406e90691eb64354991846904da125432d86f50a11214646183ad123604bc2ea873d10a258345ba4851969e151442883d4969f230c1d6891b025e174439e960d16f9246e09785d10baa15141ea873d169e2ff460393e717e22146390871521aa4c8c31a859112350eb609780990e860f541d688510baa17448e988fb115a2f5c5298bd890a32f6c1d6c099118604bc3a183d50e420eb46e093c9082e0f7489a88fd11f622dc44188ad10a2176c2a193b7185a4c349f38c1e9b83230c5ab83ad87aa1c848e988fd10d63d241d6904b14790eb639f812f0baa02641ea91d31e921c841a988fd116e22d447d88ad10862d6c5a88dc116a507b60f683ac90871a443a186b30c6e2e1c87e86df0dba4c6c9b087530882097c07e85990a3a210c1d64f498e2e4e426e0d40d27292e1ea318b43a222462a461cb4301321064097874307aa1cfc39088c30b2617442ed8543185a104c8e791d311f6220c456855d2636110c6239395183d230e20c8b8701320f548e988fb115a23f445a886b0d762cf420391cf025e175434887430e7e1c844618a5f18562c9c8258c1d272a30f431b955c970f026420c83d5170e474a20cc12f0e7a1c545f685d50ba2106461a4bed8e7a312a5c3c6bb0e8623ec47a88ad1f8a41b4203885096871cf45f18b43025e02643a183d517b617445ec91d322fe16ba5a1c6bb01320f542039027167b1d0c332c66520d92ce63328b378d76559a4f3c63728a515e63618506853f) (q (ReplayFast.packedGroup 6 0xa0c42788ff031e1e0438083ce89bb1a4c395878088af18cc3178433252510f63c891f90dbd0f562a585d10e8e46da1b2c73502660d921c1d28102750dce34b918c84d747642d942179d0655ec7a68780825f006c02180410711047e00d9502813b09ac9cf40999eaa1e4c7b0402587d2527200dc3530e420f540128099013a085c3a285430b2604bc3b8801b0d22474cab988fd11f623d445b8883111a22b485b84dd0aba157c3aa931b087a046c0b4811f05d31eb456a41918aee431422b850f0281047ea5485430ba615dc912845703160e0a00dc09907aa1cf4174801b0c6e316200dc2e9025e026404e8217004a0f5439e872106a6150c2c987450ea2239444495b311da22dc82488e7211e17f43b894fd13c62b646138c590ba61a2497b90c50aee182c21e811f08a6082400d940b0b6e30d424c86cd2925006e0c8819300350ba63d68024825f0ba404c809d0b261d1401283d512b604bcabc833b2b6d0ba61ea8099013a164c5f68691004a1d1439091d526361eb4623405d8fd21eec02e8134842f53bc01240c7894a56ea04ec0c706e60094295841f0842105404c83d50e421c5417485a7004a108420a809d004a1eb41ea86910e422b545ef81ed14c90276012842101320f5438a8b87013a2b4482d8aca813b101c01284150d7a032404c83d50c6e1a441a9872123a6085c18e88fd11f60c5c45b8883115a137487e860b007a18fc2d68599013a1c1c98d463f905e0f5404c8b87004a1c541758285025e416c5ed45ad809a43c22d3c63f0f5a2e1c5ad42e98d2215142d382e91565169e2a286910b4e0ba456245a78d220a146a540c787aa0dcc34880250a56107c21084150e42031c5ec8acf16aa07b452f40c781320f5439087150b4e18dc5c385ad137e2d4c60d86b720b630b42a291d311fa23ec45b88b5110622b404e80c68b5b00943d685ac8c7f2d4482d8b568b4f00943d683d50d221c8456a8b5b17be07b4adc4373804a14ac20f8421082a02641ea85fd0e7a27a45f189e518822b645af87ad06e6316461a8689115e441c21cc773087114ae962802489bb110431e860888a3434c89a44398bae10e20f9c5fd03e6233420c44398326128c803884d114648d438785b688331ad44f343c18d423d420f9c77322c9031e34886df0dba03f49b0825f0c12110401d85af00dd02762cc94ad0eb1009683d802507aa07cc2d783c1013a031c1bec43b06fd031e063873d18c200941ea872109b902760638c4d0872031c1ea8721013a0f741be81f30d222b6c14e8c36813b106404e837d8a560df4341869f087200941ea87210e2607cc34891d311fa22dc304843b09c24b748a344198872031c1ea8721083207cc34889568833175c56d409d8a8a0df4341869f08720094063809907aa1cf43908c8515ea1a448e9853711fa23ec47f88b7110622b440093610c124024109843b18f21384053809d150e062c8988a8714121c542c8855b0b12161c0d9815726a20fa496a8bfe86fb1a7c21c80c707aa1c5c38987cb06fa256c0f9845119022bd48e988f5216e169c9d584990831169e0c983d917fd11461ea81f30d221c8406384390e261f2c1be895b0e2e114458391d312ae23d485b83d915925284517445187aa07cc4ad91d311ea42dca4a845089bb1a44ae5860886ff1a7c29b84dc86fb1cf40638c6107ba1c4c3e5869f0872009406383d50e421a4489a88fd116e182421d853709ba0dfc1be84198d7e1a121bfca1b14120a744b3437d8e420f54012869f0d220f7489a88fd116e182421d853709ba1c4c3e5867b013200941ea83dd226a23ec45690090d220dfc1be8439018e1c5ca4c84190b4e31e220cc67b29321c8438b84190b4f4d3ca75908889bb12a42e284dc887307cc2d38025018e02641ea87210e2e1c54348873920b61a7c62691d311fa23ec45b88ad0c12402421d8c43067e05647fa863f0eb2490c2f48be50752432c1d18c370c5210e239cc0c7185200941ea85af968641222d3c5a7018e310c0ac871501320cfc01280c70e4216bc47d88ad0eb20ea481c8739083a2d8239cc5af11f60564063903908262f94142802502b240e4203809903e61c5419f80c70e4222b43a887090b5e23d480083c90ccb0fa453545af8b5e07ca31fc7210e2e1c5419f8159082648dc3ac45a787aa1cf404c80c7004a402447387bf0b4e1a249748c608b5f474c1ea45a7a3a6328a228c0c7189907b620491a0804b07cc0f683c107aa026431a80c7004a0eb462190d5186d10e6348876d0bfa474c47e929b200e2d820f6c43907aa07cc348876d0c6a031c2fe8c4d23a64a6c0f688fd11ea2d8462190b721aa30dca4a90071a962b6c5f2827f215510e631a84390c5a1afc22844398872114604c80c70e7e569a227c745231110e639f902d095218d4389869f0d7e447481885370df21384129933f056a544a0f9c73d018e3182033c10305e6544a012c49b07aa110c25c869101320d4c39091d3115e0eb447e88fb116e21ac44190492446130ca5b8635042603dc21c80250b2217a42fb855d0aca169c2a481a702ce07ca012c3d5296e144c24d80c707aa29ac86680c700ce1c544f68c5b18862ccc2c486bf223a119c2308859065205440ab824d004a225a21cc0c70e7e1c5481693df089e114421c80679486019c648441989d2147c4ab8c8c83db) (ReplayFast.packedGroup 6 0x26ac206818902060d6c4c7444b8b8e40fa081c3390e6a1a5c081432f86b60104022943118d20cbc51185c700ce38fc2218a2086b7006c1a095c4865f50c4497899d18d20dcc1f788f511fe40044009265136e0624aa691f4856342cc005808d0562016a160c03f008a1592159c1c503610ac62ef89c282070f8c8d240678e7656aa02fc01b0682510202ec2870d564dfa02dd43113d9011e393873512b2448c49a400f80160234a1889c913da176449d400d801a252c2ed8944801b177c2f089fe8017015c7df4009809a01249638e811b4e0024869800d1a82011c005869f0d4a3e9c3148e7d1d56003c74382a112f625e438986071d46133c74e400f820654da005c009258e003c34e800b00b63a8c0268e81008e0024007869d1f4e39f40068d41097625cc4fa82a10c0e3a1c3758eaa80b7013474080470012003c34e8fa71cfa00346a092c7090a1bc4374844b1d0e3aac74e82a10c0e25e2007c0491b4e4b1c0078ea300b30414862400f801e3aac3898058801f003c023800d1a82434c00480491b4e013474082710c1e184474e8e7d097625cc1508e8702060cba02cc047001a35044bd89f7015e24a2007c047001a35040268e81258e3e9c3148e7d1d561c4c50e89f70c0e003c2258e9c808f00346a08009009a3a0496386ad0d4218a47558047090a003c751871313ed011e00486a70d421ab40248da7258e112c74e80471d4604141604047a58e013474080090d4218a475586ad001a350438984bb13ed003686980090092369c0268e81258e40ac27f8ea3008e1ab416686a10d4e39f43148eab0e26003450e4047809240bc6d3400f890a120c75184bb1d390036303800b9d3a120c22540098092369c00481051d46040c0268e81258e18ac3148eab0df21c4c4ec40098092369c0268e81258e011c66690d321da13fc2828ea311f2117c31484691d5643c438990fd0012261c4888a0d011a1d1c47089b3082649cc0c081e88013013474092c7199a01246d390d321da0be487884650c52117c28288f909fe017c37c80091d320e4c0f180671d16398c73b8299056a0d6c6a0881121e900260268e81258e01246d380a1008e3334203800b1bd2019c14c82b1056a0acc73e8d4100123a4a005c041206633bc1d0400980b2003c006800b0012016c1b081ad00ba4c4a87ed2c70092369c666804d1d02434c876850511f23fec4f747138e261b6c74350f1809a093474050ed81c602840519030a1a7013474090d3258d0d461a89390a1a718a494d47138da6013474080491b4e0bcc1368712a18b1214160c4ff0a7d0ac615882c121890d6e0268e81258e0034666829921a6431415982b106b5434e14c82c505820d6e7498e7d06b6087a862c2f305f218ac45d50bf96c2429e2068b4ca0f74a14838c01b06ed41a63ba877b07fd3e4615a91cc9f1f3e3c7cb84ed1f213e3e27984f11f1d11562148454a0b309f4101504f84fa40ca813c3e70f0140362a18562a00f15ac6154ff78fa64dea420c84103f13f0604980f501613ea6080901a9f37045c8ae4f69859240ba7a8c9d1249625b27a6c6df20ea15da46bc8d708013d26043820089bf040426f4e83a992512c51b4dcb9b960fbc1f08c189b972aac1f18a5898d731ac62d4dc186e24d72332cbe50cca31826a5c7310d2246c2183c3070849329656d8c4d281630da651c175040131ae5b0831316650d761ae835f1e7131a6a5a892e8ec70a04893458ba15a1d8c5ba914d082642fc1378349220609442c591570e060ef2248c49121d9303e2bb8637181e23ea633c68b2125162e20990bf02fa06145ba914d0692440c0ac83db29d60a5c2c54bf19df23c041508d648b1709449a8858a97db029c0d94be996ae0c4c5944b7da9a60f5a431c67310c51d8e20990bf02b22df438a876296fb0d242098b752206456485547638ec616225bac413069205649c883db0d0607a403c801d03de038c23491c70bea16325b5ccef0e3d2d8e2a592c2969f2c7c0578a5096873ec46ee84ed1f512cf62948508952f153454b450b8d86015c02884a50a152ce635c95e4960f1b1ca4c4af580e601dc2d44a6d890e124428349e78d96094c22b922a923704a49ad45499236316c4f38a6d0a911c0e00d8702952f014c02b858e94db17847e88c308a93152456a4a53a38a558250dc7371fd1279e2a4891b18b630f42ef8ad4939b27342ef85db15dd273657d85e118e515962e2852909cd15265ef85492676275c99a454988262f7a2a3c443235502b61a0801b08020e1a054c13306e623fc40081b3015202b40d788fb110623f445b872d0d2e110c8d892232356159413184810432151c2a4816f201926fe35690ca92cf110ca93495b86961c7a48dd31917bd241605f80c50d424ee23aec0570eb91e5e3558796824f0ce409348d587ca4792461c49f0b6522a61f382830816166635d8598912f1aac1fb828b25061e5a42cc69907e21e02428d0a121a1210e0dd8dca8fd3152ca0447b78d1a1adc18988d528391e8e3a385df0f451d6600d8779096a533239ec5430e8e1c4239cc3e1031e479a390c5fd2a751c4e08183328c7f1dcc3c088fd11ea537480345b7908e0f3a2d6c70b0dfa1c14386890485570a1415545a7a31644449114599a09e16643808ca48b3341b437d904e8aef1a2c3c0452b8e6a53b2287c3e70d32)))) (q (q (ReplayFast.packedGroup 6 0x1c1e14590aa8a8f26e42a385590042462c47a8fc526b20b9c8378747141e2dd44ac85d90bc228647e88a048a8f26e4af0802105ce41bc3838747138615641a4802116ea151c488894d212a244c86a86350c9a16bc4a749118ef6294ca3989430e6e1ee44a745478bb217842a38a0121aa18d432685af1429151e2ac912306921dec010868b14a651cc4c787371406151c491462b801e260a2acc00f13061564315480b8266510a2acd18b11ea40042ac80210d16017c1ee89a30b33102c2cc462b80421a2c4d3840b0b3247ec1ee89168b330a142cc461f8e5a1754a82402193ae00841e84559934614144c543d1801e0f42010c7b30692008402f812f07e613961ee83a90e5a003c4ef898312da1d0c35d869924d614f447d840f115a24ec9db8b75138500864ef898b0042462c7f2896d09ca0a2c9bf83dd247100863a1800f1306010c02288fb11ea22b47e28b3712762dd44e1802120121a7430f4021807e01144a089d1138654343c389b913920084857896c8a0b102c91f44e58d3e1a844b8432fa0ca55d202ec6352b410086221832e801f003c891802080b71acc36f4021801e010c022898b0042016c4e887370c9a188202dc05d00b6279202ec96d0c060fb489a88fd116e24947a8405b8f5e003a010c98b001e016c01f802100860a1c89489d709ca274402e89b90d5a202c16a83dd061e14143d789e48a0b1a24359803f008a44d447e88b50dc2144c27084a5095226f484989c889cb010c022862a80bb0104022844306ba279402e891d02661e4c71f435d924a16ba197cfe522223f62011c69b2199003e492805b0046277c03e807b00f201fc007874309ca23d47e2879f080e23ec45688fd116e0d7439185fd065e1dbca3d87510ab2236c19b938a86bb139447a8fc506ba53a44ef805b00fa01ec03c807f001e139447a8fc5253618d459c88fb115a280c80490b314151396011832f0d32277c391878107ba3f6c02f894686bb01f403d807900fe003c02d89df2ae2275a197c96d2252275c143805b0046277c03d807900fa01fc359868b06ba4dfc1ee832e86bb008c4ef86ad0d4e27445c389b8865f003c076402393be016c3a189e5004624443b7835d131626e44b684e5065e272448e836313450d764f280670046244402f83f912e2249c4bb402393ca24444dc89110a0a246410e83530532008c1df83df07f601f403d8353077a01040218f351c32172c1ae40239222141448c821d00460104021891d02664c3a48cc91913bd1396354803f008a139248cc91900be262a48cc9b91256262c1fa805b00f601e403e807f001e24645b487b1136124ae14c9595124f0d0409783a90e4a016c3a1807b00f200fc022807d00fe003c48c8b690eaa275c472950d1f8a2ce44de49198b9625e2272c4a90b92139248bc05f13192446496807d00f601e403f800f00ce016c3b7891712c224ac3a18727123201f403d807900fe003c48b89611256019c0208045124e264c50a81330f82110c4ba91291222196c720492780b61d0c033876f124e26541b19265135d259e5ba8a0a924f01f403d807900fe003c7e588a3116e1c9c22186930c12249631a929a923301ec03c807d00fe249c49289190bfa110c2a28fcb2bde228444188db06b2158a495c067143e266450c8731088615147e588a11106158c099892a92c3017c033891d13a2010401f80450f2644fa48bc5c700ce010401f8045122e287c49584431c7e35fc0d68133015e3ddc4cc83f912f9245e48b807d00f601e403f800f00f601fc1ad85a912f23eda48bc067097201e403f8917050e44a435594650a7e25844b381331239259e4ca8997115e263a48bc07b00f200fc022807d00fe245c4b5899512ce246248bc041008601144bd84431e7638fc10e8133122d25ee020803f12ee249c05781331a652586020803f008a34cca2c8e3e925b258402d8799125a02bc4bf91290f6925e602080451c9e25ce2ad8f9e92c301f403d807900fe003c020803f008a258469a855b1b01258603e807b00f201fc0078961007e36324b0c03f0bd2362a4a3cfe50f020f9c4c44941937a41f44e149378ba24182499c49f231d24be025916c92530874ae6491396ea250a488ca170c6e2852476c5fd220123867088d6303423ae23abc68b0f111c4e0ea81cd1ced1bc66de81d11b3d1bae70994b91d751ba61f5818f26c918ae39b91ec8c1f34ac705819d1be515960b68e288a0b019c4e84503868204ba197c3f700b90b06348869912ed008e7ed89a2801f003c011841d02b20ac4023859f04a642841a083bc8563094c1d2404782b2162438e947e8047003c005808d083a008c94d86cb1f7e094c94b850301ba3d6c85d8303050e1bd419a400f80160234a1893c5001e0ac44b4876f065e011c859815b128e1d1c2a182c1128214144a7929b0aca18d449a90490682448c09788b712b20ea447685930ead15962fe80472536094c31a904911621f4419b8339074e104449b4505928e019c4b0929b092e18d44ac84cfac064022197c9430bb6251c197844b12c10cbe93285db128e24dc3be929112821534020803f0086170c33a868312260d6c1f48935224a04cc49984032aed0ac6007800b011a50c415884cf25220cbc4f985e113f1133e26785e10bba284a267ca090bbe27ea197c32f0bc2248c2258a0724ca) (ReplayFast.packedGroup 6 0x1cb414e49958cc657fa4c9c6b32ba926463a38f3292af1cb44ab498f8d4256224a7c72b129d07b639681ec813b006c04e498d8e320b7a03fc51500fd262e3bd91e29313103c85349878d32409a22bc67b08ad260e393946a92ff1cc4981497d8d2647da4bdc72d23d1247634993e892231c9448e446f82be244220bc105082d1156237845483f7095c0fd49798b964f724bbc6b32bed25d61a694ea92e3006c8f9438580360e121c5c01b07150e1e00d83868e83006c3a04009809600224b6c167279925ae00d918292cf1dcca1048078da2201a4b0c68f2515256612f939c929f1db4ab9465f8e5a197a335c72d0cd525363b89418928f1a9ca2642ef8d860bba49dc01b1fdd24b639292f692571cbc7a743638ee20d8a493c747237d203634e880c92471dc4a40473f8e7e509a48ec7432621005e0b28016922f1a34a42491586f62452488c1170269240656c88f7958a0f9c55643ed87e20fb452744e589ca0fc41f78b1890af0fa49ab43c98f7e212419c92ed0cc60f223bfc3f708b11c261fa8fda8d831aa481242ab83120aaa35ec3f508b119860b7816d0ea913b674f84ed1d4518ae29491670a1207dc96045ff9f964c1c824455985960adc17c438980360e22281c2a3034a3f02272c5ff148911460be9192883300dc07b87c881d700dc07587bc882f13fc070432f87720e7a18cc0dd0da2105c8c242e38bb6178457b42df82fe41ea160c5db16d10a9e5678ad50d6a2b2c24d85150d1a0a9c56d876f0bb641f4485886f116a0b8c05586cb15660b7c7ea872105822b4a171cad515961a3428a86b515b641f448588b50dba18d4435849b15ae1ed420c8ad322d210ec25e42a795aa1a3417188b50f521eac56c8ad708322b4ca1882a685c72b5434688fd0f521eac56c8ad70e461dfa16fcab3158a0a143b98ad515961a3424d86b515b610942ed907d0816242c68488be85831a3428a849b0e6e1ad43d58adb0ede176c83e890b120e02ac435886f116a1efc339867d21823f54a57830f062622fc0538aad0dfa0b5c1fb83dd0aee2b62153cab3159e2b54345877d0d6a1d2439187b5054e2b4499b8acb0a2a430436e83130c6a2ab49058abb258a101c8fd841515890a9e345854b0b9e4cb2055c6b5116a21bc28a91b280ff126c35a84f480fb1a3c1408313055101ee0558319054d01e6007871b21ba42f202fc105248101160b281631ed9010e0b281428083213c86c87c3120216d4330878880431cb48b993aa803b2f2c871940a801f01f4281802113da0074384800f007f101c962401d875201fc03e805f07ba277c48b803f0e56248c60789d6801f01f402f83dd003a268c0078983050a245c01f8451079100fe00e89a300fa011401f8fd313a100fe03e8043008a00fc96489d0807f25b401f807d2246245c1f3862b122e01f400d89d113be1a7439189d70f021adc18984e511f900fe48b807d0086011434392c90581007601089ed00fa003c00d804100863fcc1f9911f068601e400e841505be260c48e93292802038c4de893b00f6032401f407b80fa01e403d801b0082010c7f9820105be003c1f9911f12210b7e20a807d003601040218ff307e6003c4c1896d06261b044eb403f808200fc68d81a71b2901fe891807d865e279403f89b900fa25b4007898313160b7c31a8857125a46bc4e842df9246275c315807f13160cbc35b89e513721cbc345807d12da0fb41898f4c80fb003c03c807d12460ccc1978559124d01fe49589bd0c5624b448b868d13161db4397877f0a2a1a3435e849b00f201fc491892b097214fc47b898b11fa23d443788b50dc21b7431a82df09ee114ca7f42df8a2a1a34020804305c60b7c1708fc719d2341465c8ce307260d7c67a44e18d0613824a1c31325f125063979574925724ac47b49358d1654e2496c92313ad24ae49189d7122e4ca44c5800f13061a2c20391fb082a268a493c3ff2865248e01087ad13d924662a585b4922f0cbc4f24913834e066c6a341f38d1207ca488c041007e3f7247bc02113d9233e140821d07d60ab236fcf8f1b9e374c2758dcc8a8f006c97f432f80421ea44f6412f8d8614bc98a406788160a147f5402180421ebc4ef87430a8e242c45a800f00f201f419783330042019c31586bb0086275c4e886890c6e1b7c189896d025e50cc842898b13460f741e84547804218ac35d8b372a4a24ec203840b13462dd44e190111392171c47b44e5916a010c02294f50c421a1c9be43d1867232d2197c7b1004300844f2412f801e01e403e83f9066650ca010c62b07a20d2401086d30a8e1564197805f22461394097432f87a2151c39680210d66244c189831d0c6a24448d788cf065e215c50a894f0f0e259a42bc043008a215a197c8cf0a8e011401f80210d161acc48983130e5a55d447e88b50dc2144c96b832f001e01e400e81b7248a178406f85d9280e2802467c91300421acc18985470b8a233a488c0210d66244c1898547119e24442e2899292230084396832f07a21e1c4c88b75122224d2467c68b007e011427385130dc2233c3df8fe51315244e01086d30a8e0f442ac896c922317649224559801e01e401f804300fa1ab4145833305a9151e2a389111371151e2ac83490a8e101c02f9123025e473c2724911923a262c010862b0a8e103c8c588fd104e560c49d855912da)) (q (ReplayFast.packedGroup 6 0x3cb678086db1e593a1e36982a69b43012c6d04d9d8392367272eceed038a397272ace55037e3a1a7e3c1b9038607147714fc382ce3f0a76fc43308d5368602680491b4115966cf85649cbf397c0e18ede9cd305a40b3815f1cd135666ac80f301f635ca6accd5901ee3bfa7e1c16d02c237827e0c05101fe02326b5c7131ad509ce139827907110a9e1538acc9f1f2b5c31b8ad29e9b1a2c3918f4c8e5744d439592b69efb0c4c5ae4f7980ae120c0464f778eee4b7c9734f5ba6f2038a0e0c1c903823aaa7a8c6a70c371cdc30d4f4f8e360e8279dc1750306162279ac6f305e2499a799c1e1265d20fe0bc875c802b09848ee883d107e1fbc407801502812a3e0af8a8f27053a7e1a489b891a7183c0d588d29d3b14547204d5d9f7e4a5c7e48033268534860d181a51a41183e6ae860e8e271bc438981b9037e369a745ca51144e064c53046f19d161c4c3784e8b9b52394c0ec8ebc9d03078c93f4e7d82ca134a71dce3b24f9124e88985c70925390671b890a9c77117c128808d0c5e09f41cf4e378d1a22d443584bd2b521b72714c73524c1386e00d90c89c33152c2e985b09be70a1c6f4c6a70d09374e2ec8dd30a8a23c491c890711ea1e8485b925a9ba71764206840f0f0e48e447a90b7210244cc51e926517ae42cc5ec4dcf803654c26e6c6cb245522a634c88a89b5709cc15e83349b3f05ac0b781711c1136565678adb0ba22b4230bc02902a6037a11cc61704724462000c04b0616033400087bc9b030bcc45d4d7fa5be4cba389c1bb0e2535ae6d58eaf038239526b1d1f51fc21e8a10ec133043a38726a0cf191c76066c7704d2b827e44f40dc81c11b612b267418ac8940f4dd45034d239b1a3bcc0d08e4e92cf4cec0f781e90202023236bc0af0d1e0a0c24f945d031e228c453886b104e4364260941d0dae259a68dc5310a5a02325e4c7310e6a2f22684ca2f0bb2178453f4d058ba2175453e4cf59ef238dc2ad8f8499df15bc18d4ce9807a00ec01b8d6a99c7063cab74c699cc607046d947fd83161ff254ac2fb22aa1a12374c1330dd108ee00d834307ea08ea4c9c3e107a1261625a803493030a1420583cc8eb312cc3ac492d823e006c043827506ee0e1a476c341076e0e223dbc44322c6488a39ec2810f6d182e39a83390e79182613b827d071111ce25088f487930ce4476422584a62a52085c289044902ce08582b9277202ca1e3c04b19ba11cc8b5431b82ca166c887804285830f8c1e4429b8c6e1a2439285fd130a26041e386b50f522d843b7874305822d5c25195fb0baa242c5b492fb116e22d445f81710c12182cad0805b08f2097c14d851706350b063d48b61078e22bc5a8929116aa164c16043c7878e1ea45b043c796a631a45ab86b30e861dbc31b86890e4a17f44c9854516aa24b45a8849f27aa412489c88b1080e1f444608337078e09fc1ed8b4c925b1d0c30185cb12f214a447b843b205a24b4284859129ae32e60ef858c98d31d0cae98b550b2624b4abc843b12f22d42607c49f2bcd198607d87550ea219848ed4199823a07340cc4bcb8bb216c25bac7370e3d2dae45188a7160343644b34af78d4e2c021c2c34107092a56364863308ca037420e830d05260a3c500803502a651fa529c40b24e923560c788d491ef25e4816862a90af436ca1c463fa8621b1c9629509214a101c31f8a53152a174c5598ac50f560a1456b872310ae289a45ec17127350cc6562868b23f62aec39186350c6e18bc569823d24162ab447b88bd066215da42bc18f10ad2a5696286c72a122c1c54a8acf160e4b1454a84070d8e4294a188b5517b20a144cc8a5e952b4264234800f0aa209441ce858d095a17cc8e34a538c7e1b1ca848a0b0ba61ea43639509258a282c20390a528622d7c5f18c410f5656dc0c9921918ba309c39394468c7f1b1ca84863f1416175c3d48c3494171ea456c463fa58a101c36390a52a1250c45058a53159a2acc3d587ad15ae2b54391868b0c7e0fa45134a538d8e542485292c51416101ca1885d716a60a144cc8a5c94172f5c2eb8ac48a6714cc9af40c1a7720302329c24d0ca64472007d0d5213209c412884690d92526450585872b26055c0bc84ad001e1442511c313279d28863b895c6943f3c840cf8f7c943b030c062802924a5135e01b803b007a00e470e8d2309ae386a50cc48b0a7d1836348860d2269285e0fe81ff011928561f482aa80c7018c43f4a138e8e4152507c78920a252a2306d111007600f4395860c892305940b58de6801f003c2484759801e1d623aec00f0eb928360078b6a9237003c48d4a0b801e5662504c00f1529281e00795c2940b003cac24a03801e5012500c00f19dd27fe007955093f7003c90f49f9801e521a4fbc00f29b527d6007935093e7003c99a49ed801e404a1a3c00f068d2796007934693bf003c99c453b801e14ea3b0c00f0ec11f6600787d893af003c9994111801e04424e8c00f2115091600782449037003c40d49c9801e47ba4e1c00f254126f600791569373003c8ac43bb801e0eea2d2c00f0b49232600788c8936f003c7e144ad801e12b24d9c00f211123a600788e89363003c81049af801e406201ac00f00690236007808c93571aec4c849a7897634fa4d1c16302812676398904a93331cb487b49618d6e2582374c7330dd1265e34994b6853b) (q (ReplayFast.packedGroup 6 0x350c73348d387ca0fa4598483f95662b1456c892b1575201635682bb0d091f9e4898fdc8dd71ab416b465b8a2a2a12316c2f5202d185e062860e896f09d48d64495833e066c71c44879dea06746c74445833a36121b6c2c327c90bc646986ea854f195c04641c1a97a10020bcce471b0a068477541359de606e4753412b86da46b2060c1350be60bc425b86cd018205e4818803128621e9c1ce86170a12121c41f93530cae090a060c7a91a6e12dc366812b0eee1b4c2f485f70f560a9c6a680c1092a196c96281c1280e18b435288072701070631a87ab100a49dc200860f086d030609585e9096e1b343bb87e71a9a04ac17886d30f560a9c19a85e90bee1ea469b80c124ee10043078d211b6a289a060c12b05e21b4c3d582a7066a12dc2f494890bee34dc36687770a1a070433a80c1088a289a402c63510091f9e3f3862c9aab18a41d14d4da80612da69bcffb096d0bc63d582f08fcf40bc366850d228a12c4061462d89ce4b34252848d204610b428344b78f560a9c57a82f1096e05e48ce808c896f1f9c3d582f1096e50c407244b78f5218b43d586350fce17dc2f484b68c5b1f9c09587ab05e21b4c15383350bee17cc2f481c11d0e18b480a802d27a253fa316d2c109ce3f2431647e78bee1f9a270c67709c1349e72a8f228447139c01684ab0445344e200860e9a230d0c85a48eba0aa23ac6bd819d1dad23ae0cf9060888b50c48a0844511d63c0267ccd3719f23802489d0a7122606746934cf9834e3552505c19b034e3532475cd75034e388a264ca39062628f20fac341070d04ae095813582fe4a1409b81250a8d04ae09a81f521121eac0fa87a90bee17a409a80bb0d5a04ac31a84950b524b140bc8ea3202612de69588eb15ad04ae09a85f30bd207d409584b700d640b4a7f44b783ea1ab409a8683096d04ae96287a50f5617cc2f48af5026a07d405c877709921c5438b8a0b1bd201ac144848d140a16a40bc812a941707d435686831f8513269aa84c919f1261614488e892db068c75d491f9cf23cbc0e88ebe83eb07d43d585f305e204d49e586cd20f523ae56795d715b107d696287a50f561b4c15382f1026a1ddc05f802d051a027c9e88de9249e53fa09ac1350da617a42f987ab03ea1ab4a1284e7259a0b642468d131dbd07d63d581f502fe25b20fac1350f561ea42fb85e9204207d43aec635086f299c52d8a69099e297a0fac5e90bee04d481087ab054e0bc42f986d31b9e00f44c288eb291207d45058d591a421d7441f815d1b6a10dc533891f0c82190c86348eb8f561ea42fb85f30bd216445338a5b14ba29a452f918b0a2a1db42a1874511f63c8c7d88d111dd6391c1ab85dd11d5261609a86d30f560bc415389850f4d373e9f194fe977745bc536ca51147a29144958a6894171424af69371182526163678333204d25b68ce85a88fcf1f9ca8442a781160a9a3f3c7a503d110de6c78fb31f763e844b68e50826b1eac17885f70bd21ddc09a82bb059e1f9c31a84950b524b140bc8437204a3a8c80988059a561eac56b8a0b2bae2b3a3f3c135086e0b3c15d84b78bd21ddc96287a509b226fc7e14437826a0b3c3d582f10eee02fc36393b885e3021404085a8826b1ea409a801b1fd50a9e04385a8826b1eac2f985e9026a1ab496692c11fe6509427387a7094e12342d48fc31a1e115c79a82d4826b1b1c3bb82df0f561ea436987a7214a3ddc1ff8135092a4fc42d48087249e08d47f741358f520ffc3d3877705be1eac2fb85f30bd21b4c90594fb054e522409a81f51dee29b42d481851fdd07d61788bba826b0d4c14c82bd20320dbc6e78d591a42377c9268db511a607d408a88050fa61f9c09a8e3f1c8e4e1469942a78f520ffc3bb82df054e1eac1a08389030a466a153c7a907fe1ddc15b82bd20320a9c6e7822b22a210dc25b855513090a9e3bb901905961e9c3d485f70bd20ffc6e7822b096e0a9c48d8071202534ae3898d2b1cc136d67328db51a852eee5dd92670b510a9e2fb85f30eee1b4c15e9019096e12d407381c1054d3b2e24684311a193956723819b1dd507060e086f09a8739540e281b91d950bc61789444858b0b148974d219e5a3c8a469d1491bfa0674699460f91a6183c6908d431bd5429e4898dee9a9335240d38df0a1172b141f48ad89a6f066c0ce8d36a1133d6ca1f508587260e2283dd59d017d41860d58d50a0ab3c446b281a51d753c6673a8f19039e3aea825c3e107de2f8a035c0b9017601aa15ac2b5058e1a12769c06b017d38c6718819b1da540c6a84815a982719d460950278ce65562810d0272042384a813d201035606a46995021a82235927e1d19d1dbd377e7e18dde9ad3385c6b481a11d7d406615b91f09ac306846b04f7782f23dda809c7a50eee079c21180e3051a457a76fc777288a53fc76f90309fe71ab42714fef86820e227f5d31907fd3f6614d8b589efb3df459744458c7e2fa2166c2cd08893bde33a94969cd31a2c993872f0aed34b63519342807b00e401e80371a5935666ac8ef69bbf39a46ef81631c113f5625685069ab303e46ac4ef79ab203f407a8d609d572acc1898aac9ccb39940dc81bf1d55399673281c51ded35ae0e88e7083831c4c6b581c11b6b1b6c72e41c1838236d27add4311d463fec9c04ea381fe026c7ad8cc89cbb39740dc81bf1d45) (ReplayFast.packedGroup 6 0x32ec99b8c270d1a126c055958f0d962d7a680cc3521da312a3c2c78517be2f5c5b9cf1720f91e163da8d0107d21d1c5b98ebf0f0a311c7bac68b0d661cb429e4b73880e102c8798f7516a51e163a3878521e61de44818e1b16e643c62a992968f0b0fa434586b320de14f4483870110921efc3c24f7584a6410275fc747031e17449034d0187fe1d1c68084071d7e43c4ac64ebf87d23afa680c7471a023dd4879d07d21e3241c3df95409eeb2e7424b85430672253c6174ebf8e5a085c19c8b9c9a030fa43a38f7508162d4c5a485db0672340475f4f7587d21d1c7ba90dd0bb62ed2876c5cf0fd1438e3468172a1bb41bc78bc9070f7e4bf272ac8f5216e23ec3b6854b289d2f3e2a5818f0b9e3c5c3f44b8f979e2e3c1f08e54a1b7084c03d4619a352510a28bc517062e186272fc13321e52ed65da899316e516de3c088f5216e063c2d985b10cde1c3c2db4ced895e33b41468e5e9cef102c73b50d386922df282fc4a320be52a2866cd8d0f2635f2864c13f250d2086078882125591d8e1f58762a18f18dc9254cb38e6a04cc65988da9f67104c7d94fe1880e3ece99d89f281571a340554f778a963c544624f1786721ca478ac7732b791fa60c787e89dc7152c9fa4edb82a628224c0c40b229e260275fc76d0e5a150c8fe95409d73117ca674d5b8e6e4c02690cd211ab5385e1a083a69c0338040cf81a31c2d380670081a91d7d125676d84951e29111679184451dd539562058e5511a13ace17887930c1d3ac61f487569d2b0fdc3cb434f869e5632115c3ff08020d1411583888b9317248464d5b9c12356c0d08eb09cef54941a7cfe113010a5614a834f042139ce12690ee9cd719fc2864a8f84d22a3a731c7790cea19ec25493ee9ca73acc0e88e6a9a8739dc7318f1a852f3a6475a81db1ca5029614b80a49063350c75c8f17039e39ca395c7751826409c91588f88c7b099441844418c7a11043954e779cc639da6f0cef31d4e073c7bb4ddb82ca05ac0b88de09b67120423e8fb28123105c01680909087376c0dd8ef0837b36cc0de88429b673b8c0e38db29cc73a547e38e6303963962862c6770cfa1be274cc1d103ae39b20bbc75f02ee4f5a74ac1bd03723a6272fc779095e26146764227844e08426a1ce951cbd007e814801e92d70d1c1c3430b8c6e25aa001c6a71a85000618580010f7a1f7c0018520856b0ad48174e779d7a073c73b50c195560fb451d4b999b962e641f48bd2972f1d6c38f4a55972e292c55183e314a942fe04295c0a17b280499050a786960e8a852c72324a91c96392875287931dcc1e4509d8d6655ba848d28f22962c62844c72d2661420e34b80ec89cb13945348b3107d62ea21f3c3e711a62c7c1f88be287cf294451c83e714d141ee144803487230e443b546ed8456047a371c6e30dd933b6350909c813f40bc0618ced013e1432655ccdf033a32aa6b3cbdf031e311a69acd351c2a359c0d08ebc9a6b41ec6ff819d1a6941ee0d3819b1aa541de27186e30d093c6675394a51de51bb637686849d2f3c6474b81c303723b8274bce61037a3a5a288c6c30a2141ce8398f0101ea3592839c0f901e635d2830c05100ae142282ac2510069408e0c78856864f0c9c194808ca0431a4414e5015881a2f8a231c463018d404e848878311ea42dc7e288dea00719347a84ff397be102c5ad4feba4da44d45954e559fc2294a6dccdb909c538e634585989b73129ca304d9d8d1641dc3ab47c58d161f12176c2ed05ee1a1230cc68b0c321d5a634c1d51b711c4e2e184b513fd1bc638986f118d207146ce4e23894a454a670d02f03dd336e25295ec999f388c6708ccf03ae336a6b5ce391caa1b6c6b54fdd8e460c726e4cdc92825288e13690828acb059c2b2472b8d221caa299c6c30a651da63478a2288a3048c22840eb809203aa171c5d505c501a63b48068847309dc11c40c78d86031a7e4c59f26490646387819085cb1adc172460d8d36400a21ec73b087902a630680a89f8710348cc4fa38d1a44827cfc72525713dde74b8ee103a23e32711ce23037e072c6694e239a1606f466c4cbf9a32337c0df8cd690b732fc7118cde88ab216c22a4989a17e26242048be4900b4ee44024f2fa05e0aec9d44f2d87f240ba788c7890e5a553a781ce431dd206846c14edfa3864f8c2c74ea382f213c46a64e87819a00440a14199812e066273cd48922a616fa402c805202934167d88d8d09763e7a53fce791a0a29fc2ed8a889cf32a4c54e85cf150d33266649381279640bc25292f4992b325473c85d50ba231d273ccc7d0bb63222733cd8f1a324b72732d3cb137e40ba72acf2f1e061b6c7924e399d5e3afc36d8eb69c47066c66b432394d629842e88a5e86430c8c190808c9bbf3e1c779819f1e5525b66ef896d1c26067c6fe496d9bbe06a44b64ddf9c6a3c440cd8ed69b9f3bcc727819b1e55363e6c68ef3033a3caa67fccff033e335a258c4b1016d1b8683986e09ac31a243478b2a9a9b366468e81a11b61238e015820f11c504d66a68135037e07147304d4d9d7639d40e88f2a89e713cc7d14d4988020ffc16483889a8708b4311491f9cca247a69bc68b0d1a29e2279c4f31bad34be5348a45147a47ec5284d298a2a2972690cd49033a066c6944a0b9a4237e45058eb69a433484505819d1a5d34866b08e0e9227)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ce29787b481ab03540208172830b1b0c48293cb1cd5035602e80d50be2522206ac05d049206142fd85c5095e1de483086c9269a141c06d80d52796119422f88e914021ed41288653223a26bc373814f0d0a0e8c144904f1a25061625790610d92466c9a68507029e061406d8465217a23a2124c05d008209240b9432f88be1954a6742498d925264197852d0492285c1dd42498d92526412485ed12350eee19785310a5a12bc3649499044a02340a781e701b613fc93e88e88493195c12490ee865f1b24257850708be11949a680d501b652641dd8a01044a1694046814f111e0e8c31494ba844b195c7394173a54a31846208b5f1896102c4d5404180ba3fec0b98be500ba01040b98c430f6608943d985e318be031c2298543036e31342c9832f031e1d141f4926f12f623ec44588e7110615ec9db9009151e510a2f1c3e918be1c8c61486970f0223d485b8ee3189908961f484e9036e16ac097933708a6317c3a2872318521a5c2a185930f0223ec441888d2886113c2bd85e310a64e0a0b9c05d008208943d981730a1f143c5ec41738e5a14ac0db812f266e114c5ea912b11f6220c44688ad17b2150c5f093b70b26133c0b99442844b010402e852f20c2089441b890316a920de41b87b3266e23ca41bc7b3106e23ce4818b5d16c62d5a41bc3e90f661d1c0db812f08a6240c41b909711f6220c44688ad16ba164c2679443276e150c0b9c1730af520de4818b508fd3194475c40ad9fa602b20b9c133151d0106020817300b914ae3a1874718090f3638b83370a5647b20b9cbe517be05cc3a38bd882e71acc3458173079a1c0648387bf25d105ce97e88f51f8a41bc20394890be205ca287cbdb16c62f821e6cbd920222f6a020c0410f6905ce0f4814f111e154c0b9432f8e461d1419c8e55240505ce36493a7111e07ac38e855501b6035471d80348157150c6a5404180ba01041f48c43187a1a2c2cc800b16a9010602e80410017002c112404187d21db4364804116b62d8435992fd0e8e338c47d90dd16ae101c3bc84af0a86223c38e8555227604dc0b98b4907fe143a020c3e9050a02ac203832f0082311c71c8c4c80830fa42a5818f00820f32197c6c929321de4257890312562eac1a083b71c3605cca448555256a17b450483a281571b24a4c80ab095e223c38e8555291244ec2f885ed03d6282428380d521de0cbc4d740ab87d21c042cc86bb0d1602aa380c2850d9252641f48c5b189a1a2c2a5818f0f12010447a8837216e0ce44798919175630a424c92f1208214a476d450f867232ca0b9d16f11da4064200405d80ba1eb402e81730a1e1c04630470f9f7e432492e470198961c045fe84a30d72463c6034701989631048748c35241a1fa2287c1730a1e1c046088c0917fe199460087b3182d1c065ed8bd916c61ecc5f0450f8e1e1c0462187b30a1d1c3e38787018e020fa448790131855243e1f48b6320261ecc619470182e630e40b98c2d07d21ecc38048d38e161c143868f150b69143e1f4854b186e52a445087c3110623fc287913518be1d143918bcf17562ccc62a920f1fa51c3e0b98c4c8e03176c72f8c4880cf30e45aa84a30baa15140334517983e243c5a8437f8e8e30b46498b5282e70dfc630837f18820dfc0b987b3186a176c20e907d121222344568c5d24224edc09f83a9056105ce1bf8be306fe31840b98c40869f470c28b41738f663afc61a8b5f20fa2424456888312161d1c24d89932b3e05cc4698ba918ba314c350958682e7126c83e890b2b3e1d1c2058285121222b444185db069e32d40b9870f0e021a1c5c7801b18ba539c6294b8f8e8e0ffc5c78593293653126a5c77306721cd495d4c738bb6397a1bfc37f17b22f9499b8bd517ae578483e437f98e60dfc99b83e9183a4a6ca7486351a9630ea639d33718e61ecc1f4872d18521a5c3c088fb110622b462f8983288640241d6843b026618d462a9215175531ce99b87b30e8e0fa463986b90bb63a34758c69721113a362ed83e91cbe3092639cc1b07d2425c47d88ad110630cc1d69443026630bc6398b9c9cbf2ce4680d06524dd0dfe1bf8b551206310a65dc7432a4931ce34e9586869f102c1a7480d8672397a1bfc7b307d24cdc1bf8b6116ba2d4c5a886b90bb6420a1bfc7b318e6240caa088fb1106510c4c1813308762eac1bf801b101a30a41d68c5498e7240c62f405da9de0172217d4291fa600b4019842f11d13006a5487c311fe49ba507cf7f1ef615bc7464947aada43b23c2cfff2ae1145e3f685c28157338c4818b8280bb02ac02e8517181232340c78c790946325c1f48c910d16008228bcc410a2e321c6018c730aef0fa480945178d16145c600909317e5145e1f48c2b202630e202ecc43188230f45ec868b07d2166475888fd116a0174098d337183901765aa8c2b2536145402e40ab815631845f286650f0a27bc4f58c5b186e317c35a87230aee23ec44188ad276e4024a2182690c6a1904098813325364e6c28b8b608f0b199462d8c370d161e145078c4c8f0b30dc75888fd10d64cdc61490790a2a245c59989970876400c62a40ab8f0a2f8c3a38c59186a1acc2ed879b120e423c6808c59186a176c83e890b1e2e32ec1ee88d307c22ea499b886b184e145405589970cfa251c6294f17986a102c5af86cb01563afe99b8c269977) (ReplayFast.packedGroup 6 0x63c46287c3121a17443a3956f0f3e1acc0058ff2813310a45ad40678f62064462380670132007e00d86a9094a172c2948979284a33ac796801f167902660058191067a1ebc6248c390b2611d43698be9065a06342f4809888eb0f94594433d8f5e019c0c88c4d07f2002c61c87470a861acc6248b570e4e164c1a0840b067a41b462289091106515a214cfd916b9019e033819118710eee3e08c4480cf06443d780668323171ca44418d8da6307c594800b0d9202bc1968be9013e35d2033c0670e8a31345d0899300162d5a033cc9d178a1d1c4c9800b1709000e02087a90082000c14d800300ce01043d78191031a2fcc60281f38baa54ac3e1890d16710636020806700061ebc0c895e9031906460c887b1180506460c687b10bb626d46068c570b8e04a448d802b140241f4484888d115a48449db813f07524c820c6c7b117f1000e0338be50082019c3d781b7000606345f98c050baa1e14a95418d8a561acc8088907211e54ac3599011120e423c48488ad111a220c2a585d117f61c9c2c993b7089e402446289832426439c23a8429031a0642001c06700064cdc5ed40038082019c3d7800317b2176c359907d1216242443581f3111a22b41dd851509361a342608fb1014e17e46c743bb93522fac5f793b72422246c1d4813f04a2429a001cbf3135a2f9c5fd8bf50a86164c2e3812929e6246c5fb802b005e1a8c39d8459045e04ec1fd8b95000604cca1d8e4a83e721ac2e38beb093614541dd89971815019e02087a9008207cc3ba85a500cd07ce0f9829b0bc61ebc28b85cf1872063c2a294a10baa1f0c486866d16722efa336c60b0e8630fa305c3e106721cd478a451780ce178c3d785171742063c2e888c5114222345d3844f08a63efa28bc1f30bc60f8419c87350a2e1ec462345178e8e063c7bb41f380ce07cc2f187af0a2e31e464686b5031e52842518b6b13ce2cfa28bcbd10a2e2eac35a877307c231340c794a10946234c5b5880d13ce2d122f1c0670b8e04a494b41f380ce07cc3d785e30c1630e4a5085d50f86243432bd571187d182e3d786b319c6176c6249571121222b480489e707f6182c22c95f48c171acc2e58ce30bb6195c58d8bad0c162f1232bc5db0266195c44095708caf31b45a087c119321a8c39d8d5c8c1755c482b90788bc7019c0f987af0d66173c6718c2c8b9f2ecc63a837f18e114c61f286d683e7171c3d781f313ce0fec84885c108b214c42f185cf1839178e2ed8f868b9f22bc61d45318d661dcc5d38c3f0cae0ce439a874720fa150c336918683e7171c3d781f307f6170422c8b9d164a306c3e08c2e83e7171c2e786ab0b8e1704254812903e614c4164942a8b9f30cc615874303e6306c61785932af116967df9297086a386a298c9c126de246a1ddc5151c6d07ce4e0891b045a4dba033c1f300ce2d845a986b90b49019e03383bb0535145e63c8c8119062edc3a28362877707cc03387af0776102c3d88c570e865494483908f2942311a1ddc7b118610dfe3a1836283e74cdc0f980670f622d6a0f9c06703e60a6e3d88c5a83e7171c0f983e10f62178c00d8ba483e71ebc35d840b050a171c3ba87b10f3a315c43f88e50b7a16fc38a86750cf607cc26a94e118620a6c2ed8c3c8537363c9708d2283e7102c3a195251216264c5da8baf177a1d34a738bc680cf25dc0f9806705362d844bb85a485370a6c1bf83dd07c233ac00d8baa86ff172c3d7853118bd0a6e3d7840b0536063c4c8851707ba0f84675801b173d0a6e3d786a905360f741f08ceb00362e8214dc40b050a1e7443f88e507761d0c4c98c391742402400d94e72be9019e0f987af00ce0a6c5bb8b7f16da2e445c485150e8a150c2e787270b2638141b1919f209a2c5c5a5950117190a6e4bb837f0536127ca2e88a30f8621ac486860b0a2a17544cb95711c6e2e2a305d56b16dd0a6e5c28b7916e222bc2ed849b0a2a2ce47208b8080cf25dc3b9828500ce30a43468c37189a0a6c24d8515294238dc4514067850a25dc20580670c161a3441b840b189230b441a935909363a7241bc18f288e1bf44a648358d1a102c41a849b0a2a20dc9ac958d191120de205890b120e21acac7884909821c340d29042906b31f489c8c7a8c17102c60f8c1b183a151450945179302102c14289ab10ae31d21bfcb6719c62d92033c40b050a0dfc03387470bb6563428b89070d1a532c919437f86fe30aa0f9d33703e625dc3d78b610b8e0a14094877318be30a462189f10d1a246c14d802b005e1a8c1178bab027620340998cbc853730a461b8c550a2a17f446341f392ee4cdc2e387af03e6182c5ae8b5116a62d5414d849b0a2a41f47208b5883e7171c1ee83e103e6116400d8ba317362e9c4578b9c8c17182c26a85bf09320174347868d1645182e20582850c16195c3a1899321c62e6a32bc773184a2e9c61f85430d1a126c19c87350e8e176c68b88348c172e743058c2a8bc70f741f28797165914c661b8c43189a14c40c784a321da135445188a716022cca2d2cb5716a6251c5aa4531988631345d58745179d07ce1ee83e508b21e5c5918b25165e2c540f98b2a877732547fc818f18910176142840b19850106020805d17c503563a385d122e9017602e8ffb01a9092695a860e82e718a41cf40d580ba002c02e80d5049205ca088d2670221)) (q (ReplayFast.packedGroup 6 0x4a14178809f02de17ec2cf928529de013c4b6836d058602f43da832d20d21aa481784ab05da07aa027c09f02de17ec2cf928512661dd44b6878d009e1194034905302b2251c415404f809e027c0b785fb250a349c07d893312da1e446e78775036e05b40fc880910c205642c5882b11a6079c1fd93cb057612e417c892a89e71474279404f92661dd404f816f0bf6167c94288c512da1e343c8804f20a601a40ac894791a609d40f38e651d960e3a027c09f0bf64a146e7896d0eea05640f3902f27960aec16488d305f2013a499c09f02de17ec2cf94ef0f6924ae9e189199c86066c774404f9a4e4ed407e846504ca12e448c8e131e4205a4027847109d601ba48cc0390076380a28ec4eb09e2375223dc74f29b111de23b851d1f5e11ec7c949058db614920d3c1a71a6206746fd41a7834e066c6a74895912a34940ce8dec912b069c0cd8d44906f20dc7574835906a222a23bc47d08ed15962b28d9f112922064408f0e91e7056404f42f782120bdc9f7416f813e05640b788f30be24f2c0f348f3a9de23cc04f87b50be2053475948f382de1ebc2e648959e0e05a40b68e1088ef11dc23f8f9c8a3b11e42408f9889b711f428e88950f1105bea77816f09b52376326861a89b7172c3da416f82de136c3c988dc89b7027c2f885ed20c223cc26d8904921f3c2c768819b1c5d24162cf8159213e43ac0f380db05f21e1481748f3813e239e0a686550c1d05be04f816f0f2619562c583fe854f195415348e382b2234c0f448dd8f1633aa463c159253e419a0b7c09f0be2053430788d3118d059e0b38e0b02d63c3a0b3c16f02ce38ca469c159083a5452463c5f1118b20ac04f488b9c623c32440d52f1da9215e6f18e57034234ea429cdf1033e382241bc1a31c0d082e10588e2906b20d40cf81a91bf120d675b81a31c1d12567008494901b3b34713819b1e091fa66cb819b1b59053609e813b250a05323c4c47d0b351e16144881a8e9b1c74125470f85161aac8138c130d091bce7c285711d25132e0848f9109951b5e0d08e348cdb05ec9e045698ad2530232bc1a11c950e9e25786c3074e275c34245e3827615547f8409f8b4a027a2e7c6bb16a514469479091172511d65f48c4687db412c5c983e9175106360c683ed07de2c721ddc56b0aea3a3a1d3c05100ae1442112c22518c10d463a19086865f307c59483bb174106466168515183d027e033809f215105ceab884751891027e0b98067013e0e9c0c88fb30f264fb419790ad27e50cbe0fe81ff065e348c802813900520d44071841303dd11d6ab58656865f0cbc2ea85d118550646033817327da104c0c8902f03d511ce7808ec9033a35d2232cf0928a238aa1d3c06702e6027c7d987930f624fb461b8c43189a2ccc62d868f0ee21ad493290ab065a31ac13f8cf120bd0cbeac88c2c813f05cc0338313013d0c669df819f0356351a189c3f52151027e033809f02e5092e1d383a126d626c20c8c1e9200a3aca04fc7af0d9206443bd87b108260d24005910325c6092c239809f065e11d42e786bb0632119435d8313183a30942e8953f2021173e3b88bab18522ccc62d8c6b07d6173a23acba1188e2ca460f83eb17d202bc6b887931ae911ce36486a90b9614a4a039025205e4b32232cc3d1266308a189c3130ee202bc6538d7708ca17441f58b9e865f2d845ad8b5516ae303c5a8431996662c9c4998b2282e7044c7fd8472822711cc0338475022605ca125c32d06a20c64125824f065d05ce0b987b48b9f02bc6538465815e127c4b041138826473c08981538d8640bc8a3809e822714bc83084130ca61fa40a98a170de6044c04683b5029e40e20a9d0ad0826006c3bd846502a60ed4822432f9f7a346c25690ba844b0fbc5d541738d9252641978413069244ec11281531a361d940b98a0688bf346c7ea4153a15a533c877846508be09340a9896688cb533c877846520a9169620d806688e7019c20d84728a6f0fc4594441b88364b12295c3490e1d138e29b869f09c5145e34b8b2288e7145c2398c61188257a461a44738a2e019c23a8473186e310ca5487c311fe50349368b3288e7145c0338475281a14ac5928c2b07e211ca295c4a320261ae41f8918f164d145e0338517189627a44fb451780ce145c62689f113ed145e03384750686145c29585cf0b4a0f741f88b2912de277a2e7cc39138a27da2d2d07d0bb6241c3df85a524d6397c59745a5a0fa241c3df87b30b4a49b459445a5a66e152e59a87888a5730b44e089f68a2f11d446e806688eb019c23a8405215111ce935854b0e8e174423944758e0e019a1b1d2030eae2f0a0c6cbd307d62d1a033c0031ff6007a020c8832885007e0338bd900ce2f94020800300ce063400f87b103222f7c5ed8c0f17a90cf607b806e831b063419e93e70da2027c58f8b9317aa0fac5a78191219a17445ed433d8f5e1ec419683fb17c22c7c5a68b9317be164c1f5813306263d549428e20831b2f643d7818d0f622f9435585d117be2f84ab8859312122da444188ad2b6a2f720c6c19117b5019e0018ffb031a310c020800300ce152c0c6818f0f5e0a6c62f87270e8a0d8c5d5801f068230a4a2e853127aa22845998c5511060fe4a2b418d80821ec40208003031a019c0c787af187e1c9c3a18363187a2e7c00f8c1d0016528c5aa418d80ce) (q (ReplayFast.packedGroup 6 0xbfe1f987ab063a29ac1ee87650c6a17343bc854b08020ffc1158fd3068e0e244c28b9705960adc2a985550b721a1401a80b70d5e0bfc6a188b38bc2177c53e42ff91660bfc82046af860210922a5c61113e6101c49d890713be1efc357940d0a96196a357c6af15461cbc525493b8f4241b43a38a2d0bc229f218ec3f30f561d9401e87490c6a173418e840107fe3f4c4fe8c2918c230dc5048d35068e177449d8c8e93fb0fcc2e686350e9200f43b287ab063a0ffc20085651a6a069c5058d21068e11f41c482bd1ab21f9c1328a810bbe17844fe806095032b3c2ed8acc863b0f741df8d3514160c742a48c290a2a30da18ec5651a6a069c5058d2113e6273423e84070d662a042ef85e118c631dc4fe851900c21cb4132831c95032524518caf30a2a2b9a4a4c6b308fa1a2c3ab88fd11ea22d47e2805b20da03f4132874712920182487c6650c222954357879b0e8e297a357c9070f7e4bf432d46118d661ae454043f38b9a0fcc33a8687121e1d943088a030eca1eac9e585c31f9e07ac38e8113070e101c20e8d2e8c2319d43398779009e1abc2028611068e0e22487c3f30b9a1eac3ad87651462243a56ecad9151f0fbc55d490fa796218c34386750ce61de42e18a030e3a15341c38a8f0de24f5c04490e10c663efc1ce89891a5e0fb44874a8f932633d451388350fd213c45664a318eca19d43398779009e170c35784050e3a18441c44a13858e4f924efc9070f7e1e0c32dc65b14f126164ef8a2887e717343bc83f3096a16e44ff8b9687e717341f992e51309281e5368a05947a270e2058a50936b101c53649858f560fcc0898765279617340f585c30e3a26d45018387130a101c3658a6c8cb7196c55149858ef253849dc89850d0926d63b285cd13ee352232dc68d1216241c45a87bf0dba462c32d46df8bbe1ac62f08c2a87e717341f984c10eca1eac2e18a030e3a1b2c502462598522b7c56e85db19e913063bc94e1277226d491788e887e71d6c2e685c30e3a57142e687650b861c746a48779138619f41ed8407077e1ac41ee87ab0eb64f2c053863511e6281c37893d7010218940628d5b07e6284c36f8c61186e1a5c3968783093623f443584c10a2a15245e68e448dbf28c46298c3508861b7a518c72d0d2e16bc29e87471875284e6148a13120e1efc91c8c26942757ac3d18c62940f17343b2877913861eac32686b10cfa0f7431a85cd0b861c746a483db080e281c5048ad90e5a1a5c2d7853d0e8e2be2504cc610b5e2c2a503cc2915be2b845718ae70e8e1cc4a914a05884a189c1cf49df946228d451987b91455270e02794e0936b0b34a70490588fe241202ec6bb00b900560b08014874f1dec1d344658a26119237ac7a90535044637a8110935b06fc74c49ab82b2548200ac1c3002923de2e588f6878f05941e349a9881a358a3dbc7310f6d264e8458a26932309e49574981951a176c54049798b8a4d8a4bbc40f144d25ce04f820092df33fc66f4967810a03124b0c18b03122f6a4a6c19d1add195e6c486571ddd0c6618c8ec4928f39b469e819d1cb11e561a495610f2a2df2499c18f15a124ae37282c48fd31fa46db422984523c9a41bc92b106e067c0d48dee92573bf49e38e2091e71de4257927891cf26e41ed48d3986e2d8462688d317c91d563a193090ea920362e586a9284912c606d84b08a17142c40648e1a00a4a1465048d3850a408a0d3c1a711c1132e67c8d68889b37940cd8e5a845306746c441098212132c9f7409f813e05640008229089a234c2fb81810b121c74850826f0f660ef2469c09f04521134465c5f7118d113604f80010452113496592b2889b05642fb8ff50b1a1c7412690f88453027c2c5800104521ec41ff4229813e113411443b184ca0ec2462c58902de1c744e448538e9e4f6a226c001013e11343d887978f2e1732269c4f109a5142e42981a9281d1136000809f0f6217c447385e90be2000404f869f02b23fd447181e70b1a1c64285844d02a520266b98ec7033a3bfa000c001013e202481f48958db61522404c001013e1e5e2f492e4859f22546ab404f85760b3c3424001809e4d9c00047859efa315a36bcd550ed514762c680571385113606d878505f105be38a858880030004027816f013e159c22687490f5e14742c583ec8a3b17dc2fc81f11f0238d47c194c502d6147444887888a3b06dc87f87ef11963a440ef8ed71b8e144607884f125591136000804f03fe17dc0b794ef013e1ed42c58ff50e2a33ac3cb80c50a220bb66bd86d71dad092e72789731f6d000604f82ed000101ae27389b300d5000628e804f03fe23cc04f81fd0bee3fd438e824b03c6153c2c5858d00ae53bc3da87910f1a17e40b78567036e1134965936b119226c41de82751a1a368412a84770c9e19547ae80010db6359a32acfab1c8e156c7ca464f9ca23ee42ad8fa080033bac7308db11dde3bcc07e81650001147602788f3013e17dc7fa871d0b1a0ea412683a2800313c4000424d80ae11841268a1688cb36cc23f8fb8889b3a247b58e2b1eda012c02288cb00721fbc7b3902d1ef24e8c12a8cfd1e950bb63d786548443015c9f18483085a3de42268a050c9e0882114c14d12d9013e04f814d009e027c0b782f104524f2c29488e2845351dc04f422184520882034c47d08e23e92027c16f0bf6) (ReplayFast.packedGroup 6 0x170c25a84b30cf619d43bc81570e2600d421b860f140615ac9e594e102120e74ac58424886f15342e1868307fe10143ca83bf073a152410882c91a6902a604f8953161a2b8c5479239157e2c2434b813311fa110c054886b1c1a067426141eb941607ac26543198b9a0064a6380a5297e17342a687790b8619d433d83190703183c41a849502120d1e36d883686330ffc3ca82cf873a18ba00cc0a5297e02943d5801918b61734167811306321de444794bb02ee1bc496e8d350c1e566c2a44319814a006416787ab022627342e687791a6a4f2c378831903790b3e3d5811315a903962ad81b28033039405294bf0b9a12bc44794bb00320b3c1ff40198c1e4f2c00c42cf93e60e4c87740e5814a52fc07242a789823e2a072c0a50f56044c2e6877901ca0b3c1f683ff1116183c24a856b0db610941538836859f17344f987ab022617343bc9265059e0c660bb839d2976115c2e142cf923e1bc496e9017141607ae36d87e681cb1eac0898adb03d6039454783ff0a96222a072c7ab15b6280c4f9840507ba101c7a88c6f01c907ae5798ac115fe28c409985db1c910396359872d0a7a1d1c56740b7945628945168a35146e41f48328940814b173431a80b7014a07ac072843683d74ad465040e5816e02942e687790a320e0400d81eb05ee3f4c07284af2bda18a495a8779068e339c1d140e581ca053c00140e58b9a0e0431a92b501ca10041f38297059e071672981bf038a395a167c2cf28620cb418c42f7a8aa0dda072c01b256a1de444e940d14060cb41ee83770102039437882cf1d5620242588a311e9a1adc17b4381a56a1de409e813b013e020401780290aaa02fc474888f258a454c1c08457080e1bc479a8ef7080a280ca18883e8a3302943da42979db253140ce8d7c83d728747e990bf28aa25e2052c0b7256a17343bc94c7014a1d6c3d5948b022629ac31381eb095e0d1c28c844c83d7184414b81ea8c4f101c0f442978c2218d4483865b0f7e474c3268a62845f350c4d682971f8e3962052c5cd0ef202dc3ad948b0f56339c95a80a50c4e08ba18cceab0631189e25783430a320e8c3138506814b02dc05285cd0ef21d6ca4587ab045d15f66a182971f8e072c4a3422f868e1de467392b5074208ae1d18253084902962e687790eb60ddc040948b19ce4ad438183430b72503450e926507460394052825111d102de2e680b704564b942be4155896a0554117457d829e18d40338436845702dc2e6822b0a9a170c25a84b30d061de44ba8713141a00d42be8615269d182683a94688afb1d04ae2456b8c1e4f2c0de44c19c7a156c7c444b195ca145457843f38e86191a17fc74716f50bde55b8ab5099e2ae2167cc5715f62c342678ae2859b1d0c3a38afc858f072c14b41bd858e06f40eb81cb03ba36a20dec2c7037a3af40e98dbc858f0b1c1668c691d690b360df81c91b5d0b1e0de8f1a854f4f9416382f6845702dc3ae80b70f6a173411582a70ef20d0470d838b0b72183c363877909820b34a5842a7845602dc0a787b50b9a10047e990bf28aa1b1c96287790682386c30485b9135e40648428632845702dc0a783ff0c1e4f2c3da94310456030c06280290102056c96286f1080e20fa115c7b50b9a0ffc307822b0b721b1c1ff860f0456155438a943127961de43d382cd080e47b4a2a90310de220fa115c7790b8619d434184b3096a398c9c48a01217e185438f414fa6321ed2068cad70b262b3a05bc5cd016e4b942e680b701a2280c3d5811314d6053ca418a052906044c5dd41eb8c6a41b43a3864d0ad5053e05b87ab022603440a785cd14061eac0898a6b1386101c0f58a3d01b21d9449d89ff0b720e7c12788e8829f1734501876512d629b4878893a81a3173405b83f325ca1eac3b285cd0c6a044c53589f708020ffc1158fd30ad61d1c06884af096223a2068c76504560ffc1ee86350b9a1de4167840706822e5c2a98555006a07ac0f480d1029e0a9a167c61120da196c39689de816f173417f8fd10b9a0bfc25787ab0eca0b3c53580b71406223c4b5857d1133289c2068a508afb1c742a085590afa141c3688a6c8afb18d422985190c9a04fc2b585df0e8e1e7c84d857c8ad729bc54885af151515664c983b0816f0fcc16785cd05fe12bc3b287790ad610041ff822b11d20c7405b83890ab211322b5c3dd0f5629ac2e689f3080e0ec42b5859ba4ca28f22b5c59b120e15ac3df8a790eae29d22cdc6bb0f46297a2b5c9070f7e425c53445198eca1d6c36b444d8d92141a1d8ca2d146a28cc3a38f74859f0bfc1f9803d0c1e17343d587650ef222641df89f30b3634d450589d11852152428c8adb1416069c23e87651a4215943ad874924ca0ec49eb839d24ce0b3c3f3804d208d0ec669081a71a6a15943a483a30de209c49c383b10ad615bc8ad86d708992266257877908020ffc18e83890d9240622cdc7650aca27cc4eb81a7077e34d42a484071a42282c1ee87490c6a499448785df07624ebc47943b1941611f42cd8899108a0ec43f3490f92922b6217fc5cd05fe153449d46af9c5e3dc42ad8f728c4b0d6c1f642ff85fe1eac31a862514d61abc8b78a09132622cc4874a0999ea27f651385df14bd24ee3bc8713172d1abe50185cc8c4b0bfc1f9860e8a97189428a8acc85ff1d6c2e682ff2b8a0c764e8834707fd)))) (q (q (ReplayFast.packedGroup 6 0x173491c88f51f8a042c08487432a962cdc2a685191fa22d4c9328bd7081a040c1ad8b9c821348e447f880111ea3f1447e886f184a06cc0d7835b021106ce2a69323264a30cc22985e10d72126caf581c709f501062ec8040821716e401185cd18c230a42a6835b029a16240ab81b30312170c3898be5096612d4ae28a030f2a101401a8741073a042a0d9cbab0266425c47f88010366029c50584bb1bed09268e4909680831d0c3918fd72101008e2dc85cd0046010456d80ed848602961ee8a03132501060208023000216e41c880a504921d0c14b8c2b183a03b462042978b9a177c1ee8a0305660f02124cc3f0e8e30cc6128c5d01db5784aa540a5800216e401180410722029412486b1052e49940768c408493177c12493cb052e06f420884768493177c12444778bbe03b461a8b5f0b26543a076ce5f0b9e03b21c8c6a1186e31846148c5f0e4644ac24d88fd188617741c883dd044a19947e9828b27ee31521c8cc61052e503430c42498b9a34d414b940d0159010601185b900822b6c0e58243959a2b645678c7315ad010601185b90b9a09241c0804104850e061ee8a0307cd010602080a484934f2c06180c50de200a4040815a808309242f08b391a6a397c484812d00823102121cc3718be310c12185dd0567164c9e588431e51090e1218c5e84932c9460d8c2b015e06c62ef81b0848730dc6148b331886164c05785dd1b1502966198c3f184a31742f086b90e8e3ac2011c0010b9a1de467685b9004600042e6886927961de444785550486100430792b50276339c052903884871b0c257877913ae1a1434e8ad915962b3c56b83ad15a5072e55683f115b106c62c98d8a804700042dc85cd0ef233b44478869279604bc36184af0362008c20083e7026f09241c84023911e155436184af09d21de436989d714061a141ee84050dde1a743738477026e177c61f87430bbe008c60e8b27187602bc0df854a826f356469a92b506f604dc0048913123e33a40ae8267222e397479241b188a631846148c5f0e460acc895818911f622345f285550aa6114c3bc89f313ae1a1437381b1037e07441c0839d02b6022412141b18d8a317a011c5df183a2c9c6209239015e23f447a88ff10d63f144008b3703622d540e5898b20da1a74333802318750ace62f8723225623fc40088fb111a2ccc62186c5015e1d142a185930af60fc415946c5889e310a357cb6105562f92076c0ed1cbe1a5c60d46199852310c5d581330c32425a17dcc970ba6327a14bc297279606f43788425073a1b14ad242978d4234d414b81210d8a0bea1e0cd350782048417dc4251a850a5e69a829702420ffc3788d4306f64aac21282fb05a90bfe3cf924524be0bfa32dcaff0ba22c12323c2cd0f3d189e63885df15d5143e1f4850e8b731ecc000457da796474480b95488ab32b347f58ad3155a126c47e886b0045152e2218d5e8a7b4c8c52e44c58d6613143ab4519a646306a260d0511c3112c62ec87c489334654a05443783162b221dccad50bb2062c84086ff0f86491447f91d307432d6c24b8c4e873f471c5664391838a0a5a1c0cd391ce212ec73743778f56044a1a3c3471526174c54e43478bb2177c54440a58e3a109417e83a2807f247c37892dd141615f436d831904f21f9a00cc5d9191500060008a65007e006405287b508425122052c001003202942e692b50ef2289c056801b0682339c1bb83a1010e0c62000c019007e000462b92b5025a17346508c59009e23ec4419443187902b695a813d027602040148555111e03843784001807e1734056814f00020d6c03340ad8032173405680a500320d1c56c85cd0ef20b121a3c03f014a006409685cd0ef20b1456b92fd11f6220ca218ace858b4ad437892dd0afa0c640439071027907d69728112815b0d6c470404fa316308a01fc019014a52fc2e692b5298e1de409e813b011200c40918555111e11ac2e1867b247500660278a650032013c01f8a6714d24bf447d88ad0f6a17341ad931914b6297c5c393b714c60ea4056403f809e299400c804f1a6e1ed4a189319007e34ba0f5c5931c99013e00c85cd03d6006402780a5058a1ed49628ad503ea1ed2167c3bf0a9234d20facc57082a07d40d384cb0e9e34841c9944483eb0d049e586f1072a35240fa42c58f6a4b1404f8ad50f6a315c20a8a5507fe183c9e58dc9110212541ca874f0a1507ae0a792e500cd04260998ba6809f029400c87b528624c640278401065a12541a38834809f013c96287b4809f17343da93190f4a1de408483ff0a8e16e4162804f03d5042624a88350c1e0e0436d8a13106d02de25794b28033006453280a5003217343bc80b70a9a531c7fa83910e2e1cdc3af81570a9a3f442e18985096612d401a8109073e06f412780e6821315342e1867b059d02de05280190f5629ac2e694bf021202dca6a929b140d02dea5f877902ee52eca55888f0b8602dc33a867b077227cc1cf81bd11320ffc6c092dd18260f9c35743b9873a115a084d4bf021207a4a6a841d13690426a5f810929760ee421b89f3113215646a189ad10623b742ad8df4886f289c18cc91f0de24dcc4898db51ad504263bc888f0b861c4c05b84b5267a1bc41d083a305fa039a054c3e917bd006605287ab0632173400c94c70a9a170c33a84990eb2186c054809f0a9a) (ReplayFast.packedGroup 6 0x42dc0c5940b243230da00cc0010b8a044c03187b5018a039462586d30972006458882cd12c6257c57f865b0a8a164c39395e909423eb479488e50cc1006600c818b18ba31043a195e92ade199c35d826b16be405414f8c3481cb1b4c0728ad118721cb462487430972177c4e389cb0b263eb479480ed11f623d44568fc516721982076d1d324de480c62283dd0a1e14dc7a98ba081cb03940768b63159d03b63c38afc81cb01043c38c3e818b044c56d8c4318c2317c39680ad11ea42dc62685d3244d02b642c926f16661994a06822481131d0ca8e4063800217143d9808918c2312c62c811300c502263d98113011202b46238ad1038e1a2c61c8701218502b61dc808b25fa23d47e2956b159d022e0c584b08113044c56d8c5b0d16310c626818b09824ba2031cad903164274620402383162b0a000c0010876008c03185cd27c64c9453487ad0f56299c04492e911f6220c4c18a5e80c700042e693e3264a000401185cd14d64f8c21d808b015a04bc0628a91154e2a140318982818b0314484890711061efc8c58a6f130629da062c10914bd02b60568a7915222a9c5518983110a221c43588ef122e40245428635299d02b61f9808925d223f447d88f510d6220c7e282b3015a2604062898320fa2a0a056c61101ca1e6a045c001004617340458a6b27c610ec3d98a69015a23f447a886b1f8a0acc30880ed138604dc3cd87471f7e28fa09bc98114b6245c52e40ed8c221e8483689810e8e0312072c90b120e21ac3df80ad14f22a1448b8aa2815b0224974408b80024f8c2e682970b9a27dc04580ad00460fcc000843b01ca2a445538a350b26260c2ef8f2910fe3f14444879f03864842072c023011602b407287b4818b29bc48b8a7c815b022c00093e30b9a008c21d8a7b015a0a5c54940ad95521c9c55595331305022e3d98001004629ac9f185cd1f9227dc2e68779015a470ca1694bb0116280c4f9817707ba101c1d8831914c90226345869714e9009e2f285228047000401185cd27c64c942d280230b9a1eac00087772a6a0bec2248085091e4c640138089026e1a9c1ff83ed26d6183c285849511024fbc3a787a50ad62b5a044c4010c2d009e2e682fb089202243bb90710061008e2e681f5018a00049f185cd0046009c3da908b15b604bc9928242818b00049f185cd0046031404f8113029e428c2c6953505f61a740aa40c580024f8c2e68023004e0a5c56d87b5025e03b201fd0b50c1d008e01380010e921ecc2e693e31f920ddc01f908b018a04dc1ff803102ce54d417d860f0046220441a860308920124078847d091e125457b8d1f106e1b6c1338951255104de2179534818b1004062803105f6183c4b38448818b10048b7801b0ef206d205fc1cb281a2b7201fc3bf0b9a1ecc000803f0516503401880ad0e3a470c9d2942d07b2021457b8dab05921f9c69a8a0b112a132a056c5cd143654d201fc5cd0ef21ecc000803f0e2a470ca1681b3010a022c06283351416132c3f386db059d00fe2e6803f080a280a01fc7791c35009e00081b7007e1b4c3d985cd2a6a180c34e82fb08920214044808b08da123c09b9429015a0ef401393cb017e398c37880290b8615340ad413785f60e0406281370c06101439f837b06de009e2658d35034e159469082690e9e317c32485df10f2009a17dc02d006612cc47441c78bbe30e2018c13b027a00c41c8403f800200fc2e693e3087631646138c610f6a1acc7e48c410e8e177c3cd890b10d6245c1598c348033006417d404f9936174c648403f8f6a013c00085cd27c63f2401f8c5b17be02a461e840d0312177c7ef403f8b9a4f8c7e48779038e06dca9a8737007e1de40db888f0b861fb404291530de24f4c0de41c7836e17343bc81c687230224224404f809e1ed214bca432ac1013e00085cd27c63f2414b839118b6013c61e88f50e8e3f1459b926516b50e462e693e31f920e443bd81b71fd200fea16876b02ee00fa1c8c7372a690ace257844c852f1dec0db81c7815a006c0dace1b036750b4673876a8047183c9e587e88003008c3d6800082172584081c9331589008e00080230b9a040c3d98a6b0f2e29a40858a5b231623d47e28a67144e29743a1954a821713a42a6853c82071734011800114d629a43d980e50206296c52f918b11ea3f14084d07d14b9040ea418a5b07e6299c52f918b11ea3f141d68a3d14c6549434e83a7138503963d989fd07e6296c3968697243a25dc2cd8898814b29c42ec8a288047008c3cb8112804700042dc802301ca1734052810318c218941ee835b1fb623842728ba916be42bc0998c350afa1784aa241038a9a040c31283ef07ba04241ad8fdb17362d248c5840f20ca32ea084c3ef06b62e9a081c2250e061992072c0e515b2173407280230b72000456b926f11ea3f1456d87431596040c56686b920da101c4f98ac512060d6c55983ff29d2094c4c78558820713a4257839e81cb008c2dc810b0b9a040c62e8c270e863f4461a80e50bc21ae424d954b1216241c43787ff02123ca478f8f250976156c0da4109833606ec27d84530b1a4ad469a93cb1b35039662e8743186a1784aa589070ffe3bb47738ef109760392081c0230b9a042c2dc923911ea3f1408181891fa204243a18b372a962f5c9328b5282132f8461989f3080e57aa081c5b90046)) (q (ReplayFast.packedGroup 6 0x63ca2e85310a8a1d0c39393d511422ab43058ad311062aec1a09456835325840d485d90bbe178460f8bdb188e312461c8c2d081a4d6489c8907188a21242348fed23ea40d42c68b2917424ad491041a99d7a3b640d581a91aa637fc9e592b50de1069e53585c70b9617b456d829b18521ebc3ba8c4d18be2584aed9569186e310c234858d0a124ad496e8eb2807f00042e585c7007e29ac0c8c7af02e7296c5138a6514c2299c35985d906a100fe00085cb0b8e00fc3d78c29183e2b2c6118c250d66022201fc0010b96171c0d3878b0f1e17b43d78793007e2b446238c4902e60a2ca068ba1070604cc0d88c39036a30b40c885e11c9106c62ef81ea82e74b5459480af036205cc19741b19892311c5688d11036230e40d9858d08d230b40c885e11b0d06ce95a8971072a3a7c7f1403f8f261e3c3c5803f093e06cc56a8ad70d6607cc8c78acd159e06d6234828b206a0f620d9c5d9031616cc3e1890d248a07d4ab8926516b905ce9a193a1006200b4061860e807f4b540b98ad515ae06d40f98d95159a11a42c69035256a00fa0b9c49f0bb2062c2d987c3121a49140fa957102e6070c0d98fe90a9e4e820facfdb16b5070e1738173080e27ea0dac6b30d1a127c3b790871f961c143a188a3117e2abc9328281157106ce6288b2f0f822e9a0d3c0010b8e1e2c3c78793189a2b6c3d786f503164fec62f88a106924f5444188ad18aa539c4e48c4282ef283c1dd86f282cf0b8c313412182421bc209bd0e506022a5206bcc430bba30da000c5ed000102b62ec80638baa2bca00ccacb212a2b32000c0010032018c2e28a6080c700645348063003200042e280ad01ae56e452e868b025f18fc4ab40d78d9a1eac66d8ffb14ce1eb43bb8a2728621e9c51e84072b723a2c528828514da19acab4801b06820f741f38a5f269624b408f8319046a1222056c0630032500c20d8a272b72297434585d712ad018e00c8a69003200040568545025e04dc3da81670a8a04dc031878714be118c8a38a2701b63fd44158159140226f4a7280d7041e0e8a097c001003202b409b812e82cf299c52e85d523ad04be3c38a5f14ce1d0ca8b812e826f1ecc09b814f94ca319c52e41378f0e485c52f412f8b16289a076c78714bd02b600c8a6a80c71764a9691d714ad01062ea83972265009651d8fe5149d006600085c5003200940208c4b01da1cb43c188f52002018c0568ad080c72f6c50a943116ad009600c802500c604bc0568ad8825f106c56c4063804a006498c8063015b019c210882a80c7422c3d687ab158a2b5456b868b0e4618fc2db4025803200943d5804128621eb45f18b5f0c7e102462e87270a8a31640c581b70eee3af491288a1114e220c86c88d523ea495c91a8b3117520f740d483370036515c6ff82f70589010698c8018804b006498c818b0f5a151401288f5216e18fc2d84025a5fa02a491c40198002171400c804118950066020802500320004031812f243204dc483908f015904de61a8ad90baa059c858412f8316176490c9015244a1f0c48692472bd62ff2056d52b1869018e03180190082162c56c4063808200940c585d9244a1f0c486924524ca2d7a020c025003200042e28063026e010439680ad01da1e0c47a8fc518921d0c097814e82cf101c415412faa9630b2056c0010b8a00940318041003204dc056812e82af055c28e412f8b8a04ba056cc49185a178472f83ef0a6e50345d04041803200940318137008202b40bb81670e8647045eb8903105610745a94177a116404c5664167986615dc5f040ad808202b42c58167120e1efc901926f157650340e541678e8657ec56640ad8082162c56b4041836e062c2ec8041015a1bfc40b8b5d02ab49945f041378032486400040e597da542a031c025003200042e287b300c6039409b8155029f2f6c5688903029e2d5a0aac7b300c6055404f801b02b20edc1a086d710b905562ea8108826f04bc2ea858b0213486456640e58002171400c80250f66018c072810901da04dc5818c0d12062e0c0a7c41d105504de262840710562b42084c1370152404c08441378d161f14849818f24322f5a072c0010b8a006401287b300c60394097c58b15a1039600085c5003200943d9806301ca04bc1f883ef165a50345d2412fa02648642c58aee8213486461840e58f8a03941ee819f0346538c46240e5898a101c86980c780360d0c473406380c603942ec80c681cb0394063cc470e5a031a076c3e917b50396056808b17bd018e03185d90bc24864616406380c603941f78ba101162e92072cdd306c623d49328fc5248a2d5a031c01b0686018c1ee89c880c7374ca5f92650c6a311c2628063080e473c23a40c78d161acc7e18bda818b062c5e540ad8316403a031c6b31b3900966308019000217140318c4d18be1cb405688f5216e009456d80c5186e128c2c58ff50a8216d40c78be4818b027c3da914708c6036c3ec8ff5103620aca72820f01ae43e2012cc5f0e5a02b447a9001216e1ed434f81b70316502c61b84a5018e1b0c062866527562f94357866f004a27e439c84070b0a2eac6678e1a818b1b0c8a384a50d3e1dec4c587cb05de4b74a6f84e11d3e184c37c4063803200042e28c4d0f66316c34592e911ea018c56d809f0b1605641db8be52072101c01240638f66316c34592e911ea) (q (ReplayFast.packedGroup 6 0x101c1e5c3cb109e1f0c65244d1877e1282260c6ab19921caa044c089094a1dd4355880d0176130436488048997241c4248a5111a22912262c3b9144d13062e5849308b2132c26084c514d5132e3ba828b0d8113062e5845909261ebc3ba92db0982131604f88f68983294451e8a4508160ce4533949f14c50c260c0901b275a0404184958a811302245cd849384821352044cc290d661aac26083f705161ebc249905d14b6307c6128089159513062608a5b07c22f52260cc2909821ebc61244c186a61acc3a18a5b17aa027c19c955f159512de39891610ab912d632786550db63d72259cff7112512c662385d915a912b60388e1a8943262488a8ada84630ecc1188384892b167c133448f82b251fa244d34900e10fe6234827107f216320a7c14f14d109c6234827088ef19f433b810511f1118e35e82418bda17c42f482668007000c12043bb80060eea133c00304cd072600181c8807f000c01f41b3800606ca000c003000109ae001826a863b000c18e40c78006031a035c00300d5117e00188c48223000c088444d8006285a193c003064d0c860018320887b000c82c4079800601e2217c00313e50d8e001891a85f7000c501424580062802101c0031d3d079e00189ec811b000c29d407f80061f6203bc00321f501d6001820280e7000c1224071800626f2036c0031371015e00188c880ab000c4db4053800626ca028c003206500d60018034801b0234001c0550f52000c0f389c48007000c0288057087a10ba001c00d13e2118c83e890b10de014402b8053087a176c1b18921013e006c02a850903ce1ebc00182fb07ea01b4675857100fe26ea006c05100ae10f428481e708be01cc038807500ee25a40068055087a117c02b80510f5e257417d859300d90bee0f38af480ab014402b843d0a12079c22f892100e601c403a807700aa2c1c089894b128a25945b9896880ab1134490845f12aa027c0f380550225079e02b80530b1a117c0f382fb128a10f402b80510bd2106a17dc43d20c1079e17d85f700a2014c0f3443d8bf210f2231c44d13b5117e0db807300e2014402982010de1113621e87ad089a1df4490807300e2015c02982010bee1634089443d80a2014c0f3843c889b1ec44f4443d80a2014c378893e88671acc37042178e86085a210c58d0aad015602a80530842385a1e0c693078110be28489c088471afc319441b89e62d0a1fec5e10bae327a138d0d5213209c4364949924fa003c2a885a108bd0fe686a909904e20bec0a88d1b03650eaea1b8fd28483006c3ec871e82ef0e0412083ff0bda17c42f4826700a6015c54b8177142109063d687ab02520e043bc8c5d18b22ea44f48be30ee60ce4a188b5f048212bc2dd8fe70d9a437c2a085551882030420387450b26352c7cf8cfb18a60fe41fe42419d7e30d4a188b5f0d6e2f8c142877313c61a3428a849b0d8e4b14a84840715b22344064884d10964364417886f116a0b9445f88ad09a20bac27b86dd062e18041d5824087f307246f4438187da0e0453443f18d761e8a106c20d172d0e061f6838107e10fce35a849b0a2a13e21f8c3ed14890f062a2849f23450cf625d833c877712ac01481c9017241da1dcca6b14c2227c52843b19d2606e478941219cce0482162c6f1256a0b121d3c47d259d0e7e23e81710f910e5e6848a2f153a175c54341478ade051a1c8c16125610c4ea448312870700b42198ed287030f8c528436984fa26ba1b1c4ed1b4d0d4604f8a448687270c52c832f881629aa18cc59f0ed50c4e87085bc85ff1bdc19942fb80a6450a17bd3e31dbe168c2c642ef96ea1cdc310935529560da425b42e38d1a51a2163c2c70225099e00085fa81cf47448af80e6803f027c00f834121f1013e133804f161d0b5e1f98a930e8a2aa2167c21308790b362098378858f027c11d801e824306dc0908dce83930a3483d41bf88b240b20ddc1bb1b6237740df8dba83770b1c0dd81c91de50b1e79581d51d750b161628e151b2607546f542c5858a366c0dd8dfe858b07240df8d9081c7079c0f4842301c50ace391932a853f175c2ec8c8285373a0c52c843718210a5e0e38d9484870bfc323422f8d32145a00cc01915a103b653580ed14c1053e535814f14c1071e11781c71899013e121804e84d717a4000426784862bec2ef85d11605090e2ec85df190d08be2ec85d31885083e6a182c7045d035e36f80d682cf147c0b3851f05c617442ec8ae883eb50345de41b5881e2d5a0d9c6c9238e4c8c234927b0aa212b20d4c5d903523f2a0d5c1930e5a0ce41f18781004223d4337922883531f0c48682e6800300043d4803f80021ec401f80010b8e06a4530403f80021ea400087b1036606d40d58a650002172c0d98a5b0d6600fc0d9849f231e297c2f68a6703e6279452e41eb801635720e1c63521a906d653581b380021ea400087b1035300fc0d4801f013e00042e5877503661aac1fc815910560d04376892d0a3a0a340f393cb26e60b5a0d9c03f0352007c04f80010b961dd43c981590682163408f93e303ce4f2c7598ce7074618a48b48fa683631a3434d8b2c83571ebc00041a9800200fc189809e834f41bca928b5a807f00043d4803e83231d0c533403f807e1ec4000403f8002172c2e3803f034e06440d385c70b961ebc3c981a9158a2b4456a8acb15ae) (ReplayFast.packedGroup 6 0x46ac4428b13012b0fdc35593f680c318d42d581b703160e5c86a8346804f02ec01180270c0e018443f809514f602c62a28e28812b018443f88670176009c30380230436181401d833902a20a64399849f0a8a498c714897f0242157425e80f706c2120449887c70fa64dec05880951e79018601180bb077e0ce4013803b0c0a086c3038187216e3f2ca2e87330bfa1dc42a287d1017a151424f87330bfa1dc44988dcb1556425c47e88fb10d6220c25e92630242157423f80f70e9615a403040bd80460ce439985fd0ee215143e880bb004e061c85b945d1f96127c3028635017a23040b78a9321aa2a1c3d784ef15521d2c1e0416f8ace15b416b83c10f661b5455240bd8046009c0c390b727f616ac7418197032a51747e5827f050a28f405e8567001629fa05ec15112621aac85b93fb0a8a127c05d860700460864302803b04260a643998a9302de0f042ae847f110a21ac93180a701ee0b549bd83250faa2a9442a87bb122e02f20b7c59102dd061e80090b714f61ce433781bc82df4dbc0ac8ffd01b21472013c0270cde05bc85b818714f606f62a294d0830f05bc013866f0cc6008c19c8151053202ec39990b70bfa1dc42a28443123a488c4be95ef28ba1f4425b88b90ada1d2c4368887097a048407b84b30f11009e2a2802306721ccc2fe877102de009c3e8416f804622c49118839067229ec1f08364804f008c800873914f642dc05d85fd0ee2127c34988c10886488c4be95ef2a0e1edc45c84810ada21b425e80f70daa13bc013415194d6008c61487c11665049e11f881f083102f622d842a817730a401190491172221c22185451c5229aa011cbb10176412445890b7004502ee5d880bb1146008e9fd8a4f013e008a05dc60317921a4c221849f1336267c45b886b244612f4931826301ee11fc05e8095132a02ec40788110f8e1f5409080b110fe027c85b957d158502f6221869310d6498c24f84bd01ee22dc91180bd0c062f244cd899f0bfa288449184ef0a46445c37a887517a61f4c4ce812110fe220c85b88fb27561e04152937a82431514221897f02d6157205ec6930886127c4cd899f1f9617fc8c095ef114622843e18263090221ac44188ff097a498c4bf80f702d61f1c40780bb12461bd48e98bd28177081c4ca821e8157090411d4089894a262a035c18b1185014e1f091788067172c24987af097202ac0448127006633ac2e0845900a60dfc04f81671bbd014e01980530be614d429c8ceb0e2a172c2e08127092612e405580890b123fd40a6858702a206fc44b896d1132289c1cb82a7084a06ec19084c080a700cc67585cb08b2170409384930f5e12e405580890d56099c029859d1b72238c25c80ab0f5e172c09380330b8233ac1338493250a014c35584590b3a36e44b68775144e4b7444b81bd0de210942c18fbe80a74a1422c808912da0dfa019c4b90112049c2e4803300d60fdc1ee85cb0242014c143828d01761f94a3b84c480a70484249814d12ea00cc09387af0da61aac3ba8685094e12ac0298245017a14d40b781e702a2061c1168251261618ba0b7c247044d02f601986ab0eea1a1425584a7048a0484249814d12ea014c09382670f1a15fc93d40bb85764b32035c5cb09261dd404f806b053e059c6c782bb098e4a14133406b829a0bc44ba80bb05920aec26384d904ce01ac2ce85a106960844123800c80670fdc09385cb092604841e4809f029a0bc44ba80bb017207dc0b7854f05e202f44ba87750f1a1c7c01983990736350418184a08067153c019851d0b1e16842f9822107050f2609085c907ee0f740938493097202ac26287af07ee0f74415841d147a0d44528956314cd0a7e04f81671b9d04862e483f7024e172c25c8089053e059c1e4812102063bca1e4c5c9053e0fdc1ee84c4853f17241fb83dd09261ebc25c80ab0d66022404f8a7f05ae1e6c4f38a3d1386132a116c22d269d05be0e483ca824f17242e584930f5e12e40558089024e33ac22c85f90bee0a7c0b7837f94fe0dfa0b7c7151fea05ba1bfc7170d661dbc16b879b121624241bf8a4d15322a0c54f854509460f24390925114a10dfe2708a4703e6292214fc1270bee17e424993670b96116467587af097202ac044809f053e1d0c0b781672ae2241c847837f2a521acc04f952b2a3a2af21bfd52917822ee42c98b6882df1c540b7858702a240b410080bb09cd0a7e04f8ba718920a7ca94412787ee124c26883dd0f5e12e40558089024e13dc1ee809f09f21d0c359837f2a3a2b1227cc09f1726227c55d44f7813e2e843a186b317b62b44279c3392abd049e04f8ba7189213b414f812689db2b5c2068be0824f0b9c4838849024e2f8214fc29f2afd13461fb83dd09261ebc25c80ab0112134420384ed05ce4d6454c85d5150513b620384cb147a107426244e1abe2298a268c4930f5e12e404485f709a229fc1cb8ff502b207f40ff874c89a317dc1fb85cb092612e405580891f1a270c44c8a3d25360fdc4e18a3d2596231c4f343cb81720b249a78034815702ac5f283f705160d241ec40ab8156124c5d540ab94d61ebc1e5901d06a6027c1f084d1077e109494885cb0bc604cc65b8c5f16c2310c3a280aa879702245358353013e3a0c1f0833909c213441e544e1811229ac1a9809f1d060f8419c828704a6373436584ab21a2))))) (q (q (q (ReplayFast.packedGroup 6 0x9840df4045809a04ac79b8d791d123db47b58257023a01140a481bf8fde0e9a095c04d04b604ac73d8d3f1d4a3a8401d847d01ee22f2095c25b0255048e03a80df11d60dc49fc837b037209841a992b51d2e04ac0d640df80ea401406f817d0749037e03a9005037e32ac09c81250246037c1d2933d26d9037e03a8123024a00a40df8cab11d6401404f80e101be1b441d2933d13224994acb8304837f01d40bd810112e506f64a68efa83733be40ce8d6c835b34fc0ce8e7483431de4970414b9b1206947c1412b823a058c56340879bce068469f407585e206cc03a8101010e34cc6f38037034a047417685f70cae12440a582012036020c9d985f91a4605e42b780f708fa24bc13082651c3a04ac9fe414b85e206cc2fb81ad05e206cc0808075010e34cc2fb86570922379c08e81b702821fe444d87f510c2348c2b787ef009607f42fc817901ee11f4967878904aa3de44d78e3f0c9e12ec3218524810f0bc40d98075034217dc32b8d3f010e052c04f855b1dca120c9f1842d205a1a9400d85f9089a088c9c9823300fe0e220a5c07503420bc40d98d3f010e04042fb8657277a17e42ad8ee502964f8a0d9c10103be328a043c0750342360c17885f70cae04fc66e87f510be021c0d6c58d022f169416340878cae06846c18571027e0bc49de85f91a4616340bc855b03a213ac2668ee515d2109c315844880eb0bc40808d511bfa021c10081df1cc201d42fb8656810f0bc46fe8d51037206049d981ad05da06cc043811683730bc40c1865702ea39842b78ef2810f021c13282611d9204ac76041b381ee06ca08bc15d05e205d47308dfd1aa2045c0c18657006e24bc23e81b38bf23baa095c2bd02564e5ca0d87b111ad01d609680a705e204040db809f1a4615bc0fe812d014e0d4c9c1855b1dca1fdc42287f5009605ac0d682ed034200e403a93b306de10f47608ef5076649c400680f709163baa03ad01f1d9201d477a8269251211ea0d7ce61014e04b40d08d4d03b23bca041c0831e9106ae336941e8297388c0a540cb81e2032a0cbc11d009606e407d82da832b12e411c41878bde000203ac27b00e905be139833482b7132453240bd94ba01740ad80bd14d229ac84a8a60817b01745348a5d032a05bcaf087430d6a4d64aa58a27017a270c0c38925147905be533815b14d6056c02e86d3029e065c52e8d290d1a05bc3dc8187231641f431a88fd14be21ac322843b0ef215342cf82ef14c5065e02e8a5d1a52242c483886b211e1efc8c581ab032e15343bc868d132e1914550843b0b3e193417741abaa562a6a0cbc9070f7e242c45a886f00ba297424d86b51a521a3436e918b0c6a2a442ed84f508a60904318825106c506560ad8a6a831b17842ee8a9282b709040ad41878d1a18248c5415b82b61eac533415b94ba01740ad868d14d204bc530416f80ba29a20adca5d00ba1c9c69486b50d1a04a4534912b11fa22d436e863529fe05440608a5f08d6164c2428faa80bb1ebc533805d14ba090422c816e80bb017452e815b0e7605be4578a6282b71ebc533405d8f2634a452e87af07ba1ea43ba8a6b00ba17542ed8a6114be0d8c2a6895a80bb299c535874309361a3459c84331216017445a89252b4101762648a3d1d2a01745284151848240fa090c6cb04a63efc247830d08ce036412240e584e206ca05ecfe120d902ee70d929b1f7e123c0058435252502263d48a6a80f30474677403f8aaa00d2013c4090946175c0c984390e161bf4382870d2879009619282872aa5008e2d5802314d6027c21b80250cca0482012c7b10025008e53580130f62180c0118013004e4e5404f8024804f004c3bd802305161f2c04f87b1004b08946308adb204230da010c03f0bf5004e0118bab0026008462d86890a8a29ac630809f02660fbc8c691ab15b623fc21d818b053a20040d78c3703e209ac4df40218f5e009a009c0270f5e2ccc0108bab004a04cc0c6832d18d610140099478804b28f45528aab218201e4012402798b6008c25c8bab0042009c0444095848238d2044c6890a8a2d8463089ef14d6317c4f582250d6e027c09986371fba11047348adb1e220c5c18a829d285d01e64148942804f29ac0108bab0046180c04c8c5b18be00cc31b87631665008601180210d52009c04482910eea1b2c03c86850956129c36582910822094c428929680c34a6c9c782b12166002ca2a945f208a056a013c02717c900865d580270a8a008c9328c1518321a2404a80610d5a29646e58133231a46ac01088ff0876128c4008bff0a520392030cc1900c22c8204ac5ab14b2027c14d4061924a24a2013c02300c229ac04f818f15862c3c19c83e10dd2009c55888f5226a00cc58940618326025405d8a4f14762a9419c869507be0a0c03083cf109a1ebc45b90c7155102ee04a83bf0326008cadf80bb0b960fec76b40bb812a56fc1df8193080602f204ac3bf0326008c04a80bb173204861ff80bd84823b5a05dc03318b502560118a4f154a1a24019806183562aaa013d0b72002519c0de40239852110c2a28027004616ac0308a59013e38a414d947110fd01866148443093e15140a880230e660a2c03088a311421f0c45b888311fe488c058856306c2137404a8aaa80c305441458c29093e151405d80231f964fec03090ab0516110c3498a271c52) (ReplayFast.packedGroup 6 0x23e20e812080ff0d0405d40758f321282039c09f15b9019607e890480bf1dec38740518d0211da022c5e7030d010e0b581a3023100ee208852a802f001475140158e86102c6809524800b005c00292dd1a32001400b92dd002a341c66b81d70ef21dec0814017822e0564021801503d200148178017013e0b0c15d809b01fe07f408b803b008a01444d8859d049e1472028c01b26920c1403886790e3d011604f80431356045a01dc71d00fe163c2c485f50075010e00a8005205e4f2c35680ff205607a404f81fd2196045c1a0903921420ecc4d88f79091a163201dc42d0705005e00b81b3256a25b200bc015000a40bc00b92dd270207dc4b783091e9d005e002902f002a026c0f4809f04620d0422681170b3a162428e87190dd90056002902f27961ab407f804300be06dc04f81e303ca0194047902b002e3cac73a803b046225b400a80450a4e140405980510709011677d82311cea0d0425286ad008a40a402883a2808b3c8c08e8f2b09d2287c2bc85070aea11c4199814905a63c043fa837504b203f48f581631e1100ee08e93cb094a40bc35680ff1ed20aec16188051e5e3be417c8f0127c23c8c01d825f1e4203f42ba83c708e23c9c497848d02ba058c7e083b31e11005e002804300be027c9e580ff205e13540f2940d011e0d0481584a500ca423400d86ad0336005c15d88051e5e0be49f0804500e61c7c81e82df08621082039cd490726387a022c005011e40ac81793cb0d5a019400b8f2f01fe0aec17c82c31ed2010c0cd809b00be078c04f81e5008a503411e807309ae4ed448c8d271bce09642388161032d01ce04f8371003d005e021819f000a017c0f1902f013e0794047806506a606dc14c896d00ea0e443fb8815002a3d048868f3906ea0afc7b280171ead0056817902b00364f2c35680ff072600541058385207a0ae4039408f800a010c20e805e80eb3a440cf8e7480cb0014021805f03c640bc04f81e506a606dc4b7885b19be332c161837119e6005c67b405fa5ba01363bd8779021501167fd80e28087001466b92dd03ca39840f18ebb013e006c0db902f0136010c767838f07264d24038811680870d4c1d480171d920afc1618384802f058407c8265108100569e592dd083a40ac25280ff056a1b0c5114005802a001403a80171d76027c47583711d9e05b41bd8ec104c235440798353036e210200bc075000a335c00a817b20e2027a00ac07509be001403a92b51cc2354475d88eb00860d4c1bd83711d823b3c022801700be11cc15080151dc20bf48728eeb04c203cc0b0804b006e335c9cd847d0099017e1799016802f001403a88eb00860dc4767837b1d82098466b92b5002e0132022c00500ea23ac02183711d9e0dec760835319ae4ad4022804d85be3bba022ce611d8609846a88ebb01e605840258037002e011477590e505ba07ec40c883d0f7a165c1d74045840a098423e812712b20b7480b8ec8802f354475d80f31cc20584025803709d2005c77484ff1dd63bcc09a8125028d010e03a813b00ea04540028d511d7603cc95a8043250a01d2021c1351de6398475d81611dde15bc0328042800b01d402688eb1b8201349fc8cab00ea017c33a867701b603ec05a804d008a18b4239826520e601d495a81ad02c6047487282dd05fa06f40478229000a0444048856719ca0512002c3c719ba001440e408f809a01d465592b5035a011408280e1011e00a4316907308e6058c08e804b11d605fc09c813506f6050406f81b881f7013403a8cab00be4ad409580fb016904ae03a804d27f2036c95a81ad02c604aca4482971b1d04ae274804d035a047465580750f3202d46c7813509fe04442ba92a302850446790819d1b0503ee27f90d681b7013403a88eb013e0dec0dc804503ca06b408e8353036e036a02fc04d27f223ac022807500be06dc04f81e506a60dec0d681b9023a036a06fc26100761fc43fa87ef0fa6200c3e6846d0dc614fc25c82af03f2359206dc163028209743fb405f808a0134655805f026e01d405ac2df0bf5017e0268cab008a02d406f8ffb01ba036c16381e50bf6017c2c640df80b217ea05ac04d016901662808a9508ee4ea2026c04500ea04040bd81e30401011603a92b5009a011403a80df19563a5c0d6811d025608a40b2814b27f201644d18d650fde200c429848703f241cc07d82f3022211120a5c17d06e209bc80591768257013406f80b599560b7c03a405980ea011402680df27f204ac0d6811d1d2e268c3f7816300960e9c222810500b209b417982fe80b3011402680df00ea32ac0d6804b27f2058c08e8e9713461fd43f887d30256024c0ce87ef074e111405a81b9006e1fdc419847320e62fc415783c7063e12e479086d300b102d6082837b122a4d1404f907305320adc1659155271a02d437193a91e3a12e450c412b84c209940dc891508e5049623e87f50fde1f341d380fb1ac9037e03a810102f6080404f837101be045a091c7190b11037e0bd810111960802026c07511d604040bd92b512e640e403a88eb0202114480d85f707ae019c0a592d3024a0cfa022c07501be048c0808045241201341b5901b2142019a026c12303660e92022c075024605ec08080df06a617dc1bd8371036608042fc81b7022e159c0228f3f1cfe3d147988d6f1e86012c08e81630292)) (q (ReplayFast.packedGroup 6 0x24e43d58adb231616bc2d388fd11f623d431a86390c7621ac45a88831f8a43547d18acf0a861d1c19d900d129e41bc2ca820902360d6420587ce805f003c569802b15b203ac1ae8aca801f00bc03a8497005e01d400787b300e5003e0078ad10ef203ac916407395aa2acc0398ac500562b6439680eb15962ab4480898711fa209cac08a2680eb003c568877900562b6439680eb06b62b3c068808728621eb49168ad5065a3aac06082411ec101ce017802b15b21cb40758acb281a289c55681cb10b223f4435882724ca2accac0860d15a900be03a802f24ca1cdc55d800f15a21de40158381144e0ffc099948b012900be5138ab30e6e00bc56d8abb001e2b440158ad90e5a03ac5658373026601cc47e88fb11ea209c441883b1f8a40042828ac52ac22b3c3a3900d0876196456a81a72b02101c556828b079a0f6a03ac02f15b6003c568802b15b21cb40758acb15ae44ac47a8fc501622acc65d8407085e01d2058c02b15b21cb4017800f15a2021c5678abb144e23840998073012a49941ff402f801e2b4455d82410f5a1eac56a903f01d600ac56c8acb0e5a44ac47d8ad70eda2b3c06080d10a861d1468a8356801f03ac565802b15b2462c00780eb159623d485b863f1f95003e0758acb093e00ac56c86970eda2b6c0178ab30d7602c456284a1050a003c556890124d616b4452400f81d600ac56c80b1158a00bc5598acb0d2e12848fd8abb15b61aec06a8acf0b560eac007801881632b6c0178ab30d7603ac565849f0b5600ac56c86970e5a289c2e680bf212e187c47d88f5240a2b3441d8fc5087602c4353940d15760f345be84071976237456b40b181d62b2c0158ad9212e23f44138a270d2e1db455680af0502560445f8ad502a632a2017d2650056264c0158ad915b603ac56586970c3e2b34396893721662b3a015c0eb1596040c455802b15a641243d78f8f01d100ae015824101f2112c568854501222b143b9802f0f862434451810301d62b2c3d787b119aa1ea456b8ad515b61c9c3a1868d0d664d6446d83c5144100be07c8a2701d62b2c0158ac528ba112c568402b81f200bc568802b04821dfa017c73b2ac100ae0758acb144e2ab4057873b0206220c0558abb026602c421d8d2d005600bc96a80c302761e4c69941038f52040c56888a112122b6c46f8acd0482289c0758acb02062b442a288a127ea2b1407c89090f5e1ec40028ad708d22b54409948f26b1040e22580f981d62b2c56785430f5e2b5c06880f90f52171c56d87b115aa53cc56986a30e7656c4484907d29122b3207cc7af15ae034456780eb15962b4407c8fcb2302228456980ff910622b4ad740f98f520a5a075c0f915b64c6407c8adb28622acc0758ad901fe1eb456a868b0f562b5c56686c7258a101c198812f15a24a4456780d10e8a0aca07fc0f915b603ee2948cdb287e12947ad8241286903e60758ad90e5a4cdc56883d5159e042463381f315aa1ecc56b40eb8f5e2b5c3d48adb266e03ac56881f3021103ae3d78ad70d524cdc5688acf01d61cec3d88ad52ad656c448440eb8f5e034499b8799052e2b5c5698b6901d31ec456a40e18b8a522206dc8fb121246ea043cad70b262b6c56c8b6315a21d1c06d9337159644ac26788fb0c6a220c04387b481b72b5c2c98ad30d220eb48e982b3159623ec7c7888315aa0df44c140878a861574a21843b2aaa006c55d8133144d01be23e807880db17c40fe806d144e17e46c2817b013605d469f815d1b1a03c4269406d80da07442f88d8c80db17c40ba8d3e8093446c946937305ea1a84338403d8bae176461b4007813e17c42fb820102024ef4041807700da4eb40f880071f6e52447b78d8d1ec637740b8847d04ca03ac3f78017200a04e478c8ea7022a268a00bc5f11a45001e04f85f10bee036c100810f020203a49de808300ee01b49d68017027a4ecc32b809b27fa05e4070804904ca11f407c80fb000e021c25c806f007200dc69940078ace195c23e809b0092161c781854f007a112425c806f000e46f201ec09b009200f4772845519f903ee0b38313200e3c0a07cc5f102f217dc28488632846021e32b847d013601249f1803d010e3b9200bc13d002d036e04f87a90be24ef40418077027a036a072cdb103b2398206dd31901b503860b881691c95021e19e855b1a6501b62f8809f0402043c08080e9277a020c03b83bd275a01b40d59037029a06843ba877b0cf219fc3bb906907da14340b38d0280db1ebc06d834916fa0e4c036903f2912115c2df406d813e348c3d780db06922df41ca839326321d243af8767259603842b3845f00da1014072862f0ce64b0416a82f70426195c0bc80170c3612440438c3509b6169c57640e1a1de059a06dc3ff07da0bb2043c09b01b6073404340db9aa206bc6fe402398aa008c626405f85f642e498f828b0dd603e407094fb0b3e03ec2c88f5900be09042f98d0501b6307460f8787184d03ee7ac80e101f2167c14b40f981f20384813931f05a218bca5f838c81f3038498f82d1051603e438e83d881f309dc3bd8703041903ce624830b1889038e62d85490961013e2a4804e81c33d64145954900be1ed206fc6a105b1036e62a8c4d230230a2014c029005e055a05dc1592072027a05ad5df14b901e60e8807881671ea40bb409b800a3532048c10b1d15) (q (ReplayFast.packedGroup 6 0x9c359800f0bbe1e6c48488ad111a242c413849300360d4c3d789a513422c7c5ea86a919d629441ee80c30a864edc8048b6904d2439c31a864117ba4e6c86d861c80ab1d1c01386b3001e177c3cd890b116a22dc48487af015a01545f040ad801e1d1c01386b30bbe1e6c48588b5116e242424987af00aa01ae597892714cd01562a188ad111a220c00d835328c6164c9db844f201256cc87384530c8256b4134868d139e4e6c7df80b30851009e3d88a650f62009c5ef801d18b61ebc62b874304820154007840d00d62e9419c83e10e5245ec44f87111862311c2a085ba80d7015400787b1004e2f7c00e8c5b09262cb41f28927113e30f41ad8c4680ab1ec40138bdf003a316c3d78c570e86027c033849306b62cb46238d6707ca39dc0208b5b001630c2013c7b10156009c0078349003a1ec462d87af18ae1d0c1208a6500d649941ed8b5b00aa1aeca8e8c4680d71ec453283bf003a038c00787af18ae02ac5d2872918b61d0c4ea89d90482101c208925f16b6242c48489070d7621ac413882f115a423c44b8b2d07d60a040568c2300d6233c0d880af055a50746238c4f0426097c10a831129121a8c39d861d0c4630c431a843b093603243a88753097e0bac1cf881f10f502b63d8801d0f5e315c62d841116b61aec0078a65003a316c3a1951d266e311a04cc09f2a3a003a030c0670645008e3d8801d0f5e008c0308351013e29845328a6314ce57c419185d507f22972011c01d004501863d787b1001e02b400e8061188e2e846228c492be20d549ac85e1038e101c20681b5185a2f6c368814d112e0a449d8821d1651018600787750a8a1764062952d0f862434922809902aa07ccab8925f1862101c03040ad803a29845358a4514ca298c53385d92be1018e03183fd18fe02b46424063960a018c58940d5803a1ed2068c87107e502e625485c50d5a02e4a1540c185020a1458f408b974229140458241003a03445d487af018103462ec818b003a2e4c44f924707da01ac0198b9a8183225c3da40b1803a30a2013c09f14c9007698c82410f521eaca77800f004e02c4adb8c5d17c6310400e8c4b01821774a448c3481831ea405895b70f5631740138c410b26030405fc2411f6d0076393801d0ba62d7c367841f265230d4aa1948c816350c4058868b004e53bc0079319017e2f645aa81ed14bd030e2c98be0817f02fc058802729de4c6412087ab01a21a2c00780c317c207b453340c38182030a068c0c116ba030e2c98fb6817f53bc00785d30bba02c434593190f561ddc05f8c2d17b631245ab86cd01f60a1449a8409183e2e848c583ad11fa3114172922d17d102fea77800f0bba090405f948916a502fea77800f0bba02c43459319016e2f5c0f68a5c816f0904a4440b38d6e4422058c7ad26322f7ca77800f286202ca013c7ab0f5209043d6931929de02c4a18800f004e56dc059cb5b050a10244cc8a64804f02c4a18800f016e31745af8727003a312c1ad80b2803b1024142819329f2309c07d8c35004e20b436c801c816f1cb4058800f207e50c405b868b03da2984aba88f50c7e290205bcb5d16ae1c8c0c9960709322d4407d8b5281632f7c5f1868b07f22f5c097903f17b5029e0e881d51b49025676795d11edd023e9f78d04810f0b0ca0a407584f20cca039c5811c3500be0af802e80af0e8c025c3b3076a003201cc74914d2012c01c94d5283d00e63cc8a6900960d243918743075200e49328a3d2a4a242445687530c6a241c3df890b105e1aec3aa818100ae104c1c98a27275a406c08790ef14ba503451c917124b20f7453290c507b1015e00d8a690e46473c51c917107ba40ec101859314bd012e3cc803903021d0c1d48057147a01cc9ac879f20da012c53286b90ca62974006844d011a0fe408080b7052d01ce3918909115a24943a940578f3200e402b8a510e4606043a183a92a4a22a44848907147222b41608753148a18d41d9920b14c62444532808d28e9015e52881810e861d241d4830f021a433c13c8057147a0cac19986bb2a4a021c485890914c620bc456872520c618d411e911c80af06043a490cf0682015c9d687230e861074025849d1211012e9ac8a650ca24a6a01cc181007229ac0258899076e07fc0398075010f482c21e8fd280eb270c51e938f138628f41438407064a4b62039ca6b0096270c51e8039076e0d042038a3914ce1d0c03983e714d21a6439189d30f0101ce535804b007222644e18a3d0eea01fa025c039080e473c025937705220fd40e0404b8072101c5358a3d12ee0edc7d9858b14c2297c025824106f21ed2025ca670f622d8c53440398072499401c83a9147a29ac4bb86bb1f66162c1918a5f0e8e1e6c48488ad00964edc533404b8f5e03b4534403980720d0c51e4039a5964a6a017c04b00723e6a015c09f001d0066047848f1f7e0a3c149834d13e9003e0758acb00562b6434b872d0eda003c56985fd088600bc56b8741170e2b54039863500ea2b6c043912b0b4e2b3c47e88f5042643544358acd0032126c35c95c51182130c13f8995014e2ab418e80de80eb003c569802f15ae00ac56c80eb15962e1c174407380562b640078ad301d616bc565402f8f6603ac565800f15a600ac56c8ad5005e1ee4566402f805e2acc56a86b701d62b2c0078ad3088600ac56c872d127a) (ReplayFast.packedGroup 6 0x1d2406a86d30072045c02d85671b623bbc7758ef301e213c423e805d82ca148c43b88730fe643fc7434039802600e4535405b83c606042f885f70bf20f74003811703464a7c091805b20e20e2a02dc3751b32392c7238e4f01e213c473e405980260f9a02bc0130809015679d800680a7167422e8cb92bb1010602c8136806707a40074031851a0a24256402b868a1bb2011c0230019009e0ff844d0047027402b4019817a296a009c241008200c400984590045004e0098031008209043d7878d00a600645978e9500562f8200cc0530f1a009c00986b300620104120874300323a54594809914710066009874300a61e443c683dd004e1acc01880410f6200743d78019006601540078173011654742798bda80ab1acc04f835114a2298452d83d1210e02f451e95df00c100663a18b1916522c7c44f83d1001e2c5402a95f1165600640f540558ba2175459395df1649014e020829907f61ebc0208053013e299c14c87910f1a00c4120801d0b160c8c01181eb00b5014e02980130f5e003c02a85d900ba2f84533818b244a49943e18b5d121a205a02ec00f002601542ec80270d661d0ca8e805b00a64994528405b8026009cab8890b0532009c00986b3006201043d88241004628f40ad828100b5015600780530532009c00986b3006201043d882410f5e2f6c624802324ca06d45ab847526b20a0402d890a80a70a640209594802700c402080270f62090400e8c4d0026315422c8053185200cc02a405b8d1e0f7441388b5059e0aa202ac01d189a090453583fb013e003c932832d18d64eea029c01d00821ec40188c4d0026315439d8bab04821dd40298b331d2a29ac5f2818f0266522c6fe40538f62090400e8041006231340098c5508b20f745d58089013e02bc09987fd001d00ae5d38c4914ce0f8444f802a8063090400e8055001e0544018948901ad00c602e81510082009c02a800f00ce014c02d806b173e04cc25c824100f600c4727407b8482009c0208055001e0174033805300b601ac0a88b9f2be230ecab8890b116a45a431a82e3291230aa035c7430bbe164cab895791212220c40580ff1745016e0a8802700a61acc033805d00aa003c02082410f5e2e9c61f89a90e8e177c5f0879b1216242441388b5110620ec4f089dd0d1a1cd42a18133201a157c21d843f0886165462884590efe45a4a7b83dd165e18d4109805b06ce01ec8234053848240fc1209489003a1ebc62f806700ba01540208027048230dc02988af18a9014e00780d7186e2eac351873b08b20f740358e9513ce2f942508b610312014c06480d080d730dc28a8b331aba1cf45b04067803a019c99b8c2880cf015400780670bc2177c99b8c1d2ba6306a033c241207e04c401386b300821ebc3a3879b266e2e6c6128729121222b4441805d004e04cc1aa90090a86164c2b08635087645a499b8c2080bb009c05b805d0185015602080270482007404f8fb32912017452d803307f61702020c04100d6015400e8493004e1ec412087af059a1dd45338a5100fe28f41978a3926b2242c45a88270d1e28f40ad876925e618d4531906b08b2084c1ee80c1055101063d8824100aa0b3424980270f5e1dd40338e1b06b615440208be11892063c056841d065a1e14764404180aa1ec412082cd00ce1dd470d8551004e0d6c03586b309261ebc0208bdb16520a0c1f280ad080e10743ce8b57104623343b4807d0c6a5774afa40ad80ce05641a0824101610106035874300aa1ec412082cd00ce1dd470d8551004e05641a08493008202b4058c1e9017617dc2fc81fd03fe4b4c1d9858d02de3de44d784b4815b1dd402a8241059a019c70d854100d6124c00d8027080e10749ac890b120e22d48478849015a2c7c0c7946f27ea0f746758b22815b23545eb8b4d03861da2035c24100aa0b3400e8493004e2ccc5f2806b06b6313453583e50a6230a40568407083a0fe446940ad82b207a405d85f70bf207f40ff83b30b1a33847bc84e680d7090402a82cd00ce022202ac01d0926006c01387b10f5e015462f806b07ea118c3848ceb2b4e31542148c6b18521adc9f5406b803a01540568c4d266e007402a806b18861ebc62f8593015a31343a2849316662f94141801b004e0904058957918aa1a8c22c83dd14d604a439f95b104262092056c00f00aa00745f2819300d6310c2e980ab84823bca035c055003a2f943d78c5f001e006c013824106b631340c9806b08b233ac62a93d5016101ae0078055003a2f94013835b0eea31340c9849316660a0c12083dd0f220ee42988c29000a36c403590231dc230dc403842480d707747794055801e0074249802704821acc02a80ab00d61d0c0598907109202b41ee80c506b60ee406f951d17b5037e44f8fed165103165ec8b271fda297a056c241004e02ac05984930f5e1dd422c8d61015902ce3a1906f2ae2552c20685d917ae2f647f38bda815b1d0c1a0830b17ba30ec70d835b0a8254b4079406b80aa02ac007801b004e1ebc5f08c3f09da0d6c624889f03520f746758c2480ab090411d800f09261ebc02a806b17c1015602a800f015a006c05980c519d6296a062c01d07ba0ee4061d33714b502ce3a380270d66177c3cd890710922424456888d0682124c00d8fed164633ac9db921107ba0ea409f82ab28b62c52056c0550e8e)))) (q (q (ReplayFast.packedGroup 6 0x36b496e80e502f617c417640e580fa03446d68101008e0802068c07d016a011c00781d1000e05d40bd8da3198a4b7442b40cb83aa076472b40b5816a03545288a45008e02d403383e30e5e031c19c800f14d6299c2068216816b000c05a854d2522223c00c40b5808e29445228067003a0f8c2624047813e000c0a8807d013e000c1a88a61008e00742cf8a6b00ce29440018a672ac628f480980b4808f007404f806700fa29440018a6b008e031c3458599147a577c03f4047813e29ac03e8a5100060d445339563008e28f2058c86f105e0344065845322fa039201dc0b100750396896803a811f023c01d40e3884600ea01cc03900750386aa9803a80ff1b4c03f4025804a00ea016c02d0075037e271803a81bb1b8c01d40db864e00ea027c04f00750366299803a81af3ab401d40d58f5a00ea068c8d900750236046803a819f1f2c01d40cd90ca00ea065c64b0075031e3d9803a818b1b0c01d40c38d4200ea060c329007502f637b803a817714bc01d40a98df200ea038c415069201d2029c52d00a500b6356802c803f029c00f4065883a01c202ac0ed00cd00b601683ba809f1a7c83b403b8176007401d8c5b00ca1e1c623403b80aa30f405e801d00aa02a40db80c1077e013c62d80650e5a150c3a380db111a00ea05ec0bd16b503065ef801d18b6015405480650e5a103405d800307d2062453989070f4619a432e88472bf902f605e8285077e02a400e8c5b081e01540328999000502f600e8c5b00aa02a40db804f017a300c92289070f7e2a34032872d10b22cec90181f4817b007462d80a9081e0fc448387bf00ca462c99b8c22817730f402aca6500ca015405d80a9017a0fbc6e940bd817a2e9202ac0bd14ca311c2a6805504d640fa05ec01d18b602a4032835b188e15146e985d907ba475c62b859f246252fc109863511e257344839245074102a605480bb803a316a054ca65001e027c032872d0f3202b462380bb186254ac3e188ff10b22cb4a0680a9202502ee532800f0f3201ec03280a72bbe2f7c4818b5a81730d7c6df40b7920e0f0c4bd4071803a027c03d834110563ff485085f701b2093c0388ff48087140c9348042806b0a5401a40b38cf21a0418340b1820e0612057c0c700e902b604f835b00f5029e2c5807a8057006c1c783930911000e0018a5e80173c6405380e480070074528806714d6002c51e8003115228e2001ca51003a002c51e832f14d61d1c033856700060c8ca9289070f7e462c061400380ce1cb4033801d14d61d1c0058a3d14a2294c48387bf005621242828a4523a6298c7e980ad14c244ac3c18a5b07ba111c001402b8dfa47fa001c00b147a2944033801d14d61d1c52989071092141452289090ee6150c46d83370ef200ac08f8003046a02e2056c00b147a2944033801d14d61aec19795e28017019c00e8a6b00161e1c530400b8ef20074535874700ce02b453280af0da212bc00592bf1be6296c1ae8a628017019c3968a6b00b2548c0058898815f299400e8a6b00ce294452e801920fa241c3df901d2a7a28e2056c7b30ef20074535806714ce02b443484af01c203749538a27113208bc2ef90a4815b00745338a6b0bd6297204ec5d91de5026600e8a6a80df1b4c037409794be29747e88a60811f14bc0104063800a018c178408b9d42269c74d40898546024c31e408785224742031d2b51a5500fe0e283b11db1000e3bc803f0005004e009806280ff004c0a7407d80260e0203dc013022501e600984e480eb004c5be406f80260352035c013080101a60098aa680cf004c534406580263162030c0130e81017607a910a80b7004c1ff40399256554a008c8b3031a2a1a006c01303c607840ff81b7030217c42fb85f9001a016c0308db11dde3984779801101e213c42b7874901aa1b4c02e400d83fe06042f885f70bf23eac01c846d1b6609f40064039802617dc2fc85f11f5607847508165036e3bac08e8fb10ade050c3fa87e103c6375c04b81ff030201e43a4803901aa3e046e0865500ca106c8168f7904f25442032c0cf27b2033416e8d8501de021c7af40618026078c0f081ff036e06042f885f700b6019c03280611b4a377408e816500de15bc3a48039028603546e387f50da6218428d8523097203f407b8dc306da3472032c5f70be206040ff81e300ce016c0f085f908360da4035807500ca01a443b40758be206040ff85f903c6106c03d85f700ce07840358165023a016c0db852100e901ee00985f103c2078c035818103fe17e420d83690bee019c6ee806f0e9200e406a8dc71b8236642ad8dd11ef209bc88e407590ee1f7c07884f10196149468c82dd00ea3d8c17083931e8d01d625c807504f21bbc3728f79011d019600981b70da6145406a874900f237747dd806500d23d8c3ef807505ba032a035cda509e23a9a034c7f3036e04740b2814080c3004c07881b7255a20843ee87e30ff621f429186d301aa1d9403080130da603543a481b7003a047403c831b1f76159c2b986d506ee29ac843819880c3004c36980d50eca3aa436d80611d09019e009805b036e3edc6ec851109e203c43f1887d0a461b4c06a87651f721b6c7b08061883a01d202dc06906d21192008cdb11dde3bac77980f109e211f40b2856f06361e2400887db112100e600981e3036e00742f885f70bf2) (ReplayFast.packedGroup 6 0x2c014812325a6339c133808f28fa0014a3b400b85be17dc2f4896e800f001c03740098b1a26342c74007803a01ec0ac809f00360edc18c885d0c52007a001c067000e000c004809914ce297c5b18a60800f001c06340098012000c53040098012162c04c8007018e064400580988013026400380c714ce1d0c004800baa2e003a004c099000e031c53387430f3229448e08a5d2bbe28f41a19547002a02dc32f4007800e007400183f900fd001e00e805500070544000801d015a3ecc0014005805a1f9405080dc8003001400780130012074400c80010bee090400e85f900de001c96e81010366137c01e858d00660bdc6f38ea50ab63a6a003c241001e002c00e824100120004007800701ca004404c903f0bb22982003c001277a020c0ba80770012006495a85f9003a0904009800f03aa006c01d834106b64d2c284809b072d00160048019000e006c06380050682005c01d835b0069005e0658005803a00040808201030606cc00c92dd000e004c007800903a2005c1ad858d048217e402893e3000a022c0528a6a802f000400485f10079001e063800f002600240e881d5000200ac0238083283e001c02b80791b464b546e292b501ca08dc6cb80b914890026000800902ea4ad49de808300ee005c01f8a61006e00745358067005e101c9328a3d0d76578a01fc00100124ef495a80410b2200fc2f8824a805f004c023802f0002002495a93bd02ea020c03b8016806f00240098001001e09047c681d303663772004c00f001209046f0402f80060d6c04840098082004c00c8001010600241ee80cb25ba040426f8fa90092080403681a5003a00bc01b82a3008628e41a9805f008d00de1208f62805f06941ee8e2d1c4a0a8c0448a3905ba017c21240098196000400c92dd09be005c000801925ba004c080820100da020c0248fa909be010400780450482376c00481f10bf202547b18ea704ca393c07a8093006e00bc14c805d08fa5242017c06b00ae0f4c1a9838908de00bc3f5848108f211f43eb8fb51f2e06549ff4045a9860002020c0010bee02fa009c013015500fe99b834e807b003c0028010806b4d2c01f4013800200d40ba81b3275a0904009804701ca49941a48a3d00ea0e746d88ec905c23b0a009c01d048200042fb93bd010600d40ba80770ec206cc00c92b503e2003c00d834100760d6c70d934b0a9e00fc28494bf22de23b41cb803d0026343c1ee8c4d09ce3b9432a85e10492319201fc01d001e01bc06b803d00fa313201dc01b000200646bf4035800217c4000800f016a040400e8e79000a00441fc83968067388ca1a4011868e5224008402b808e49940388001020249fc1fc82970be239e200cc01919b200ac3bb871b0ef600040198175030208aa019c77b008e1c6400793ad040204040278cad03b2330200cc04d003100ae000800f0056342c66c81d3039e32c40d98ccc80570004007802b03ae07540e88cc7036632ba015c001001e334c0ed81dd198206cc65640198ef61de43bb800f14c229ac04885d919b100060078001048232fa000c00f003200ac00081ba8057006400785e9037500660078019256a01640078019256a000409a4019a5ba003c00c8035008e0d6c015800105e20264048809d14c100ae00c8035008e003c039859d0b42167c019806f01aa10941a0897505fa008c1d180d3005600fa01ac05b008a018400c80350b3e001c03140358032016c96e804505e245542898567001e0d24034803b006a101c02080dd0d0e01bc04c85870d661c541ca83190c6a1b744668fc505ce57ac2ec809680d345549a5841709fe02bc05090e505fa0c0406e862f0eb601ba02dc019092a001c02d826700c701cc1a4858300ae00d41ec405b80321254007806f01aa008402cc5e90269006696e824105e2006400e805480a3388c06f4019803a4cdc2df8e79291245540428081004216a400c80c6807f01ac02c803e809f151c00d93d3073a02ca01dc34907b600d633e8683010e0a440288506805b028c27e87e4800f0d2414583d9005a00ec02d8411080e0074383800f281a1dec1208035000e4b747408062800f06ec0038175001500d603780c307ba28f41cb8099247a1aec48589070f7e00d437d874300d22a645418781226a128c33180b1153d00d604c8a5d14c24704033402d8076016c2088407003a1c1c0078349051601bc05d8a3d07b20f741208099207e1aec00882431216241c41787bf14ba032453380672aae3f343318a5b05d608f4145877b005a12a4027905b0592154c2aa8034817702ec120806f018600ec02d84110e0e003c3bd903f0b7a16fc2aa867b01ce0b1479980b48177090401d805b08221c1ca0680bb1d02001c0ba80b4817704b4120803b00b61044383800f05e240ac0dd406380c6003a01dc06f00760a2c3bd870700b602ec1ce82410186003c0dd82f901c502ee120870700c304d4007403b8e0e016c208806f05161dec06782410176031406194f10076030407080cd001e002c0ba83f927ae185403040c18e0e016c208806f0ef6031406194f101824da4065c241016b002c007407d8bc230b202dc28b20fd00ce1078032808f016c05a8047001e032c03e9005007d02d606580b5048225b2065c07d00b6530c03e80b5008e003c06880cb01cb05d400340d180fa02d402380d119a2)) (q (ReplayFast.packedGroup 3 0x17dc061809f0682006c2bf86790cfe02a4005801d00f6001404f89750c520dc400f400b82b20d0401180d911c5001e002801d014e01ac037807b02b2027c0918029000e002c032800d011e238a006c1590682006c97080271fde014c006902b03dd002e01481590b12153c0e48123018600741a0801b00720384012867b017a008497080271fde014c45d800d03dd001e002801d014e01ac03d81590b1a090404f834106de0dec16490f9049a0bc2002c005000e17dc2f4896c800f027c002916f00de007403d809f068200141c5838704ea0ed404681590b1a09d400e802108c21132002c09f0682007403d8159000e) (q (ReplayFast.packedGroup 2 0x564002859f076e21743b5862921f10016002801d014e01ac00382c90011001e002801d014e01ac03d80070b3a01bc2d080db0bee090404f800b01c20dec178400b8d0200c2004c01d00f6001c2ce85f30bee056404f800b00123fbc025937511c5002e002801d014e01ac03d80070b3a01bc2d080db0be6) (ReplayFast.packedGroup 0 0x18001013e006c1a0801d00f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34144 : (runProg 6 (evenMask 217) (s34144,get4 s34144 0) p34144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h42 h46 h64 h77 h78 h91 h96 h106 h111 h112 h115 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s34144 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4522,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5551,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7066 u77 77),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z168 68),Z3708,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1027 53),(R Z4855 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),Z5731,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),(R Z7224 u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3879,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1175,Z5028,Z1175,Z1175⟩,⟨Z2013,(R Z6557 u111 111),Z2013,Z2013⟩,⟨(R u57 Z2918 57),(R Z7430 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4201 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1334,Z5286,Z1334,Z1334⟩,⟨Z2219,(R Z6860 u111 111),Z2219,Z2219⟩,⟨(R Z3180 u64 64),(R Z7755 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,Z4690,Z887,Z887⟩,⟨(R u91 Z1598 91),(R (R Z5592 u32 32) u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2610 u113 113),Z7108,(R Z2610 u113 113),(R Z2610 u113 113)⟩⟩,⟨⟨(R u65 Z213 65),Z3737,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1088,(R Z4892 u78 78),Z1088,Z1088⟩,⟨(R u53 Z1881 53),Z5860,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2783 117),(R Z7279 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1209,Z5114,Z1209,Z1209⟩,⟨(R Z2054 u48 48),Z6733,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2946,(R Z7470 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z657,(R (R Z4369 u32 32) u96 96),Z657,Z657⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5344 u32 32) u96 96),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u112 Z2275 112),Z6904,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3235 u64 64),(R Z7813 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3583,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z941 u27 27) u51 51),(R Z4778 u78 78),(R (R Z941 u27 27) u51 51),(R (R Z941 u27 27) u51 51)⟩,⟨(R u42 Z1726 42),(R (R Z5623 u32 32) u96 96),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2683,Z7150,Z2683,Z2683⟩⟩,⟨⟨Z277,Z3801,Z277,Z277⟩,⟨Z1115,Z4950,Z1115,Z1115⟩,⟨(R Z1948 u46 46),(R Z6172 u77 77),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2834 117),(R (R Z7316 u46 46) u77 77),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z514 u27 27),Z4074,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5169,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2083,(R Z6761 u111 111),Z2083,Z2083⟩,⟨(R Z2998 u106 106),(R Z7593 u46 46),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z710,(R (R Z4428 u32 32) u96 96),Z710,Z710⟩,⟨Z1448,Z5391,Z1448,Z1448⟩,⟨(R Z2346 u77 77),Z6972,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3333⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3647,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z984 4),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u115 Z1799 115),(R (R Z5652 u32 32) u96 96),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u53 Z2724 53),(R (R Z7184 u46 46) u77 77),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z329,Z3841,Z329,Z329⟩,⟨Z1135,Z4996,Z1135,Z1135⟩,⟨Z1973,(R Z6340 u111 111),Z1973,Z1973⟩,⟨(R Z2883 u64 64),(R (R Z7366 u46 46) u77 77),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4114,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1305,(R (R Z5246 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u42 Z2160 42),Z6787,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z3092,(R Z7678 u46 46),Z3092,Z3092⟩⟩,⟨⟨Z737,(R (R Z4459 u32 32) u96 96),Z737,Z737⟩,⟨Z1506,(R (R Z5518 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2421,Z7042,Z2421,Z2421⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3472,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u1 Z819 1),Z4550,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1567,Z5558,Z1567,Z1567⟩,⟨Z2581,Z7071,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z172 68),Z3716,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R Z4868 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),Z5793,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),(R Z7244 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3883,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1179,Z5043,Z1179,Z1179⟩,⟨(R Z2025 u111 111),(R Z6589 u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2922 57),(R Z7440 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z602,Z4258,Z602,Z602⟩,⟨Z1338,Z5291,Z1338,Z1338⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z6874 u46 46),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7773 u111 111),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,(R Z4739 u78 78),Z894,Z894⟩,⟨(R u1 Z1663 1),(R (R Z5597 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u115 Z2649 115),Z7123,(R u115 Z2649 115),(R u115 Z2649 115)⟩⟩,⟨⟨Z237,Z3750,Z237,Z237⟩,⟨Z1098,(R Z4902 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1905 117),(R Z6013 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2787 117),(R Z7288 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4035 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,(R (R Z5119 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u112 Z2058 112),Z6737,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2950 57),(R Z7480 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z664,Z4376,Z664,Z664⟩,⟨Z1394,(R (R Z5350 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2292 u106 106),(R Z6917 u77 77),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 (R u112 Z3293 112) 128),(R (R Z7827 u46 46) u111 111),(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u115 Z947 115),(R Z4791 u78 78),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R Z1760 u106 106),(R (R Z5629 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2692,(R Z7160 u111 111),Z2692,Z2692⟩⟩,⟨⟨Z301,Z3809,Z301,Z301⟩,⟨Z1119,Z4978,Z1119,Z1119⟩,⟨Z1957,Z6212,Z1957,Z1957⟩,⟨(R u117 (R u115 Z2844 115) 117),(R (R Z7339 u46 46) u77 77),(R u117 (R u115 Z2844 115) 117),(R u117 (R u115 Z2844 115) 117)⟩⟩,⟨⟨(R Z519 u27 27),Z4087,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5195 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6768 u77 77),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z3052,Z7633,Z3052,Z3052⟩⟩,⟨⟨Z714,(R (R Z4438 u32 32) u96 96),Z714,Z714⟩,⟨Z1469,Z5407,Z1469,Z1469⟩,⟨Z2382,(R Z6998 u111 111),Z2382,Z2382⟩,Z3352⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3674,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u115 Z1808 115),Z5678,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u53 Z2729 53),Z7191,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨Z1154,Z5003,Z1154,Z1154⟩,⟨Z1977,Z6425,Z1977,Z1977⟩,⟨Z2897,(R (R Z7379 u46 46) u77 77),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z560 4),Z4120,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1316,Z5252,Z1316,Z1316⟩,⟨Z2190,Z6791,Z2190,Z2190⟩,⟨Z3098,(R Z7709 u111 111),Z3098,Z3098⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R Z4464 u32 32) u96 96),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1510,Z5523,Z1510,Z1510⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z7050 u111 111),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z859 u113 113),Z4616,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u91 Z1590 91),Z5565,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2599,Z7077,Z2599,Z2599⟩⟩,⟨⟨(R u1 Z176 1),Z3725,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),(R Z4874 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1862 68),Z5813,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z7253 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3959,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1185,Z5054,Z1185,Z1185⟩,⟨(R Z2029 u111 111),(R Z6657 u46 46),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2929 57),(R Z7449 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z614,Z4278,Z614,Z614⟩,⟨(R u91 Z1370 91),Z5311,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2242,(R Z6885 u77 77),Z2242,Z2242⟩,⟨(R u128 Z3199 128),(R Z7800 u111 111),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z901,(R Z4745 u78 78),Z901,Z901⟩,⟨(R u65 Z1694 65),(R (R Z5604 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u115 (R Z2663 u113 113) 115) u123 123),Z7131,(R (R u115 (R Z2663 u113 113) 115) u123 123),(R (R u115 (R Z2663 u113 113) 115) u123 123)⟩⟩,⟨⟨Z249,Z3775,Z249,Z249⟩,⟨Z1103,Z4920,Z1103,Z1103⟩,⟨(R u117 Z1913 117),(R Z6092 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2806,(R Z7296 u77 77),Z2806,Z2806⟩⟩,⟨⟨(R u42 Z453 42),(R Z4047 u78 78),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R Z1232 u96 96),(R (R Z5125 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2065 112),Z6743,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7497 u46 46),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4406,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5362,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2318 u46 46),(R (R Z6928 u46 46) u77 77),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 (R u112 Z3304 112) 128),(R (R Z7837 u46 46) u111 111),(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u115 (R u91 Z958 91) 115),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u115 (R u91 Z958 91) 115),(R u115 (R u91 Z958 91) 115)⟩,⟨(R Z1764 u106 106),(R (R Z5640 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u115 Z2698 115),(R Z7168 u46 46),(R u115 Z2698 115),(R u115 Z2698 115)⟩⟩,⟨⟨Z309,Z3829,Z309,Z309⟩,⟨Z1123,(R (R Z4983 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1963,(R Z6256 u77 77),Z1963,Z1963⟩,⟨(R u117 Z2848 117),(R Z7353 u77 77),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4105,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u121 Z1280 121),(R (R Z5235 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),(R (R Z6775 u46 46) u77 77),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3073 u64 64),Z7645,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z718,(R (R Z4446 u32 32) u96 96),Z718,Z718⟩,⟨Z1473,Z5416,Z1473,Z1473⟩,⟨Z2413,(R Z7012 u46 46),Z2413,Z2413⟩,Z3359⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3686,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),(R Z4841 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),Z5717,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z7196,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3866,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1160,Z5009,Z1160,Z1160⟩,⟨Z1986,(R Z6477 u46 46),Z1986,Z1986⟩,⟨Z2901,(R (R Z7389 u77 77) u111 111),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z566 4),Z4142,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1326,Z5260,Z1326,Z1326⟩,⟨Z2198,Z6819,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7733,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z758,(R (R Z4468 u32 32) u96 96),Z758,Z758⟩,⟨Z1520,Z5530,Z1520,Z1520⟩,⟨(R u128 (R u112 Z2496 112) 128),(R Z7057 u77 77),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3498,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z4638,Z873,Z873⟩,⟨Z1594,Z5586,Z1594,Z1594⟩,⟨Z2606,Z7085,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z192 1),Z3730,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1076,(R Z4880 u78 78),Z1076,Z1076⟩,⟨Z1871,Z5825,Z1871,Z1871⟩,⟨(R u53 Z2762 53),(R Z7262 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3986 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1198,(R (R Z5075 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2046,(R (R Z6692 u46 46) u111 111),Z2046,Z2046⟩,⟨(R u121 Z2940 121),(R Z7457 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z621,Z4302,Z621,Z621⟩,⟨(R u91 Z1379 91),Z5339,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u42 Z2258 42),(R Z6897 u46 46),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3211,Z7806,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3563,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z913,(R (R (R Z4755 u32 32) u78 78) u96 96),Z913,Z913⟩,⟨(R Z1706 u113 113),(R (R Z5617 u32 32) u96 96),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2678,Z7135,Z2678,Z2678⟩⟩,⟨⟨Z264,Z3782,Z264,Z264⟩,⟨Z1108,Z4934,Z1108,Z1108⟩,⟨Z1924,Z6145,Z1924,Z1924⟩,⟨(R u53 Z2820 53),(R Z7302 u77 77),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4069 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1242 57),Z5146,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2071 112),Z6749,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2976 121),(R Z7527 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z706,(R (R Z4422 u32 32) u96 96),Z706,Z706⟩,⟨(R u91 Z1429 91),Z5382,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2326,Z6937,Z2326,Z2326⟩,⟨Z3319,(R Z7844 u46 46),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3633,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u4 Z976 4),(R Z4825 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1789 u51 51),(R (R Z5648 u32 32) u96 96),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨Z2703,(R Z7179 u77 77),Z2703,Z2703⟩⟩,⟨⟨Z321,Z3835,Z321,Z321⟩,⟨Z1127,(R (R Z4989 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1969,(R (R Z6284 u77 77) u111 111),Z1969,Z1969⟩,⟨Z2875,(R (R Z7359 u77 77) u111 111),Z2875,Z2875⟩⟩,⟨⟨(R u91 Z538 91),Z4110,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1296,(R (R Z5241 u32 32) u96 96),Z1296,Z1296⟩,⟨(R u42 Z2138 42),Z6781,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z3078 u64 64),(R Z7649 u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z723,(R (R Z4455 u32 32) u96 96),Z723,Z723⟩,⟨(R Z1498 u77 77),(R (R Z5512 u32 32) u96 96),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2417,(R Z7027 u46 46),Z2417,Z2417⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3692,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),(R Z4847 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),Z5724,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),Z7200,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3875,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1165,Z5023,Z1165,Z1165⟩,⟨Z2001,Z6548,Z2001,Z2001⟩,⟨Z2908,(R Z7407 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z581 68),Z4167,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1330,Z5277,Z1330,Z1330⟩,⟨Z2212,(R Z6835 u46 46),Z2212,Z2212⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7745 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4510,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1544,Z5538,Z1544,Z1544⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z7062 u77 77),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z4530,Z811,Z811⟩,⟨(R Z1551 u78 78),Z5555,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2560,Z7068,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z169 68),Z3710,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),(R Z4856 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),Z5751,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z7228,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3880,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1176,Z5032,Z1176,Z1176⟩,⟨Z2016,(R Z6560 u111 111),Z2016,Z2016⟩,⟨(R u57 Z2919 57),(R Z7431 u111 111),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4202 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1335,Z5288,Z1335,Z1335⟩,⟨Z2224,(R Z6865 u46 46),Z2224,Z2224⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7759 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3527,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z888,Z4730,Z888,Z888⟩,⟨Z1599,(R (R Z5594 u32 32) u96 96),Z1599,Z1599⟩,⟨(R Z2611 u113 113),(R Z7114 u46 46),(R Z2611 u113 113),(R Z2611 u113 113)⟩⟩,⟨⟨(R u65 Z214 65),Z3738,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1090,(R Z4899 u78 78),Z1090,Z1090⟩,⟨(R u53 Z1885 53),Z5871,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2784 117),(R Z7280 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4006 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1211,(R (R Z5115 u32 32) u96 96),Z1211,Z1211⟩,⟨(R Z2055 u48 48),Z6734,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2947 57),(R Z7475 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z658,(R (R Z4370 u32 32) u96 96),Z658,Z658⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5346 u32 32) u96 96),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2276,Z6907,Z2276,Z2276⟩,⟨Z3237,(R Z7819 u46 46),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z942 u27 27) u51 51),(R Z4782 u78 78),(R (R Z942 u27 27) u51 51),(R (R Z942 u27 27) u51 51)⟩,⟨(R u42 Z1729 42),(R (R Z5624 u32 32) u96 96),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2684,(R Z7154 u46 46),Z2684,Z2684⟩⟩,⟨⟨(R Z279 u78 78),Z3803,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1116,Z4951,Z1116,Z1116⟩,⟨(R Z1949 u46 46),Z6176,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2835 117),(R (R Z7328 u46 46) u77 77),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z515,Z4078,Z515,Z515⟩,⟨(R u121 Z1268 121),Z5170,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6764 u77 77),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z3000 57),(R Z7619 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z711,(R (R Z4434 u32 32) u96 96),Z711,Z711⟩,⟨Z1453,Z5393,Z1453,Z1453⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z6978 u46 46),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,Z3337⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3649,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z986 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1802,Z5654,Z1802,Z1802⟩,⟨(R u53 Z2725 53),(R (R Z7185 u77 77) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z330,Z3854,Z330,Z330⟩,⟨Z1137,Z4998,Z1137,Z1137⟩,⟨Z1974,Z6377,Z1974,Z1974⟩,⟨(R u128 Z2893 128),(R (R Z7367 u77 77) u111 111),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4115,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1311,Z5247,Z1311,Z1311⟩,⟨(R (R u42 Z2161 42) u46 46),Z6788,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨Z3094,(R (R Z7682 u46 46) u111 111),Z3094,Z3094⟩⟩,⟨⟨Z739,(R (R Z4461 u32 32) u96 96),Z739,Z739⟩,⟨Z1507,(R (R Z5519 u32 32) u96 96),Z1507,Z1507⟩,⟨(R Z2425 u48 48),Z7043,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3475,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),Z4598,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1568,Z5560,Z1568,Z1568⟩,⟨Z2582,Z7072,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z173 68),Z3718,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),(R Z4870 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),Z5794,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),(R Z7245 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3884,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1180,Z5046,Z1180,Z1180⟩,⟨Z2026,(R Z6592 u111 111),Z2026,Z2026⟩,⟨(R u57 Z2926 57),Z7444,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z603,(R (R Z4262 u32 32) u96 96),Z603,Z603⟩,⟨Z1339,Z5300,Z1339,Z1339⟩,⟨(R Z2239 u123 123),(R Z6875 u111 111),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u128 Z3196 128),(R Z7788 u111 111),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z895,(R Z4740 u78 78),Z895,Z895⟩,⟨Z1680,(R (R Z5599 u32 32) u96 96),Z1680,Z1680⟩,⟨(R u115 Z2658 115),(R Z7124 u46 46),(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨Z242,Z3756,Z242,Z242⟩,⟨Z1100,(R Z4903 u78 78),Z1100,Z1100⟩,⟨(R u117 Z1907 117),(R Z6016 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2788 117),(R Z7290 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4038 u78 78),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R Z1229 u96 96),(R (R Z5121 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2059,Z6738,Z2059,Z2059⟩,⟨(R u57 Z2951 57),(R (R Z7483 u46 46) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z666,Z4378,Z666,Z666⟩,⟨Z1410,(R (R Z5351 u32 32) u96 96),Z1410,Z1410⟩,⟨Z2295,(R Z6920 u77 77),Z2295,Z2295⟩,⟨(R u128 (R u112 Z3296 112) 128),(R Z7833 u46 46),(R u128 (R u112 Z3296 112) 128),(R u128 (R u112 Z3296 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z948 91),(R Z4795 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1761,(R (R Z5630 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u115 Z2693 115),(R Z7163 u46 46),(R u115 Z2693 115),(R u115 Z2693 115)⟩⟩,⟨⟨Z302,Z3823,Z302,Z302⟩,⟨Z1120,(R (R Z4979 u32 32) u96 96),Z1120,Z1120⟩,⟨Z1959,(R Z6220 u46 46),Z1959,Z1959⟩,⟨(R u117 (R u115 Z2845 115) 117),(R (R Z7340 u77 77) u111 111),(R u117 (R u115 Z2845 115) 117),(R u117 (R u115 Z2845 115) 117)⟩⟩,⟨⟨(R u91 Z522 91),Z4088,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5207,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2095 57),(R Z6769 u77 77),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3060,(R Z7639 u46 46),Z3060,Z3060⟩⟩,⟨⟨Z715,(R (R Z4439 u32 32) u96 96),Z715,Z715⟩,⟨Z1470,Z5413,Z1470,Z1470⟩,⟨(R u112 Z2388 112),(R Z7006 u111 111),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3675,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1813,Z5683,Z1813,Z1813⟩,⟨(R u53 Z2731 53),Z7192,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3861,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1155,Z5004,Z1155,Z1155⟩,⟨Z1982,Z6432,Z1982,Z1982⟩,⟨Z2898,(R (R Z7384 u46 46) u77 77),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z561 4),Z4126,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1317,Z5256,Z1317,Z1317⟩,⟨Z2194,Z6798,Z2194,Z2194⟩,⟨(R Z3102 u123 123),(R Z7719 u46 46),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R (R Z4465 u32 32) u96 96),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1517,Z5524,Z1517,Z1517⟩,⟨(R u112 Z2493 112),(R Z7053 u77 77),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3493,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,Z4618,Z864,Z864⟩,⟨(R u91 Z1591 91),Z5582,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2600,(R Z7078 u46 46),Z2600,Z2600⟩⟩,⟨⟨(R u1 Z180 1),Z3726,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),(R Z4875 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1863 68),Z5814,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),(R Z7254 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z384,(R Z3974 u78 78),Z384,Z384⟩,⟨Z1186,Z5056,Z1186,Z1186⟩,⟨Z2030,(R Z6664 u111 111),Z2030,Z2030⟩,⟨(R u121 Z2931 121),(R Z7450 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z615,Z4282,Z615,Z615⟩,⟨(R u91 Z1372 91),(R (R Z5327 u32 32) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u42 Z2245 42),Z6886,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u128 Z3200 128),Z7803,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,(R Z4747 u78 78),Z905,Z905⟩,⟨(R u65 Z1698 65),(R (R Z5605 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u115 (R Z2665 u113 113) 115) u123 123),Z7132,(R (R u115 (R Z2665 u113 113) 115) u123 123),(R (R u115 (R Z2665 u113 113) 115) u123 123)⟩⟩,⟨⟨Z250,Z3776,Z250,Z250⟩,⟨Z1104,(R (R Z4924 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u117 Z1914 117),Z6129,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2808 53),(R Z7297 u77 77),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u42 Z459 42),Z4050,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R Z1233 u96 96),(R (R Z5126 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2066,(R Z6744 u46 46),Z2066,Z2066⟩,⟨(R u57 Z2955 57),Z7502,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4407,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u91 Z1422 91),Z5364,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2319 u46 46),(R (R Z6929 u77 77) u111 111),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u128 (R u112 Z3307 112) 128),(R Z7838 u46 46),(R u128 (R u112 Z3307 112) 128),(R u128 (R u112 Z3307 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3613,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u115 (R u91 Z961 91) 115),(R Z4820 u78 78),(R u115 (R u91 Z961 91) 115),(R u115 (R u91 Z961 91) 115)⟩,⟨Z1765,(R (R Z5641 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u115 Z2699 115),(R Z7173 u77 77),(R u115 Z2699 115),(R u115 Z2699 115)⟩⟩,⟨⟨Z310,Z3830,Z310,Z310⟩,⟨Z1124,(R (R Z4985 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1965,(R Z6260 u77 77),Z1965,Z1965⟩,⟨Z2859,(R Z7356 u77 77),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z531 91),Z4107,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1288,(R (R Z5236 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R (R Z6776 u77 77) u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3074 u64 64),Z7646,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z719,(R (R Z4448 u32 32) u96 96),Z719,Z719⟩,⟨Z1474,Z5417,Z1474,Z1474⟩,⟨Z2414,(R Z7013 u111 111),Z2414,Z2414⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3689,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),(R Z4843 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),Z5721,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z7197,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3868,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1161,Z5010,Z1161,Z1161⟩,⟨Z1995,(R Z6480 u46 46),Z1995,Z1995⟩,⟨(R u128 Z2903 128),(R (R (R Z7392 u46 46) u77 77) u111 111),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4143,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1327,Z5264,Z1327,Z1327⟩,⟨Z2199,Z6823,Z2199,Z2199⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7736,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z779 u32 32),Z4470,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1531,Z5533,Z1531,Z1531⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7058 u77 77),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z879,Z4646,Z879,Z879⟩,⟨Z1595,(R (R Z5587 u32 32) u96 96),Z1595,Z1595⟩,⟨(R Z2607 u113 113),Z7087,(R Z2607 u113 113),(R Z2607 u113 113)⟩⟩,⟨⟨(R u65 Z202 65),Z3732,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1077,(R Z4881 u78 78),Z1077,Z1077⟩,⟨(R u53 Z1874 53),Z5834,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),(R Z7268 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z3988 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1203 u32 32),Z5080,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2051 u48 48),Z6719,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2941 121),(R Z7458 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z653,Z4309,Z653,Z653⟩,⟨(R u91 Z1381 91),(R (R Z5340 u32 32) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2267 u48 48),(R Z6898 u111 111),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3232 u64 64),(R Z7809 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3566,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z914,(R Z4767 u78 78),Z914,Z914⟩,⟨Z1712,(R (R Z5619 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2679,(R Z7141 u46 46),Z2679,Z2679⟩⟩,⟨⟨Z270,Z3794,Z270,Z270⟩,⟨Z1110,(R (R Z4939 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1937,Z6148,Z1937,Z1937⟩,⟨(R u53 Z2821 53),(R (R Z7303 u46 46) u77 77),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4070 u32 32) u96 96),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u57 Z1253 57),Z5161,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2073 112),Z6754,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2977 121),(R Z7542 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z707,(R (R Z4424 u32 32) u96 96),Z707,Z707⟩,⟨(R u91 Z1430 91),Z5384,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2342 u111 111),(R Z6942 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3321,(R (R Z7849 u46 46) u111 111),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3642,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1790 u51 51),(R (R Z5649 u32 32) u96 96),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨Z2718,(R Z7181 u77 77),Z2718,Z2718⟩⟩,⟨⟨Z322,Z3837,Z322,Z322⟩,⟨Z1128,(R (R Z4990 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1970,Z6316,Z1970,Z1970⟩,⟨Z2878,(R Z7360 u77 77),Z2878,Z2878⟩⟩,⟨⟨Z541,Z4111,Z541,Z541⟩,⟨Z1299,(R (R Z5243 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u42 Z2151 42),Z6782,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u128 Z3089 128),Z7650,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z724,(R (R Z4456 u32 32) u96 96),Z724,Z724⟩,⟨(R Z1499 u77 77),(R (R Z5513 u32 32) u96 96),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2418,(R Z7028 u111 111),Z2418,Z2418⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3694,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1015 68),(R Z4848 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),Z5726,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),(R Z7211 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3876,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1169,Z5025,Z1169,Z1169⟩,⟨Z2003,Z6549,Z2003,Z2003⟩,⟨(R u57 Z2914 57),(R Z7419 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4175,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1331,Z5282,Z1331,Z1331⟩,⟨Z2213,(R Z6844 u46 46),Z2213,Z2213⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7749,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4518,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5539,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z7063 u77 77),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4542,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5556,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2573,Z7069,Z2573,Z2573⟩⟩,⟨⟨(R u68 Z170 68),Z3712,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),(R Z4857 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),Z5752,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7234 u46 46),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3881,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1177,Z5034,Z1177,Z1177⟩,⟨Z2022,Z6577,Z2022,Z2022⟩,⟨(R u57 Z2920 57),Z7434,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4203 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1336,Z5289,Z1336,Z1336⟩,⟨Z2230,(R Z6870 u46 46),Z2230,Z2230⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7760 u111 111),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3530,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z890,(R Z4735 u78 78),Z890,Z890⟩,⟨(R Z1603 u96 96),(R (R Z5595 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u115 Z2645 115),(R Z7115 u111 111),(R u115 Z2645 115),(R u115 Z2645 115)⟩⟩,⟨⟨(R Z225 u77 77),Z3739,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1093,(R Z4900 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1900 117),Z5872,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2785 117),(R Z7283 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4018 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1212,(R (R Z5116 u32 32) u96 96),Z1212,Z1212⟩,⟨(R Z2056 u48 48),Z6735,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2948 57),(R Z7476 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z660,(R (R Z4371 u32 32) u96 96),Z660,Z660⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5348 u32 32) u96 96),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u112 Z2285 112),(R Z6913 u46 46),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u128 Z3246 128),(R Z7823 u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3586,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z943 u27 27) u51 51),(R (R (R Z4786 u32 32) u78 78) u96 96),(R (R Z943 u27 27) u51 51),(R (R Z943 u27 27) u51 51)⟩,⟨Z1735,(R (R Z5626 u32 32) u96 96),Z1735,Z1735⟩,⟨(R Z2690 u51 51),(R Z7155 u111 111),(R Z2690 u51 51),(R Z2690 u51 51)⟩⟩,⟨⟨(R Z280 u78 78),Z3806,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1117,(R (R Z4966 u32 32) u96 96),Z1117,Z1117⟩,⟨(R Z1950 u46 46),Z6196,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2836 117),(R Z7333 u77 77),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4080,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 Z1270 121),Z5191,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6766 u77 77),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z3002 57),(R Z7623 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z712,(R (R Z4436 u32 32) u96 96),Z712,Z712⟩,⟨Z1458,Z5394,Z1458,Z1458⟩,⟨(R u112 Z2376 112),Z6982,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3651,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z987 4),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u115 Z1803 115),Z5655,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u53 Z2726 53),(R Z7186 u77 77),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z332,Z3858,Z332,Z332⟩,⟨Z1151,Z4999,Z1151,Z1151⟩,⟨Z1975,Z6404,Z1975,Z1975⟩,⟨(R u128 Z2894 128),(R (R Z7373 u46 46) u77 77),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4116,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1313,Z5249,Z1313,Z1313⟩,⟨(R (R u42 Z2162 42) u46 46),(R Z6789 u46 46),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u128 Z3096 128),(R Z7693 u46 46),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z748,(R (R Z4462 u32 32) u96 96),Z748,Z748⟩,⟨Z1508,(R (R Z5520 u32 32) u96 96),Z1508,Z1508⟩,⟨(R Z2426 u48 48),Z7046,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3488,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),Z4607,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1569,Z5562,Z1569,Z1569⟩,⟨Z2585,Z7074,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z174 68),Z3719,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),(R Z4872 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),Z5795,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),Z7250,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3885,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1181,Z5052,Z1181,Z1181⟩,⟨(R Z2027 u111 111),Z6608,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2927 57),Z7447,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z606,Z4266,Z606,Z606⟩,⟨Z1340,Z5302,Z1340,Z1340⟩,⟨(R (R Z2240 u111 111) u123 123),(R (R Z6878 u46 46) u111 111),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u128 Z3197 128),(R (R Z7791 u46 46) u111 111),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,(R Z4742 u78 78),Z897,Z897⟩,⟨(R u65 Z1689 65),(R (R Z5600 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u115 (R Z2660 u113 113) 115) u123 123),(R Z7125 u111 111),(R (R u115 (R Z2660 u113 113) 115) u123 123),(R (R u115 (R Z2660 u113 113) 115) u123 123)⟩⟩,⟨⟨Z243,Z3757,Z243,Z243⟩,⟨Z1101,(R (R Z4908 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u117 Z1909 117),(R Z6040 u77 77),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2789 117),(R Z7294 u77 77),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z440,(R Z4042 u78 78),Z440,Z440⟩,⟨(R Z1230 u96 96),(R (R Z5123 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 Z2061 112),Z6740,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7484 u46 46),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z669,Z4380,Z669,Z669⟩,⟨(R (R Z1415 u27 27) u32 32),Z5355,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2310,(R Z6922 u77 77),Z2310,Z2310⟩,⟨(R u128 (R u112 Z3298 112) 128),(R Z7834 u111 111),(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u115 (R u91 Z952 91) 115),(R Z4796 u78 78),(R u115 (R u91 Z952 91) 115),(R u115 (R u91 Z952 91) 115)⟩,⟨(R Z1762 u106 106),(R (R Z5631 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u115 Z2694 115),(R Z7164 u111 111),(R u115 Z2694 115),(R u115 Z2694 115)⟩⟩,⟨⟨Z303,Z3826,Z303,Z303⟩,⟨Z1121,(R (R Z4980 u32 32) u96 96),Z1121,Z1121⟩,⟨Z1961,(R Z6224 u111 111),Z1961,Z1961⟩,⟨(R u117 Z2846 117),(R Z7343 u77 77),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z523,Z4090,Z523,Z523⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5222 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2121 121),(R Z6773 u77 77),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3062,Z7643,Z3062,Z3062⟩⟩,⟨⟨Z716,(R (R Z4440 u32 32) u96 96),Z716,Z716⟩,⟨Z1471,Z5414,Z1471,Z1471⟩,⟨(R (R Z2399 u78 78) u106 106),Z7009,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3677,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),(R Z4838 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z5684,Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z7193,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3862,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1157,Z5006,Z1157,Z1157⟩,⟨Z1984,Z6456,Z1984,Z1984⟩,⟨(R u128 Z2899 128),(R (R Z7385 u77 77) u111 111),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4138 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1319,Z5257,Z1319,Z1319⟩,⟨Z2195,(R Z6802 u46 46),Z2195,Z2195⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7723 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4466 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1518,Z5526,Z1518,Z1518⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z7055 u77 77),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,Z4626,Z869,Z869⟩,⟨(R u91 Z1592 91),Z5583,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2601,(R Z7079 u111 111),Z2601,Z2601⟩⟩,⟨⟨(R u1 Z181 1),Z3727,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1067 117),(R Z4877 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),Z5815,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z7260,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z387,(R Z3975 u78 78),Z387,Z387⟩,⟨Z1189,(R (R Z5060 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2033,(R Z6673 u46 46),Z2033,Z2033⟩,⟨(R u121 Z2933 121),Z7451,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z618,Z4290,Z618,Z618⟩,⟨(R u91 Z1373 91),Z5329,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u42 Z2246 42),Z6889,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3203,(R Z7804 u46 46),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,(R Z4749 u78 78),Z908,Z908⟩,⟨(R u65 Z1700 65),(R (R Z5606 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,(R Z7133 u46 46),Z2666,Z2666⟩⟩,⟨⟨Z251,Z3778,Z251,Z251⟩,⟨Z1105,Z4925,Z1105,Z1105⟩,⟨(R u117 Z1917 117),Z6132,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2809 53),(R Z7298 u77 77),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z461,Z4058,Z461,Z461⟩,⟨(R Z1234 u96 96),Z5134,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2067 112),(R Z6745 u111 111),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7512,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4408,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u91 Z1423 91),Z5369,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2320 u46 46),(R Z6930 u77 77),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 (R Z3312 u96 96) 128),(R Z7840 u111 111),(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3620,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,(R Z4822 u78 78),Z970,Z970⟩,⟨Z1787,(R (R Z5642 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u115 Z2700 115),(R Z7176 u77 77),(R u115 Z2700 115),(R u115 Z2700 115)⟩⟩,⟨⟨Z316,Z3832,Z316,Z316⟩,⟨Z1125,(R (R Z4987 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1966,(R (R Z6277 u46 46) u77 77),Z1966,Z1966⟩,⟨Z2865,(R Z7357 u77 77),Z2865,Z2865⟩⟩,⟨⟨Z532,Z4108,Z532,Z532⟩,⟨Z1290,(R (R Z5238 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u121 Z2128 121),(R Z6777 u77 77),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3075 u64 64),Z7647,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z720,(R (R Z4453 u32 32) u96 96),Z720,Z720⟩,⟨Z1495,(R (R Z5509 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2415,(R Z7018 u46 46),Z2415,Z2415⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3690,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),(R Z4845 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z5722,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),(R Z7198 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3873,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1163,Z5011,Z1163,Z1163⟩,⟨Z1998,Z6509,Z1998,Z1998⟩,⟨Z2904,(R (R Z7393 u46 46) u77 77),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z577 68),Z4158,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1328,Z5266,Z1328,Z1328⟩,⟨Z2207,(R Z6825 u46 46),Z2207,Z2207⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7738 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z780 u48 48),Z4491,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1533,Z5534,Z1533,Z1533⟩,⟨(R u112 Z2498 112),(R Z7059 u77 77),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,Z4679,Z882,Z882⟩,⟨(R u91 Z1596 91),(R (R Z5589 u32 32) u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2608 u113 113),(R Z7091 u46 46),(R Z2608 u113 113),(R Z2608 u113 113)⟩⟩,⟨⟨(R u65 Z207 65),Z3733,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1082,(R Z4882 u78 78),Z1082,Z1082⟩,⟨(R u53 Z1877 53),Z5836,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2780 117),(R Z7269 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1206 u32 32),Z5087,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2052 u48 48),(R Z6727 u46 46),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2944 121),(R Z7464 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z654,Z4310,Z654,Z654⟩,⟨(R u91 Z1384 91),(R (R Z5341 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 Z2273 112),(R Z6901 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3233 u64 64),Z7810,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3581,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z917,(R (R (R Z4771 u32 32) u78 78) u96 96),Z917,Z917⟩,⟨(R u42 Z1720 42),(R (R Z5621 u32 32) u96 96),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2680,(R Z7142 u111 111),Z2680,Z2680⟩⟩,⟨⟨(R Z275 u78 78),Z3797,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1113,Z4941,Z1113,Z1113⟩,⟨(R Z1945 u46 46),(R Z6153 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2822 53),(R (R Z7304 u77 77) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4071 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u57 Z1254 57),Z5163,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2076 112),Z6755,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2979 121),Z7568,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z708,(R (R Z4426 u32 32) u96 96),Z708,Z708⟩,⟨(R Z1446 u96 96),Z5386,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z6943 u111 111),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,Z3325⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3644,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1796,(R (R Z5650 u32 32) u96 96),Z1796,Z1796⟩,⟨(R u53 Z2721 53),(R Z7182 u77 77),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z327,Z3839,Z327,Z327⟩,⟨Z1129,Z4991,Z1129,Z1129⟩,⟨Z1971,Z6328,Z1971,Z1971⟩,⟨(R Z2880 u64 64),(R Z7362 u77 77),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z546,Z4112,Z546,Z546⟩,⟨Z1300,(R (R Z5244 u32 32) u96 96),Z1300,Z1300⟩,⟨(R (R u42 Z2157 42) u46 46),Z6783,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u128 Z3090 128),(R Z7663 u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z725,(R (R Z4457 u32 32) u96 96),Z725,Z725⟩,⟨Z1500,(R (R Z5515 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2419,(R (R Z7031 u46 46) u111 111),Z2419,Z2419⟩,Z3384⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3696,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1016 68),(R Z4850 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),Z5729,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),(R Z7212 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3877,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1172,Z5026,Z1172,Z1172⟩,⟨Z2007,Z6552,Z2007,Z2007⟩,⟨(R u57 Z2916 57),Z7424,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4178,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1332,Z5283,Z1332,Z1332⟩,⟨Z2215,(R Z6845 u111 111),Z2215,Z2215⟩,⟨Z3158,(R Z7750 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u112 Z791 112),Z4519,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1548 u96 96),Z5540,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7064 u46 46) u77 77),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4546,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1553,Z5557,Z1553,Z1553⟩,⟨Z2576,Z7070,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z171 68),Z3713,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1053 117),(R Z4858 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),Z5792,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,(R Z7235 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),Z3882,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1178,Z5035,Z1178,Z1178⟩,⟨(R Z2024 u111 111),(R Z6588 u46 46),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2921 57),Z7439,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z595,Z4239,Z595,Z595⟩,⟨Z1337,Z5290,Z1337,Z1337⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6871 u111 111),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R Z3183 u46 46),(R (R Z7763 u46 46) u111 111),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z891,(R (R (R Z4738 u32 32) u78 78) u96 96),Z891,Z891⟩,⟨Z1659,(R (R Z5596 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u115 Z2646 115),Z7118,(R u115 Z2646 115),(R u115 Z2646 115)⟩⟩,⟨⟨Z228,Z3741,Z228,Z228⟩,⟨Z1097,(R Z4901 u78 78),Z1097,Z1097⟩,⟨(R u117 Z1903 117),Z5981,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2786 117),(R (R Z7287 u46 46) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4026 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1221,(R (R Z5118 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2057,Z6736,Z2057,Z2057⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7479 u46 46),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨Z663,Z4374,Z663,Z663⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5349 u32 32) u96 96),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u112 Z2287 112),(R Z6914 u111 111),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7824 u111 111),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨(R u91 Z945 91),(R Z4788 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1744,(R (R Z5628 u32 32) u96 96),Z1744,Z1744⟩,⟨(R Z2691 u51 51),(R Z7159 u46 46),(R Z2691 u51 51),(R Z2691 u51 51)⟩⟩,⟨⟨Z281,Z3808,Z281,Z281⟩,⟨Z1118,Z4976,Z1118,Z1118⟩,⟨Z1954,Z6200,Z1954,Z1954⟩,⟨(R u117 (R u115 Z2843 115) 117),(R Z7337 u77 77),(R u117 (R u115 Z2843 115) 117),(R u117 (R u115 Z2843 115) 117)⟩⟩,⟨⟨(R Z518 u27 27),Z4086,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u121 Z1271 121),Z5192,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6767 u77 77),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z3011 57),(R (R Z7627 u46 46) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z713,(R (R Z4437 u32 32) u96 96),Z713,Z713⟩,⟨Z1459,Z5404,Z1459,Z1459⟩,⟨(R u112 Z2377 112),(R Z6997 u46 46),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3351⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3671,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z989 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u115 Z1805 115),Z5661,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u53 Z2728 53),Z7190,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z333,Z3859,Z333,Z333⟩,⟨Z1153,Z5000,Z1153,Z1153⟩,⟨Z1976,Z6412,Z1976,Z1976⟩,⟨(R u128 Z2896 128),(R (R Z7374 u77 77) u111 111),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4118,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1314,Z5250,Z1314,Z1314⟩,⟨Z2189,(R Z6790 u111 111),Z2189,Z2189⟩,⟨(R u128 Z3097 128),(R Z7708 u46 46),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R Z4463 u32 32) u96 96),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1509,Z5521,Z1509,Z1509⟩,⟨(R u112 Z2491 112),(R Z7049 u46 46),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3489,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),Z4610,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1573,Z5563,Z1573,Z1573⟩,⟨Z2598,Z7076,Z2598,Z2598⟩⟩,⟨⟨Z175,Z3722,Z175,Z175⟩,⟨(R u117 Z1062 117),(R Z4873 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),Z5806,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z7252,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3886,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1182,Z5053,Z1182,Z1182⟩,⟨(R Z2028 u111 111),Z6656,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2928 57),Z7448,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z609,Z4270,Z609,Z609⟩,⟨(R u91 Z1368 91),Z5310,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z6879 u46 46),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u128 Z3198 128),Z7797,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R Z4743 u78 78),Z899,Z899⟩,⟨(R u65 Z1692 65),(R (R Z5602 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u115 (R Z2661 u113 113) 115) u123 123),Z7128,(R (R u115 (R Z2661 u113 113) 115) u123 123),(R (R u115 (R Z2661 u113 113) 115) u123 123)⟩⟩,⟨⟨Z248,Z3763,Z248,Z248⟩,⟨Z1102,Z4918,Z1102,Z1102⟩,⟨(R u117 Z1911 117),Z6068,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2805,(R Z7295 u77 77),Z2805,Z2805⟩⟩,⟨⟨(R u42 Z444 42),(R Z4046 u78 78),(R u42 Z444 42),(R u42 Z444 42)⟩,⟨Z1231,(R (R Z5124 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u112 Z2064 112),Z6742,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2953 57),(R Z7486 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4398,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1418 u27 27),Z5359,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2316 u46 46),(R Z6923 u77 77),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u128 (R u112 Z3302 112) 128),Z7835,(R u128 (R u112 Z3302 112) 128),(R u128 (R u112 Z3302 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3595,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z954 91),(R Z4798 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1763 u106 106),(R (R Z5639 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u115 Z2696 115),(R (R Z7167 u46 46) u111 111),(R u115 Z2696 115),(R u115 Z2696 115)⟩⟩,⟨⟨Z307,Z3827,Z307,Z307⟩,⟨Z1122,(R (R Z4982 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1962,(R Z6236 u77 77),Z1962,Z1962⟩,⟨(R u117 Z2847 117),(R (R Z7349 u46 46) u77 77),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u91 Z525 91),Z4098,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u121 Z1279 121),Z5233,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),(R Z6774 u77 77),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3072,Z7644,Z3072,Z3072⟩⟩,⟨⟨Z717,(R (R Z4445 u32 32) u96 96),Z717,Z717⟩,⟨Z1472,Z5415,Z1472,Z1472⟩,⟨Z2412,Z7010,Z2412,Z2412⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3684,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R Z4840 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),Z5696,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z7194,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3863,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1158,Z5008,Z1158,Z1158⟩,⟨Z1985,Z6476,Z1985,Z1985⟩,⟨(R u128 Z2900 128),(R (R Z7388 u46 46) u77 77),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4140 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1325,Z5259,Z1325,Z1325⟩,⟨Z2196,(R Z6814 u46 46),Z2196,Z2196⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7727 u46 46) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R (R Z4467 u32 32) u96 96),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1519,Z5529,Z1519,Z1519⟩,⟨(R u112 Z2495 112),(R Z7056 u77 77),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z871,Z4634,Z871,Z871⟩,⟨Z1593,Z5585,Z1593,Z1593⟩,⟨Z2602,Z7080,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z186 1),Z3729,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1069 117),(R Z4879 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1865,Z5816,Z1865,Z1865⟩,⟨(R u53 Z2761 53),(R Z7261 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3978 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1192,Z5072,Z1192,Z1192⟩,⟨Z2040,(R (R Z6689 u46 46) u111 111),Z2040,Z2040⟩,⟨(R u121 Z2934 121),Z7456,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z619,Z4298,Z619,Z619⟩,⟨(R u91 Z1375 91),Z5336,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u42 Z2256 42),Z6891,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3209,(R Z7805 u111 111),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3560,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z911,(R Z4750 u78 78),Z911,Z911⟩,⟨(R u65 Z1703 65),(R (R Z5607 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,(R Z7134 u111 111),Z2677,Z2677⟩⟩,⟨⟨Z254,Z3780,Z254,Z254⟩,⟨Z1107,Z4928,Z1107,Z1107⟩,⟨Z1919,Z6133,Z1919,Z1919⟩,⟨(R u53 Z2810 53),(R Z7301 u77 77),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4066,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1235,Z5136,Z1235,Z1235⟩,⟨(R u112 Z2070 112),Z6746,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2974 121),(R Z7518 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z705,Z4418,Z705,Z705⟩,⟨(R u91 Z1424 91),Z5372,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2321,Z6936,Z2321,Z2321⟩,⟨Z3317,(R (R Z7843 u46 46) u111 111),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3621,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),(R Z4823 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1788 u51 51),(R (R Z5647 u32 32) u96 96),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u115 Z2701 115),(R Z7178 u77 77),(R u115 Z2701 115),(R u115 Z2701 115)⟩⟩,⟨⟨Z317,Z3833,Z317,Z317⟩,⟨Z1126,(R (R Z4988 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1968,(R (R Z6280 u46 46) u77 77),Z1968,Z1968⟩,⟨Z2869,(R (R Z7358 u46 46) u77 77),Z2869,Z2869⟩⟩,⟨⟨(R u91 Z535 91),Z4109,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1291,(R (R Z5239 u32 32) u96 96),Z1291,Z1291⟩,⟨(R Z2131 u106 106),Z6780,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3076,(R Z7648 u46 46),Z3076,Z3076⟩⟩,⟨⟨Z721,(R (R Z4454 u32 32) u96 96),Z721,Z721⟩,⟨(R Z1496 u77 77),(R (R Z5510 u32 32) u96 96),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2416,(R Z7023 u46 46),Z2416,Z2416⟩,Z3376⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3691,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),(R Z4846 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),Z5723,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R Z7199 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3874,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1164,Z5021,Z1164,Z1164⟩,⟨Z2000,(R Z6520 u46 46),Z2000,Z2000⟩,⟨(R u128 Z2905 128),(R (R Z7395 u77 77) u111 111),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4166,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1329,Z5267,Z1329,Z1329⟩,⟨Z2210,(R Z6826 u111 111),Z2210,Z2210⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7744 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z781 u32 32) u48 48),Z4499,(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1535,Z5536,Z1535,Z1535⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z7060 u77 77),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z885,Z4682,Z885,Z885⟩,⟨(R u91 Z1597 91),(R (R Z5590 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2609 u113 113),(R Z7103 u46 46),(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨(R u65 Z208 65),Z3735,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1087,(R Z4891 u78 78),Z1087,Z1087⟩,⟨(R u53 Z1879 53),Z5837,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2782 117),(R Z7275 u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1208 u32 32),(R (R Z5102 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2053,(R Z6732 u77 77),Z2053,Z2053⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u123 123),(R Z7465 u111 111),(R (R u121 (R Z2945 u113 113) 121) u123 123),(R (R u121 (R Z2945 u113 113) 121) u123 123)⟩⟩,⟨⟨Z655,Z4311,Z655,Z655⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5343 u32 32) u96 96),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u112 Z2274 112),Z6902,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3234 u64 64),(R (R Z7812 u46 46) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3582,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z938 u27 27),(R Z4775 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u42 Z1723 42),(R (R Z5622 u32 32) u96 96),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2681,(R Z7148 u46 46),Z2681,Z2681⟩⟩,⟨⟨(R Z276 u78 78),Z3799,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1114,Z4948,Z1114,Z1114⟩,⟨Z1947,(R Z6156 u46 46),Z1947,Z1947⟩,⟨(R u117 (R u115 Z2833 115) 117),(R Z7305 u77 77),(R u117 (R u115 Z2833 115) 117),(R u117 (R u115 Z2833 115) 117)⟩⟩,⟨⟨Z493,(R (R Z4072 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1256 u27 27),Z5164,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2079,(R Z6760 u46 46),Z2079,Z2079⟩,⟨(R u121 Z2981 121),(R Z7584 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z709,(R (R Z4427 u32 32) u96 96),Z709,Z709⟩,⟨Z1447,Z5387,Z1447,Z1447⟩,⟨(R (R Z2345 u77 77) u111 111),Z6949,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,Z3331⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3645,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z982 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u115 Z1797 115),(R (R Z5651 u32 32) u96 96),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u53 Z2722 53),(R Z7183 u77 77),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z328,Z3840,Z328,Z328⟩,⟨Z1132,Z4993,Z1132,Z1132⟩,⟨Z1972,(R Z6336 u46 46),Z1972,Z1972⟩,⟨(R Z2881 u64 64),(R Z7365 u77 77),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4113,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1302,(R (R Z5245 u32 32) u96 96),Z1302,Z1302⟩,⟨(R (R u42 Z2159 42) u46 46),Z6785,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u128 Z3091 128),(R Z7674 u46 46),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z736,(R (R Z4458 u32 32) u96 96),Z736,Z736⟩,⟨Z1505,(R (R Z5517 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2420,Z7038,Z2420,Z2420⟩,Z3385⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3707,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1023,(R Z4851 u78 78),Z1023,Z1023⟩,⟨(R u4 Z1837 4),Z5730,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R Z7223 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3878,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1174,Z5027,Z1174,Z1174⟩,⟨Z2010,(R Z6556 u46 46),Z2010,Z2010⟩,⟨(R u57 Z2917 57),Z7428,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4182,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1333,Z5284,Z1333,Z1333⟩,⟨Z2217,(R Z6859 u46 46),Z2217,Z2217⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7751 u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u112 Z793 112),Z4520,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5541,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7065 u77 77) u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3452⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34144 ok34144)
