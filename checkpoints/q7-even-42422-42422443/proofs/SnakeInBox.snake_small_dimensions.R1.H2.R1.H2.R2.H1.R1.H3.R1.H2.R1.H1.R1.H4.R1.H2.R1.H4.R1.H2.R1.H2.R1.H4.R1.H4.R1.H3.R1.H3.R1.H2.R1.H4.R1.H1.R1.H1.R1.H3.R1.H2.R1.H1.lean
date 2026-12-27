import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s39080 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 25502253116) (lf 104463939911706) (lf 90117)) (node (lf 55528894308389) (lf 14630821978) (lf 55528894308389) (lf 55528894308389)) (node (lf 12752191664) (lf 8855464075059188760628) (lf 12752191664) (lf 12752191664)) (node (lf 17114603743) (lf 118753900298272) (lf 17114603743) (lf 17114603743))) (node (node (lf 1384581) (lf 3326245) (lf 990895283120865316) (lf 1384581)) (node (lf 11611234467) (lf 139646433132549) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 8265060181606887161914) (lf 15638143177) (lf 15638143177)) (node (lf 135805189808295) (lf 1022435875420307518) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 936845489248256140) (lf 3277145) (lf 990910677626060856) (lf 936845489248256140)) (node (lf 26941189365777) (lf 8043591158634331406380) (lf 26941189365777) (lf 26941189365777)) (node (lf 12396716465226405969936) (lf 1080989262411497556) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1859755) (lf 7231916387398939181068) (lf 1859755) (lf 1859755))) (node (node (lf 1532059) (lf 810742499852582956) (lf 14765654096) (lf 1532059)) (node (lf 1405154423310975000) (lf 125356003328046) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8191327264458147414166) (lf 1044959917515800588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 679987) (lf 7231862348601457147924) (lf 679987) (lf 679987)))) (node (node (node (lf 1204359) (lf 3227907) (lf 882802288551657504) (lf 1204359)) (node (lf 8412526040113556504708) (lf 17046757502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 131953878499386) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 1022431475628900388) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5033385995) (lf 3424565) (lf 127554355527716) (lf 5033385995)) (node (lf 90671650296583557193433100) (lf 1008926172224684122) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388921869) (lf 8412697184591615311930) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738601) (lf 15235334214) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161240211) (lf 3457381) (lf 7969930291925018607676) (lf 14161240211)) (node (lf 11879686313) (lf 139649520484396) (lf 11879686313) (lf 11879686313)) (node (lf 132505178579089) (lf 9371972927815693402198) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177957) (lf 118756651761676) (lf 16175177957) (lf 16175177957))) (node (node (lf 12684796045) (lf 1144008872412823596) (lf 12684796045) (lf 12684796045)) (node (lf 34638576115739) (lf 9150548926545760272430) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769417) (lf 1022418280415428628) (lf 66526963769417) (lf 66526963769417)) (node (lf 1728691) (lf 107762072190996) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1220741) (lf 3326221) (lf 936853181466918944) (lf 1220741)) (node (lf 1035923583015338118) (lf 1144016568994218042) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736542807803314182) (lf 15435874388) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 843875) (lf 15235072038) (lf 843875) (lf 843875))) (node (node (lf 13758472331) (lf 3309887) (lf 14765309990) (lf 13758472331)) (node (lf 130304812884109) (lf 1144037459580928096) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 8043744298613848326220) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388457) (lf 1802339) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1252047977019793414) (lf 3482023) (lf 7969930293024530235454) (lf 1252047977019793414)) (node (lf 837768498751226002) (lf 1080958476085788716) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 981902380672499858) (lf 8486529217773582450784) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194287) (lf 7674638246268285353998) (lf 16175194287) (lf 16175194287))) (node (node (lf 14966513807) (lf 1026916381612605486) (lf 14966513807) (lf 14966513807)) (node (lf 4094124077) (lf 119858847760436) (lf 4094124077) (lf 4094124077)) (node (lf 9150593986187843141784) (lf 1022418280549646358) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114783975) (lf 7305658333195195957270) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 598023) (lf 3293463) (lf 122060555403296) (lf 598023)) (node (lf 11879653541) (lf 1144026463994478599) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 139652607492186) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041039229124) (lf 1022439173552586808) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1140973581) (lf 3490125) (lf 114361021104176) (lf 1140973581)) (node (lf 91277957943850287122169894) (lf 1144040757645852677) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040730767) (lf 9150666036628746534988) (lf 16040730767) (lf 16040730767)) (node (lf 909387) (lf 990873291277369356) (lf 909387) (lf 909387))) (node (node (lf 10268893333) (lf 3416479) (lf 990910678431367236) (lf 10268893333)) (node (lf 103916265447589) (lf 9150593961442522431532) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151174) (lf 1022399588180606988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507191877809) (lf 118756785979406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2885984291) (lf 1144013270325116980) (lf 2885984291) (lf 2885984291)) (node (lf 174830805049390) (lf 9371864822732938641460) (lf 174830805049390) (lf 174830805049390)) (node (lf 9224371956382669815962) (lf 1022431474957811738) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 990910675344359446) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 155655) (lf 1720444884563640414) (lf 990910675612794906) (lf 155655)) (node (lf 88255274414891845003001860) (lf 15033171975) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97322144410151951708749891) (lf 9150620987438333214772) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699612375) (lf 127558583386144) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1646737) (lf 3309863) (lf 104464611000356) (lf 1646737)) (node (lf 12550791339) (lf 981902375437156438) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 963872580610719802) (lf 6107521091) (lf 6107521091)) (node (lf 9076843046387410583718) (lf 16845881406) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3422724115) (lf 3440987) (lf 14765457464) (lf 3422724115)) (node (lf 62125695672361) (lf 8855247897879028072492) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101206733) (lf 1117019159478976596) (lf 15101206733) (lf 15101206733)) (node (lf 9224444023323630321834) (lf 96766418878476) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14698373275) (lf 837764092583575557) (lf 14765719640) (lf 14698373275)) (node (lf 11511308765289616048152) (lf 139649654702126) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798001593970114710) (lf 1022408384407977998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007267) (lf 990888684977258516) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335435) (lf 3383707) (lf 11811553312) (lf 1335435)) (node (lf 10846892702916925472774) (lf 102263507550266) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97926681115941660810297348) (lf 117661435084876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401054597152) (lf 1044959919126413348) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 13624254603) (lf 3211577) (lf 990893084231794726) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 1035947767908483079) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12248998395249496195084) (lf 8412724206189379584058) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 108807751456828358694338600) (lf 1022439175163199568) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46732801155093) (lf 3211625) (lf 114361826410556) (lf 46732801155093)) (node (lf 132503030833297) (lf 8264979109117012951084) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 9372062999808240975958) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 81373390077966) (lf 15906676909) (lf 15906676909))) (node (node (lf 103364428988556) (lf 11678048302) (lf 103364428988556) (lf 103364428988556)) (node (lf 11584825526706189451290) (lf 9150566940944269787182) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 103972048137830297449857048) (lf 1022425976996937748) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16443547829) (lf 1044956069761974292) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 122887) (lf 3260687) (lf 12751192096) (lf 122887)) (node (lf 3825541159) (lf 963882479503720524) (lf 3825541159) (lf 3825541159)) (node (lf 14430052551) (lf 119861129461846) (lf 14430052551) (lf 14430052551)) (node (lf 1892579) (lf 1022424879364341808) (lf 1892579) (lf 1892579))) (node (node (lf 7527046280383705464964) (lf 3195205) (lf 101166881374256) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 1080989262411497477) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 8855419052257054507084) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803241) (lf 15235530846) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 963853893275631750) (lf 3473779) (lf 990910678028714046) (lf 963853893275631750)) (node (lf 33538930286629) (lf 8265105209906579554348) (lf 33538930286629) (lf 33538930286629)) (node (lf 1531272257522515988) (lf 9150621011627589025888) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2089199) (lf 101164599672846) (lf 2089199) (lf 2089199))) (node (node (lf 122056126677134) (lf 1144009971790233646) (lf 122056126677134) (lf 122056126677134)) (node (lf 12685107373) (lf 131953475846196) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 124809334931478) (lf 52232909840411) (lf 52232909840411)) (node (lf 2039929) (lf 990893083158052886) (lf 2039929) (lf 2039929)))) (node (node (node (lf 598033) (lf 3178785) (lf 15570108448) (lf 598033)) (node (lf 15637815465) (lf 119855693643860) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 136354475212896) (lf 5973352521) (lf 5973352521)) (node (lf 9003074083391570215076) (lf 882808887701962812) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731789) (lf 3260753) (lf 122057602613296) (lf 2214731789)) (node (lf 97318524510351) (lf 1144046255204073479) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040648847) (lf 1026938369496236116) (lf 16040648847) (lf 16040648847)) (node (lf 614443) (lf 6493947545257412608012) (lf 614443) (lf 614443))) (node (node (lf 14563877013) (lf 3539325) (lf 14765555780) (lf 14563877013)) (node (lf 134702591025317) (lf 9371981911925203976236) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 1022408384273760268) (lf 119311441748167) (lf 119311441748167)) (node (lf 132506789224625) (lf 675621310113693716) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11208532131) (lf 12482723847) (lf 11208532131) (lf 11208532131)) (node (lf 1564847) (lf 1144013269855010868) (lf 1564847) (lf 1564847)) (node (lf 15101305037) (lf 1044959918455324698) (lf 15101305037) (lf 15101305037)) (node (lf 1121531563521933496) (lf 122055857782806) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 548875) (lf 14093884494345342271550) (lf 122056126218266) (lf 548875)) (node (lf 125905692565667) (lf 15436128358) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 9372062981116543303732) (lf 13624729795) (lf 13624729795)) (node (lf 17114587351) (lf 1022408385884373028) (lf 17114587351) (lf 17114587351))) (node (node (lf 7379454317793767374980) (lf 3522861) (lf 114360215797796) (lf 7379454317793767374980)) (node (lf 6862972516324592599178) (lf 1026938371845161046) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698520779) (lf 1144016568389894202) (lf 14698520779) (lf 14698520779)) (node (lf 66527500755045) (lf 1044959921273897028) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10134659219) (lf 3162463) (lf 7969849227131725791292) (lf 10134659219)) (node (lf 11216124826914660876304) (lf 11543412780) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16174948553) (lf 1144050653250650196) (lf 16174948553) (lf 16174948553)) (node (lf 7584194637) (lf 101164465455116) (lf 7584194637) (lf 7584194637))) (node (node (lf 14698111115) (lf 94566926155820) (lf 1044957174105440350) (lf 14698111115)) (node (lf 136901614280873) (lf 9371864819434403758126) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332287348809) (lf 1022435872199081998) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023651) (lf 990893083023835156) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597603) (lf 3260681) (lf 120958627545120) (lf 1597603)) (node (lf 96218610196643) (lf 1008908580172857402) (lf 96218610196643) (lf 96218610196643)) (node (lf 125907840344261) (lf 126457528238156) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961617) (lf 1022418281623388198) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1155085) (lf 3359035) (lf 103365233573926) (lf 1155085)) (node (lf 103915460059277) (lf 1117012563415990362) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301387) (lf 8486529196882861523002) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835916005) (lf 120960775381080) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10182981059645284720644) (lf 3359083) (lf 999920076172542012) (lf 10182981059645284720644)) (node (lf 1466419) (lf 9371783753541599313964) (lf 1466419) (lf 1466419)) (node (lf 5839151171) (lf 9371954915616207143002) (lf 5839151171) (lf 5839151171)) (node (lf 8523751535) (lf 84671925010446) (lf 8523751535) (lf 8523751535))) (node (node (lf 120958896734348) (lf 918829990555516974) (lf 120958896734348) (lf 120958896734348)) (node (lf 9224227824150620029098) (lf 9371972905825460846638) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043081) (lf 1044959918052671508) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147495) (lf 990876590483390486) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1171591) (lf 3227925) (lf 13153894432) (lf 1171591)) (node (lf 7046766629) (lf 1008918475777507404) (lf 7046766629) (lf 7046766629)) (node (lf 15503777987) (lf 131955757547606) (lf 15503777987) (lf 15503777987)) (node (lf 59930430971941) (lf 1044959919931719728) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1215997189231337478) (lf 3162439) (lf 7305793455477668479024) (lf 1215997189231337478)) (node (lf 26941189349415) (lf 1117018059967332359) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 9150593979034708475980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150634525732254580904) (lf 639588115048153100) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3825410071) (lf 3408249) (lf 122058542137406) (lf 3825410071)) (node (lf 11363464596172608782372) (lf 9371909854331165917228) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 48934106587207) (lf 9150621013826612281444) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129856913489) (lf 990896381156114446) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 999903581216882830) (lf 837768495663366196) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 12685058221) (lf 7896044232040197341236) (lf 12685058221) (lf 12685058221)) (node (lf 1558295504352788506) (lf 16845553686) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1693419988264484952) (lf 103364159832086) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 79791760605869320014184452) (lf 3326241) (lf 8560081973902582349860) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 123154362794068) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 136354743648356) (lf 14027399367) (lf 14027399367)) (node (lf 65427989127239) (lf 972880880249536572) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5436088337) (lf 3424597) (lf 8191201146618365050936) (lf 5436088337)) (node (lf 96218744414351) (lf 7895990184446622285868) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978771065159822) (lf 1117012562409111636) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056429) (lf 936825693675978764) (lf 2056429) (lf 2056429))) (node (node (lf 50031738707987) (lf 3441023) (lf 118760544075846) (lf 50031738707987)) (node (lf 9002857885867424759972) (lf 7896017207143898185774) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 1022421578413490188) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919390896) (lf 84672327663636) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013854883) (lf 13691314252) (lf 12013854883) (lf 12013854883)) (node (lf 12819341497) (lf 8265123228703135580212) (lf 12819341497) (lf 12819341497)) (node (lf 69825498701915) (lf 124805575901216) (lf 69825498701915) (lf 69825498701915)) (node (lf 1121530463204868280) (lf 10335027226) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1148555359906676926) (lf 120957285204000) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 16644087928) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 119859250413626) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1022421580024102948) (lf 1843297) (lf 1843297))) (node (node (lf 2885787659) (lf 3244337) (lf 999920074561929252) (lf 2885787659)) (node (lf 33538393350181) (lf 1117010364392734806) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663115) (lf 8855401027962940342330) (lf 1663115) (lf 1663115)) (node (lf 66528037642341) (lf 1022435875957178438) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403111059) (lf 3490145) (lf 7674728343549600366652) (lf 10403111059)) (node (lf 132503030849705) (lf 125355869110316) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709085556937) (lf 9371927891819419615318) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315693613) (lf 990899679556829196) (lf 7315693613) (lf 7315693613))) (node (node (lf 14832328853) (lf 1080958477629521964) (lf 14832328853) (lf 14832328853)) (node (lf 1531963) (lf 1144009971320127534) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 124804502126612) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056403) (lf 103364025614356) (lf 2056403) (lf 2056403)))) (node (node (node (lf 172037) (lf 3195149) (lf 972880879511109664) (lf 172037)) (node (lf 783718705347707014) (lf 1080966174210916410) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1026932878448541828) (lf 14362001492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709958062288) (lf 1022435873809694758) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 81000834017446539126980612) (lf 3506491) (lf 114360350015526) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 1026943869403299936) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 9372062984415078187066) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835915977) (lf 15235481688) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 810731505810817156) (lf 3375473) (lf 990899682912272446) (lf 810731505810817156)) (node (lf 12148170915) (lf 8855355984270085161004) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 8855473103149164445786) (lf 14430134467) (lf 14430134467)) (node (lf 8523735087) (lf 9529720846) (lf 8523735087) (lf 8523735087))) (node (node (lf 12819062927) (lf 963865983540641799) (lf 12819062927) (lf 12819062927)) (node (lf 9224227823600260169882) (lf 102266661453876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454570696) (lf 124804636344342) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986798679) (lf 972859988789952534) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 57349) (lf 3162391) (lf 120960238354464) (lf 57349)) (node (lf 11342766245) (lf 1080976069681348684) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 125358956118106) (lf 1646665) (lf 1646665)) (node (lf 13134568224772871192612) (lf 1022424879901212728) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 11745222795) (lf 3293511) (lf 107763951239216) (lf 11745222795)) (node (lf 25841409253391) (lf 1144039658738401380) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730823) (lf 9150611993433217990732) (lf 16040730823) (lf 16040730823)) (node (lf 893027) (lf 666609712812425228) (lf 893027) (lf 893027))) (node (node (lf 5972893717) (lf 3187075) (lf 108864805060676) (lf 5972893717)) (node (lf 101716973740197) (lf 9150566939844758159404) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 9372026979807314968678) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510795824) (lf 108861181181966) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 158336117121040) (lf 1026919677798285319) (lf 158336117121040) (lf 158336117121040)) (node (lf 1564735) (lf 8855274923874838855732) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 1022413882771505178) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456473) (lf 107762206408726) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1384583) (lf 3195173) (lf 8560118002699601379364) (lf 1384583)) (node (lf 3154468875) (lf 126452897726548) (lf 3154468875) (lf 3154468875)) (node (lf 14564270277) (lf 139653412798566) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798918) (lf 1044959920737026108) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14026940559) (lf 3490135) (lf 990899682509619256) (lf 14026940559)) (node (lf 8781505959783715651726) (lf 9371729710346070769708) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 1080987063388209236) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056431) (lf 7674584201973245181964) (lf 2056431) (lf 2056431))) (node (node (lf 1270064576834265106) (lf 1105925) (lf 127556637229126) (lf 1270064576834265106)) (node (lf 9002857885867424645268) (lf 11677630510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 972854491970469900) (lf 118211661586583) (lf 118211661586583)) (node (lf 974931) (lf 846758097832902676) (lf 974931) (lf 974931))) (node (node (lf 29140078338083) (lf 14362386518) (lf 29140078338083) (lf 29140078338083)) (node (lf 104466222612656) (lf 8412724202890844700724) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101321435) (lf 124807186710560) (lf 15101321435) (lf 15101321435)) (node (lf 3113068) (lf 101165404979226) (lf 3113068) (lf 3113068)))))) (node (node (node (node (node (lf 155653) (lf 2089087) (lf 990900780007997466) (lf 155653)) (node (lf 55528894341157) (lf 14630469639) (lf 55528894341157) (lf 55528894341157)) (node (lf 12617973936) (lf 9150611980239078457396) (lf 12617973936) (lf 12617973936)) (node (lf 1843423) (lf 124809065988128) (lf 1843423) (lf 1843423))) (node (node (lf 1646725) (lf 3162407) (lf 8191201135623248773156) (lf 1646725)) (node (lf 12550774955) (lf 139646903238740) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769540) (lf 8412634134196832010298) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266394310) (lf 1044959920871243838) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1204243) (lf 3342681) (lf 118759604551736) (lf 1204243)) (node (lf 62125695688749) (lf 8264952087519248678956) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473473078722576) (lf 1117018059967332436) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056395) (lf 7305703363693911605260) (lf 2056395) (lf 2056395))) (node (node (lf 1794203) (lf 11543085061) (lf 122059750096976) (lf 1794203)) (node (lf 1405189058262892568) (lf 126455514972206) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 9076798002144061571222) (lf 15234859020) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1666396739890462770) (lf 7674584206371291693076) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1335431) (lf 3260675) (lf 891809487940616224) (lf 1335431)) (node (lf 8412526040113757855876) (lf 918836587491065914) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042086981) (lf 136351925076026) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315920) (lf 1022435873675477028) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9597722763) (lf 3473717) (lf 6789194543922755797030) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 1008926172358901850) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 42336231399437) (lf 8855419042361449857082) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642313) (lf 16845946950) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7748434236364146507923) (lf 3506533) (lf 990906279847919676) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 837764094328520748) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353737) (lf 9150621006130030886998) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177933) (lf 14765096972) (lf 16175177933) (lf 16175177933))) (node (node (lf 14832279693) (lf 810743599364210734) (lf 14832279693) (lf 14832279693)) (node (lf 34638576050203) (lf 9371909855430677545006) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769369) (lf 1022420479438716948) (lf 66526963769369) (lf 66526963769369)) (node (lf 9224480056518695862450) (lf 108861583835156) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1351813) (lf 3162383) (lf 972881979022753824) (lf 1351813)) (node (lf 1384489) (lf 112159112200268) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 16107044948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811075) (lf 16845684774) (lf 811075) (lf 811075))) (node (node (lf 11611021453) (lf 3350935) (lf 122056931524646) (lf 11611021453)) (node (lf 6936768500368374268044) (lf 1144037459715145824) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 8265105227498765598796) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899593) (lf 1859804) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268893331) (lf 3359091) (lf 990906279982137406) (lf 10268893331)) (node (lf 1482805) (lf 1116987273641623596) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 8855464099248444571744) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114718439) (lf 990888684574605326) (lf 17114718439) (lf 17114718439))) (node (node (lf 14966841495) (lf 1080959577141149742) (lf 14966841495) (lf 14966841495)) (node (lf 4094074925) (lf 123157382692916) (lf 4094074925) (lf 4094074925)) (node (lf 1117015867454455960) (lf 1022425977131155478) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114783959) (lf 91269531746326) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 204805) (lf 3326231) (lf 127558113624096) (lf 204805)) (node (lf 12416524453) (lf 1144026464598868044) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 125359358771296) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229092) (lf 1044959920468590648) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214731791) (lf 3178833) (lf 990910677089189936) (lf 2214731791)) (node (lf 91277957943850287122169870) (lf 1144040757645852679) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966939847) (lf 9372062994310682837068) (lf 14966939847) (lf 14966939847)) (node (lf 909355) (lf 81373255860236) (lf 909355) (lf 909355))) (node (node (lf 12416393367) (lf 3441021) (lf 8191327254005001420868) (lf 12416393367)) (node (lf 103916265447573) (lf 9371954890327439704108) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151126) (lf 1022401787203895308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856721) (lf 14765113358) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2886000675) (lf 1144013269854748679) (lf 2886000675) (lf 2886000675)) (node (lf 12819325103) (lf 963869282075836468) (lf 12819325103) (lf 12819325103)) (node (lf 123709890977997) (lf 1022435873004388378) (lf 123709890977997) (lf 123709890977997)) (node (lf 136905641107641) (lf 118757322850326) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 548871) (lf 1720444884563640382) (lf 118757591285786) (lf 548871)) (node (lf 88255274414894044227608580) (lf 15033491552) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13356277955) (lf 9371981916323250487348) (lf 13356277955) (lf 13356277955)) (node (lf 14967070935) (lf 811040) (lf 14967070935) (lf 14967070935))) (node (node (lf 1384601) (lf 3375405) (lf 990899681167441956) (lf 1384601)) (node (lf 11745452171) (lf 981902375571374166) (lf 11745452171) (lf 11745452171)) (node (lf 6107521035) (lf 1008908577555513402) (lf 6107521035) (lf 6107521035)) (node (lf 9076870067985174806694) (lf 1022425980218163268) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570207763) (lf 3473755) (lf 122058139484216) (lf 5570207763)) (node (lf 62125695672337) (lf 9371756731943835041836) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948557) (lf 1144040757645852756) (lf 16174948557) (lf 16174948557)) (node (lf 1941613) (lf 6936804511016068513804) (lf 1941613) (lf 1941613))) (node (node (lf 12550627475) (lf 837764097616855084) (lf 8560289168072744091736) (lf 12550627475)) (node (lf 12416622761) (lf 7896044228741662457902) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 1022413881966198798) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 96766955749396) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597579) (lf 3178761) (lf 846777889042399264) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 102263641767994) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342723) (lf 119860458373196) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025212121) (lf 15235055652) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 10403045515) (lf 3227961) (lf 8560118003799113007142) (lf 10403045515)) (node (lf 97318390292645) (lf 1035947770123173978) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386380) (lf 8855446063959214129210) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 108807751488355205487591464) (lf 1044959922079203408) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10182836929063844724740) (lf 3228009) (lf 990910677894496316) (lf 10182836929063844724740)) (node (lf 16174686377) (lf 8412553061706957799468) (lf 16174686377) (lf 16174686377)) (node (lf 5839167571) (lf 8412724223781565628506) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 990874390923231246) (lf 15906480301) (lf 15906480301))) (node (node (lf 120956615032972) (lf 837765197128482862) (lf 120956615032972) (lf 120956615032972)) (node (lf 11584834533905444192282) (lf 8855446057362144362542) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709622509769) (lf 1022431474555158548) (lf 123709622509769) (lf 123709622509769)) (node (lf 136355885383860) (lf 14765162516) (lf 136355885383860) (lf 136355885383860)))) (node (node (node (lf 188423) (lf 3326223) (lf 891820483057057824) (lf 188423)) (node (lf 7046766631) (lf 981896877879017548) (lf 7046766631) (lf 7046766631)) (node (lf 15503794375) (lf 123159664394326) (lf 15503794375) (lf 15503794375)) (node (lf 1859779) (lf 1022431476434206768) (lf 1859779) (lf 1859779))) (node (node (lf 1171471) (lf 3227973) (lf 990895283926171696) (lf 1171471)) (node (lf 8707709974640019669132) (lf 1080989262411497479) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 8412724216084984234060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063176) (lf 16846143582) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1253401) (lf 3539315) (lf 8191327250706466537534) (lf 1253401)) (node (lf 33538930286613) (lf 8412679162496524402732) (lf 33538930286613) (lf 33538930286613)) (node (lf 1531270608053633044) (lf 9371981940512506298464) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114718383) (lf 7231970431693979353102) (lf 17114718383) (lf 17114718383))) (node (node (lf 122058542629014) (lf 1144009971924451374) (lf 122058542629014) (lf 122058542629014)) (node (lf 1548475) (lf 136351522422836) (lf 1548475) (lf 1548475)) (node (lf 1558297154224275530) (lf 1022439171270885398) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 66528440295513) (lf 101165136543766) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 335897) (lf 3211553) (lf 91270471270436) (lf 335897)) (node (lf 15637881001) (lf 119855827861588) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 139653010145376) (lf 7047094345) (lf 7047094345)) (node (lf 1892455) (lf 1022424880169648188) (lf 1892455) (lf 1892455))) (node (node (lf 3288473613) (lf 3293521) (lf 127555160834096) (lf 3288473613)) (node (lf 105015240155303) (lf 1144046255808168048) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065159878) (lf 1117010363385823316) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13355938164704931299370) (lf 84671790792716) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 14564139161) (lf 3359103) (lf 122058944790596) (lf 14564139161)) (node (lf 134702591025301) (lf 9372026947921477763116) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1022413881831981068) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587536) (lf 6789077440436839301140) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11476967587) (lf 13690830853) (lf 11476967587) (lf 11476967587)) (node (lf 17114325167) (lf 8043744285419708792884) (lf 17114325167) (lf 17114325167)) (node (lf 123160135155916) (lf 10335576090) (lf 123160135155916) (lf 123160135155916)) (node (lf 1121531563521802424) (lf 127553416003606) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 286739) (lf 1148555360443678942) (lf 127553684439066) (lf 286739)) (node (lf 125906229436579) (lf 15436144742) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 112162668904506) (lf 14161600707) (lf 14161600707)) (node (lf 1827031) (lf 1022413883442593828) (lf 1827031) (lf 1827031))) (node (node (lf 1138699) (lf 3359023) (lf 990910676283883556) (lf 1138699)) (node (lf 1417261) (lf 1035945571099918422) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 8043744288718243676218) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642343) (lf 15235317828) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403094675) (lf 3318163) (lf 990896384243122236) (lf 10403094675)) (node (lf 11879702701) (lf 117659287601196) (lf 11879702701) (lf 11879702701)) (node (lf 16175079633) (lf 8265123247394833252438) (lf 16175079633) (lf 16175079633)) (node (lf 7584194605) (lf 103363488743436) (lf 7584194605) (lf 7584194605))) (node (node (lf 14698373275) (lf 981879285692973100) (lf 14899970142) (lf 14698373275)) (node (lf 16711622825) (lf 981880382318870574) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769431) (lf 15234875406) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023635) (lf 101165002326036) (lf 2023635) (lf 2023635)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 12348489760) (lf 7158066364012550996100)) (node (lf 127004935774371) (lf 1026922978548154426) (lf 127004935774371) (lf 127004935774371)) (node (lf 918844288368394372) (lf 131955086458956) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714764496) (lf 1022420480646676518) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42334217707533) (lf 3391803) (lf 104464745218086) (lf 42334217707533)) (node (lf 103915728511141) (lf 1144034161046044762) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 8855464078357723643962) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803303) (lf 124809335472216) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10268876947) (lf 3391851) (lf 14765490236) (lf 10268876947)) (node (lf 3959857203) (lf 7896125292435443646508) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 8486529214475047567450) (lf 6107586627) (lf 6107586627)) (node (lf 7584210991) (lf 792711602964267022) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403111055) (lf 95666437783598) (lf 10403111055) (lf 10403111055)) (node (lf 9224227824150620029082) (lf 8855473078959908634670) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136903762043033) (lf 15234924564) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147479) (lf 84672461881366) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1237127) (lf 3277077) (lf 120959567183904) (lf 1237127)) (node (lf 3825606697) (lf 1026932874152804428) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 136353804124246) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139018789) (lf 15235153968) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11745239183) (lf 3211591) (lf 7969876242132420296752) (lf 11745239183)) (node (lf 34637904994343) (lf 1117018060974129252) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966989003) (lf 9371954907919625748556) (lf 14966989003) (lf 14966989003)) (node (lf 9150666052579047833768) (lf 6493893502061884063756) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5972893719) (lf 3424633) (lf 127556100358206) (lf 5972893719)) (node (lf 11363464596172608782356) (lf 8265123224305089069100) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 52232775721031) (lf 9371981942711529554020) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129454063665) (lf 104463134605326) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 158331889188880) (lf 918833288956182580) (lf 158331889188880) (lf 158331889188880)) (node (lf 1548469) (lf 8043618184630142189620) (lf 1548469) (lf 1548469)) (node (lf 12765570287405265141786) (lf 124804904779802) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1693419988264484920) (lf 990896381692985366) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 1106053) (lf 3359011) (lf 96768029491236) (lf 1106053)) (node (lf 3959791659) (lf 125353251864660) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 139653278580836) (lf 14564270279) (lf 14564270279)) (node (lf 65427989127207) (lf 1022435875286089788) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 5436219409) (lf 3473749) (lf 103366441533496) (lf 5436219409)) (node (lf 7010555477762724118670) (lf 8043564137036567134252) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065127054) (lf 1144034160575987796) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1941707) (lf 120955674558476) (lf 1941707) (lf 1941707))) (node (node (lf 50031738707979) (lf 3473791) (lf 999920076843630662) (lf 50031738707979)) (node (lf 9002857885867424759956) (lf 9371756733043346669614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 1130511268005314572) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367650955440) (lf 738671705165398036) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013887651) (lf 1089620) (lf 12013887651) (lf 12013887651)) (node (lf 12819341489) (lf 8855419039062914973748) (lf 12819341489) (lf 12819341489)) (node (lf 69825498701911) (lf 124805710135328) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089211) (lf 90170288537626) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138821) (lf 9408965512754617893054) (lf 11006148640) (lf 1138821)) (node (lf 6641602578041397330052) (lf 17046683653) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55530505150531) (lf 123157785346106) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690018385) (lf 1022424878559035428) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5033271307) (lf 3260721) (lf 1044956070835716132) (lf 5033271307)) (node (lf 26941055082509) (lf 1144031961552699397) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 9150548933142830039098) (lf 14698504387) (lf 14698504387)) (node (lf 62129454227529) (lf 124809335324742) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12013723795) (lf 3514795) (lf 990899682778054716) (lf 12013723795)) (node (lf 11879702673) (lf 126455380754476) (lf 11879702673) (lf 11879702673)) (node (lf 132505178579145) (lf 8412724221582542372950) (lf 132505178579145) (lf 132505178579145)) (node (lf 893005) (lf 107761535320076) (lf 893005) (lf 893005))) (node (node (lf 12684845197) (lf 1144008871808172037) (lf 12684845197) (lf 12684845197)) (node (lf 34638710399027) (lf 8043744282121173909550) (lf 34638710399027) (lf 34638710399027)) (node (lf 53332287332377) (lf 1022407285298987028) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056371) (lf 990896381558767636) (lf 2056371) (lf 2056371)))) (node (node (node (lf 303109) (lf 3244301) (lf 120958896013344) (lf 303109)) (node (lf 8486285992611741450374) (lf 1116994971229945914) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878649892996) (lf 14630469716) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709823844560) (lf 124809335062566) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 9887797121270128132100) (lf 3522875) (lf 990910676418101286) (lf 9887797121270128132100)) (node (lf 130304007577741) (lf 1080987064931844192) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 1008918473160163404) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915945) (lf 16846094424) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1237015) (lf 3408241) (lf 107764890763326) (lf 1237015)) (node (lf 12148170899) (lf 9371864818334892130348) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 9371981937213971415130) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 7231862345302922264590) (lf 16175194343) (lf 16175194343))) (node (node (lf 14966546575) (lf 963865986829303854) (lf 14966546575) (lf 14966546575)) (node (lf 1548349) (lf 112162266251316) (lf 1548349) (lf 1548349)) (node (lf 1008925627905540248) (lf 1022407285433204758) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114800375) (lf 120956345647126) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 139271) (lf 3211543) (lf 13959299104) (lf 139271)) (node (lf 11879653543) (lf 1117004866834595916) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 126458467762266) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644037) (lf 1022425979412856888) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1171595) (lf 3342663) (lf 8560181059691454447664) (lf 1171595)) (node (lf 34637770711055) (lf 1080990363332509798) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027382927) (lf 8855473095452583051340) (lf 14027382927) (lf 14027382927)) (node (lf 893003) (lf 6051198665889813790732) (lf 893003) (lf 893003))) (node (node (lf 3825475609) (lf 3219847) (lf 7969930296323065118788) (lf 3825475609)) (node (lf 101716973740181) (lf 9371927868729675431980) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641470535) (lf 9372063008604333998182) (lf 52232641470535) (lf 52232641470535)) (node (lf 13577312605488242360368) (lf 990906276760911886) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1297089471455625232) (lf 1026919680147488820) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216705583) (lf 9371783757939645825076) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956933029675162) (lf 1022420479841370138) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456441) (lf 990900779739562006) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1646727) (lf 3227941) (lf 101166076067876) (lf 1646727)) (node (lf 3959775267) (lf 131950455947348) (lf 3959775267) (lf 3959775267)) (node (lf 15638012101) (lf 136355548954736) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798886) (lf 12617277500) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456909) (lf 3178841) (lf 107764488110136) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 98967589650476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 1117015860944044116) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958091) (lf 990882087370522636) (lf 1958091) (lf 1958091))) (node (node (lf 1270064576834265098) (lf 1089543) (lf 8560262142076933308496) (lf 1270064576834265098)) (node (lf 1515577) (lf 117659421818926) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 1022435872064864268) (lf 122609976533143) (lf 122609976533143)) (node (lf 974899) (lf 972858889278324756) (lf 974899) (lf 974899))) (node (node (lf 55528894275619) (lf 14362001415) (lf 55528894275619) (lf 55528894275619)) (node (lf 104466222612656) (lf 8855446060660679245876) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101321435) (lf 124807723647008) (lf 15101321435) (lf 15101321435)) (node (lf 25502253116) (lf 990895282449776666) (lf 25502253116) (lf 25502253116)))))) (node (node (node (node (node (lf 548869) (lf 69826975096895) (lf 108861986488346) (lf 548869)) (node (lf 88253503491431971867082756) (lf 14630838362) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 9371972909123995729972) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 15235514400) (lf 17114603743) (lf 17114603743))) (node (node (lf 1253521) (lf 3227943) (lf 103365099356196) (lf 1253521)) (node (lf 11611234443) (lf 139646433132551) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 8855355991966666555450) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 12751495230) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1543675923) (lf 3359067) (lf 999920075904106552) (lf 1543675923)) (node (lf 62125695688745) (lf 8412526040109193527340) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901350691461164236816) (lf 1144039658134208596) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056363) (lf 7674638245168773726220) (lf 2056363) (lf 2056363))) (node (node (lf 12550627475) (lf 11543814188) (lf 127557308317776) (lf 12550627475)) (node (lf 11511308765289616048152) (lf 131953073193006) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076770979996205891734) (lf 16845471756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023669) (lf 990882087907393556) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1597575) (lf 3416479) (lf 936845484885409824) (lf 1597575)) (node (lf 1368103) (lf 918836587625283642) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 139650460008506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457315872) (lf 124809335046180) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 10403029131) (lf 3522869) (lf 8560081975002093977638) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 1026940570734198874) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 9150566947541339553850) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 1022435876628267088) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1220629) (lf 3359079) (lf 8191291220809935880252) (lf 1220629)) (node (lf 11879686289) (lf 7896044227642150830124) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353681) (lf 9371981935014948159574) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177901) (lf 122055186694156) (lf 16175177901) (lf 16175177901))) (node (node (lf 14832607381) (lf 11678031918) (lf 14832607381) (lf 14832607381)) (node (lf 32439015923739) (lf 8265123225404600696878) (lf 32439015923739) (lf 32439015923739)) (node (lf 103971162662587912732344344) (lf 1022421578950361108) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712114405) (lf 114359142055956) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1613957) (lf 3211535) (lf 120959030247456) (lf 1613957)) (node (lf 2751782949) (lf 112159246417996) (lf 2751782949) (lf 2751782949)) (node (lf 12027736550504451858438) (lf 16643981396) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 811043) (lf 1022418282294476848) (lf 811043) (lf 811043))) (node (node (lf 13758505101) (lf 3547567) (lf 127554489745446) (lf 13758505101)) (node (lf 8707709976289488486564) (lf 1035953267547095140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629901) (lf 8265123241897275113548) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835899561) (lf 2056412) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429659287) (lf 3391859) (lf 8191291221909447508030) (lf 14429659287)) (node (lf 31339638579221) (lf 1144008871808499756) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 9371972933313251541088) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958119) (lf 96766553096206) (lf 1958119) (lf 1958119))) (node (node (lf 14966841487) (lf 1116988374025961518) (lf 14966841487) (lf 14966841487)) (node (lf 1423171021246464044) (lf 125356405981236) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1794139) (lf 1022431474689376278) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 96767089967126) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 204817) (lf 3162395) (lf 1802272) (lf 204817)) (node (lf 15637749925) (lf 117653516222471) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 126458870415456) (lf 5973286981) (lf 5973286981)) (node (lf 8707908163813707907236) (lf 15235219512) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288473615) (lf 3211601) (lf 118759067680816) (lf 3288473615)) (node (lf 91277957943849737030778894) (lf 1144040758250029158) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13624729743) (lf 981902372551442516) (lf 13624729743) (lf 13624729743)) (node (lf 811083) (lf 990874390789013516) (lf 811083) (lf 811083))) (node (node (lf 14563877015) (lf 3473789) (lf 8560262135479863541828) (lf 14563877015)) (node (lf 134702859493557) (lf 8855464070661142249516) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511405016791359471638) (lf 124803965255692) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507057856689) (lf 122055320911886) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3422871587) (lf 1144013270459334708) (lf 3422871587) (lf 3422871587)) (node (lf 1564859) (lf 1008905279020630068) (lf 1564859) (lf 1564859)) (node (lf 15101305051) (lf 124809334964250) (lf 15101305051) (lf 15101305051)) (node (lf 136904835801273) (lf 999920073622405142) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 155659) (lf 1720444884563509310) (lf 999920073890840602) (lf 155659)) (node (lf 99517145063587) (lf 15301910628) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624713411) (lf 9150666023434607001652) (lf 13624713411) (lf 13624713411)) (node (lf 17114587355) (lf 1859616) (lf 17114587355) (lf 17114587355))) (node (node (lf 1646745) (lf 3440941) (lf 107763145932836) (lf 1646745)) (node (lf 12550758563) (lf 1008923973201428566) (lf 12550758563) (lf 12550758563)) (node (lf 1679563) (lf 1080966172667183162) (lf 1679563) (lf 1679563)) (node (lf 1908841) (lf 1022431477776384068) (lf 1908841) (lf 1908841))) (node (node (lf 1812127763) (lf 3490139) (lf 127555697705016) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 102266124582956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432081) (lf 1117024657037197396) (lf 14027432081) (lf 14027432081)) (node (lf 7584194661) (lf 7231952416195958210572) (lf 7584194661) (lf 7584194661))) (node (node (lf 14698111123) (lf 837764092583575559) (lf 122060286967896) (lf 14698111123)) (node (lf 12416622745) (lf 9371783754641110941742) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 1022425976594284558) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007219) (lf 7674674278363839266836) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335443) (lf 3211529) (lf 882806686598234144) (lf 1335443)) (node (lf 10847144904496058220550) (lf 963872583899070522) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125907571876035) (lf 123158993305676) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025212113) (lf 16845668388) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 11476787339) (lf 3277113) (lf 101166210285606) (lf 11476787339)) (node (lf 97318390292621) (lf 1080983766262743130) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124496039062568972) (lf 9150593969139103825978) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 108807751488355205353373736) (lf 15235416144) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10182981044251920580612) (lf 3309929) (lf 8191327249606954909756) (lf 10182981044251920580612)) (node (lf 16174686353) (lf 8855274919476792344620) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 8855446081551400173658) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 82472901722126) (lf 1957999) (lf 1957999))) (node (node (lf 120958896783508) (lf 837765197262700590) (lf 120958896783508) (lf 120958896783508)) (node (lf 103916399648923) (lf 9150593962542034059310) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930391) (lf 1022435872601735188) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023543) (lf 122055723565076) (lf 2023543) (lf 2023543)))) (node (node (node (lf 319495) (lf 3178773) (lf 120959432949792) (lf 319495)) (node (lf 3288670245) (lf 981896878013235276) (lf 3288670245) (lf 3288670245)) (node (lf 127008023060679) (lf 125358687682646) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859747) (lf 1022435874480783408) (lf 1859747) (lf 1859747))) (node (node (lf 1215980696489771014) (lf 3260741) (lf 103365904662576) (lf 1215980696489771014)) (node (lf 8707709976289488437388) (lf 1080989263955099748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 8486511192379956658252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579048063144) (lf 15571116136) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1677910037) (lf 3252619) (lf 118760007204926) (lf 1677910037)) (node (lf 31339638464533) (lf 8855401020266358947884) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531272257522401300) (lf 9372026976508780085344) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1958063) (lf 990895281644470286) (lf 1958063) (lf 1958063))) (node (node (lf 122058542629006) (lf 12080685108) (lf 122058542629006) (lf 122058542629006)) (node (lf 12685107381) (lf 139650057355316) (lf 12685107381) (lf 12685107381)) (node (lf 1558297154224275482) (lf 1044959918186889238) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 66528440295481) (lf 990895282181341206) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 598041) (lf 3244321) (lf 6789194542823244169252) (lf 598041)) (node (lf 8560118009301034123428) (lf 123154228576340) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047159881) (lf 126459138850916) (lf 7047159881) (lf 7047159881)) (node (lf 65428391796839) (lf 1022425979681292348) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 5435957261) (lf 3342673) (lf 7674692312553558081592) (lf 5435957261)) (node (lf 97318524477583) (lf 1144050653854679160) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480043151502) (lf 1144031961552699476) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1958125) (lf 738667307118886924) (lf 1958125) (lf 1958125))) (node (node (lf 972878684850667668) (lf 3383707) (lf 127556503011396) (lf 972878684850667668)) (node (lf 134702322458773) (lf 9372062976718496792620) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 1022418279878557708) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587504) (lf 990874391325884436) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013838499) (lf 13691297868) (lf 12013838499) (lf 12013838499)) (node (lf 2089151) (lf 8265105214304626065460) (lf 2089151) (lf 2089151)) (node (lf 1826911) (lf 15234973722) (lf 1826911) (lf 1826911)) (node (lf 9187586568371679461560) (lf 792718200034033690) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 548883) (lf 1148555360443678910) (lf 828752495148040224) (lf 548883)) (node (lf 99517413531813) (lf 16107217008) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161633475) (lf 12482936890) (lf 14161633475) (lf 14161633475)) (node (lf 17114587351) (lf 1022418281489170468) (lf 17114587351) (lf 17114587351))) (node (node (lf 1006739467) (lf 3457327) (lf 8191327236412815376420) (lf 1006739467)) (node (lf 26941055131661) (lf 1080981567373705302) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663171) (lf 8265105217603160948794) (lf 1663171) (lf 1663171)) (node (lf 62129454243881) (lf 16845930564) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 12013707411) (lf 3375457) (lf 8560145037491505184828) (lf 12013707411)) (node (lf 132503030849709) (lf 119858310889516) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101206673) (lf 8412697199984778100822) (lf 15101206673) (lf 15101206673)) (node (lf 893029) (lf 990896381021896716) (lf 893029) (lf 893029))) (node (node (lf 10403094669) (lf 1026915281966759980) (lf 15571058792) (lf 10403094669)) (node (lf 16711622809) (lf 1080959575597416494) (lf 16711622809) (lf 16711622809)) (node (lf 53332287348761) (lf 16845488142) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023603) (lf 7674692292762348781588) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1089541) (lf 3326217) (lf 855787287454646304) (lf 1089541)) (node (lf 127005338443943) (lf 1026922978682372154) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 136353133035596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709958095064) (lf 1022425978204897318) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9887652990688889487364) (lf 3440955) (lf 107763280150566) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 1144034161180262490) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 9371972912422530613306) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404873) (lf 1022439175700070488) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12147925139) (lf 3457387) (lf 122058407919676) (lf 12147925139)) (node (lf 3959840787) (lf 8265060173910305767468) (lf 3959840787) (lf 3959840787)) (node (lf 6107586579) (lf 8855464095949909688410) (lf 6107586579) (lf 6107586579)) (node (lf 8523735143) (lf 936826793187606542) (lf 8523735143) (lf 8523735143))) (node (node (lf 12819062935) (lf 95666572001326) (lf 12819062935) (lf 12819062935)) (node (lf 9224227824150619963546) (lf 9371981913024715604014) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904298930377) (lf 16845537300) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523800679) (lf 747680004065984534) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1368199) (lf 3293461) (lf 1044943972181000224) (lf 1368199)) (node (lf 7046832169) (lf 1035940073407561804) (lf 7046832169) (lf 7046832169)) (node (lf 15503909063) (lf 139652339056726) (lf 15503909063) (lf 15503909063)) (node (lf 13134568226422340206660) (lf 16845766704) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 1187983) (lf 3227975) (lf 990899681972748336) (lf 1187983)) (node (lf 26941189316623) (lf 1144039658604183652) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027415695) (lf 8486529206778466173004) (lf 14027415695) (lf 14027415695)) (node (lf 9150666052578913616040) (lf 7674485122781442850828) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2214797333) (lf 3449251) (lf 990900782826569796) (lf 2214797333)) (node (lf 11363464594523139899412) (lf 8412697176895033917484) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65427317923927) (lf 9372026978707803340900) (lf 65427317923927) (lf 65427317923927)) (node (lf 13577312605488510992464) (lf 107761669537806) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1297089471455625232) (lf 98961684070407) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1548461) (lf 8264979113515059462196) (lf 1548461) (lf 1548461)) (node (lf 122610379350227) (lf 1022407285701640218) (lf 122610379350227) (lf 122610379350227)) (node (lf 1693419988264353848) (lf 104463671476246) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 1187975) (lf 3457315) (lf 7674674287159932289060) (lf 1187975)) (node (lf 3154468899) (lf 125351037140999) (lf 3154468899) (lf 3154468899)) (node (lf 15638012103) (lf 131956831289446) (lf 15638012103) (lf 15638012103)) (node (lf 57731273252903) (lf 124809335242812) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9731956877) (lf 3490133) (lf 990896383974686776) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 8486285994806401679404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978770662473870) (lf 1026943867054456916) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941675) (lf 9395503116) (lf 1941675) (lf 1941675))) (node (node (lf 1270046982567772170) (lf 3506559) (lf 14765572166) (lf 1270046982567772170)) (node (lf 9002839869819446395028) (lf 102266258800686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1022425976460066828) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085497268139327664) (lf 792714901499150356) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8338730055520019054755) (lf 1106004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819308721) (lf 9150566944242804670516) (lf 12819308721) (lf 12819308721)) (node (lf 69825364451415) (lf 124806381305888) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056411) (lf 91269800181786) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 891803990382395424) (lf 1335429)) (node (lf 8412490009117514285188) (lf 17046741118) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042021443) (lf 125356808634426) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018337) (lf 1130511269615927332) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1812062219) (lf 3309873) (lf 14765293604) (lf 1812062219)) (node (lf 33538393350157) (lf 1144031961552699399) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504331) (lf 9371909862027747311674) (lf 14698504331) (lf 14698504331)) (node (lf 62129454227497) (lf 1022439174492110918) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14161207443) (lf 3375461) (lf 107764756545596) (lf 14161207443)) (node (lf 16174686383) (lf 131952938975276) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353741) (lf 8855446079352376918102) (lf 132506252353741) (lf 132506252353741)) (node (lf 892973) (lf 108861046964236) (lf 892973) (lf 892973))) (node (node (lf 14832328845) (lf 1144008872278605868) (lf 14832328845) (lf 14832328845)) (node (lf 34638710399003) (lf 8265105211006091182126) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426865737) (lf 1022408384810631188) (lf 66526426865737) (lf 66526426865737)) (node (lf 1859795) (lf 104463537258516) (lf 1859795) (lf 1859795)))) (node (node (node (lf 565253) (lf 3260685) (lf 999902477677985824) (lf 565253)) (node (lf 1035920284480454790) (lf 1144016568860000314) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 15033172052) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 1022439172344627238) (lf 1859683) (lf 1859683))) (node (node (lf 9887797121270329483268) (lf 3309885) (lf 118758396592166) (lf 9887797121270329483268)) (node (lf 103915460010125) (lf 1117015861816655968) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960662733) (lf 1117004865827668044) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905372803301) (lf 124809469722718) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1252013892092182534) (lf 3441009) (lf 990900782423916606) (lf 1252013892092182534)) (node (lf 12550824099) (lf 963864884029325356) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 9372026973210245202010) (lf 14698569923) (lf 14698569923)) (node (lf 17114734831) (lf 90169483231246) (lf 17114734831) (lf 17114734831))) (node (node (lf 14966841499) (lf 981880385338818606) (lf 14966841499) (lf 14966841499)) (node (lf 33539064504365) (lf 12080283700) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867454570648) (lf 1022408384944848918) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130791) (lf 10066591766) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 204807) (lf 3227927) (lf 120960775290912) (lf 204807)) (node (lf 12416524455) (lf 1144026463994478597) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 131956025983066) (lf 5436416071) (lf 5436416071)) (node (lf 128108474179749) (lf 1022431476971077688) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1433743) (lf 3440973) (lf 108863462883376) (lf 1433743)) (node (lf 61027123585063) (lf 1080990363466727526) (lf 61027123585063) (lf 61027123585063)) (node (lf 16040845521) (lf 9150621000632472748108) (lf 16040845521) (lf 16040845521)) (node (lf 892971) (lf 6936642381429482881036) (lf 892971) (lf 892971))) (node (node (lf 5972959257) (lf 3375485) (lf 8560226106682844512324) (lf 5972959257)) (node (lf 103915996995733) (lf 8486511174787770613804) (lf 103915996995733) (lf 103915996995733)) (node (lf 65427317907527) (lf 1022395190134030348) (lf 65427317907527) (lf 65427317907527)) (node (lf 13577312604388730732592) (lf 114358739402766) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1297089471455625232) (lf 1116991671687872519) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 174826577149998) (lf 8265060178308352278580) (lf 174826577149998) (lf 174826577149998)) (node (lf 9224371956933029609626) (lf 1022421579353014298) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775325369) (lf 108861718052886) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1187973) (lf 3260709) (lf 7010609514903689986084) (lf 1187973)) (node (lf 3959775243) (lf 136347495596039) (lf 3959775243) (lf 3959775243)) (node (lf 14564335817) (lf 139654083887216) (lf 14564335817) (lf 14564335817)) (node (lf 128108608413863) (lf 15235252284) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940557) (lf 3211609) (lf 108863999754296) (lf 14026940557)) (node (lf 8781505959233624260750) (lf 810742496564248620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 1144037459110920276) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958059) (lf 90169349013516) (lf 1958059) (lf 1958059))) (node (node (lf 1269907) (lf 783720902088310828) (lf 118761215164496) (lf 1269907)) (node (lf 66524279119913) (lf 119858445107246) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116066455) (lf 124809334849548) (lf 135804116066455) (lf 135804116066455)) (node (lf 811091) (lf 120956211429396) (lf 811091) (lf 811091))) (node (node (lf 29140078370853) (lf 14362402902) (lf 29140078370853) (lf 29140078370853)) (node (lf 12752224440) (lf 9371954894725486215220) (lf 12752224440) (lf 12752224440)) (node (lf 15101321431) (lf 124807857881120) (lf 15101321431) (lf 15101321431)) (node (lf 3113020) (lf 103364428267546) (lf 3113020) (lf 3113020)))))) (node (node (node (node (node (lf 90119) (lf 69826438225983) (lf 114359544709146) (lf 90119)) (node (lf 88255274378863047984037892) (lf 15033475168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 8855473082258443518004) (lf 4765294659) (lf 4765294659)) (node (lf 14967070935) (lf 124809468690464) (lf 14967070935) (lf 14967070935))) (node (node (lf 1384593) (lf 3260711) (lf 990896382632509476) (lf 1384593)) (node (lf 11745452195) (lf 139647037456468) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 9371864826031473524794) (lf 6107537483) (lf 6107537483)) (node (lf 8781695141208057757862) (lf 15235268670) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812111379) (lf 3391835) (lf 1044956072177893432) (lf 1812111379)) (node (lf 62125695688721) (lf 8486313016404165951532) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027432137) (lf 1080990361923141716) (lf 14027432137) (lf 14027432137)) (node (lf 1663147) (lf 990888684440387596) (lf 1663147) (lf 1663147))) (node (node (lf 12550627467) (lf 11543085063) (lf 999920078051590232) (lf 12550627467)) (node (lf 1405189058262794264) (lf 136351119769646) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9076798002144061472918) (lf 124804099473422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056437) (lf 90169885884436) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1204363) (lf 3514795) (lf 120958090608672) (lf 1204363)) (node (lf 56628003282983) (lf 102260219002885) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681079912863791333380) (lf 13690896460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457250336) (lf 1022439172210409508) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 11476770955) (lf 3178809) (lf 96768163708966) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 1026940570868416602) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531386436) (lf 9371927876426256826426) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 108807456308923179341512744) (lf 124809335406672) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46732801122323) (lf 3457383) (lf 8560226102284798001212) (lf 46732801122323)) (node (lf 16174686381) (lf 8043618180232095678508) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609772716176) (lf 9372026971011221946454) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 15906676941) (lf 127552744914956) (lf 15906676941) (lf 15906676941))) (node (node (lf 14832607373) (lf 11677319175) (lf 14832607373) (lf 14832607373)) (node (lf 11584834534455804051498) (lf 8855419035764380090414) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 103972048137830297584074776) (lf 1130511268542185492) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712114357) (lf 118757188632596) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1105927) (lf 3244303) (lf 999903577189629984) (lf 1105927)) (node (lf 3288670247) (lf 963882479369502796) (lf 3288670247) (lf 3288670247)) (node (lf 13490512067) (lf 17046683732) (lf 13490512067) (lf 13490512067)) (node (lf 1876195) (lf 1022420481317765168) (lf 1876195) (lf 1876195))) (node (node (lf 13758734477) (lf 3359043) (lf 8560118009296671146032) (lf 13758734477)) (node (lf 8707655931444491223180) (lf 1035953267681312868) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 8412697194487219961932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803273) (lf 1044959923018727518) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14429642899) (lf 3424627) (lf 114361960628286) (lf 14429642899)) (node (lf 33538661834773) (lf 8043744281021662281772) (lf 33538661834773) (lf 33538661834773)) (node (lf 1531272257522516036) (lf 8855473106447699329120) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16040911023) (lf 7231952417295469838350) (lf 16040911023) (lf 16040911023))) (node (node (lf 104463940632718) (lf 1116988374160179246) (lf 104463940632718) (lf 104463940632718)) (node (lf 12685107381) (lf 126455917625396) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 1022435872735952918) (lf 52232909905947) (lf 52232909905947)) (node (lf 1144050661371723990) (lf 7969822184643240591382) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 335889) (lf 3244315) (lf 14898937888) (lf 335889)) (node (lf 12416589993) (lf 117656804573268) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 131956428636256) (lf 7047028805) (lf 7047028805)) (node (lf 9003056068993060733092) (lf 16845832248) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5435957263) (lf 3244369) (lf 14765391920) (lf 5435957263)) (node (lf 97318524510375) (lf 1144046255673950320) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966907023) (lf 1008923970718318676) (lf 14966907023) (lf 14966907023)) (node (lf 811051) (lf 82472767504396) (lf 811051) (lf 811051))) (node (node (lf 12416393365) (lf 3506557) (lf 118760409858116) (lf 12416393365)) (node (lf 101716973625493) (lf 9371972904725949218860) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 1022407284762116108) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507057660081) (lf 127552879132686) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87650737709102135901454371) (lf 12483338298) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17114325179) (lf 1116991671688134708) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 1022439171539320858) (lf 14832853197) (lf 14832853197)) (node (lf 1121531563521933528) (lf 14765178902) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 286731) (lf 1720444884026638398) (lf 14765211674) (lf 286731)) (node (lf 99517413499043) (lf 15301927012) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 9372026952319524274228) (lf 14161584323) (lf 14161584323)) (node (lf 1827035) (lf 2056224) (lf 1827035) (lf 1827035))) (node (node (lf 1646761) (lf 3457325) (lf 108862657576996) (lf 1646761)) (node (lf 12550758539) (lf 1026938369496236039) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 1116994970223018042) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243941) (lf 124809335308356) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3422773267) (lf 3539291) (lf 7674701321951836094524) (lf 3422773267)) (node (lf 11216124826914795094032) (lf 112161729380396) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101206729) (lf 1144046255204073556) (lf 15101206729) (lf 15101206729)) (node (lf 925805) (lf 990893082486964236) (lf 925805) (lf 925805))) (node (node (lf 12550627467) (lf 918828890909671468) (lf 127557845188696) (lf 12550627467)) (node (lf 16711622837) (lf 7896125293534955274286) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882133) (lf 1022431474152505358) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056439) (lf 7969822183543728963604) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3227913) (lf 972878680487821344) (lf 1597587)) (node (lf 10847144907794660253702) (lf 981886982408585274) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 125907840311491) (lf 125358016593996) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025179345) (lf 1022413883576811558) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7453250302387237781643) (lf 3309881) (lf 7010609516003201613862) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 1080983766396960858) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531337228) (lf 9371954898024021098554) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132506789404901) (lf 16846028880) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 83418980840614172431630340) (lf 3342697) (lf 118759872987196) (lf 83418980840614172431630340)) (node (lf 8855234388183685070992) (lf 9150422824656682041388) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107619411) (lf 9150593986731289870426) (lf 6107619411) (lf 6107619411)) (node (lf 7584211047) (lf 990876589946519566) (lf 7584211047) (lf 7584211047))) (node (node (lf 120958896783500) (lf 918829990421299246) (lf 120958896783500) (lf 120958896783500)) (node (lf 105015911276715) (lf 8486529190285791756334) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709622509721) (lf 124809334915092) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523817079) (lf 127553281785876) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 581639) (lf 3195157) (lf 1044942872669356064) (lf 581639)) (node (lf 3825541157) (lf 1008918475643289676) (lf 3825541157) (lf 3825541157)) (node (lf 14430036163) (lf 126458199326806) (lf 14430036163) (lf 14430036163)) (node (lf 1876069) (lf 124809335144496) (lf 1876069) (lf 1876069))) (node (node (lf 9961448974183116652550) (lf 3342661) (lf 104465416306736) (lf 9961448974183116652550)) (node (lf 1433647) (lf 1117018060839911524) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 8855446073854818779212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855486620552901755048) (lf 16846225512) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214797335) (lf 3375481) (lf 14765506622) (lf 2214797335)) (node (lf 33538661720085) (lf 9150548925446248644652) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 9372063005305799114848) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 103363622961166) (lf 1974385) (lf 1974385))) (node (node (lf 122058542596238) (lf 837768490630152197) (lf 122058542596238) (lf 122058542596238)) (node (lf 12685107373) (lf 837768492375031860) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224209946) (lf 15234940950) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 66527500640313) (lf 8191201127926667378710) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 598057) (lf 3277089) (lf 7674638258362913259556) (lf 598057)) (node (lf 1400875) (lf 123151745449991) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 131956697071716) (lf 13490512069) (lf 13490512069)) (node (lf 61029942616103) (lf 1022431477239513148) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288604689) (lf 3375445) (lf 990895284463042616) (lf 3288604689)) (node (lf 105015240155279) (lf 95669054717996) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074081079438) (lf 1008926169741606996) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1941731) (lf 792710503452639244) (lf 1941731) (lf 1941731))) (node (node (lf 1269787) (lf 3408255) (lf 114362497499206) (lf 1269787)) (node (lf 6936804533563976614036) (lf 98967723868206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653084887) (lf 1022420478901846028) (lf 135804653084887) (lf 135804653084887)) (node (lf 8892402629997261095088) (lf 82473304375316) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11476983971) (lf 13690830855) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 9371909858729212428340) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034775) (lf 16845586458) (lf 53332690034775) (lf 53332690034775)) (node (lf 1121531562716496056) (lf 120956614082586) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 548899) (lf 1148555360443547838) (lf 846766893925957664) (lf 548899)) (node (lf 125905692598437) (lf 16107233392) (lf 125905692598437) (lf 125905692598437)) (node (lf 8338874188302428700867) (lf 117660227125306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2089183) (lf 1022420480512458788) (lf 2089183) (lf 2089183))) (node (node (lf 1812045835) (lf 3211569) (lf 118758262374436) (lf 1812045835)) (node (lf 24741897609229) (lf 1117010363385823239) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794251) (lf 8412679170193105797178) (lf 1794251) (lf 1794251)) (node (lf 66527500755017) (lf 1022431477910601798) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161191059) (lf 3408225) (lf 104466221613116) (lf 14161191059)) (node (lf 11879702697) (lf 123156845821996) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 8855419057754612645974) (lf 16174948497) (lf 16174948497)) (node (lf 7315693645) (lf 104463000387596) (lf 7315693645) (lf 7315693645))) (node (node (lf 12684845205) (lf 1026915282100977708) (lf 127558247841886) (lf 12684845205)) (node (lf 1116994424494424216) (lf 1116988373153251374) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332287332425) (lf 1022399588717477908) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056419) (lf 8191201126827155750932) (lf 2056419) (lf 2056419)))) (node (node (node (lf 106501) (lf 3178765) (lf 936852081955274784) (lf 106501)) (node (lf 127005338427555) (lf 1080966174076698682) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026930679425286276) (lf 139651667968076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709958095056) (lf 1022431475763118118) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9887797105876965343236) (lf 3473723) (lf 108862791794726) (lf 9887797105876965343236)) (node (lf 130304007577765) (lf 1026943867054456839) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849485) (lf 9372026955618059157562) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404841) (lf 1044959922616074328) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12147957909) (lf 3285391) (lf 127555966140476) (lf 12147957909)) (node (lf 12550840499) (lf 8412634126500250615852) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 9371972930014716657754) (lf 14698602707) (lf 14698602707)) (node (lf 7449927727) (lf 120955808776206) (lf 7449927727) (lf 7449927727))) (node (node (lf 14966546583) (lf 963865983540641797) (lf 14966546583) (lf 14966546583)) (node (lf 9224218816401005428890) (lf 9372026949020989390894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930329) (lf 1022401787874983958) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523800663) (lf 828744798566613014) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1630343) (lf 3326229) (lf 13288128544) (lf 1630343)) (node (lf 7046897705) (lf 1035940073541779532) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 123159932829786) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134568226422340206628) (lf 1022420481854636088) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 11745239183) (lf 3260743) (lf 8560172052492199690288) (lf 11745239183)) (node (lf 34637904994319) (lf 1144039658134208519) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966988999) (lf 8855464088253328293964) (lf 14966988999) (lf 14966988999)) (node (lf 909421) (lf 78074720927756) (lf 909421) (lf 909421))) (node (node (lf 3825410069) (lf 3473785) (lf 8560181070686570725444) (lf 3825410069)) (node (lf 103916265447603) (lf 8855419034664868462636) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232775720983) (lf 9372063007504822370404) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510992432) (lf 990900779202691086) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 158336117121048) (lf 1026919680013271092) (lf 158336117121048) (lf 158336117121048)) (node (lf 12685058221) (lf 8412553066105004310580) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350171) (lf 1022408385213284378) (lf 122610379350171) (lf 122610379350171)) (node (lf 1693419987324829752) (lf 990899680227917846) (lf 1693419987324829752) (lf 1693419987324829752)))) (node (node (node (lf 1253511) (lf 3178789) (lf 990893084097576996) (lf 1253511)) (node (lf 3959808043) (lf 126452763508820) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 136354877866086) (lf 14027399365) (lf 14027399365)) (node (lf 61029808136231) (lf 1022439173821022268) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879456911) (lf 3424599) (lf 104465953177656) (lf 11879456911)) (node (lf 8781442908838841073806) (lf 9150368781461153497132) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1035951066443415636) (lf 1712209) (lf 1712209)) (node (lf 1958115) (lf 6936714439023520940044) (lf 1958115) (lf 1958115))) (node (node (lf 1270064574753816586) (lf 3539327) (lf 122059079008326) (lf 1270064574753816586)) (node (lf 9002857884217955877012) (lf 112161863598126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 1022431474018287628) (lf 135804250415255) (lf 135804250415255)) (node (lf 974947) (lf 828743699054985236) (lf 974947) (lf 974947))) (node (node (lf 1351717) (lf 14362001413) (lf 1351717) (lf 1351717)) (node (lf 12685090993) (lf 9371927873127721943092) (lf 12685090993) (lf 12685090993)) (node (lf 1576329145255452758) (lf 124806918242336) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 2056379) (lf 96767358402586) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 11140382752) (lf 1138823)) (node (lf 8412526037914533249156) (lf 17046683655) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 126456320278586) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 1022425978070679588) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 2885902347) (lf 3375413) (lf 122056797306916) (lf 2885902347)) (node (lf 33538124849165) (lf 1144031962157006934) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 8265123232001670463546) (lf 1679437) (lf 1679437)) (node (lf 66527500738633) (lf 1044959921408114758) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013756563) (lf 3424613) (lf 108864268189756) (lf 12013756563)) (node (lf 132503030849681) (lf 136350985551916) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709085556881) (lf 9371954913417183887446) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315497005) (lf 114358605185036) (lf 7315497005) (lf 7315497005))) (node (node (lf 14832607387) (lf 1144008871808172039) (lf 14832607387) (lf 14832607387)) (node (lf 33539064487963) (lf 8855401021365870575662) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526426865689) (lf 1022413882368851988) (lf 66526426865689) (lf 66526426865689)) (node (lf 1859763) (lf 990899680093700116) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1155205) (lf 3293453) (lf 12616957984) (lf 1155205)) (node (lf 1035923583082487942) (lf 1144016568389681159) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12027664485213765386246) (lf 15301640276) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 827491) (lf 1044959919260631078) (lf 827491) (lf 827491))) (node (node (lf 11610988683) (lf 3162431) (lf 999920074696146982) (lf 11610988683)) (node (lf 130303739076749) (lf 1117015860944044039) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 1144026463994544204) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789388489) (lf 127558584336488) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10256777027746147745798) (lf 3457393) (lf 108864402407486) (lf 10256777027746147745798)) (node (lf 12550824083) (lf 1008900880974118956) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 9372063002007264231514) (lf 14698569875) (lf 14698569875)) (node (lf 1974511) (lf 91268994875406) (lf 1974511) (lf 1974511))) (node (node (lf 12819030159) (lf 1026916381478387758) (lf 12819030159) (lf 12819030159)) (node (lf 4094124085) (lf 117659824472116) (lf 4094124085) (lf 4094124085)) (node (lf 1117012018962432152) (lf 1022413882503069718) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130775) (lf 90170020102166) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 335879) (lf 3277079) (lf 14496235552) (lf 335879)) (node (lf 15637749927) (lf 1144026464464650316) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 136354072559706) (lf 5973286983) (lf 5973286983)) (node (lf 134705543946405) (lf 1022435875017654328) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1187857) (lf 3457357) (lf 990906279042613296) (lf 1187857)) (node (lf 61026049777679) (lf 1117019160485757030) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966988943) (lf 9371981929517390020684) (lf 14966988943) (lf 14966988943)) (node (lf 909411) (lf 7231790286609372577804) (lf 909411) (lf 909411))) (node (node (lf 5973155865) (lf 3391869) (lf 114362363281476) (lf 5973155865)) (node (lf 99517816152213) (lf 8855446056262632734764) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 1022398488668962828) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192074417) (lf 990910674807488526) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2617548835) (lf 1144013269854748677) (lf 2617548835) (lf 2617548835)) (node (lf 1432213954964701230) (lf 9150503893848021368884) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 9224362949183415074970) (lf 1022425977399590938) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905641238745) (lf 114359276273686) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1253509) (lf 3309861) (lf 7674692301558441803812) (lf 1253509)) (node (lf 11745468587) (lf 136348502523988) (lf 11745468587) (lf 11745468587)) (node (lf 15638077641) (lf 139654620758136) (lf 15638077641) (lf 15638077641)) (node (lf 131407143297191) (lf 16845865020) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027202705) (lf 3227993) (lf 114361557975096) (lf 14027202705)) (node (lf 1450033) (lf 7896017206044386557996) (lf 1450033) (lf 1450033)) (node (lf 12396644407632368042000) (lf 1035953265466703956) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859787) (lf 91268860657676) (lf 1859787) (lf 1859787))) (node (node (lf 1269899) (lf 810742494416699397) (lf 999920077514719312) (lf 1269899)) (node (lf 66524279119897) (lf 123156980039726) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061571270) (lf 1022439170599796748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811059) (lf 9932374036) (lf 811059) (lf 811059))) (node (node (lf 55528357437477) (lf 14630469637) (lf 55528357437477) (lf 55528357437477)) (node (lf 12752224432) (lf 8486529193584326639668) (lf 12752224432) (lf 12752224432)) (node (lf 15101321431) (lf 124808529051680) (lf 15101321431) (lf 15101321431)) (node (lf 25502253116) (lf 990896381961420826) (lf 25502253116) (lf 25502253116)))))))
set_option maxRecDepth 524288 in
private def p39080 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47cc51983bf13ad276e51a83bf13b5265e96989c10f1e1e1c3f486c90d8e39fc8fe83bf132d47f63fb91fd0805265e3cd87050f0e2c141b983c100824b644cb92bb08054b661938402960b276c4eb83c101224aec58280c305914b4e4e0879b0f1e1fdc3c392cd0d7a39fc1ca87eb1cce05a41b98db506962f5c20183c1064e2c12966c78f0f0e1f9c0b587e8a5870f0c59549c19c1e1e1c3c789c10fd64b0c37c92d325b21dc496687870f1e1fa436386c90e061be41968091240a014427752db9072256c42d52d98fea3b1431892d78a1617aa68ac5f11a294b4e3c3878f13821fa436387eb25861fd43a7807f0b6e05a46da803925a64b5628585eb1d894b4e75780f11d8a3abc3fa87030bd6067c24f81a71bde36142658097086e02dc20588391d46256c22e88e50a014b2e28b8770a58f2a9c5528090a3fb28d451992ba9d1321e441649c1a5961acc363826b25861c1437c83f107ee0e5474487711caa145c8fe89c11c860bd416989be93831fcc1ca92c50fee47cc9638a3507b62702418c831025a24dc42952cfa59e20ba968c8ff259f2534473432986520242966ceaf0e06011401f84cb1d2a36142528a52a5971be4964c3f70ed94b1e38286f9241a024402882fc90f7253443d52c595aa2b6404852c38f1e1be43c386bd0eda0fdc3f452c181f2024295fc16b01214af618e8400a5770cb41958090a57349f48d051db8302476a95bc7f30f821d0c40a48f792aa23da95ac58d23114ace0b58267234703fc04848bb918a22ea493c941124d181630291a2a5631154341496b92d622c440592af8ef60e9a956d1e312b94aae29785ef0b954aa64b08916a54f0f2c94452a58f6a1cd4404524d920e4932951c50b09dd4a8624684c6a33311ec04846cd8fee1b341db9199067a0cfc92b486592b2219294fc86f244b489403846cd8fee1c1c146828f0d994a7643688ab929a22aa94dc70f0eb122be48988aea53314bc2b152978cfa1b4294ac7230ed54a4e3988808926b1d043b846eb926a1baa948c73d10254a3e3e18812a4ab1fdc3d0833d067e49542f04825904a257a946c71b247120a6414928b92ba1fea944c7f705120f8c1da528785121c22942c0dd09e14a0e483890524994a062848632a46f1cac06382c8920b48dc482527f92da2412926c5cf0b9a1b8492649198e7a2062483c96b12de20a4412895d120e49fa413c827123149fe2e7927d8db61fe293dc58d0ac549e617f83f8a4ef1c742ded263101116e62dc808d0b7949d638e87fea4e748ac44952718fee064c924526f8e3649a22c3c9390eb116062c387930b0149b639f8708a4d7126424a8032a4d31fe491e92678f6a1cd440552658c921d1422a87c50d15498e91e87fea4c3097c12c8662a4bf1924326823a926320a449886eaa4bb200492dc6eb12ba25b4498490d904e243292cc961120d495e24e9255893600ca929c493091e00ca928c80923c34784483524f8d1e19ea926c7791011492e325864d0065492629b860b0bc1237e4a088dea48f1d5c922c95f12c224ea921d19d1271484e3959212a4831cc4405523f8e4e1c2291ed22b12d548ee405923992d648de414923592ba1fe2499c9330dd548ce27b8758a4631bac4858941126948be06382caa45b2414915c96d12b922564a08894a453044409c5227870e01c44569225926e20c225ac045015212d40644379808609640f4821e86df0dbc3c68378a4470554083812b03ae4886427921f92b621aa0bdc5370bb505e60bd800d02f1487607481d2822b045c08a87a2a4370cdc1d852198f2a1e842bf52178082059c04852158cfa11d4903505583d20872827c25b04b20b12825d04b20aa116c827504b88c2119c82544e389c6485422b84d70816131a90ac46f08e2131a909c7f705061c22908c745241f1234384520780aa481a906c05504ba0242905c253070148264ad8896a40f08f40188456a40b015c23a8090a40741a43a9905a90f3256c43c51fb80aa47ea8ffc25923fd48060078001040a1c6410451ff80aa07a411e51fd80aa09748fdc23d003a02428fcc05504b608fa8fbc011000e0004038843f105623464ac88d08a33146404851f58e960fac40a51f387260e5404851f188fe02428f7d1ef1002257441488b112860e9c3738782a3df1b6436e8783074e22d64a38955116947b60c991eb87ca47728ddc7f50bf246ea8f4c0850b75479e295858d0ac147963a684f483231efc2d8857e831b06340c88032a3c725b445851c1a382188a8f0c82512dd14f629e85e0a3bf113c01951dd8fee476e14183c90769476606e82f8a35f18fc38c91aea3a71fd42f391d2a3af0cdc1bb51d58b1a188a8e9c1830c1e125c2ee51d18c8e19828e7c85d129a211a8e6c0dd0399469e3fa91a6a39720248e4c6e10b95471e1ce9130a38b0e3c1b951c388f21f9a8e0d19d122946fe2178032a37b1fd429b86072377125c2ec51b98fea14dc30384970bc146de38e83c30ff546d640786d70ff546ce4b788b392c222ca8d8c333074d46be1018658a35b24144838829104a25744b791ab8ff21b5c40451a99086256447151a7892e14dc2f0493392c224ca8d2c71b0ff5468e3f983ed1031468629685caa33f102c23787a5086d46764b6896aa3371c743fc51998bbe1e841db46cd8bbe14f629e853f00651b2e365808f0d99) (ReplayFast.packedGroup 6 0x497a8cfc045233d4d9614e82991df9207640e8018a6c70f2c610536180e204ac427882ca6bf43143a990b8a6bb115c32584130f454d6e3d1812326a94d6629c853b00654d5e81f91290c4244ba9aac70126a94bce0ac803d25e54d5637f80af24954d4e0d881ad014a03229a8c7890f221f9a9a7c05100aa0bda9a6c7a50d7a1f9a9a5c71904060a8a958c7bf0e7e192435992b0a693015c2c053478c9a1c0410f82c6a68b3d4c16a90b28cc31e948e18660a6871efc2c1878b0fd54b8e826865320311fc6015849925c51fbe3f787850fe14cfe4b0863aa677126406d80aea61b11cc23c841692c316d44b052cb82ca058c3f551d78e7e123427849d78b6616024e8c0790046087a4dfc73f0a161dc24d1c73f2595260639f86c70a221daa180c30100fa020403f89c10d66020c8fd831d0e820fa406e82fa86030104021930d0b52475c022899713020c0499889bf1346275c4e889e10e2a4c1e13b888a937f16a4180933123ae26040228997260e1c7499d89bf14662b54138888b87b6222a99dc5a923ae26041809307134a16a4998933b2682279a99dc04304064222983c03f00864cec98352a98c52257e954895ea6774cc48eb933b267e4d061ed8a1c8603475c4c08300a60f4c1c4be533f807e010c983898a930300fc02183bb11622c144e883c3131522c619382cc8603475c4c083011399222e39c896a86031c741ec8045132e00d43e489e7141a25ec4d28277066646c431f8203116225b448e888b113e195c32c82a306a20d5412a846706024cf60ab9226930300fc021933d260e260299ec3d92677475c01f8043260e01144cb897d131626548d8871510514cde3c5856b0fd5475e8eb8045132e0f94021803f266628344e689a5130a1c54101827107864ce415189a500e6020400e823900864cdc169906aa67322444628969236d4cde0219088a5171c5494553358e2a1fea992c64926494cce1938283058d4cc63dd925ca65f0d44151932d9146223e4a0888ea65742147cc834d21e5475e1e6804100861e9c8eb53298e7e144c279532790ca05d28d8c27723614c9635987bd149d4c8e11282ff05c14c861a6901aa63f1cfc2898770a63b1acc98dc73b0ed948ae29785f50b9925ae3fd922b12d54c662fa8808905320a445852f38a8a4bca98bc5690f454c561a087a2a60f0c9c98353138082010c98653118082010c19b83cd06ed4c3e01f8043062a09fc163530d871e4c2e1e9836ea6130a8c48f895511194c1e1ea82cca60b1bf43b848b5916a1e0a981c5fd0c71224e4b68892a603080c70b52ff8ca63b32974c2451c7d4b569748070a59f01c497480bca5871cfc285876aa4bb1cf440a4e1d92da22c41d34da7807e010c3b686fd058d35ce39f85130ed5293e39d86848c2b18549484a4b8f7e16b43f349c18e820c743b649978c8e1e9435e86609323454c89d8653211116a62d4803f008627044cb87051b4e1da4163850b0d661fd43f987f714961c5c346863f0fea1fcc3fb8d73132124864a089209497297c52a8a23131e292c3da8735078229a42898a4e9b4f16a401f804513821acc34689970c7e1fd43f987030df21fdc3b884cb0e2a0c9c6d3899094d317c493b4991945226445218a8314ee29a41e082730e6a121c92e4da793da35ce38a8041007e010c022863f0f361e1c21186551ae6369c70e891f12aa258c40083bb053e0d3c1bb89809d47180c31c48438092256442180cc9d2b1cd433c4a3591d224dc437482f929a20bc038487191da0754461887091ff140c41cd2cf00e116a63c38a3513821b2437c92d50ee2265c96186b30d1a193c3cd87970e0a1d3c3e48eaf1c1e03c42d487e5065a02442d9816502d236d401c88ff1d46117474a8327063a088c41c91f903e93a260388e8904093a5638a863f06ea0dcc0fb83bb0cae390e3fd8d85923e25544b148ff9b6a00e407884570062102c74a8463063a20e66e8804b1cce056c11d8e430492489a2d4ceaf0f0e1e3c70780f10f921fac75d846902ba188428188e711ca25344ad88ff107216a42d3854f25fe115c2058e95007a108c2a28db51d8a485c0d180f71b0a365404a80b6a5ff1c0c37c8ea30ab237440b1809101ee13ba97ec16301214bee175823aa5f315b42ba81cea5ef23ec42cc95910b125862db8090928b25844a28782906320c403852f583aa4b36966885ca5e74bb409688fd109f256c42752099072482418852f1877e2ca2977cb0b077e2cc2976c4650b514bae03880b525d33b3c41652e790da077296ac5130fea4b52972c105027d22664558898a43f487c41c52e388ae13d2970c5250121251e4aa89470f054b7e4a688fea5bb21a496cc95910854b4e0ea88ff259b253443652c38e061be45eb51fd91ca3b3e4ad883897af014402b84ee9383265c51a86f90eda1dac4e08043008a3b3c71686531d292c161e083bf1301270607f87870f1e1fa413392cd0f2e1be4048920d00ae1a145098ecf1c8619d47514997946a1e5c3c786f90f0e4b4c4cb86bd0eda1dac33087e90cc6099c07f80450122008c133838f064e086a4cbca350df2265c4e082670d921db251ac78f0df21e1c363876b13b711f43f349c1932e270451a87f71cfe0cb44ed4a35932e4b4c4e087050df21fdc3b88e7f13b603f4164838f146a4b0c5eb4a35877e2c124edc38f13b6)) (q (ReplayFast.packedGroup 6 0x4f2e3d491d08dcb1e949e545cb8dca172aa0fc7bb102d50762c987d4a8371ef43454bb38e722ecaa05c3e32815506618983fea82f1efca0954158e364e42a09c7a7071e1faaa08c2190cc52ce638e8b38a81f0cdc1d9540d851e0ed2a05c28924355026063872b04fe0c4c1645407906a2572a02c46b280703c494fd29f03a55006047808b0b854ffe3a48814a4f714ac93d51c58f4e47129fec707059122661c0889906214fee0428526a73b0f3c9ce53f984324fde3948668a7eb02142e153f3a6f648b44a553f189224f529f7c18927d54fb6139833307514fae24885e70bbd4fa62c687fd12be18921a2c8f11226251c2a483450fa920e641c8500a7cf1ebc8d653e5904a1fe29f1c7150ff14f3e29693ce8bc712442f153cb8f7a4f2a9f0c45509d54f7e3a2878b0f0a115434187df0afd4f763db858d27b74f44312521b878e486a9ecc40f08654f5e3e0874310254e561f19394a7ab1cac06384cca35b46b42e586db0dc21fe491e8808a79f4ae48d685cb12de4f3a9e9c38f0fd14f4648b8915104a46748d551cba33a472a9e7c6e110114f36346843d0d054f2e35893bf8d061a24376874724c24efc11c53c98d1a162c3e853c7879642129e2c1ed04354f0e0c483cb0d994f0647a8966a77f07a433153bda6e6259a9ddc4810d054ee62da86b90fcd4ede46988c7084d4ed612f8238a767259c3fc53b1a4b2172a9d7c425118601c29d6c47308ea1f9a9d5d05f20ae15647de46618d861982218c727086247429d4c423266d4e9e4128950a74b145431c53a382d6170a9d0c26b0d9d4e7e34887d2a73b0a0c1db539b905a2224114539985f20bec143823ca72f092c417539585120ec22e7d3910b9d2276834905f0f9e40ca187c82d113a0c3a9c9c691259f1c5c9675337a66e252a4adc95b232d4e469168800a71f17a431d52b9a4b2209495c538d88464e2e2c693898a56151a9c3c31b062e02429c2c48725554e0e1f5874b10314e0632a937f8a8e4df647a8922a6f71c6c3fc53798e3624149b853778b32188a9bac56d0b814dce4138622a6e314bc9b7c4870b95178e2f185d8a6db1d243008812a6d717942ec49558f8618444aa536984c2088a9b3c2690d9d4d1e192832101214cde2a388f112114cce2cc87d0a5f720b444e8310a5cb09a43d286cea59f108c32a522f8b261f4274ac2690da525b63dd895489db1bec276495ba2161f3c8c649598816115a4aac74910250b6616c86ea92a72074411494d8b1e1f424a5c4872341252601b92ce9287191c9a347f1803e1fc229ec7f50a791986323866092831c3c91c44e380ae138a49fc793266d24de02592e4925f190474a46158fe61852458c725116124b639293329257015497d49258e5648ba32ac63f0ca904ae01c812a8cf3190433c42078076081a104c03b0411081601d8204884f00f42134425807a1092214c03d085102e601b80b8817700dc05d40b5806e02d205bc037016d02f601b80bc827f012c09f41418096050209ec04b027904be01c812e819f012406740cd80920332068c04901a108ae026822a845b01341164229809a08a2098c0390261082e01d820a845f0134117412d807204b2220c04f0881110e0278442887f013c21f4445809e111233dc6410cf520d64b68834881325b4204483392da20ca48dc96d1249006649b8018919b24dc4664887926e221a43ec93710f920f649b883c913724dc44d4849926e2122474c93711d1235e49b88d69043253441048d5929a24aa465c94d119522164a6888490bb253442e4851929a2142462c94d11a9229646288a49123231444848f9923623e247ac91b11e9238648d88e08dd7250437541e79282079a48fc941127d244e4aa89529143255445048f192aa23c2467c955123d230e46188ce9223230c49749039186240a476c8c311d9236e46188da9193244c49648c19226230245ec91311792276489889c9113244c444487f922621fa40fc95b103d231e4ad88c8903b256440e48bf92b22442441c959117d21d64ac88828f07252c3c1487392921e0a41ac9430f051026463840883cf21d40f3483390e6079a038c83500e120b64198070905720b40384823905601c200cc823003120864108018903f207c00c524f8e5e190492746578c7e195a32cc63f0cb14c36325930ca6631fcc998525d8fe64972527c649149d475e28591d6937f1c8c4df51db8fee476a48cc7f312314a463f99290a51f1fcc94752618c8e4982914c041245149263fa924882f71fd40bd521b8fee486a82ac25920a9485612f9214a3eb1fcc8fa423980aa08e211dc055047508f602a823c84830154120445780ae115a40bc7f3102d20563f9881490331fcc40c48138fe6204a40dc7f3103508fe02a823e843b010c10e45dd8fea17722edc7f50bb50ee63fb83b88bc31fd42f045d98fea17622efc7f50bbd07d632681f4882f192c20b468b8c921a2a0a4c0530291032601f80c88273010409c46638c8e198a333c6470ccd1a2632486888d0f192434346858c921a12341c6490d05086e021821a8447010c111421f8086087a110c043044110d60228434886701142194439808a10e221bc045086d10ee022843a87631fdc1d843b38fee0eca1dac7f707690ede3fb83b68ccb191c33246698c8e19a24e8c04313a1265e3908996a61f1c94987525f80aa) (q (ReplayFast.packedGroup 6 0x194c4ec405f809a3cfc0278f591b2a364c02f81650aea11cc0a4802f29fa1a0422b405f9e72013479f804f1eb236546c9805f0af215f43d181f12b2e08f4120825b04ba56661f48400ab2f013c22a8f58ab1f076c435884f0255017e7b0804d1e7e013c7ac95970cd619f434095911ece364c6ca94fd2b1e013479f804f1eb2016c02e806100be56647a487cf14fa052404681611e52076c2a2886d1eaa235420586a90c9e10daaccc16329e6052419d811d0f45565e7b0804d1e7e013c7ac89591eaa565c8ff92151e7a199c7b3865314ea2a3c2c78ad0ab2f4854acb81630fdd565e0a49215005a1fbcacac25d0479564e08881610291564633e86810fcd563e0278f590c4218747ae84d71ec948a60b09228ab1b07a410d558b84b609a434451218a5e4482ac4c21f06f209943425587867a0a341d853b58d164ed434155858cd209948e855838e4e10bc33455818e560b2aabfc0fb01fe132a366c1890bce1b32abec7670ec21c220e8c05300a20742abdc19324aa064cabc83b8a4ab1e8492a55798e0e0a34147853caaef47cc04886c90fdd55d62119532aae70c9c3b65571891a142c9f0556f89221762ab6c263044555ae016821eaad31cec359876aa86b1dcc0fb9434aacf1edcab2c52f23595056a0a93708eeb4aec3b9c7750dda1dcaab1c7230a3a1daaab0d22d0ba1557e3d985932abb1fe49d387d0aab7182440d493d927a1d52aacc43d09ee13aaaabc91b12b955564b2891f0ea949562f0849d24a9554e29b857eaaa311543e2857eaa9f1a4c3aa53198f6e4c62973c82f25cd49c693881930e0e0ee2aa6c6990fa1552e34c87d2aa93064c1d952118c924842aa3c97112261f42aa2d19d2549550e3d4821907a20dc244bc0eb061a02d47678896aa83202c37183a6927b244c49e553f8f8a1a0aa9ec6af0e761daaa9dc5af0c714a3e39e928eaa731f3c2a355379242242aa9ad531095954ce32a84a72a63238449151c3887611ec8e1552f84ca088aa96c47b087554ae13983a6aa531a3417f8756aa4f142495055258f2a0dc2a8bd51712e5548e10c872905895486a3f8970aa3f1a6432a551d8e6217c44a08808aa370cec09a8372aa330b34164820f050a00caa8bc91f0ead54563c987ecaa270efc3fd5511a4862022a87c675232950463949410aa1b1b241808090aa17149c07c84f4aa13046c08e95078fbe1f643d1550585b608a2a81c34d040954060b187e30fba53fe0a494fd823a046c3d154fb887e212e46d884a89a31b3ca0d86d4898b134437984c8896f131425b870890e303c443884fea9f30cf414683b6a9ef04ac1c094f5915e2152115c675045553ce0b1825d072d483e21b84330e4e483aa78c859027953be01b80ed104553b607480370096041441854eb86ce04e2a74c7e509021b4433494e78fca5324a72c7210da1538e3188770a9c31ea433444f391b6218a276c4ed09e5537e3a1881aa31b18848c654dd884a536e4618840a9b3022c2e054d781fe149aa6ac4bf0a4d534e09e80130451534613487eea7e3179c9f854cf8dda1bec2664b4f969e16642c98b3c969f2d0c2c68b4ea99b1d4c8cb54cb8d1e109aa64c7e50da5531e04e8842a98b1c3c92354c388c220baa60c6f30e0e0b12a5fc38b07f121fe0ac8105070b156409f422d83be01940338889115e21fc11683850d220822a5ec48d099952ee2b685baa90303d4a4054b98cba10daa5bc2930439047e08f87a2a96b0414096549f820a527aa59c1ed043d52c631885baa95f096411c54ad8256003405a54ab8fca0e5aa54c54f0b75529e43f883ea94b21ec41d80b4a94712e421954a1820e04b2a4fc93710b6213c096549d801a02daa4dc87f10a952660ef822ca92f102c4ac86b1086d524604a9490908b3b3c42254578256515c09f5495812a033aa48c0cd29222112a49c10d02ee04fc42e8866a9233b3c05b548f812e02d40bb8865106d52363bb877f2917202c8d983a6a8cb125c30785e0a3bf4d64a32857f028e477aa44c261043d491e92387f8a90f053ca39810d108e217409f5199808a4662a42c4690c4203c447f54838cba10eaa40c0a301914f5624685e927a951fe48987d2a25b17d49f351218f66164c2f78560a07344b4890861f207151f62f985f51a5551ee36b880aa8f320d44a75477821a04f2a3ac0e501c64092a39c09d019951c607880e71e65434e234846321a551be42e813ca8db00e401e803b1f0151ae39c827712d523ae2348eaa919323244755469905a23243565467a04e438c31090dea8cb4d642c1546384ee0b8a4acc46f12b151864898970a8bf077c1024d1b856a087268acd211a2a346aa2ed1d1086225625a5c7150e3a2d2aa2dc52b0a9151660959457909e216aa2acbf304062d5aa29c739102151464508352a89f0944912544d8e2e50b2a25c83d10a5512624384aca88f2fec6a1820316bd51163d7880ca3fb03b428291fd017147263bc91c8a88725d44b39441901e1b5c3fc543f8f5e50a2a1ec7450f8a1154341543b8406195aa1cc63f128d50de1df91b0a86b1a3432b54338f62251aa18c27f05f150be07480bc96731c6c59c4b658e2a1c745b2542d88461962a07c21906ed0f361e6940e875b0eb43d148198e922062a15d26b0e1150a63fc923d1019509e2d69416a84b1424a11c48d27c31d149f054218e4e) (ReplayFast.packedGroup 6 0xb3604b80ed25aa594a161c2c30dea0b32b33c4f30885599642f88d7087d598e31081daa95705aca55467d8cfa08f2b30c407087d597e23d8436acbb11d422b565b843604bc10f565982d61f9424085be9a8f351c0e9563bac7604aab2bc40b08de10cab2ac4790b75594e07684a5016d594604b80b6ac6f0554b1b48178f86184440b563191ce23944628ecf2c62593e22e843eac9b053c97a813eac9709ac0485649827a0e1cb23c8af10c152460709490ac8b1bcc27a5643812a038406656418d7a58fe390876cac7b074c94e8386ac77213c43581d2ac7321ac0ee5637820a580ab1ac4070abe10fab19c2652409210e4218868ac63004405b54c3809e530ab17c1ed0681006e00d801f012158b61b483590f4558ae22e84fea95b3b3ca5654f5a9ea04c2b14c04b253d589e0278407275d0dae1ac821e86b704e41ad836b0f4558963a28684ac470554a5040a7814e02a4384562188fa05942b885baac3f197421a54b988f652e2b0ec2db019d563612c958cac3721b40e94831807220c2b0cc4070cea1102b0bc4d509c21c22a53c4e509d21c22259c0fd096602a406440bb8176529ca2f5615820e0d3409542a984920e02150c2a10dba0aa2b09c04d2c2320b4b07c8af0701513e01d8153009611b4a27560d829e043497a813ca3d302248f4560b848a077c104549f829a527ab04c8d7244a001421f560781de4b9ab02c723099d580e0ea9221025947c607f91f0ac0300f42329224a94711dca5155ff8ab23732afec15b070557ee75b861d1d8d57e6055924aa90f038ca4355f79bc618846f055ef8e0257baafac053023257ce0bf924a9caf188472f4d9b9b36385472b834f1b4157c60718d8eabdf0b2ca4482c8abdb1d4c6ff55eb9b3205647014cff8d2633faaf4c4a501da02f2aedc34b02ae04aa684c14d020a04f2670c47d0b85336e3248cdb1a12108c6708cdd8d1e337266dc6990d22336c2118d069d23191c3248bff97fe300c3498c009d1b3a3474884631d554ba6aed92e91c51579e1a7945eabcb05740aa8daca09f413c11e55e390a604b2af0d2250f9e22b41c455df81d2577604b80b4a913191c3269488981b05a42e14c09981a30226cdd5dd1b460d246cd55dd86960d3470b55db84a2092c70855d9807a00ec70d4e8d88d6119c7464e8983be3a22aead5d51055575e07480f11aed52b642794acabab213c09855d3898610e2ae8c6f70dfe13aaae7c36714f9573675586211d6d362602680491b11572eae58e51048e38faae5c255049638baacdc4732b3557267548e031c0e186c6ff4ea9ab923a9430e8ea8ab93188430f8eb4ab8f36b43108daaab8b05ac23985c2ab87217c09f55c18ed24e82adfc10725e5342632386491a1a340e681868f1a1156f609f92f70b4930363478c0cab7703a404b80b52b73487c0ea4d47a9e221a253ec6470c9a29f26a1cd431a821a646a34d438d221a4c6a155b7a3c6227a72cce5d1cb212946b64dfb8ca637eaadac14f027d56ce027804b1b8556c63c8879d0b0a135c2c155af9d9a3ae43e78e64ab5b035427855ab9c0a56a675386211d65569e37485d0ab4b191c3268265043d4e0638b84232701568e74985451d7156866fd85451c05567e2f785cd8a5e1732acec6470c9610da4a1c07d010e03f407f8942ab371924325856d08ad565e76780b4ab133ae475686211c19535625c941188ee10d2191c32304d61db2532c04114c94eb67148db1069a398a94bc47701fa12ec2934ad18c8e192403d80790d9d2afe07e94d4956f1b1c3b549db8f221e2423f89da952f1e443c493ac94fb098c10f4a759d3a3ad42ac8dca94cb044c052924a93bb191c324808d01161b3a4eac7310f5e202a42bc7a928211a062fa85f1192919fe64985f3193d002602580091e59197e41688af2415196e37686f505f107c60f8834086db0de4ac6812f8e524742030c1650aea052202fc1650aea016623985be8013017c0278f5900b215d47b0868106da3ca40048f55233e102c4ec87a90cb6197c7b3400986da3ca40278f5900b215d47b0857b1eca153c02f804d1e7e151400489d513ba19fc32783791e7a194c1a68f671e921f84a7940098a8a3d942a7800900ba01841a1812f10ae240c2d289dd8c3a3ce21b6c681009e3d6402c85751ec2017c0268f3f24520db41b587a70f523cf47a489d91eaa27747b3825f252d27763e7865315a1276620584368d03013c7ac80590aea3d842bd8f650a9e017c0268f3f089a11d4238846f23fe3d9c7ae8f551e7a186c329867f0a8a3ca491487a90c722ada33fc00b00ba01842d28429119a240202cc05f009a3cfc0278f5900b248547b386811ec22764046808f08de05247aa802d0232044411e8f311e5219fc2a28a7d14ca1f3c2c98f4929e60d0c9118f3893b31a047b0804f1eb2013479f92151ece27640a4816102c63ca47a487ef0f9e29f454b85450b1a3d547b18abf081610cc30184b90c71276602f804f1eb200bc016811108ae3ca433f865f0f5210dc7aa854514fa29d43e786531e920da479e465f80be013479f94f31e921f3c53e89dd0a8a0d347aa8f3d0cbe10da33fc04f1eb2013479f867f0f0a1e9c8cf87a52b123d5479e85450ca629d2340c04f1eb2013479f92151ece017c0b28473029216fc08887a7233e1f8c3d28f291eaa3d241bc8f3d069a)))) (q (q (ReplayFast.packedGroup 6 0x54c6a989448aee314dc3d150d5806210bc86a576f8dd20ea2bb6c4232a3d5dae21b84c4aed31d34275494d8f662532bb3c08d01161b524a9c0e912a55c563dc8946a46317a4b8a490f8a5a1ccc13b87112e9248c43bb877f121d5d963a187c10d095d8e2c78548aec3044c09c490f9212243c4a388bb0dce0eaabafd22903555d7623c8432aeb70564b47575187ae04dcba85231890e48c2264c4eb098a11bc2645759808600fc161575789421d62baac47b0865503e3d4940eaea703ec0645231a4625d22ba8c5e9018e06c2ba7c6930ead5d3614483b4ae9755e492a83b68bb7176c2ee87a10e0e0eda871c7a921c55d1621197452e9314b424385d0ae8f20d448e5745aa6e1962ba1c48d25095d06376973f8df6131a206c40d08715cf623c8436ae771ccc3ab57398d625cde3de8684ae6b06c407d9352a1c71c9c8e890e30cc55cce2068432ace359c403857318f4a1ac437286630cce11bc205872708655cbe3d9858f0fa95cb60b48138ae571a64b92445380ae114c019572984ba08eab93c08f0b7d4eee2df805927755c963498d52ae4714b42e8572180a601440e74415882a1502b8fc1810765561638982a4a37f180c8e650e3842646fa86ac6692b0a086a7c4d0e31f12151486a4ceb8f5e1edc67552858e9a4a121f7c28907de0ee29d8d3190a5e17d49d8896eae3b0c9c3928770a6471cec3b79323149d5c6e844829f1e2d54963c295248caf248448f865705321d5aa94c74705ea54a434257198d1a1d5ab8bc0d509d95c5606381aeae271ebc62256018e2a195a92bc7a10676495c2f055178922031c39584ce8a3f060419b939c8a33147c28c42e5aa2e2754182830712e6580444a804d00920b92b00c9d512e62484a8f89711226545c34c87af2e261f440af9601115a482ab89c6992a4354844ea55178e621c344ea86992a2d5c46138934a9c3b25743718e1cae1f09fc3928708a7ab14249ea45cf890e173ab86c7330e72343a45bc73904ee0f6c37588b712160eac3c085d0ae17060c2f05461a8c22752b84c3c32e0f09c418191b72e0b4d2cb81c89112d15c06931880aa5c3148c97056ffaa264ab4a1b56fd87d20ffaa95c333077a54aa67fc69919fd5436363950ca3bf184c8ef562b81da58aab13c45b2c4d02ee12280ba86b7059c1ad5609809e5822b01c1552c0553de0ab94f6aa031924a80548582ba52129aec05726b95b8e1eb96e2ac9b0434b2656fb8f5e16f2340c14f03a919fe340867ea9db053ca7654e984d653a2a2ec72728b9523636f948ca66f14b499b52238072488a098c15702615ac623b96b0ac2b055cb0a56f981ce51cab7bc0e7019958662339618870b054c1c255e7848a579a191c72506455bd60aa812c8457092c1155503849e540aa73c48129cd532613594c8ade717fca9d56f18c064e92a4bc47b292d4ee63de93b8a73f1ec49cf44098c8610220f3c64503cd20ce3228832addf11e42df56d382ca5b4ab5dc2652d750dae131836aac4318bcb1054ab84d652aab0fc47b2c3d19f612f867ca8bf0914a2f49438dde250aa8fc70d2a3d57be37795eea9d7059ca75553d8e4254f2b76c0e12929346e1308d1aa8eb039ca3a547181e651c259cc70f16712d963878b64a8130f54a044937829a24da497c7b5125d18563e186149257096c4954009809200224ecc46f13b15bae23c959ca9bf1f04a6f53f98f524fe22d4c6f10b5141560219054add31d3406e82fcad4f0cecb5356e791765b964b487fca5231eec94856e38f5208644929583050a0a04019833b026a0ddab70c4910bce1772b6fd6df0e3a2cfab6fc70f19f20c9c38d89bf197547868f08810adbb249c33d548b8dae1b74a4556db83024a22b6cc4810b854afe13392be886b10d401580c8adaf098410d56d588fe1da413486d4ada715dc0a4568188665a0421b56d188d203cc41156cf88fa16fab66c08f01120ad468d802901915b2e3e28688a797086c9e5821cad93092c32996c783be081ab62c7a50cc55b0e3098580a9b701bc03380bd29b6109ab60c6f309e15afe2d68580ad7b1d34277548388f6520ab5dc65d043d5ae601e88cb105e002c21251a981c2025430f80cd235213fab5bc6fd0e0e13d2b5ad21f243904c61a68130ad671bb437e82c4ad63011407e84bb0122009421a489b913621bab57c1f305215ab63df8588ad1303f4b4451f184d247c2b55c0ff04d21da419756a9a4c208f2b53c33900655a9607e81b0ad4700c410e484390860752a57c1e9295d5a8620594a2ad3f1cfc24687230e115a7638d8487094d5a6e3e1925c830b061c0c2924aad3316643ea87790a8d5a5e9228758ad2b1e2c3c987ea927f16043df893f0afd0bee96c8859019a003409e42f385f61bf417956938c821cbc498497792ee203ab48c6b30fdd132626484cd0e4e2762b1ac70f2a2558c62319634a96b0534a5a562bac6258aab47d2251202169ab46c4332cae1034275568b9d9e5942b44c4bb01915a1eb23813c8243589422b411f8242047ab41c0952d055a162c487bf0b855a0e07080b6ad031c9c33142af855e1c22b3fc4072c9d59f601e8463244959ee0ea94c710d156e6adc80b6acf311cc0485629806e03c40a79628acef1f743f18114aceb127cb285673809e4b9ab38c8ed09fd59be4688444acdb127c05b566b812e594ab34c49f0865) (q (ReplayFast.packedGroup 6 0x4f8ac3fd37b245a5d22c3ec44f082d61ee14d8f22adb70f2cb6d5879af861822c3bc05300a2071ac3ac045007e133aa28d45112c54efe8e89657277d07660b8817303b161beb2b9138b09b61344ea586d84c65acc191586b91a2593ac11c61301ba61aa88bc1652db1182688b8c1b0c12552c633870f0ff2258c48992b718ca1a4c4a688171895076600c81d8aa9f0f4c1b945cb92c625744a3927f0b9518263048c5718d614b41ed93e716fe17b42fa880730da312c06e896512c62574c35891f24fe3194a1983a12e465d2436d8485185a4a1428584f72a9e319a0ecc86f03af075c03281d88c135b8cc378c4b0f66608c30458738f2651960c19464b0e31c3c3fc586fadc6312c635852b0b1e1ecc1ed8b7f30da258c47b84970c1e03748f2843d0aca04ec0e7586db03e4dec58b9409185961a622a9868a52b142c94a586b8e9a50f422a91e52d6e13b424682f908fe0c74a6b57ad850e5eb2c34c7c50c1614dc2c4857f0d06619e0a296d8a9bf25349f2d3e512a1445ea6f9116b0cb058c0a458458e426112a6fd6e329bd60b63879268b047183448c56e3830646e2aa9c6072add537e3e485b9305a312a304cc670e1e1fe44b28963124e244caa98c6529be1d0c3e086093046312aaa9c6930e5e253433c87d1189610f42c586092aa5552e30b8918a22f552c60d8c570a5a282c5038e85229e618c2f58b1707aa445c1df8bc32dc6318c9f18963128e50cc3d78c65256e31aaaa5cc5718360ccc5e183d31416281c3bd914f222e17ac1e0839f162e49f4b71895118c6610c1fe8c6706f6552aad3d5a70755150e34c8542b0c709cc1e0981f255a0e9a938c25f047d49560c9860b24aa49c24a2c945128e25bc4b1947ab0c31a4c33c585f8f5e4a4ac2ec7312631616e19389beafab14acbea58598c921b2c766585786660d52c2ac37b0801614e1ed89d4ab6f0ccc1398203075256dc1aa51618846458249ac31d1269614647488acb09f0e0445688e909fd613634c863f0f5e25cc4b889211226150c4a3584b81ba1d34942870705f1612630981cab08f478c48e58458d5e1db2c21c3d5064e0ffac20c183307f183c8e6583d863a0bcac1dc3cb272960e69668140b06f095c94f58358bce46f2ab7c5e72add60ce2f687392df560c639091d0b05f258c4788548a8f751ec3fc582d8b1e45321bfc59f06fe1f529e4d43d27925542c15c725059160a6348943ab04f4c342e1571f87965c7a445c3c104e61c74445582587b65fdac11c5ed0ac1608634c8d40a79b0ccc5fd45618f66163c29588f7122615849e6894c9ce314ac2c787b31ce2251aa8bc5e72a2d607e1e09274adcf0efcb73581dae5e0d2c738581ba6f2333ac0cc333280e544ac0bc71d2dfd605612d832eb0272d943fc58118f12191c82a8370a73b06249ce580f92c623c44b2892118965f2c631852b2a716036a96843b08ee1dbaa16c71728594a3e304928e82f7182c0bd57cb98965f2c9bd580b8bb2067c2f0555b808601041bb47c38f86556aa16c37b0846233c478942d259e07dc3e7836f024a1532c04c4550f8a1d149da58078e725c02c02d27f02de5d22928d2511295600e06e82f2b00317b48e657ffaa5a10ec23b876aafd33eac8c4854522d15e564a397948bbb1cfc285876e892312442f381832fd21772bfec5f5279d5fee96c80d0aff303748eb57f78e72202abf4c1bd038607148058fe320be5fa47b057f592ba5fce8ce89d4aa831cc43879700a91b03740e74783a91a1e0c4a388bb12e25502a46c6e729195b9eb7391b0a50f1d0494357f1a25e44742a28f988173025407080b8ae1f1d04b8757ef88f2170abf6c4750b015fae3c58588afd3038cb0657e78e46011401f97e0afcb06241e656e183065b82bf1c7230a1652f2bf0c50b2fbf123426557dd88ee10eabedc0b1058549f62969259104a49f42e85459820a0534a2c57d988a64ed2bebc2ff03ee0b0abeac7b328f22532be9c479087519a602280430cd15f46346943ca75314b49d457638a565d8abe7c8f10a8d5f2ebe58962af9b259421188df094d5f2e489972eaa734b3c2119538af930734914948103515f1e2899284a8671904a1957c591e218fc9678423128e1f2c2a349698ffa22964528968af8706041e657c181de095497357bf8dfe1e8abdec46d2d1d495e19c9256af77060cbbfc5e52efd5d0e3019742af7304940d557b7ad4e1e8abdac15d2b755ece2959714af63125c2ee57af89ee18cabd6c2372a515eae3298426af5311ac97355158f165452bd3c46b105d5e963a684f0ae871424ba157a396ce1a3c5b457a188a25e7e3de8682af3b055c2a4577b88465deabbcd7790a955e6e3c687950fd95e6639396c48a871f442a1951eaf2f015402b868a910f08a4443885eae9f1cbcba7579592c61ff22edc3cf0bb55e4e38d848709555e460f4823a8cf71cbc34987b10cf55e3e490976caaa71f0caa9578d8dc212aa2edc5e50312176abc5d2dd03a956e604b80e92b715e2639391d0a8b3516409e5787820e04aaac7c10702aa563abc2c039007a152abc1c6930f621f4abc0c7270cc95c563209714aeff125c2fc85dca62b00bc0189314aefb125c942537da6fa1962bbdc54b28925de609280b103511d46211863f090e1c4449088df0dd64b3c3a884a6aeef1424942577581a60402bb9c13506dd) (ReplayFast.packedGroup 6 0x60aaa21c3c326954ece187825304aa1f4a482c71b0ef224149b752b3a51a510c406890d0ef262d2330c7210d7a59049a686610ed64acc3f44907920e4934407890d0dae4ecacadc29d1e45592e23f964ab2b317cccabc7b72525655638792392525654e12b995182b64a7aca7c3ed266165362af91748bc717ec2f1594b8be24f3aca4c80f257225baca3c47d09d9651623f93a0b2871124276594181ba13ba173c25b03de0b9c11c593fa87a305aa6fc70f29bd64f63dd881a9d13091474454d390ba2214a69593b893e595ac9cc7e30ad61e8ac9bd0e51f16151486c5935a0a2417c2a28f7eb2674b3c2119530b26314b42a3592f891a142c2634817a36e0f0c101881712c55e36bc68754b25b1a34c95d6011b0a4f8ac8dc7233235548e13f831507ae548ac94c4870dd510ae247842ab0531c64c1458598c8e6162c08c79f30214a1e3fb9286af57119cbd550d58e4e4352ab3c5f12acd46ee2f291baae3f0f94b8f57e18e465f82bbec60f2ef950ee38c943aa9931204a64436b83da0daac93d2050122014427656138076584ac8bc38b322d649634686910d063562c91c0870da964863488d54b23f100c1939352a8330f54a0c591d8a5a172c40086d90db6251c48491a0aac7147426684c5299e123cb2f9562b23714743b8573f8a3a5cfac8cc50b09d5645e132836eb0db0c9cc36572782d65c9c1cb59158e921812c89c6d92a2564462848636b21f1834c85590d88a24ed2c85c3ed123130063498691180164263c593eb83064faa9c7c51d271d641e027804b0ac96406c8093e2a46f0f4c91b590593b21a0ac81c6af0cc961a63a29868b2031a44c7c53f581124fd2c7fc0dd23c924f63978693127963f648b8622b1f71cbc3aa58f9a74e4ccac7bc0c7058524f649e9332b1eb622c3b948bf89ee18e22fbc8bf0bed4a062fe9280a8f318fca3c954cb1e7060c0e45457820a515ac78c277074d62be3e298ae99cb33bc2c98ce4b1df035408058ed8e7e13bac75c3e931d303740e358e78e6a1baac72c77d26dd47361f486132399638e27c87110eb163860c198df87d260fac6ec7310ea9636e074929eb1b3123426758d7a7a2188aa3dc951129e20948ce947ab1ab03bc188889b9136074aa15c73f285556f60a995bcb1a7060c0d658d18c7e1c5cc6458cf8bd2147406394cf2e395de6bbc84acb19b20949f158cb8a2618e2c5dc82526f55cfe31b863b0bfe5cfcc5d85beb1931ce413b86eab18f54ac5f958c58c265542440c9031101630e13987130dd56306077929eb17f144cc5ec6030c6d62ee0b5816907fa06f40d6573f8e46147424084792e7e558aa73c5130c72100c98f87730de64f8413594e6b1735204ba9849909e162b628998acb15717948de98aaa86303741f483130e9a50c2c5bc43d125d174e37085d2b1431474c5058ad8bca62b2c5ac5f126dd62ce06e82f6b0470fa4c1158b190b256d2c57c4550b114a5639f9294b15b17e431b58ab8bca17ec0c1989f0c6a05a40d658a9b13e05ac31a58a78de61bec3b658a58f8a1d1c34258a3810e02141cb58a18e4624d2c4fc6352d9e18dac4ec16f2efd626e15582b70e1162663ab87552da21f42c4bc3132df96256089972cb1230c9cc4858938e761a1ac48c725263d623e39d9562b11b051409b838d02d9622e2ff96f30c7216ac95d444d8d6a1f1439d844d0d0562261bd8402b10317a428e8636b0f30c74b7e54258bfa5092c0bc16f237d603e0bf80d903995f2e0be81470395198e060817f035d084e39387a923a210bc331821321c64d64b53813502fa051c09157af8fa21d542c597ae8c131c9c92986090065550e1f491bea4fb1a4c49747838bca46f2304c42f098d1246304927d0f06315c248860907b21ebc91d95432f96306a3c1c6090f060f9c60d83eb16fe12441ec83d507a62c5cc0b8bc28f07182424883bb07b231ac3d7954318365b8c625852b0f065f2e19983d31785550e1dd83d907c60f245bf8b170e721c74b80527d87da31aa248c60907da18241ec8c6b0f5e124462b923b07ca0fa460d8b7f0e721b361cf880a892331ac3d78a0b140e18241ec86cd18d61ebc30483d90f92306cb7185b9189614ac2c7912f077e0f045e18b17092230b49bd97cb301e25141bd83312a850e7e4b7882524fa0e7c3fe46cd87c62dfc39c880b12de20949bd86cd1859150e489863f0a856116a4597008a87150c4a3553f8e8e54fac19d23d27c5609e099816ca5130084c445237864e48dc37e9288b03b1c943b657e590520e9aabcc73b30894a2639283270eda5c7423f83d53102100a0ecc1d91c1548ee2968945928a1b6436f923a9ce3068c161481791420d423e1c4530d151826c3c8bc30f86315c29692890c121f241e588170b72312c2c787b31ce2258c4788913068a6074bb14e71a336476c58b47c3a512282c50386090f920f2c0c486cd2fca0ed48ee83b3185a2f0c37e8b1706624dec3e183c312c616e47388c4aa513282c50386090f9231ac3d7928918ae4f3c2f685f518960f2c0c0971f2b0e0ed43ca87a1067e072c935828f23be00cc0a29826a5131824bf28bc31416281c1e581890d9a477494483b5185a2c5c5bf95790e360f0cc19588980ee04e2c43c68d298962161339216b1070214197442b8a3610ac2635881871a0e2c95d80910a421dc2a03c63f280e))) (q (ReplayFast.packedGroup 6 0x493c6a453f1873e1c3427c875905fe10041b283fea7df1e9c61a53e18f16554a9e4ccb3052f0a5c9d3c7a718bd4e763d38c7aa49f1e9cc3442978f4e31ec28f87a7052e493c2f88c68a49f0e7c9ce93e3249e25929cec51f0f4e0e7c9f1895d233a5c4c949524f923e493c27b851f0f4e0e7c9f1895d24fe468424293cf0f6a251463b8c530c264f82927c51f0f4e1cc49e787b5073e1c544a287550d1a314ca1e8c76928b1edcbfe42978f4e31141cf871506861e9c28f939d0c32308c63d940b0e622e1c9f1896512ba249c8ce9319052e314c61a942518ee1a3c3da9269128a493a9cecc7b188a1cc438a86190c7e14b49f1896512ba49fc8ce91e326324dac14b8c352e862e1a9b5c3db3192202c407877b0b92569a991c63f0782630c4b29334a5871cc44074e4392be4752440c3d105850a5e4b188f112ca237c490852d0e2a108c3a8944d259e51242a5854703c21a7434d829702b2081444085a6998f390c9674ca18d1e63ea64bc5e922652a3e2c690e48a3f1e1428f8a8e96ab041c59bc1552c752b26296977a951f1e9c63f4a0f8f165192353c3e925790e7e1cf87a70f5231c21cfc39f0f5230fa2fcc7850a3f0fb49ff439f8f521e9c1cf8ac90f5e147c248994b0bf21c3c3fc895d233a656462c9869189917e62fc87a917022b2428f84910d4e1fe436b870b073e1ea4637873b0f5e65b43d7859910124f44311897109ee244c999868d32dd1a9e56487af0a3e1244ca587a90d4e3162488c2570b32188c235997291330f1c50746a795921ebc28f84910b32258c48987d52666095c478854d12ce209c1cf87a918de1cec33587a70f0a65b49ed86230ac2056c078846b0d4e24440389869151d17e6564851f09221ce43d785f9101625bc41287f90e1e1c2c36e919b12ea209c4b988950b3251ec3ea933304ae1a34ca5839f0f520d0c3c587851132519469a4899a646293c27b82250c520b840ad80ef113117e656483db0f521e34b8f8c1c8a3f2b243d7839f0f52147c4b1895d122646742fc87391012202c1ed8b370f1a1e2cb8f936a966f17b43d7878d0bea5c7c3668c968bf317e4cb546cd8f164f2228fc78b2376147c56487af073e1ea43668b371942607c5aa46cda6f61ea49ea8c2e8a3f147c3d48ac926f61ebc1cf8b3723361b345aa4b37a6f64f3c2fa87f92336604c2f68b4b2ae22cda2fcd40b073e1d1c3d48785198e17b42fc89630ac217f462645f995921ebc66385ed279e1ea4cb885f91941331e1f4839f15921ebc3d4878b198e0fac1bd87d52e5e162caa88c4ca46f05bcc3f4cc78f522544412937b185e6284c388c6e9907257c3fe4b2ba87a6314c3398ae95932b241cf93d70c2e2b263d48c72954b0f4c20146cd8f1a1e2c36642278e6e1ec4320852d0e1e1a4c8f0922b0ff25314a6f804d044e167c4b2896305a2249c48f86eb11e2244c33c875509125e14c3598988a9b00e401e854c941f0f94aa4494585a65312366d39d27de2cda34bc44f0b110e7e1cf83fb8f1a5c7a1cfc7a918da1ea41cf8c1c87d70f4c1fe439f8f520e7cc3c8c72873f0fac3d8839f154a1ea43c583db24ce25c44b7897512262094413937b303e1b34248859926661fe43fe922b0faa1c2c1dd837b07f61a5c66b8327166d1b361e98a0d141e2c6461783ff06425d4428c93f0873f1ea462c87a9183a1ea41f598790d9a31cc1ed839e8d9b14b46a98cb10f5e1ce41ed86cd12892a96c3c83eb0f520f6459584910b322b2491b92c3274e320c69b8d3324de2a9466353a7a74e31ba91bccb519421ebcca54aa5aade1ebcca58aa7154a48dc5aa556f95aa2b6491b8b66a5870f6438e83c128d631ca564d8790f5231cc59584910b320f641f587a90f161ebc39c880b28f625bc4ba93330faa2094413868d26f61fe48cd870b0e1e1a5c66b8b370e7e55ca34bc68d06864b0c12b8c7515962b2434b956f0bda65ca595cb2b19671e2c8dd4b2b87b261e43d48b2b18b2320e1ec8c6d18e60e7e3d8923b073e499a595ccb5183e49a4387871b0e3a32cc64198cf165561e63c2987926da1242cb9c6250c46056c0789610b0f31ea4c3c8785264e31bac3cc5990f524e9e9158c6ca64f0fb492e527d878e0eca8fad3a726f51d2e993884c87d71ea48fa849124fa0fac5d8878526d90fae1f5927d0f5231cc3c2874b10290fae93e87a907d631ca93ed1f5092265ac93e940b07b21ea4636926712de20949bd9879104a65c6c0f937b0f5230bca048b18b0f35d0c641527d8f5249f4636536ba376328295ed87906ca4af293ed1f5092265ac30197430f5265ac8fa849132e265cc3c5936b198e4dec94298ff12ca144c21e892724fa34d2cb9c74d0e0e125c06e96e905f2089418e91e11a6965c63d49743185e60169bd895d300a550a8fad1f532d71ea45c051f5a3ea65ac2cc922b0f621ea4639873532da20249e8862312e225bc27b8913104a4ccc3fc868d0e1631bc3a0996f863a1dbacb6c7a9329617cc62c96e3189965ae3d48c6caaaf15c42dc51f58f521e148fa522b8f621c3c349955ca3eb47d45c051e18e1e19ecaab87f89a1b196c3b74d078bea47849154d03a486202a680cd011a1a1a446834cff99fe340acb4c6bd0ee5659e14b84acb2cb13e48e05963929654dca2653db8b321ebc9ed596189d6657e2398456b2bb1efc3f6582b864e) (q (ReplayFast.packedGroup 6 0x17b43c68c3b187a27d44f98c150bea0f941e38c3924fa486cac3818b031e00cc22793f103665ada2d0c56116f10f762b08b7903fe1ebc1cf878d0e7260cc40583db07b9158661e8561073e168461d83e9257a50c4ba18c431622309c398848726451686a058c148ac332cc61e454d8e7e13aa00bc561002e33040ff839f0a9a1e9c3c683d32e3e17ec5958c8c8ac3005c66081ff073e1c542a687a70ac20f4c2fd8b79188650243988aa92df515860ff801719820e7c38a854d0f4e0d0c39c930707b609dc1dd83c105ca17ec9ea8b40802f07fc1cf8b2b073e4f8c0ff87af12ba467440487390dc620344b3882712c6244c4b2888f124233042a6849f073e0d0c3c585a10a9e005ca328560802f005ca0e45a1a54a33043d3878b188232f461c43dd91323052031c2a701d60a8a00bc3dd002e01b402e80630b4665ca1eec6a1049e580200bc7150702229c45488ad115e220c43c88c711d20f7468687d12c0219542d0803b084a002c00b882d040a0f0469ccd390c4e03bc07482a49a7303cc07682a49a1b1a7c3e786230c4a03c42804cc183fe0e7c38a854d093e1ebc1a195a730be330424895270ff24f6c4b193d10c46244c07887d50fa2056c34f86a1070261442804cc18a9a07fc3d795a710121ce4c2f93cf0f16178c3d497430c0609d45d34b93ac1e218251ac0f103a628d42804911a4fe472a2fdc5e92e7d15360ff87af0f16153448893cf0bf61ce4404896f104a4dec8dd8c2a8bf724440ff87af279e0e7ca1a8d390a9a1a9c3d4878516ee2df45c184230bf61cec8b5952d32092aa61e08b10922334e435381ff0f5e0e7c5bc8739306620222a6c39f0f4e1e2c2a6891127c625748ce92a5197a3102488c54d1a7207fc3d7839f0e2a283c9f1942912c625741ec8913233a202439687390ac230e43d793d12ace164c5c986230fa20c7406e84f70d1a34322b0ccef2aca339a2a6c1ff0f5e0e7c3d487a706861e2c3c2952727c650d44b193d111e2244c2a687d5298216e4a3287af09224f8c4ae919d10121cb44b1891326661a34ca595270bd624442b08683198227648b049118f5e4cccca58aa9122153060ff87af09220e7ca1a994b2982283c62d54c18f4e1e2c65e4d39aa6a53043c594651a7154d6a608c42aa4f166424854c183fe2cac1cf4d3983fe0e7c38a87af0f0a50d49e78d3919924f8c211896512c62574490919d0caa2024346872d0ac250f468b545b92424b3aa1ad83325494fbe5cf940b19314e9e4b193e2a64f3064a058b7ca53b113c2754d2f8bfa1b3267dc15b03ba338e94e83808cbf16742cf865e862b108c38b87250f121e1cb87831504fe1214a6082c903ee02c4a9a944c99a3147c5bc8c4304ee0b92595d83330bd0c2e18583092c21197e12980f30cbd147e398873917290a5ea1e8c1e83ff0e7c0ff851f052e4cd44ae919d19a2559c2f892a519c607fc30c87a70f16184c5958c7699c71e9c6294cd18f1651949d34cbd8c262caa14bc3fb052e32f40ff839f0e2a147c3fc895d233a1e9c3c58619170e1ce41ed880f24ce17b42f98c771656314a65ec7a718450a5e1fd87a718460f041dd87a7052e2c7a1b4c13b03950a5e14b831d0f121e1cb8794c106d232b61f483f8975b48f44074ba98b1a516a5b0c19d098d2716092930a83ff4c9c1cf87150f4e1e340ff8d111a9e2d8467189c516da0f4cc55971f1a7e32e42438ba907825c8c400816f12ca258c46f88f1159127163d3932703fe353c14b83d113892ea621187151216243449088df12ce5134a24829f10012d863d38b6083ff1e9c0ff8b6196c231a25d0c3db101d2d8614b88c98f5222de3018275891a1cfc28e872309d617a44ec952683ff1e9c13a8a0f1a5e17ac3d487a704ea0a5c0ff83270e4a0e7c67d8cd10e7e603424384230e2a18fc1a1878d2e3e32b4a188bad209a22dcc64922311e655220ffc7a704ea33449bd82750f4e2d8467d839f19a2108c38a82970e9e18fc3c589651242237ca2692cf04f207fc464848728ca34ba13ac27507a60a5c4e287a7197a2d0c6598cf117520f045d04ba98f4e1e34b8f8c8e97430e7c38a880112ca121c14b87a731a21a9c5cb4275873e09d45acc96527c527163d487a70f161e243c387850e4a0c9cbac84032c5a0e2c1c695312d664b84291876d2f2e1b4213ac27527dd232646f86eb094e12b439a846b01da1aac464850284eb0a5c2898921073e4b3c3468773063a1e9c3c591bb04ea271c4e28ba9311625145d042798dd2659a13ac921073e513496782510d1a108c44a8715052e18fc3d3878d0f161ce48dd827504e21bac24284872e3e1cfc2898603194a13c43b983db2ea109d646f871506862d64374827904ea129c256820501da52925acc9210e2a18fc37584870a2650d45ac575181960bfca31543587a20c9ca1a9530ab4f25bc41293e3073d4abe407880d0dc64abaab7c70709ca0bf2993c2970f0a4c9aaa9d3e312c623c44b288df0a5a108c9f9969d0c36151a1f3c3e724b9552629684230a9554c639296b30ee14fc63c587850bfe16229f0c60309d94f26211953128993526c19880a852f352414b539d8d1e454a6a4cd490bda1e2c927c4972e1535261cf93e30a3e4e7439887a712ba467440487b718a6147c9ce873112ba467440783d9254a259448f82970f4e4f249f093ef27e2) (ReplayFast.packedGroup 6 0xea2257c77d0eee1dfc8f744a9895e1b6c2544cbd8c92191c3684cb381860b0a5d3c3db2dcd2e6e9bd8d8528992e3e490943a97171c3c3fd4b3384d60e5a595c26504392b8e19e828d07712b8624f85ea8ba7467493f852f0bea174c98c4aa98a5e251a54ec52f0bea1edc8d642df87ca476a16cc2df05b127ee052803293ef1c5493449c58fea5dc24dcd48b308a38743fd49b7aa4e353c2c68d2892371434ad648c9a55a0ea244cc61f22811ea624699188f4f0134744469f88421a7c32a45f987ae63da00bc5f9002d1b3627b97de8d4f1ecc917410986860e0200bc0170212311a350c3c11641178e2f499108b3f167cbce87d6873f1ec4c80422783d60a420ffc4c7034e132a084c39f02121c540ff82270ff22594490960103ee549c4b189130fae0dec47887d10ef227142a44227844e232400b8c3702120e7c2d0c899259d0e6e4b1937a844f005c63e85a107360e7c0ff89f5002e1e2c61b85e318c25094ba18c79044e2e222d0c39b002e07fc3d3878b2a4e48ac65e8c788ac363e43fc439b802e31541cf81ff02122534c668950821f163c9c441098ac204241cf81ff002e16841cd8343188e1a8434f868d0a5a4dec0c7896311e25e14087943d1539168635086910d3e0d0c66f8ae315c2342c087c4230a5a1c549bd987f12ca258c49088df11e25f14b4e94492a92151c08780ed02b24d822b0c109073e1c540ff8691002e1e2c2b08cdf1a76342c21185a11a96549c3fc836512c6349447889132d3250b424b8607301516861cf81ff0d22005c2b08cb31a7515862b085a1196604241cd868d002e07fc1cf943d031e34622d0c561002e32cc6794561802e15845078cf28acb1c94ab9456182120e6c0ff839f0e2a12443fc89631226108c478969907a650b21eec707098d0426c84839f03fe1a4434c868d002e1e1408483dd18ea34f46a693e312c623dc3a29925287a10f48908d2687bb0e7c0ff8691002e31e40849909002e31843c2868d0e761a0c21e839f0e2a005c0ff83dd09221fe44b188f7224250f462a43dd99fa4f8c4b188f7224250f467641098d1a0f74c4783dd002e07fc1cf86990d1a343c084943d1a4d103686c865320e50f761cf81ff0d22005c34c88c91ab1042629581ff0f660e7c1a193e3280e258c47889132ec62534b9781090d4253da1cdc0170bf230da19ac6990e660c5618194c484eb0f94be140178f16519400b418f8b1e0d9200bc18f03fe0e7c1a183dd04ea005c19a8b7d062a4cd44b289631242247c489839b0c321a9c5958c5c87371ebc24899013046316a18ac1ff073e0eec1e08b15281230ac4fa831518b90cd60ff839f07ba1ebc172c73907b6352200bc39f0c7e0f7438a81ff031e14b49f1896512ba49fc8ce91e305ca258c489891f12421ebc00b85f1092209d42f68343165634bc19a89a9134a16845c24335ae861a9c61986cd18e90b9639c936a84eb07fc0c780170bda0e7c13a80dd05ca475c19a858f0bea30ac1b2c42326f64f049c44335802e17b413a80dd05ca475c3a781ff073e1c540c787a9066a144c9428485081a2aa462489fb13ee108c9bd852d30fe25944b1816f1242237c47892cf2d3a5de42a395390d4252141b2902c866b005c0ff818f092217c462442e583fe063c00b82e5092217c42f98c4885cb09d40ff83dd031e0e7c1a186192e860b9419a933512ca258c490891f12262cac628433587820cd44fa943116990cd6a188b3285cb5d0c30c81ff07ba063c00b87af073e0d0c2c785f505ca0cd41e0839b28c255321cdd43116ad0cd60ff839f0e2a1ebcb80873118b90b963d782e50a560e6c99a896512c6248448f88f112262cacb97953919910b96295940684eb07fc1ee818f002e1ebc1cf834304ea163c2fa85f30a56124419a82e5174e1cc4aa6947912a2253c412919d266a0e6c40542e58e2a1ebc39c827707b651ac40583c105ca25bc5ab882527aa4dec664433583fe063c00b85f3092214ac2c7839f0e2a0f742f687af0c7e0d0c39f85130ac21ce41ed880b12e625c444a98c911ee244c4a384852e5e0cd427584f1087a032c2b2946302a253c4453920a8ac3005c2fa8b7c84eb07fc1ee818f002e1ebc1cf87a9068609d41ed8b9b0be214b424893e3280e25944b183a11242247c489987f16562e3c4648b9e84eb312438a85ed0be214b42b0849127c61b84398873912ca258c5cf89b71372248446f88f104ea2e3c21192cf2d3a12b42a3869f0d4203b42cf88fe8b43144cc4585a08d9b0e7c0ff8691031e005c2f6878b0f0a4e4c9c0891d0b16246cc5b857e87bb0f740c7801703fe0e7c1a183fb198217c42fa849127c625944b18921123e244c5958b8b0d9a307a5c5c1ff073e4f8c4b1891312ca249c490818f002e17b43d7878b0f0a1a449c9892f0fa210f42c5857f15522dd2366c0170bda07fc3d78cd10d4e1b345c54cd1802e17b40ff87af0d9a4fba660c3dd264d2cae38a87af0e621a644fa951f0eae1d54aa696010fa6108412680f30b3e613a554d743185127d6bb688999b0a4dea1eec73903fe0e7c1ee83d90ac116861e994e68ac31ebc6a443dd802e0fec0ff839f183217d41f5837b0f5e4f8c4b189130fa64e7c34683c7b27e307a0c7c017031e17c45078c3a831f0d0c1cf81ff0ac216840c78715260e0f6c6688aa9312230f20c7c3dd002e))))) (q (q (q (ReplayFast.packedGroup 6 0x32faa43d5bf1bb115462a8977b071e5694323864917ae4e8456887010dde0b14abb8af89aab3554a438c0eaaef020c54bc7010f3e59e22a8cbd715a254e413589dd23325dec1c795a52bb2191c32493a1152e11fc22c89430fca1f24326823d0e021e7c1fa83f7076231f42a88e33269f2f341df8c248aa31e7c38083b10c8e19240268c7318f22f34612870d06660efc70b8e6d048a15425ebd77b0dde55dc9a78bd7072a0cb4a864bd78dee1bfc5eb557792861bbc98f4943928631aa9a7c6470c9255da4a1d34f128555de23f95c0a69f5dec3f286490c9a09ac11e86f70e02191c37783952aee0fd49a782f72b1203e423f950d274155de324864d04d608f437b87010c8e0bd4abb831d3289250ebbd87e50c92191cbd1838f072a5694635957708fe4e84bfe894330263a1a4a1c647176227244a18e2ab027191c324847f27421da4c06c2d31ca55ff6324864d04d608f472057a38c8e31ccbbd87010dde0e3c1fa83f12b4a2f341628e2b04062c82abbd77b0fca562257cd2ef1cf9250e5b989cb040655dc4a18af88d431a84598577b8c92191c365826b284a1b4404697a3072e1204bbd864d0dee1c043cf86ef0f125c743b88b2b07ea0ddcac483b118d618ec2f481a3164230dc73583c118495216a1d98472a5527964f2948514815f162348504af7f1204b6057b984d65092b60c26919792d9e32386492d822d9abdbc6470c9a530270dce211ace129470d57a59bea0a646fc57a38dee1bbc1fb8770a5931bdc37792c8a5df4bbcbcec3c307822f6abbdc6470c9209acbbd577f8dee1bbc3b84e6b9ade39ac2528e6eaef711ec368547f8c8e192cace84390bd251fa65fc6ff0dde132c7568d831d26568c65f57798e2a331aad1d5a31b6532fe2528cbeaee308741b082c8aedb0b546f9423b84be08eabadc24f04a6384aba8c6490c9a0cac18e823aae7f1bdc377876cae4b191c8db83c312ba385c8f182032a5632d2b8ac7910f121faa188c25301de0c42194c6470c9a010c130832904395bd6324864b0aea115a980c3c326015b065b6869116d15a3e8db951316615a16572869115d959e60c283b69bf737ec6f8560f8c8e1924b075645869a53daaa7c79f0f12553ab19c03b24b7093c9734cc18dfe1bbc66044d184ca496c24084d0ac5b0d34711560f980a57e63478c0aabdb0f4410e45519cde39cc30c8df901e20574400968f12c61544b8a55a786660efc1a84e499b3e151472455739c56394c14d8d82aacb38ac732834d1b65551612f925eaa73191c3248089010e1b3a6abc6491aad54d632386492f45356e2f78d369aaf355c34c868f1ab5355e32386492e4a355aa8fc7531ca553f6323864d05665306130821ca9173824af68df4a90f080c5b55485866609cc101934b265a0d42747ce250ca63a3aa3fc6ff0c8e1bbc3258477099a10e2a3cc00d2de951863489858a8b71fac2409366a8a30464afc54358f22191c32487890d96097c3f5942d89021b3a9f7d3ef18d1509623f8cbca83b304460286911815501e07493f182aa074a9f7c49119f94f6e23e92e10b854b0623e92c0a13f427c874829b1e494e7ea3f8962a7134064813829b1de54dc680d8ef5053640a2994c49118d14c9e83291810c3e464a948d065231218848c0512d8302071a70ec6ed2d8129b62488a6c947700fc021909d30f6439a518d5270fa928aea28880092db14bc89647c38e361a4caaa937a8c231b1c364809080e71bb4b22402180e628c4010805700a2184428484ec8c2301cc518802100ae01445128611148213b4318919300e628c4028802100ae13b431880530f8628bc2fa8f631fce4194a43987f14551f0e02b8053237a28b4ca68fe68c234c9c60f8611147200842c5896d245628ea308c05100ae00840399329146101ce30c802100ee015c029807b00e628bc30885372d09184630c936a8adf125c70e40738042015c0288073144a15bc2f88a410e92123427a456f80e62894010805700a2162c276848d09ee13d431187490e8a24549ed8a4080e7008402b805109da127c30c802100ee01d403d858b09ee149c03985f114824a442e14073b17663f2010c58b0bda180c5189389145e4fbc512890500421d249cf8a408043162c3018a31271228bc9f78a250bda0154010801f00e6008c946937b12ba49fc9b88a2d0c2215bc3e18a41254a307a9f7c5ed00ae014424693ef09de13dc3118917257228aa9f7c7490e8a290460f87b5329628aa9c4c60300ee01ec9c453dbaa8a307a9cfc72d0e7e2024cb28a38a713181c2dd536b80f601dc2dd52a38e7e015c028848d25454d863478c1ea64f1d0c3e09796a64701dc03d85bea6331cfc37984d30ed54af6239847d09d549f6359979e914b22941aa525b808658ca68bcd170be617d46964d179a3a17c468b522f8eee5fda90dc1932efd482e02980570b11472e1dd87fca377060c92450418c364102421c095108545ae02b9678a2c31c1c37a9874a283628c1fc512182de4732816d23d0ff93a26133832e9c3b1d2427a4d4f81625ee26a4c48d2f4934bea2d89729a5311c422b4d0d86665f9224ec0170fea1bfc24e97b699e71fd4bdf85e090231ed44084cdf8a5a251a0f8c6490f8a11543a298af0f461a2ca7e81f099a3126406d84f4999303b4bad4cc18182133a414c63f0e2a496c99a477d9052) (ReplayFast.packedGroup 6 0x514474885852b82348aa5ac6f70dfe52d46e2805328a213bac3dd8691d2557de7068e931a86535407495f730f661a474b587b812e00dc323864b298620ecc5b4e579c1a03a401b98d11d26350ca6a86470c9610e44ec849f033257dc04b80b71076395ca618e990c423a5a72bd87b04ae395a6f1c255049a094c71495cf1cc5364605b9683012e36440558de2b20b359cae78d6cb0f7095c1288e5d2b9e3882563c6470c921a643498ac6affb014cbfe45a588d213fc96885a49a873a4c323864b2cbe3a4cc3d8d42b20303bc0748d6a9b8f05740a78dc69a87350c70658fd809e013471a58f982ba21c2c7bd5a125d1350ead486f70dde18ec9a88c690ed6350c76658d182ba633e0ad8e5ea4bf090c92f92e8abe303c4af858cd98d212445f255ff838a13aa748c6490c9a08f2604ceb72bfe3a7a603c6491d2230247438699180d56f608695bcb1770d0c91458b7acda10e2c59c26b242d30263248c091d21628624f8438b1331bdc32386ef0c921b2cb608770a8af0534a2b55f382fa57cac48c6470c9610e4753849f09865a0c6bb588f8dee1bfc27758798c8e1924c3c587b88ee5672c3cc76926cd61d6323864b2cbd547e766951f1d5961a632389d8b0cf3af474d855f1b91370e1ed82f494eb29d4c3385530aae370ac33ce990abe371ac28c053023227eac27c0952c86211642280b4b08f1bfc37b84f0adeb11ccb7a584581d25932c19c7910f3a014c02b8584b053350c6344d47829e04346a34af990b22be2c09c47d1819603623e85c09a87191c3248d42affb044492557a383821612055c051015534a6324864b1a515e7676795dcaea31694a9385a693f71934325803f13f55cfe12d82ed24bd5c9604b80eb01695a1643688ab02ae093c1a68380aa671c5ca995679812a02d2b09c34f02550ae637f86ef0572069c2639480ac1f18bc2dd55d98a9e24daaa2c47509d554d6026824b105551863cf878929fa0dcca44545b88b25b047464d8b853e517a186c0ef11360c326acc0e301de362a49ac6f70dde5d4449a95450ed924d66ac86ef138224d4a1ac25f284935663c887892b4235643f453018f221e24a1a87e89d0f1a443478c7a998f36fc0888d9e94431d5c32ad245171515463c887890fd21fac0b4861085eb0bd4510855107a62f322a8ce8717120bd46638327164209c451083bb05fe192463c864718e615443c8878904064d2c44688cf2c0260a434686549d0f0bd418e8cc785ea15449ca945a8cab1fa463f42f58caa0f64324864d05ea0904bbd8b8885eb154432a83d90f221bdc38086ef0f120bd46ac87e90eda516a32ace870caa4c041dd86f70dde51843b88cc70a1630da663c7910f1215443f4864718e61c543468cc7188d51863238c730e2a3a1c32a930107761e443c485510fd21a3437f86ef0c9631f4a308c472cbe331c0ff8c36a8c3192463c872f0c8e31cc38a868d09ee555499a53018aa2100a32ace870c8e31cc2a886f70e021e7c37787890caa516c3b68771284a0994162837116424c045e646558c9231e43238c7318fe1a44c2c8c7f1d0e1bdc377874f2e7e1dc46ac942504860994a3083bb0c8e31cc3248c790d22286c50f85511ca639947158e411c1a3ae4077815b0e2a4cd44b289210caa1194b09820325f551861dd864918f21ec43238c730d22162c3e88951104a4cd2743ce871443287451085510f221e7c323864d0f1251843f487eb272a09a43638327065a024410e816906e2366c5e654618f12191c2a8879f0c9a39f4a2d832706562c8410e83c306e22f32a2dc64918f2191c639946118fd3a1e1f98e86a72b1e4432386490f12516c3f453618c92193412d823c81570104326864b0156044c01952c984e65f926acc6490c9a097c11e4d5781c62ec60678b67a5b22be643481d293cb1bdc38098b2934364b43b745518aa23b342a886f70dde2be44d0876d18f9268657c8bb118fa099c5b3816b072e1e7c964870107ea0ec417f86ef0aa20dec37b86470ed60c9c196830108fa4aec96289a12f3a27925d8c26725922d9c0b585510dee1e7c32386ef0c921e241c7955b1ab21dac196847d25765a149624af98dde4b24ad086f70e02191c326874f1aae0e4c1c7821f2c1e4d845d8939515f20bd416283d92e4a54d257cc31315f14d866ab838f2c1e19343238393043e4b24380879f0c9257641fa83b12cf20efc9b08cb4acf34b2473e55d98e021bbc16295352bb20f0c72352c98aa23b34ad0967907e20fdc2a892c917625dee720980d1d0d576618195349763191c3248bb5176e1a3c5d84b678aa21e443c487e716ce5762b3cc6f70e020fdc1f882f4a72b1bdc380879f272a0f8c1fb82f496cf193432385510dde1bdc3b6832b064e08743cf92c90e020fd41d887890ed61e443f38e2b1d9a2d9c73e829f1b0631cc977838d2d6237eaaeccd591d995706ae08e96ab4b56946fe4d599aae191c3248c7b32423562475c8eb08da11ac75248eb91d63adaa6ac6470c965352ae0ceab0cea38daad2cdf30cea3822724ce491d995686324864d2b2955de324864b0c0e115a745ce8b0ca6387a724ce410cea3a826ccd5a11b31388e3298e229bf73b3474986531c5532fe6fd8e0897af392472649439b6656fc6f64551aef61f94323864917ae4e8423f89430aa22b44a9c826b13ba466431d81a5034e)) (q (ReplayFast.packedGroup 6 0x5144032413380d6191c324804302662b12032c05b01d22f5c0718d5d2e7e35a4aeb8dd91b02136c6ba86750e021e7c3248d6300ca35bc1db8c1f073a06fc6b841338ca6359a032c06500825ff402d80e917ae038c6ae973f1ad2575c6ec8d8109b635d433a806b29fa359c32983f30f221bdc380879f0c8e19246b883b9183e070406c881b1b862eba032c0e900b62f5c0718d5d2e7e35a4aeb8dd91b02136c6ba867500d6191c32481a929fa359c3298c6c80b72f5c078806501be01ac20c86470c9219343c4803f1a36016caf882b91c420144051973f1cde492c71b810302f2194c755822b0ab6378409997fd040e36ac42a834f115e488c15481c11cba53a4754455b8c9a191c68d8e2100d6106437f86ef14ca36acaf3829316c20322099c0f100b637145eb806b0c9a191c68d8e2102f2194c75582692be2014401f80a32496037c3ce879f0246156c42c886903ae04cc0d18091090256a22adc05b2be2014401f80a32496040c032813c845703c402d806b0c9a2f5c3238d1b1c4257c4028803f0146492c08184190572019443b887d10a6081ca788dc4840f39bc01f822a82f303c43268bd70c8e346c02d8e212be25cfc71b8051007e028c925810300d6106415c8e6f00ca05e443b887d10a6081c6e2822baffa584c6d5420780ca53c20bcc1df00ce582c1e182068143582c43c88a90701027e03280691b59016e0718d9300b606740289851007e028c92581031ab2372202dcdbf00a200fc051924b02062f5cb9f8dd90c9a191c68d805b00ca01a4033806b007a1e4437b863d09be136c658822b1d3e373471f8de91c52101cbfe81bf03be36c440d8e8305ea201440388d90256213442988d110ca207443e843f0142027c900855b0bea1bac0bc83a110e523666d8864d0c8e346c714834f275a0fdc73c422b8c9a2f5c3238d1b1b7e137c26d8d332e7e01ac3c886f70e021e7c3248dd71baa36dc6ef961903be06fc33a88d910360ee46ee8c1f11120bd41ed822a9a67028c028803f249636fc6d481bf1a6536a63ce879f0246068c6e44d3381ba19345eb86471a36028c028803f2496040c26f84db0f3e1e243c8879d19e65cfc032806b08321bdc380881b03960ee417a97fd1a6636a471a8e1f1d16379c43e8853025658541a78dca9bcf582c1a7834d1b9739b41fb8e5a9a67014401f80a32496040c5eb973f0c9a191c68d805b1c8201ac20386490cea586460f88d31a6638641ed8b829a6701ac01e86470c92077c329881f02e634ca658c79f0f121e443ce8cf317ae5cfc02d806b007a1c0432386491c7a389c6f38dcb1d3a3b1c0ef84070ca619d4b0c8d3311a606fc40f83b902e632c26ecc47f30f136fe0518051007e492c3ce879f0276048c08181a31ab136b6b32813e910f221c09e4d5982760194034806b09be136cc338e9b027e101cb324bd781de03c43ce879f1ab264047258051014600fc9258bd70276393c0ce8cc78346048a5ebc051007e028c9258cc71b7e61446ec8dad17ae38e6b11884f10d6075a5ebcdbf30a21e7c3c487910f3a137c6798051007e028c9258cc7024a01ac20c8bd71c9e12fc31885ea9b5b36fc26f98510f3e1e243c8879d19e618647278d9d897e17aa6c7c24304aa095c1288d8f1c8935de767884f28f202da6a1d44b2ca11f3e22e922488731184912406b9d265bac74998750f9e10e40358eb70496568471c406b9d26350c323864b2ba601aa691c6470c9a572c68d92e880d710e4691824b1aee1f3c7498d4329aa38346ce8e370c4201aa6ced5a10f9d363e38086470dde1934709977114f901ae03580670486191c3268d9d1ad24ba453e821d06860a4c6c74d239aee10e4035806704861f3c7498d4329aa3834323864d2b9a36c4c7b8a7d043a0d0c1498d231b02363ea5696389aef10e43e795cf31ed10e675c8e931a865354ac4843891d75a2c41544399d26191c32598a11a863a4ca6a88eb0f9e61ec6c88e0d02ba0dec74994d5008a191c325959d087201ec26195d71b5a20ac0388ecf11da13fc74b8d772ca2378405b968323ee363c2ac94511b8936b601c803b006e64146af4d91ab4263f2691ce931a86191c32595d28f9f3a4c6a186470c96364469187cf2ba636026b6c10710611f3e7498d431b22348c3c887890fda3834a6a86470c9610e42618d7b1aee35b43e786210bd231a26c8c7010c8e1bbc324864d0486364412a825704a2092c7228e151c620874a7e904e9b23090c324864d1cc6092411e8e3e9a47348c70698d11d26350ca6a88eb1b22383407480371d26191c4ec96731d3d36467498d4329aa36446918e0d01d200dcc6888eb30d259cc72d4d919a46383407480370f221e243f698d11d26350c323864b1cae397c6d6843913b2127c74c94c31076364272fc7cf18d23a4c323864b0bd210e272bcd231c1a02c43c887890fda63447498d4329aa23acc348e570f9e51fc6344e579d223a62691ce0d31a23a4c6a194d511d6191cae68e572b8e348c72f8e9113b23a62748c2571c1a03a401b8e93009e530c41d80371056213c323864d0c96567421c808f093e02dc4a4800d052604ac10e962c9a4738347498d4329aa573472b95c701d200dc3c887890fda634447580450f3a19243108e5d0f9e095cafb987b1d2e013ca61882b1076213ca5a858d312256746c7807b011e) (q (ReplayFast.packedGroup 6 0x176e2ed83e313da2864bfa937a8bb726bc0c789ed14aa28044d7888107c61c3c021987124d225745088a0713e64674b9892c3125e17b42ed4a5587c61c3c3988035003a35d493489f930122842529c035134926be01a89af134928ee1ea832e935f279c1f1870f07b65bfc4f689cd07c64dec4ae919d13aa4c4c50c488193da00d44d283e30e1e1cc427c937b12ca247c3ac82ff007e010c18189af110226124d7c3e30e1e1cc427c8a3b26f6259448f875906060bfc01f8043135e262c1ea82c2935f0f8c387803f00860f6ca3589af07760b0a523c82530e128ee01a89a507c61cc430c870f007e010c4f68d6126f6259448f875905fe0c0c4c283c90585274e27c918089470f0c38d863f0406274c8d791b712ca223c25186ea93a7233c4b191b687c70f8c4f949af960a4c1a251c4a3054d26563d787d493271edc2f985bc92d71cec93e43fb878225aa1f1c0350086011450a83fb132e0c0439193131326294c1f189af13a6222c1e18203278e288a4c9c3fb26260c043928045132e24be506898515422732496c721125d0fee01a803f0086269450c87390f5e264c40583db13ce24b40c78985139a5f9c4f68aa1141a1c841fd8668932700fc022896f104a4dec185498f87b650da4bdc041007e17940d8492f80860114c8143e38e461c944c743cf879e5d620c7c017262100d601a8a072e860f8c0c789f327e627b2144c71b2722252a0c7d8e1140227cc0c7980513d9063e497874f31c2063c4ca807f00fa020404185eb051124be50a85ed006a063c18086f32f8e281a403c0dd0cb50f8ec708a00806b63844ca8619006a0f8c2f88aad125e201c2f543e3806a00fc02283e3006a265430c98e113e6063c2f5892f128a652c9f9897b0f6a29649588a54925f00d4c708aad261e0c7451d8992900f24bc0c74035932a61c44b2891f0e1e1cc430c8035100e1a346b0875492f7638452389f2900f1864c7089f3006a17ac4ca987112ba4674cac874f100e4a944bd8a4795124fcc523497b80fa020c30c874f0a4e184ca1e917f09f22952403d8e1031e265403f807d0102020c144c807051100d64ca987112ca247c38787310c32638403f807d0102020c1f480dd151a13dc3ac98dd05fe1a341798035051250f48fd4035932a1c3c4f9987112ca247cc6e87310eb209544b38827006a188c313846d0b3603bc4bd929e951b12344ca987112ba467430c92850c262a326b0ca0709f227b2550c4230a852a364fc9959140d24be39183008d3f247cc6e467d802e4f4a31ec4f731b9178639887568a8746dc6c291ae87df0f2c1ff430bafc227b2144c289151a17c454442898be617d4550418f93e60a2431e871d132a28643d782cf006a25ec1f789e70782607c4b289631242223c489869f0a86063c4f697e7142a1cc434c954d0fa653140af830a831f24840c785a1272627e4346943d1421150e34f891304e61ebc199820326960dfc2a1806327650fbe144863d143200fc022940b139a46dc1018965173624844f6943b0d320f8ebf08a14851328346db8db112ba478c4b189130c7a0a4c4ca8a190f5e0a24582827313e6273419983a902de0f8c34687d12a86549a1f1c63d051209cc6db8293160a36c44ae91e3143226544e68333075205bc4978a11233a010c02286670cca1e2c3798721142a617c2f685e1140225b46b042898086011414486670f1a60ec4f342899b62258c489899514321ebc34687d10512163c4f942899b62258c4898a19132a1ebc34687d10b1625748ce8965123e24bc31e871d003a279c50889f905120f8c3a386af0f8a2854398875730be54a417f85ed0cfa0be490c858103660fba6dbcdb112c6244c4b2891f0c7a1c744ca8a190f5e010c0228343002e2834a7086670e421a343e987d102be00d44f9897b142a1674398830b0ead36c68cd863c925f18f438e92390c7a1c743fc8a19125e283402180450d1a1a4c3328dad8e422852497c965124e265493383d9254a17b403e808100fe020c33591fb125e356621e8a648c7b27cc31e8d59130918f66d683bb0c7a26126d6ca19007e010c6d6898b04fe4c3c1898a37058e2e2c395872912ca288cbc78a329b5b265450c87af007e010c4c2827f261e18f41898a1507a20b1c5c589cd0e5225944b18333141a24842a14dab8e621c3c2de4da98bea50526bac487276135c61e9955a9ac7080cc954d61a87a27e26afc4f92aa92b163498ac49abb164c3d987d49ab30f2431e45cf8e36173a699d015069e40aa658c19f23710a5638e84872f260a54b494bd78f4a4fda5d7d2e320c526564ca8a1c96c3056c7c74a6581ba5adcb7449958c2e4e0a46cc7150e3a2652439d7e114bd211638e92c89037025407088452929201e2f688070b5a18d2403c3e90bda608c8fd96e90e0e458429392848c7b0c4cbac455b80aa014438386fb05f90ee6203807111b652a421f42b981ee6052115c0f7065d081ea81949b2c2905e6073967c82671c5caba40ab8f5e51ec3e9409f80b63832032c407013d016e034806b01d2038c5eb805b2bae35746ec973f1b0235a426d8d75080e19d40328d610156358c0868133088613ccada413389b635d42af84df1afd02ae03584db1aea101c05584df1abe35fc2af9667126d0196074805b17ae575c6ec8d8101c63574b9f8d6909b635d433a813300a2) (ReplayFast.packedGroup 6 0x55ba541c717326529de38b93c894e70ef4adb4a6d8e2e5d1252fc5f327b900d60a6803494b3041caed4a5388b6598203ec47300f90ae617682b8948714e4c3e456f8c1a15ba215c723085528f600b951a86e3005c1b84377802e0dda1b9c01706e51eae00b87aa946f059c0b487ee8caf1c3432b493d8f6224f2519c7232ac528a6ace920e9447549c6724a1d8f5e548250cc03d2c4d285666d806a942317c48d64a0dadee187cbc54035820a04aa003c4a52d7220ec05b8007002200d2503c01d056a346c0529753033a18223e7c0f10f9d2806252874893f30534082855f12fa570a459c82511660ccca8986dd074d27ce1898cac93db1ed4ca546ed8dda1bcc27745858f0a1e2c2c249e780ae014c29b96ac93c3252ca9b92ce939b61c491e9958840f077c10349c985a6091ca694375802e0dd24d9c039318126be96997509357005c91449a58e464c9432485a9263a55a4173848d2af91ade35b931a93430a74b92499d803a47ca4c5c01d2c9517262af964c875717241d548eb806e23aa4c2c1572d0a48724bec84911ae0334008843e8853101c22d842892f7098c1b3956b29d524be231803d01e2056c415492d806e038441148d982d204e400b94eb08f216fcb2c87dd2d02103c1ad487382d211e42e185bb0fc61f743f2967706b653ac29c96808f8303a40788f1e8f7700743a687c508aa1a2cc7f8cd1046e49ac9ac81470b1102ee14f80ba8e9303a4b28473b88c611ac8ab4737807200dc76c470b84920e1cb2381408d6b1c9416482c30dfa07dc4d046919a0a1c6414983990d2250ec46789632d1d1a46682871905260e64542968f0c2b0ef4139833304061c644b2896312ba248444788a123c646bc15180632b4e0d541d4846704a6055c6b645db82a6054488043e3802e0cec1bb43c9aa4e4ca42c68c9a866b054c09f4283803a024495f82690fd1063e00e80ff23e24afc3f440d18e8e5ce4ac6973081071c8435e96c48103007402992fc80ff039c068407d8aea01840178456808b450c78a84a52271010e9c8972280831c8c39d851b0d6a1daa01fc4d7039900d601e84a508c64eba00ec283002e00741988d70803b007438a863f031e00d4022807d143a269413b804310025f944b183d9007e261419a8a15321e497430a8a010f5a2aa44fc403f831e0a0c50e804107a200fa021c18f143a011402083bb0782261401fc283002e556c3ca803f00860f8c1fa88150dda1bf4165407d8bb62862022c3c913cd0106141804100864c2a00ec3c9006a00744d58045050628cc9fc898b008653843908a3706061ccc00b98870ccd00761418045003a4fe4506401d8506010c022801d29c2283200ec9850e160a0c98983c114a600d400e808104721cdc49d807d1b5a283203ec283002e063c03f807d0102020c3a7873306061d5c52c868d258a2b3cbb286908e6f20943fd470b8506010c022870b29c223622edd31305050f3e8a982db21890e7e38384ca86030c0cb884283939a0c040c7839f15ce0a0c51e9635031e00d41cf89c9050628f44e6895d23c64d04a1b4283831e0c041cf8ae70e1e273401a89c90e660f3c39b8ac10bb626741418a5f26f613e4b4b45db831e1c3c01a89c90e6646dcb84896515aa247c3ac875709f21a342ed8a5e879f063c01a89c905fe0c0c1e7899c8e6f063c1cf80351392273403f807d007e011404080830e6e297c284848d0506132c4ce8727078609c48db970525891cde1cf818f008200fc1e5897b03522a0c91b8ab28da7067c873439f8c2e0e7c3a483ed327a2862302c7952e3d0e7e3e487490602010c022808101060fb430293ff256e1e14369866714da2834508839f13e519a63dd881486171eec9b6430186160c0439289cd135e0eec1e58985010200d400e8239264a0c043928723008a265c3348a29136629dc5398a4312fa1cda334ca0726620f6418087250e461c2c02289970cd225f4686466994662a84511430b935e0f2c18589cd135e0eec0c78043008a19a45068a19143a279c390892d0cca4a3c19989f314221a344fc86412fa919a60c78a0d143228744f38a010e4224b4334833313e628443c2852d0f6249741ec91ee861700fc022864f10e61f044f9892f061521ce4e689af031e0f544ce8a83031e00fc0228aa110e51f0639e864f006a007404080830e4a5c741938da70da21f049da84d727ad26be0c789af13da653c4f049ed86021c8c0228997007e010c4588035003a020411c9325134a261450689ed142209c439bc737094526be50c89cd140e1cf4302808100fe0e5c4d7807f0106170c4f99527225d281e0c78a1c935f281c4d74a89a19a3c2414f907294db29b455e46918d222b124bec03504ee09cc4be46918d321a4456d4a598086011433486670e165c6252ac34f069a3c2a503c04100860d241a58f86935f0104021907b069e3e4a440c34d1f15176e02180452f0112861df930687c70f54bac418f8792063c529888b13cd063e01a89a50792063c1f1870f008601144f389f3130a0f6c98396ff0e560eec4e694e1002e556c9898a0d0662613450c43c98796010401f818103510a0e01f804305060f24ac0418f87c61cc44d78a530bb60f644f989ed031e26148f691dd246e28020c7d37b12ca247c447818f139a1c3c022827106060f0c3ac82a5094212941e58e690dd5)))) (q (q (ReplayFast.packedGroup 6 0x480266dd1811e4612948b4400788c6001a544ca8926ca336aa81c14502d953c638a955ea9d311dc29354418b6a5102a73c0512902028ca70cd7729bb105c01954d581f63a22330c7a50cc1534e2d6930284ff09fc32387290e110fee13983faa4b30f5459a493389f2121c3ac893b24b263944994e9b80a23a6aa61c407118a232ca658440a96b07ac10d524b821a11a4ade9527249552a612b803902ae530a2a0c15902ba057c7bb440f8bd6150420a81a3081e132aa4dc65d2d46587aa4ac04b05f603340008822a8ff015c23a98b2a8f703e4028816b131551e631097b4a8d7236c4205469820a56d2a29c08b31055146016802705214f1e9e38708a8971d34ca054418b6e3724acc53a58e9a4e929e1c02927854c3e9878b0ca6bb4d7498e84569693200c5a38b48974b0ccc5e64b4996922d4a5cecb9d0bea2e925a3d4410be217cc5a3544196b617bc5a854398f6a1edc627542b8c42401aa0ac3331835502e1ed8c36a7ff32742f78ca69d075c5c74153fb81ee02429eecf7f1ee2351c7b753dba066440c31090fea7af1974a9753d381ee10029e4c48d0e8a13ba5bcc3db16f14f1e0f982912787009c1a053b387b210028cdc5fd23354ebe3da8cdea75b015412f8090a74b03749cc539384d20cba9c8c58b2f9d4e1e111952f07261fba0f6c1ed04414e0e1998c18967b14bc2968b3c969317d45a4537f83720ffa9b6c5150a1e02425f5d36d0be217cc5f5536d97e217d45f6535b97fa2fdc2f78beea31b46348c15359853e4d563298b18a6a70224047832ea68f3fdc80390138ea6404a348cbe9168a1a4464853418f7e4d028bec61f0c3a45f29a0d7ed0fcd4c3e9878b20a67f31ac60d83db16fd4cb6015803105214c76017803106814c6e047808b0b754c4e329931188ce51a2987c3db15dd4c2e19c821ca3b30e3c1f5495f8e9a476224ec49b0939189e313895f0ffd4bf6347943a83170cfc0c583b2a1073e5c1a69082a5ef1c4427c875ca5c714b42438423289a658c97189230c3623842535141a2820322971c42326fe5132970c3d503514b5604693faa5a73f7c2528ee6a5933b8c2528fa4a58b099413583748ddb145c18f80d70dda1dc22cac5950b224a7a960c71109f263ea95fc71b27224e1295dcb0107822f4a95bc3d323894acebcb8adea51f0ccca1c4bb38e6a1cc45d9447b88f6103c21b45df8bbe045c09c527d81d2351a935c26704c60b0a931c1072c89495e1b88339047127264e4961aa4ab00dc075922483b7076c9668adaa4a71c4448f97570dd5492e0a985a725ee0cd291ec0ed2ca122ce1df88b2a403594c25294dca393191c3d287a2910f17c4900880d101e24348e440cf8e525b12007c24729a6211c067800d001e221a90cc1692ca9484e0868557027d483e1ed9452a41b09841b852058f7a1ac43d287e8a40325d44b385f1288147ee1f483fc90231cd440843478c7e0d3c1a397470cb147ce0af9610a3e3121cab0937aa3df15243ea812506f60dca8f6c2592f21473e28b95aca1ab473cb2140a7814e03227c0c285017e05fc99d4f0b88fe149a513c3032e75273e247841693131c9c3fb870924260a3c86a803292ff00dc01d803d00723e1476d84c31f0125a61dd83cb07a60f544e7897f12d226224e7c03700761c745138f0b139d289e8db8963114240ac8718a2692d325a487151df8e1e498ccac51dd8d7a1daa88dd0a1211e19d4835502b807600e481550158e2a405499a4f19807a3c6488d51af81f60cba8d1c6032de2468c31c51ad822a5cb28d1c50f1339466e3d285ad0f7e1f9c3f586c30d8a0e548cd93a51a19466e2d696bf2de202028bfc5e90c6d45ae39085fd0a2635cc98f86bf2a7636b21cdc8f1073545863f28402a2af0e3c55250e3807600e41df98569e3300dc01e80391e3206847cf504f86aa4cb4153502b91e22284bc2878106a940566c2901491e714b4bc288f311be00dc01e871b2891405601d803d0cb13e3e4b298709e1709cc1538ef9911e259493a4ed981d6091c96a97249d6f579c1a7887d10a600d22a8c34b29ed007600e85509d530074af94e9d803a5ff274dc01d2581061600e8184952f007454b4e97803a4f6a308c01d0c21127600e849c9d2700748b54e91803a63d2330c01d0cc11dd600e87749d170074c8f4e83803a649a736c01d285539a600e97d8842700741094e5f803a622a304c01d0c11397600e957a9cb70074ba54e57803a4952229c01d08a5392e00e90e29c7b0074b9a4519803a146271ac01d24ad38a600e92e09c3f0074b534e19803a4afa6f4c01d2785063600e818c9bcf00748f84de1803a57d26efc01d2a31375600e91de9b9700749ac4dc9803a4e1a6e2c01d26a5370e00e935a9b7f00749aa4db7803a4d1a6d8c01d267d258600e89609b5b007495d4da7803a49aa6bbc01d24a535c600e924a8a7b007429e4d61803a4832686c01d240900ce00e8032812300740484ab38e722aca683c0312cb9341614e82991df1339622d83b899b73c4c14d908499a32e1c1ed8c22960b05140e74ae7803a11f48d14adb82a204f256ac7bf32712b3e2fe94e68f9f013c3e74ac581d235da560c3bf1a191e9e01d87a684f31b7413c4abd892230f2559c7b71a0d2ab62f892b290e75bac43947bb8c261eea0bcc04902f12aa618d97749237123448d4a8d8e9a) (q (ReplayFast.packedGroup 6 0x5b16b6287df2def0f4c8d656c5adee5b14b96802f086d5f9e2408e948fe352043f880c8afcb041c7d957d981d202dabeac61707da2062ae0d16d094a3c9a835c24f049241aa3aed5c10eb95f3e23c93d92fa65d743d29314af8f121c0214bb197623f9abdac155029e3dbabd4c46708c24562bd3c15502b63e4a583c47d09892bd660f8b072dfe2bd2bc8ce1f06ed5e3e2f485b8af1705ac2dd578581c603a476b460986721824985578183360ff29afc24726bd5b163d287272d8a0454a7587e8aee306841ff515f8ea6457abb6c1ef04715d96434886b25b23b3ca3987491dad5d667289203268e5c44babc1d3243f487c3a45753891a5af296ed2dd21d5370e3c4879f0f3a370a6c3d76d1b0d2b465688122ab8303bcae0574b8e560b22ba3c14f02b63f2aba2cfeb1f8a1d4c7ef52dda14e19d486e4f419e824b72007c0e5001d5cee3f4811506b55cd62f596b8ae4b5244791571981f60a0ab88cf091e4e1d4c78f57059f163ebc3a98fa4abc33ef47bf90332bc2406a5d8c14f1e462ec47b156f7802e0d8c3f456bf84a64a7ab5cd18121ce1d4c8ca440d881a43aab57c47d0a4d5ab67988bb11dd55a9e07b8282ad471aec0485203a40640a2b47c497091a17aa090d4af02415a2e0e4805101b6048c3d196af0e1159f60a8800eacb70294064439f8dea0e7ab2ac5d70bd558f6ae981a32a75124e24980aeac27012c7ed55d38dde1bfc26344cf8dde1bfc267530ba6160dca9b2d58703164d92985d30b06dd048e3cf879d0245436e140853c9c0f387c1b94c4f8f661ec46274dfd8c92381c6fe8db92b4a157c62750c7811e022c2df507988ba11ac86d506d82ca55ea7dacfb520f241b412890c6ab3705ac1cb54d9811e5362954d5d30e1e4aa43ff53fd84d24fea910c26127f5449eacd988ea2331bbc38082caa0ff0ab415d8708a0eb1bbc38082c89ed71bcc9fe4cd58d321a4c66a4f699ed63da215fc1eb04410abe15f82ae9f1b41fc893865322313de601c8f7782aa4a7a7b9c15502b63e32699cd331ee63ddc1a48f789f2b4fc491096229f073e0c83a8f95069a41faa6ec3d51b6e0fe27c1d07506960d247c154b390765a0a876c15b2c7941d683a8f8d069e43b2a45c039007a00dc76f4edbacb652ccb2a4e519db639427b4d6131ed205447bb50718f4253727dad07920e13c163a786490d96522a778c04d00963ed276dc0ef1e09394678280f301d63bc2709c039007600dc76d4d6b80d60b0c6b58e471ca24d64709537588e64dd283bd077049e095c84d43dd8dea0f72b3cc09d16cd048e0918d70a62b192c98a567389e213b424a8456accf03c4bd4473b81e20754436886f105e1f3c39d4fc180963f027a0c0ef1e814b7696e8f40ab872be4ada4f6b82aa3daaacbc14f3072074a96ec0f32b8541e612a824d04a60db483c50d7a43a4b74b2141e9acb600c40f481209763025490e8bb110d60c0cacb492d812a00dc417892d10760c0c05a50d1a1a2435c22d90daa1a3119c23090d0accb037c2938f04a0e30db4838566183da0884b2ac64d0f450db6121836d214541c6127825720e1593614c8b18a9eb093c1a694f4ac97061c01955e1869a5162496d5e112593f06027804d1f8141de83b8251220d405e02a825b012134ce699834b069a405ab23c5572c8b1564874963b89ce43728c6d2b70f2a504a8bed17d231958e607680e11eb9575601c95d4ac67095caba4b618a822d82b16c0ed01e23bd2ae9d5d318d1589e2ad96bcac3f0254b7b547181e251c2b09c15702aa05347db4d5181e2438234ec6a50d3a1a546a855f79e3e59e47ae55f5abd202d404a8f54a7f701449fd55f39fee3c2450090d88037006c06455f180aa0242af0d2d92dd95766aeb918508c245baaebc46b08ba45e2a94cf4529223c228f2c26104ce0dba812d52910993cd600b83910fd93c1679a80e901e23c1279aceef01da409276acda723c91d763ae8f3301c23bba768ced51e6a03b40738ed09e6b3bc40708f349dab03a407880e31da93dae0ad814f1ed551d602880f5012151c60718f5c9e8351d4a388f40aba71a4cc1055ad84c2099c1ba4ed388ee56b23aec0e901c63b4a3adc75d0dae1d6a510c70f1441340e39898dd2872340aad6c0fd2b595736c6c8526ab8f1bc438184cca9eb055ca7a8388ab87039479a446f80ae11bc04849c9829e27229aac29b26a9570607280eb1da156f601380c8ab6f5fec4344b6796ce0332ad6c01b2d1156a60aa81052c7510e60278438ab3303e4a74557b82320522abac46d2bc155be16b8bb0a6b703f4293492f909e24ba8e8c723325d35b639489c18f4a474232dc9c1063a196a212c1552c4635b4429800b119a10925f5cbeb26b555ae0b285baaac7012c01c88232ac32164aec85baaabf11cc2ba81650b81556e027929eaaab1564549554d87b62df2765c7030df213c2757ceaf1c1e187c76542cd88c60b32a9dc6ef0dfe132aa9bc8232a534b64b2150ab802e0d7c3d150a5856a5d4a80ec04f009a4072851d0a52146095412390aaa1474294851824b218d4296124825704a64292a90d0ad048e4322a8dc15b2c6554660b28e9296e3095cbd342ed85da22f612d823890ab2f445f783db16e10f16bc3839d10aa22f41e2540d829a2e4c6845365a81a00ca007c2d5001d48060a8870a802b4bcc2a2800d002a) (ReplayFast.packedGroup 6 0x206e793917922da03347b343ada9165ea412a83ad103605547718fa11e52033652980951096033240dc009105e47dc411884711a203345298f54875b00247d18f1d1eb2055449643578aea15c437c856b0f7e5f4c3d291c90fd20d5c78c83ad2f9d110e78e94911eb109663a785b102f6212455f81a50972522c24f80650aea16cc12c8f8b1e12437486c90d102aa03a402795291d36090c1dc4259834a12e4a4585750b6609647938faf22f245b40aa804f08b66304121830506123a6c40d8f6684b312f425c89c1034a127c0cf825886d7101ca65844284b3522c2ba825902aa5e9c7b88db51dc63e847d18ad50e92101c1b5883b1f0e232cbd5425984aa15d4bd480ef0b66556c005d7a9200a3c748ac874911d620ec026800b0012232c85b8e9b2f560964847484980ca15c48c1857502f606942d8854f1dd2069caec970502aa00e47288d511dde212487090dd0c3e013c0ea92e710d21a54b374eefa30a45e4ae0861f08660754202986b10d12126aec88489dd3460c24f81a71aa35764b82815500725c447288d511092438430f90789aa346148bc861f2c55212612a87532ab645ba032c17b033e05ec0d285b30b62153c0328fbd0e9e480c55f8d511dde3fb47ba893710b6217c767884911ae3ba43ae96650972136c8108a5320453ba6b28849f2d5e03e4a398f329aa33fc477a80eb0e6e3bd47bf9069126e053412a885b10be558c21c8ecf08ce415cb28993b20a101963a785b102f6354455f854f2eae037c07480ef0eba149c7738ee909b612e40868f0300ca3c02babc17b034a1d3c2d88d51157e5d5aa4ec86910d62164767949d027d6146b5780f930d13546c1d80ef1aa15d5e2a797571dce570c7755757aeae153cae1814f03a621a442c89371ee15d5e0bd8fb32f6a5d5c24f9847a37217aac1dd2030a9e4d1cba295c3829e0434ae158238c3e56e2c02c93725b65942bc6c10d2b695cd6b9295a6a5f34be4276521fa43e4872b63c30316614f1e3cd93c6aadf038c0ea400781da001a506c0f114192366b7588d8908705544214b6182aa2d82a4dcba51849473e39f91cea427057490946ed8e821bb2513c713144d27ce1ea89f2a9330914a4c5127a24e611a521c26529351ea612296c68d8b1cfc3d440cf8d8a033a24ac49514852b2638b8ac8831f11f40c741f18c2607c29ecc7112f1923ae07488ea908703a442147c38e5e1f0a734c7c51cd14c86775829b1fe52ec67f3910902a21c2a440d03326423dfa2c4d07330462204864417b8b1205ac5d8819702f60684ab796d90b8611f423c93d8aadf2ec42c4819706c616c43f292892d720fc44ce80f930714f662629734976316240b58bb12db2170c23e96b8976316245d880510b621f944ce80f92d712ec62c48bb103363c6286fc1cf2e4204640194f1987e260e25d8cf190eba453c7918fab20ca439c5d88f629e330fc42c44bb182aa55ba2c4d3d903423c642c48bb10a9e41947d5900f2d72437cbd381072db2074c0b2886931623f9a78cd8050b124f643a783bb08fa4a5c26d85c30296439c832910922d245d478c80ef04a6116caad580597625bb42c4c5b30b621f249ec854f0b12601407a8401037e3da4b5c93ad0e1560165d898510b132ec43df85b10f924f643a7854f26b61304309980500a2028c26d8401037e3da42c481230f32372cb0b81ef0e1560163a785b127b2184c94b80fd0b662ec41dd81c900a615d40488243300a3c64c2b983ab00b3454c02886925b2403ca398f62b0af013c0248f56b0773df48188f37204e4134829815701ca3392b76c6132dda0722b62cfa521fe4244b4293f0a1bf03bc07890dea7b33b0cb628bb102f661d48328e512e6a60ec0b496d90f7e1204c338fc930ae4f6499381d510d63b3c791900f19b65942c2bc1692db21efc2b38ec530ad61e61e99228ac27013cb0956c5b0ea60ec0b484c52b8e11e4ace85c30f7e5b12c2bc7df30ad1be637c870309e961d6c1d847d02d2170c3df83d3080248a4b96811730ea136c0e28588b0eb60ec5d883d3245261a630981c8b0cf48a42b5801706ba3b143d15857aa0e0d748d6582fb05e1ffac28c61309da15d40e4584d8f4a1b143f453d9a7b2595c2c4583b976206aac1cc1c70ae207325d8cbb103721002bf5c7852fd55bb630981450aea651c2e14abd957a31a286acf231f563d8c86a8fe69763066c5d8470ba2123f9c38590c0976310040da8bb0a1ab435449b4bb18eba41945d890e6861b074c186886904a64b6478896ed1e91608e7e294571f153ed68538fc50e1643221b6c36d1f69608697c98158c2613b21d6c7f7075960169f881d302b63e42bfec461253d5d9649b885910d24fc205cc0b906065bb2ab7c0952add457e8b6915f21b15c9612990ecad5b5ab4bb281d2a99b3ce4a488ef4a8fb1234ba084eaa0f341e44384d4381da350a8c1d183299a43a27a1c70703ea369a6add7251ec51aa623586a89a2b038c0778f4296932d245a38b6299a3334463f4cd99a2a51f46ad8d4499ab335466c5243a482490c2f04cd38c96192437f86f732c1330e6698cc50bea330a7e4c15b029e3f22776c299053a3bb21a0d62f068207cc1624cdd84c2337210bc1551f21033e10b80ceaff700e499e55118e6250e4a888758afeb1c343898b1899bb4c2c1114cd999ba3362bf6c38f0805))) (q (ReplayFast.packedGroup 6 0xf2c1ea83d30776198428b873f2c821a444028b3b16b62c6438d84872f9a4cd2402c3d507a60f2c34885eb077649d44b2895d11be478c464871d04e62b041ec83d5100a006c1c9840091932f845fb8c0508465a72402c2730e3a0eec1998ac107520f640b7840103561f8cb7b46619482321c5ed8c9116622a8439f866119691c2e27b83cb07aa0f4c2d887c900160eec2c5852726b6037c1d691bd11922ce4465870b1a5a2fec67c8b5f199e0ccc8db8289108a258c4028ec119bd1c2e38590e71e4641943ff8bf316ae0a6c4b188a12e69232e651870b195523261d6800b0776219c0b7975f30a11c0e4df98350e05219e6078cb716d609cc19988c924e91c0e27b83cb07aa0f4c2d8800b0776162c3818c5d18ce1c2e64185f10c451c0e6078cb715d62dac139871d15820f64200850d1339019603584191d1a38247558d812c523732005c06500161d3c1fb939529fa0f4cc2c8c072aca069476146f19e3e416c7d290ff130a4242141c2830999162602896a6888712340ff4283891e5daa005c00b0de20f5403283f707e60f4c1419481075a1d3c15c854f0c260374be5935328a65cb42e181ab0f9206cc1abcf690e150a0e24f83d50e9e019415c83f707e64f4c02883cb07a6255430980dd2f964d4ca29832f2e5a4ff42e1824304c21f243df8283309a0d5c993933f0886451c824919f2bae5e9c4384357893e067c0d3897f039615d4aec83572c5a162480e9033267a3dfa2c4d5d92f4e162443846f1801601941f998208d3b14dcc054357a1720d5c12591848cab038c6a34589af4e074c30f8fad10da442c8bb94a9232d13469938abc88874cfc4c88c6286af45bc82d8f73009e1f0494f42598e1e4a0a103c7bf0b66063a0bdc70f040d002e12c800b02f6067c3a7806507e6066c0b4835707aa5234a2943578a9e110a0bdc25902f601941fb83568887137c86a435788fa03fc80b854f0b861f245d84259801605ec3a7806508fa535c0cd849f0366356a0bdc19f0017002c03283f33091002e1e583d300ca0594029847d1b9236dc00583f3077648a40b2805315ce09842bb85752b16379c23e80ff202e1d3ca6b848d05fe06ac260929702f5081e32a875882f71994bfa80b10aea15c42b5895530725f2c27094e7278e07d4137817b2b0a4c3c58c939d15e905ee44789651715002e03283f3309201940d283f700a60594573824304c2002c7f88f7f2066498c80d400b8e9e019423e94d7093e0fdc55f84b9034a15d40b280531bce2b9c1218261291605ecbd3800b2f52013c94f80e91dd63b8c78892631df905ee2ba816508fa2afc25c948b2f4e3c9c8bc916d01d20962032c17b00ca081c0cf809f0a9e37b470695c31b9d081e03282072a3e05ec3a7847d157e01ac01e96eb0dee1bfc2a785712dea0694a85849f1ca63b347068db31d4203bc6c797a902aa0d5a103c17b033e1d3c0bd80650c9227742409539275a191c37b84d1299206940d38e651c8238ac6f68db32ae6081a1b5c7910dee1bfc3ce87010f2e1bbc3c489e5034a069c1ea83cb0c264cecb4581471ae10b5e9a282d305ae3cfa186d0c91f8a50347c5406582f6067c03240b98de21c0c265406582f6069c0bd984700ca02e4b6c816b09020c34606836a861b019488b80b982f6069c0bd819f01710c1607c96ae8173162424f8867299a219c34e857502f606942b880650fca16cc240875d093e014c22184b92f4e54a405c8309060a0c3205cd48b0012074c94f886b1d9e2b5422d8f5501723c6a221d7a7093e04044658443275a0244496826512fe5e9c004875d2d8a32c622e929e90cf019434e81bf10cd2b5680296511e3924b61299520919743847fb90e930463c22433c7e508011a760bd819f0d39212e9669468817321a443592d91d9e02e2424c61f03a90dae24f8f690a9e21248148ef501d60daa424c8491f8a3c247fb80e92b851a76032817b034a069c34e8737adc617aa34ec7e51ed216cc3e4854f093e1a7439b8f69090203e474d93ad04ca57847da884981de4f740e9886910d6216476789371f665944773469d9ca21a741b581d310d221ac42c8ecf10923dbca4e8ee2909324dc7d9923d1dcd206e6d397688d3b39447ef905b2b86401a2c4d84702f50dae7bf8ef51fe260147de4177a0aa0f5c1bc406580ca05dc3a7861308fa05ec55f8c0d27ea149c25c948b0b8605940b5814b011650f427b83bb0b16153c0cf96ed09b603741b597a92fd65e2434e92a907a60f5411f82231f8263042c447378eba54a4b5694cc86d743ac7f590691f5e03bcbb241778e6e01940bd81a706d6014c2b585770ae205940d2955f2fde170c0479705240605540cf9347020e5c4404b8e510bd61714c05975922be05dc24e84a510ce0e5c8c290ff295245ba39bc17b034e1cdc032955f02f615c40d29183093e153c6a892028e6f05ec0d3836b82f6067c728983a819b24dc4be885e80cb16cc2d8817b00ca15d406683ad034a1d3c9018abf093e12e41b5904b1dea41a482b90511e72530ca59436ba4063a6c121904b0e6e3bd47bf90692052415c82880eb2986096441d8157206602f4131937086af013c4158071118e236c1b54259809e3392066c74f0b6205ec4248abf00ca15d40d2854f04b25abc06f80f906ae03321d6ccb10bd5033640d83ad1e12437486c80cd1e89) (q (ReplayFast.packedGroup 6 0x4a441f483e507b217b445881af035a135c26984dd01fa2aec33184bb018e142c28384c107ea0cbca298261176628f4665907106e11306283850b035e031c26084bb01fa13dc0d6840302ce2f644c592171ac20e2c1318687226619943e3868925dd330668a81d310d24b6442c8d4116ce51cc006900920060e147d84abb89ba135c0e288b1035e2aec7628d511982535a6a8c767064e29c255dc8b1035e135c0e28abb19824d6a55dc8b1035a100c0b381af01fa262c26e981d157641926a0cf2f1ebe3cac7ab8d35821a0e12695c5110a2e485a688cf5b0c423cda687c67f27fd33de0b1957a99eb514cabd48b191622b42672d1c5322e1e5479a48b1a52206ec0db84d7231245d422f88b0819b15640664cdfab1a52d4b744ccf829e074a666c2870e9a0be2660c459116132060ae814f1fc125f6b5a942e916341948c48f631fce45d40ae80e303a615644be886e843f0c9c39288b1059249ac140821e97b31434283899c84ff1d3413f4b4b8112648a5a0d43910112cb659683c317b1026e04d80990dd51a263448b41169632025a0cc7516824b725a5d7f51a062d2c67f4b4198ea2d0414c911a97670ff41ec80ff05fe13dc6f38db7202e3724343913319822ecc9774ccb867204dc1b882610121331617d886897672ecc6408973123e4a6a660c35718e92d0663a8b6b16822d2c9524cbb81c62d9a655c15f2c6532a607e965a991b05447dc4c83a6b606c2640cbb3101d2fee9a994d697f31564acb4bf3844e0a440f983708b331ebc2cc98d6841b08341b84bcf87820f0c5e744a38e3a128a5eec5110a2e26745d887ee969725d4413896f104a1fe48ea8b4a97631da42014bab993e32546408a691956322c39887b724a12e567dd90530ab241724dbc9b719da164c2c68d10874b0e944a345db9f92176c7dd4b8faf360dc25b2d12b207618848914b5d8f161e4c3f34b578c221f9a5a9c9d912ed2ce6290851b012107ae0f58b0784c24f2a57ac25126252b56140803295a341948c4861d23252aeea409189201e3d8c55cc15d155f038cb3c4a7b829e2d9a538c0fd014d29a633f8cae94a31c949364a398de61bec3b84a13b05261624f2cb912816321a4d1c3e50395226e37b86ef31321daa188c15b11360c424ccc71d04e61df24c8cf9b208a58dc7e949778d8a5204464492d9e5a0b547e148cb88ba118c8aa48c98e7e13d245dc8bb204e03ac77948bb81de03a4783486782d25fba402c48108fa1dca330c479160d133e035846708b63a7a1b5ca711572108c528426d8cea284a103c26d0c2616c4103879d0dde16cc3df920b100a3aa4330431f8bae279a136c26d040e1bfc303869c84db081c3df800b04da191c3ce87970f120f541e994472cc238aa136c3d5040e09b41fb939484db2554103864900160eec17a8c750f6a1cd4136899914d22aba136c613040e1e743df86470f2e1e241e99661001609b42f58e251d7a17c4a2a8d3484db081c75485b12b3a1bdc324864d0b66246c8e68091133a09041b5826d099e33040d0831f15a1081e1e58613040d0eb645d8976840f081c1d685b30b622012422c05100ae13b2402c3f32e4236b2103c00b040e0eb42d985b119560f4c9e68abb07760fcc1ea941f1b922d7c6a68bab07b621121abd1752a1e430218fc0530ad615d40a394e0840f0f2c4aa820686330c6418f809086770ce419d82911cd9081e10383ad0b6616c43e4854f07ee0fcc1968dad202e014cc3b8197033e0d5a103c3ad0b6616c400582071a1e323453d8dc91b6e2e544458b40840f081c30596e11009081e0058c5d0c260eb41f982ff0b6616c400583bb2e4236dc4338207002e1e949ef8b6518ea20044b2895d111e49fc8ce91a1254a1ba45b58d550545081eb9085b30f7e16c42c4820725f1219e2f88c7c8bbb1c8c2ee470ba39e1bcc4d14703889e1b12330c5b30e7e184c4d1876d0ee21b243088e9b00a60722314c91112290eb64aa83ac8ae346cc90744a38e2a2c621d6c3cb07aa0f4c2c584a30ae21dcccb4868d0fca26fc20083d90c520eb43308be5167e322ca428cf48cc30f2c1ea83d30776232c381866124b11c0e38e8273185a5de45608bf8875b0f2c3b986b3137e1f9420083d907761ff44ae919d23c6499c60f92af0bda0eb4993462987761a44464862916761986bbc8b188c531c74139884515821e045f09381180915c6251800b0c52319c1d6918121ce03cc2a79065264e565c2b88fe68c53128c0058c670c520f2c1ea83d30b62002c1dd87fd12ba46748f198350e061c2c33093b3110e631c5ab470b9472328c4ce93b3110d1c0e06298ee8cc3285c4ce462987960f541e985b100160eec6078cb715d62dac433833302de21141ec9839080203544ce44a387960f541e985b10776162c2a784f70e061c2c330873f25620eb428b88052c8218a44968be5167e32ec6458cf519ee09cc39a84a2925b232c4968b0316322d745a983330c7e4cd44bfc7b519be258a496c71d04e649d44b2896311be24b44bf8d2b1a82121c32098e692ff2a84211969d17e124b65ee8ccb198a3334199863f275d18a687387c90ffa259c413862901de5c94acb91091fce0e4c04048cb99022f545948aa1195118564b28615171d1986381870b0b661efc2d888050cc123266438bdb16622a8465a4805875a46f2330c5a909ee) (ReplayFast.packedGroup 6 0x14bc2f785ca9073117441c4b9f8e4247725a6cb4d173e222c64c4f038f4a1b0c21848c980a2015c46441938c1e064a780c7b918f135663db8d589cb75aac3f741938326396a3a3c7472f3d3bde389830304e20a92225c74508961ae4bcf4ef3839e55ec0e646bb8f7a1aec11996249ddf0f446db97ec9dd3058ca7f4edd87b62e126acc7af18a5326e17f84f702f519ee3d787b7193519e63d8872f0d2619ec33c82251ab13b1696f85a69d7b1ebcbfb4eab8a56606274fc52b251d3976bf089590d8914c63218531128d37363a297369b6b1e543f54d818e32080c94a89bf0d1a0bfc984943a97bf1af40418bdf0fdd07460c981d11cb935c64a88825266a1fec38e8b189aa3071c26f81ca898f1bcc2634d3187d25232696c3e5079915c61ed8571236134763ee84009a27420c8784cfd82aa2bd267bc8431e2533be0e68cf7039d339e1e6839681cb0394b3e4ce58dee34a427a46fb8e7e211437992bd0ee91bce37986fb0ed5330e00b837319171e543f442f38ea645e2118c23105e5300e3c587930fd12fd698c98ec8b0f417c2c3900a97e35e140708f3897db01ac20c953a97cf40c47be834d20312f9683a90ab05852f7e131821a94ab3b7452a8ef69757323c2c98c88973b2eac5ce4bb3a8563fc25d5d17d0cc92e768be905e957703ac1298aba8d7f1b0435f8090972b300c5fa8be713c22f7a5b3cff10c3a404255dc29d2412268253dc28b092529a6285873f2c7e5042511d13332b6439a487c0ff0ed23c2a3edc7e10fb61e8a332d0670c36416a2fcc1590255176e85282b500525b5a2e9c7611aa1161e7f1927d1e4113063fa849721b6294219ac0fb20fe029a10acec3042a0cd426081ad2b26268a260c181042b130410a8587035a174c895903b1ff6075c43488592426564c7e645d3842a06bc0d684c1066a161c2ed85d314d2288c1e0932916920e3c2fc80c72862330c487866520ba564c7dd8557189519966619431144612441a181d710d221b442c88ab25be29ec0ae92131322564c7ed965727f23f5c2118cd88ba708542e945dbaf62176a2c3c3350b0e44c22e9c3352f61161e2c38215035a0cd42608cf90686174c3e4838f20c2461c882815d03ae21a4436885911560e2412482572b2642fc8c892150cc9161e55d84c1066a0854bd885869577085419a9061098206b40eb886910b2461c0ae900d245251dc7f2460991d25f1210ac183098208543048343157629a45a48a2309224ca41c783c1207643bc0eb886d115657f255dc335226a130410a860906860cd42e987c9071e41848c3910503ae057443688ab0712092412b824f217e464484c921523fe1b9482a45f9871e46343f78403026e1b1c6d642158c122aec06381b1026e1cac06394bd0a0e14346db8091042a17e255dc609030605bc19a84c10b0e330ca188abd1ae2288c487ca6916ce2e741ed8d171576243c3db8d1296cf61fc6984abb973a0f6c68b8941248129ee880815b0712092412790bb295e424a511cce719fa17d46774587868641848c3815d03ae161c43687c9071e22ac4f991050712092412790bf295e42624c8c55308be169a304c183066a130489991930bb729a41df8bea8b0f31a49f79329144625b467343358982161c0d6959331d60cd40e28abb267e1fdc6c043358b0e06b4ac983350982071c1f285db0c12322c67c4609a25640ec0ae86088bb7161c0d69593038e0f94c7581af066a13042ed840301f6182467c8137157a1fbc30893928c1340ec7a680e317c9161e30781b703760cd40c081bd14f613044c8933f02fe05f40ca83fd07fe0bfc07d8e3d063a127c2c38abd0c12267467c8459225640ecc7c91228b0f05bc27b8bd92652161a4c8d113229241147e98f5119f205740eb80e3068621ac5b3884f012a00d478a81951f350cd62609431132206b40d791eb2b264cfc55e8abb066a0e3cbf682b52a4a504a55dc4df038a139c8a18fff22923f4c89e855924950cd62609431132206b4ac981c7066a0fd42ed8bb2866b183c2609431132206b4ac985ed23d606bc0638abd1ae2030c19a8f4115762e54a3f96b91a3a606c6964b95835e031c0d695930982176c5f28ce5172a2eaa5f2cffb1e9a59e481d4b95877e2f945f6894517e12aee6da8abb20b241747dd8b9524950cd694b84d7066926460c081bd036e06ec99f9149208a3f4c7a8815d03ae038c5b38869001a025442c8f15070a0654063913d13223e6c2a2986e94f73c8c7f390651ec65e1453d4db595763fba6c0d71f03161e543d0835b07f935c639f8bdd2e39339665783bf17f918261c792b719ca1822068c9d901a2256267cccf907864bc267ccbd507822c0a645c38f1579174e9948c8b07822cfa2c3ccef19ce33f4b6f8cf90ba61cc42c34d5b86661df25f2cc8b077e2f926a0d1632316194c84a4d1599b22fac1018b469a230ad466e4cf186962cda665c1531995000e17d94951046211c001946e8003000494f4a23944633c219acabb0669332e0af8fb69983056c0a78fc694f7025453d48b181c60d2c5aa44c1898222c4ac981ac990334447af4bb39ec6403c5579064957732046604689a3123f9c2ac9174866b3fbc82e8fbb172a414c826810d14a613cc19a44c189822b42332d00d230e3f9469a917289bb00f494f44c1916213040e384df2521134e0788d468983)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3c98080150c92192c2d6995f31fa069c166430f833e0c3a26ec7010dde0b1c03584190c8e40221dbc06b25fe38aa187c015061e18c423e82072f150c3e00a87e5061e1924325836b040e657c6c881a72b424ba4166c06b007a38347568db31bda360c0aa82cc86d700542d6862b19a5005600a971481771374035404980925cfcc7e4015802a059c66580ba86c737c465f97a5163102ee05d8ec2827b04443c8879d00a6564c6df84db1ebd02ee00a80bb0346573c0d287910c8e19243c487e713b6376413593a12b42040c729813d1c823844695804d00d600f4029805702a6250c94f8dd31aca3bb476c4361871e33e209ec06b007a39cc6ed8da31ade385c7238e3308ca0a6c0268ed881770054ae78167027a01ac20c86470c9219343258361032e044cbb083432b2a0d8cae995ab032a0dac01980931d4e38946be8e751c76129405d4363802a06641b0c01506c20edcad581af06c648a40a9806b1c0a3a9c6f28d7d094a56e2334d11900d6191c80c43b780d6106437f86ef06c2132c00a95cf027a56243349119076e37fc6f88d651bf2129414f8b34876f0d8400a95cf0cd24464380879f076e5624752813d00d600f402d838f2b4233e47198da31c2e013412292e68cd3069400a4361802a068c761430f80d610643c8879d0f2e191c3c4826306c23b6a00acec3002a38320c2c06b0c8e35bc70b93551cf1005632387910f121f9c00a8dd900b606140ce8f4100d600f438086ef0c9a067c1648b2b1ca656847208e111bc20134ad88d2912864a7a0c2cec3002a06140d4830f1bb24d42187c4bf01fa1c041c78a7d07260e5437782c513b6006a0c2c38f14fa568400a8f41027a1e4432386490f12069c1f883f70fce276c9d0874f137e39040268e531c22040c035803d0f221e743cf87890bd633ccabb89432ef60c3a081c05b1bea03ac6b24015827a01ac20c8ea5002a574cad581851d0201ac323836b0f9227ec0818e151d65061600a87c91ea1005609e8669002a5724b2a819d17d900561c7806b08321bfc32386ef033e067426580152bde0dac0c28cf88cd304f43e486f70e021e7c6cf838f07ee0fd41db95890cd23694701933f062633e26dec06b08321bbc32682632795367e6dd977f1d4a1f243c887890fce562413589dd2a72504cad08d0d14fa36446cf8dc69b77016c6ff80f31be9332e1c79760952301ac3238a4914ce108c548413d8f221e243f5813d0f22191c37786490f121f9c4ed8dd9263e4e824a1cccb00d504f63c887890fd6250c09e81990c7504f672689430c320e3cae781671d4a192432692290272027c0a981032b2a404480e8df303ba21a442c813d1b7609146de501d80d600f441592e71d9e37fc6e9966b1ac939364a181a30c7539162ff95929be737c41228df29bbb38ac1228e409b4737e40ae8e72928718644a18ddc802b3a943e4806b1ce639bc6b780151b4538569798dae928718ec0ce87c90c3201ac4a18eb89c0701ac7398da32b7e376a6e3cf410f9201ac01e922525ce24047018d9925d9367e0358e111c9a521c6cf4db99b725d6c1268e1482a7371c0a94d8d9c8a633c7014049809e01246c64ea580d6118c2328ea49e835794af54e818f9201ac7598ea71b5e00546be4d8780d600f47a08d871b1257949734ddd80d63ae423287c900d63ae47568db3002a360a6ccc06b083236626d2c7c900d63a046d295bf1bb940666f88df91aca4d647044e4582be05746fb4db9aeb639120a9ce0302a636e2808c04d009636f2710ce37048a3882708c24d048e3842807c07b00ea149a806c5b9042940266fd95731631400e37b86ef20061db2444c07b00f232f2416cdf3013e01ac01e95b3105a2224ad294989b8337046fb81511b7137060a7815b1b8140160578e9ca0075ee43b84fff8e824e625a6cb4d1a4d3fee78b90890536433a7f7ca3931d93fb68a3862122993fae1958b38969705440ad8fbc8dab1b2c5a586d51a1a11fc9e44241802e1e54a7f41ef8dea07bc1204bb39766402a736c029003e009c1428e6c9fcb023404783969fc3097cbb64e998ee653943b84ccb88b6119474c4cc1806210ca646cccb198232348174fdba96a48fc1114fd7ac964d927e9c24b08713ebe8868faf069a42827e6c93f1a1a1fba7e4d8592aca301a7e3d78517e23bd27e0d6c71719361e6c38df485c71ce41714fb9a7ea2e727dbc5ad26853ed610393428483090411c4fb18dea4c127d6c73f1c3a1dc235bc63515a22af2120c6b7048103967f390c12212439c0728f629f47117c2329158842f3e8c0ad82169f4740c40ab8f7c9ef74e245d78b189ee71ebc7b94f758f6231e278ec16716653c2e81c8f1d1e150b06a00959a85630ac416087088d2f00cc6e586968f0b1e143c585829ee71ed463b4f5faf4615fa7a8c06b1b5e3794adf8eb29e6b15cc98b4b6196c23cd48bd846722b53d363cc857e96c311a47a6454196c215047a84f5b98423b7463e4ccb82ba332a7abc291294d3d46817815702b63dea7a6c46308d6459279bc6b92e6d3cd6232846d22b93cce23484ff25a23c7a797c5b30b620242581c6b113812c065858b030be22c0235cc6b92d453cae310924a9e3f11a42d34f1d8c3a186c81b4f1b84061c641534f19a54a31d2785d1250c4240f23adc2ff0eb50eb61ed83ad31e13c1e181817a9933) (ReplayFast.packedGroup 6 0x1bdc3b78dbb0c3218e4a8f8e4515973a9400a864702a6019480e8a151595001e5ca800719ff3aa40d44b49802a01ac20c95a316926162672c0150dee191c37786490ee21b2a003cb950c32005437b86ef19ca53f41e983f719fa3d04752801500d6191c32498990d9611d43a78935009233fc6ff8d651b3237cc0034cff80d6106402d85051c36546c72c4cfd8ed63f22672cb950c8e19341e983d50442005437b86470dde19243b886cb09b92d2600a86470c9233fc5a44b958bd217940d381a3033a2e5266bcdbd06e52e5632386490c9a18e42f68cd71a362e54a408ce507fa24ac6c4892e99cb1864a4086470c9a346c7a08ea52b423624035803d1c1a37746724b958f3e191c3268d1b06ee03ec00a86f70c9202fcb8e832102461b2c67e8d9b2b5e301c5ca4cfd802a3f940404cef80d600f4672c05b25cd335e31c83ff19ae520400a86490c8e1bdc37787710d962cac6de951f1d4a186432696fd2e522e1492f8d8699af02fc0e1812285eb2fb400a806b0832191c3248e6b05ea39e4669ccd519ad14166698df303ba21bc47485051c41334e035803d00e24b9c47685051bfd2d2600a86470c923402057c6ff0e023a740e080ae9657005437b86470dde19243b886cb2a3e56bc63d4a7594ea2a42194c3291ced20b65f58b49077a19fa194c06b0c8e3b1c6bf93591c4d0c7e26782cd1b8220b46f842f580d6385c3298e78859b0b3412b824b1c610b3673182491c7d00760358e6f1ade28046ed401585ea1e443c4831f0fd2376400e801500a2449a00ec2f50f221e2418f87e9002a12049ca82cd0652007476143298f3e0dcc1b881690651007617a87910f120c7c3f48dd9272a1bbc00a806b08321bfc595957f09960074a868165018206740914b2b85ea522466987910f120c7c3f48dd9002a1924326864b19ca16cc0b485eb32be06345954ce585ea1e443c4831f0fd200542408dad2729334e17a87910f120c7c3f4801509024e542db8dac863f0c7c7614ccb8c62611a18fc31f002a0b343f28cbfab9e068c59ad11906d50c7e1c786ef002a0bd413387e502d601ac01e84190dfe522418f8b352afe574c749847d2b423644267808125d232fc7064b35863e0bd41668e3d063e0bd4a4482cd002a099c3f2816b0f92446407d8e931b22133c669847d2b4202049748e0d013e332ca6b874f1669332e30c8cca99a70054166831f224e014475481ac863f0bd4a448267002a1f940b582cd00d600f420c86ff0dde0c7cabf8e931b22133c6698ce508fa12fcad080810cd24ba465fc09f197e4a7a672c01505ea099c0b5806b08321bfc377957f1d261f9437b876b28960cba669c2f5063e522416680c722310dae03586471cfa3b346c193591c550c7e1b5801505ea099c0b58cd308fa03fc318978b00360c7a669c36b05ea0b3437780150fca1bdc3b595a107ea32a4669831f26d6365a669c2f507ea00540b587910f1216b42da862b0b1233ba654c6f70e02520417e94d486d70bd400a87e50dee15941b58c8388fa18c4a6b436b8f220bd41669489223206743cf87890f3a0dac2f5860f19e529f673e8db3069e38aa17ac2cd08060e3c16680150fca0bd453e8ca8876f38344ee8db285eb0b3420182cd0e021bbc64182f5097e0b2400a87e51af90bd664182cd00d610643cf82f5076e58f41b943b785ea320c5f680150fca0edc0638dbc876f0b3403584190f3e58f41bb42f5859a100c641806b083258f41668a7d002a1f94a8f977f19062fb432385e90bce0304062819d07fe0bd41c98f2f076e2b3217ad36b02460fb40e182f51a2e3b22654c7010dde0b1403584190c8e39d47278ebf1c4a3a3cb2647538f3e191c1b88db91ad648a40c28d050ea60192187c06b007a0c3a18fc5eb059a365c18f81a8990700543c886f70dde1e246418cd30eda1fa4ae78ca919fa11f49ad84dc9953320c3c8878919a61fa400a806b007a192432586190b5a657c2678d912b42572c706805b25ce053cac98dce99070b3437780150dee33f423e8cd30eda359c6418d67002a1e443c48cd30fd205ac3778cfd059a1bfc38085ad0c5e06b40d88ca9058a33941318e9a9acf334c00a87910f121fa467e847d0dde1bdc3b682cd0e0218c49ad8d9285330a6414e8d669b2f193432585eb031a06a267eccd30f221e243f486ef059a1c0467e8d93859235f66de84dc99fb005466987910f121fa41668cfd071e29f267ec6ef0e020b14a40912699a70b348b080149997027c035803d25ce32fe0aa814f1b2d2cd6035803d1c4a36bc67e8ebe93f7573c26e42cd859a3b0a4eec06b007a016c0aa92e6859b069416642078b5a081a3cbc06b08321e443ce87970c8e19343c495ed1db50c3e4ee929e859b0c3c3c887890fd200541668631040e2cd40d3819f08fa18c403584190dfe1e744fd84df30165f842f54b358c62191c324931b28590b3616687910f120c3c3f449dd82aa056c6d042cd861e00544ee819f0599277637b86470dde1924a3082650ee250b2166c30f002a0b34324864b13ba081ccaf8b2b809224ba4fdc7910f2e16ec9b581651b8524be0358e0d1d5a38ac6d98ded1cca093c497961493bb0b3400a84810f221e242db862b0b12069c0358e0d1d5a3b246c98d8308c612948d442cd861e005424086f70dde1dc46dc89dd059a276e10385ba859b)) (q (ReplayFast.packedGroup 6 0x10643c8879d0e021e7c32386ef0c9a192c3c48103034a06641648cf302a6604c09e809f2b9e4f2c110905507f236341218343026a17ac0198dbf093e024c26d84cf0afe63f441581bf017e20bc767886d016e37f40ee861d1af5027e38086ef0592005432382c51ad60ca40c282991632027c6348491167d054e3cf87890f3a00743c88049033233cc0038bed0bd504f602481a5076d02fe035803d1d8e3984aba8eb4813f01acafd861d1c45016e0d18049813e02fc00e8049027a054c09e806b007a38346d98ecd1b06016c0aa8467166a5224bdb8343052652b4a9a95a11c81054ea308b34817f0124a7e80bf013e0bd209ec0150dee1bfc6ec95452d8102fe1fb8048815f3b24706861d1d71027e3cf87890f3a00743c8819d19e6001c6ce8007003a01240d380af0c8e193468d809f0dee1bbc3b540af8c8e193468d809f0c8e193468d8374813f1e7c1bb80152f7e3764ae48a7d3199012600e80070dee1bbc024809f015e1db41ba80bf20ea03f425f96af169102be00a86470c920d8c365409f813e069c081806b007a191c7068ecd1b6613742338d8f02ee39040268f76813f001c00e8049002a1bfc3ce879f2f72509496282653016069c38086ef058e1bdc3c888131d925594ab98b0080931bdc3778771002a284c7648ead0c3e383200ec01d015e054c02481a3034a06646ec8b35291228f409e404982a60074057830f1bb2193432483fd12560b34a3084d7099e01240e1809e861f054c00e9461034e0bd67068e651c5636cc4c28d8282a700740578dd907ee32fc00e80af07ee048c6ec84d7099e012467f8dd90c8e193468d8375126a4ba41b68e0c815f054c54b801d000e01ac20c82f5015e0c3c0d181992c7a0c7ca4497b7026e28f46db85eb1b7e005403584190c0e139c2dc8482863f001c00e8153152e0bd418781a3015e2cd2187c0af28c2553c1b5409f813e0c3c18f40af802a1bdc3cf86470c925efc36596c12b121d3cb8e893508ea1414bdb804903460dc467c80ae8a0b00543cf946106e6366cc6642f582a6007400382f5197e1bdc377876b0c8e19341ba8d1b19fd0dd6766801500d610643cf86470c9237ec1bb8a7d17fd0bd600a97bf2b122af2057cdf900b602ba0a9c19f003a53f40d28007002a1bdc3cf86ef02a60dd417a8cfc86d7005437b86ef19f90bd600a97bf2b124ca4537892e82a70fdc00e412381fe11f470c40bb8902303200ec01d000e005403584190e021bbc326812303460b2405d8c0d011e12049e584dc8177048c05d8402827b137c6df40bb800e007409181a3076e0bd408186472b9e0b146b58de309ae36444a18199034602ec09e815285eb2cac37786f70ede1c0416486472b9e35ac17a82990dde1bdc3b795892a3e2d7a1b1d7b917610b1638086ef058a01ac20c864706c5048e0d2801c817f1e7c323864d19ae088200ec66908061414334801d000e00541b58dbd20ea02fc0ce955702450dae3778701058a0dac37786f70eda1d4ca8f847d157d1d4e00a8c7b0f3e0ddc323864918ea29f46008ecc8cd31414003801d034e005426e94010f2d14160038015003a1204a008cbc86db3d04035803d00b64a7a00ec6f70dde0db400e83b7802a192432386cb20061bdc3778bb10ee1007637b86ef003a0db63b68b48803b005437b86470dde1924365877109ae069c08180150c92191c3658f410dee1bbc3b8942504ca090ca1a874f00d600f44a198fd1ca655cc97d4007800e0edc00e836d1bb218c430c86ff0e02192432681a3033214146c683fd12560b3470686691a52136c80295b08cd3250c0248cee8a0b376428243b7834a0076003836d1bb21bbc6b9801c86db00541b683b72006100c0d2836c876f005432386490d96068c0d289fb08050db600386ef263e0072032c1a7080500763188b48800f00745f686f7000e005403586470dde192403297bf0ed63b347568d83142a12946694065803a1bdc00380150e02191c377864929c61b2c03282c91afa100a032c0150c92191c365864d07a60f5411084dc803b068c00386ef034e1bdc00a879f0c8e193400e8d1b2f7e0ddc3b58fc9000e1bdc37781a7003a191c3268d1b0f3e0ddc00a97bf0ed639f407d806b0832516c30c826707ea05ac74980490bd20194a0c95a11951019671586f70dde1dac00a925f1b660d3c4ee8c071c11007600386ef034e1bdc3158619002a01ac20c86470c921934a7186cb1d1a100c2f4819d003a5204aca8d231b120eda00ec0bf02465bd4ae840078bd23a9430c801500d6191c3248b95000e06940cc801d06da14140328dff1aca19a46e98e09094a5edc04b8cd5052647f2032c36d00b60192282d5cf16690db600a96c108ea012432486470dee1b2cb8e97b7126a1d3c31c8ea50c32391404f8153203a37cc02d806b0832407428281dd1c3621ac1228ecf1ad2375c5008e36815f3a9403584191cd6368c28240659b1a3a9430c8639015e4d8416690112039007600381a5152e06645ca85e90c3200543238ce51a0200746b28df91ba63c146fa8abb1bed00766c687010dde0b246dd8ea503ba21ac767801d00ca6044851901d009a35a471789a11bad01966c686ef0dee1dbc38082c91b763a9400a806b0832191c3268789245208841b68065159640746038753077e2632680cce50c8e573c6b58de30dde) (q (ReplayFast.packedGroup 6 0x544b438382917f0ce445f4a71a95e495a452c3bf2c6a0ccc4524a6f802e1efc1c794130fd216cc3084a69850a2b52528c5ab0b5e36b251dc3c10d410bde7d882f6942b120437992bc9427059402f85bf0a9a120437949dd8e7e13c244bc1b907f917963b99659080512be346955c8617100c3f2974481a7034c4ee859e81a70c2c4ee81e50c5618c42f485e51426225c61b8c61090e311c2d68c55184a1c3c2db85b501a62e2413b84af07b24764779949b269e20044b289630ea25ecc06a8c7318f2267490244af8e661c3cb7f8bcd1dde2c841e0981f095e630c4b240d38b6e16b41f480d31de5225e2db85b50b5a1cc450a88971832251460b4a15984e30ec6ba8c38912f1c3cc38896512ba467450a8c291892121cc3f889702de550c5bd4a158f6e251492084dd07b23724c254a138b5a162c63e8c21188631446198c5d0bea36a49d49337077e0f04637841917924fe458e40d38b6a5104069899c93bb277435989b70c6216d42db877493f71f7c3b549e58e7e59ca4eec9b70c5616dc2da85ad0c6236b43ba87df0fca1f642018a390b522a941e5935d0a9927166d3929d00650a6629d823705310ca61948c86936f26240f24973979e2c8c1df8afc83cb64540f248bf841e0dc20f2c8bf03ca179462e48bf83ca167c2f28973117e2774c38895d233a1c3c26e89d518322df462f84a1284e2f0245fc97330e225748ce87310bca277426e88be92e7179463048bf98921edc405489787b663243bb92408eff1e943588729277d147e0c089a307960f948f58d2d2f910a56ac9837283cb17a40f28c4313ba167c14a8c7b18fa1ebc5c28c2107b63af491d8c3312e61dfc243871b31910a5663e8c330e36167c3018639136e308476e8b852dfe2f220f2c5e90a3e277445f859f0c0618e40f28c3730e225748ce8c1316ee30d4a0589d483cb13dc296870f090e23cc4e28731128a4decc3f896512ba237c48f919d2f261d643aa80970d1a09540f2829507b648bcc644295af262dec44b943d052a2e0a0f2c9e9184664fc0f28c1e938b13dc3878c2517121ccc4f28bcd269e5bfc4e2817b07b24c3c17f83d507fd279639984f70e1e0f4c282840305fe5a5c9bd48bf8b3e1c3c30191a30c721fbc27b89b70d1a284c45f89e50d3f1a7cc3849e593ca2e44b7f8be0917f1a3438788bf13f6526c9a78c73234a466c358896318aa5ecc63c4a1398261a343878c2513f71a7c9bd451f8bd2147c4eec3e90c065bc4aa1948d0c72067c28791fb2dfa0c5c040451f8b3e147c60a8c470e625c4c5bc89411015147e61384870b3e180c8d186392d2a1fbc27b89b70a1e2774c628c470a3e30e24eec68d13ba466c9b3840308020f541ec8691305a31024eec70f13ba311c5bc8d0293bb324428f8c888b3f1fdc0c083cb2e3e0f948f592a707fa0ffc3ca87a1067e53541ad81a88b3b1a342d041e5a6f6258c48988f112ca247c4ae871b0d26478491594332f061f0cb49974f0b3e0794124859d09f60b449cd49c9b0122ed24e2c7331e0d22fe2438423117d26de1e9838f231a5fb43f781371bcd26ce0b78258935f1cc4ca449a1a9a617f428a850f08aa267449f498d9cb6100a4c4c5131d450a5e3468693052d250ec228f088a3f147c9d848bf93c254cc2f688be92735fcc49c469f8d3e259249ac3f507ee0ec2003c0071cd924ce0038fda8483001c120492f800e3cd2495c0071ead0ac600382b0920b001c7744335800e0cd2260c00709811f6e00387da9137001c85545d3800e174a444c00720fd206e0038a709027001c528433b800e0cea3e9c007278d1e8e003973a8f3f001ca7f42af800e0aba053c007014d1e7600391ac8f2f001c4c44791800e626a3c4c00713891dbe00392868ea7001cb874709800e5a7a08fc007023d1c0600394a68dff001cb0b435b800e0d6a37bc0072ced1bbe003957c8d97001ca8444b7800e12da334c0072a0d045600381148c9b001c384464b800e1e8a324c70f31b9191e1c5838d1c5114161c5838d26d9133e489870f0e5e5d3c8f0922b2f061a4c123804d0b3a133c3aa44ddaa9a3062267c0f323e5126e37a86fd0ed5120e0158031093614f2207c4972ed10feeac38fd687731cc45d68b8a876f1cbcc3043ad8f6e3aaa1bac2ff07b20fe21b6c7af0fa50dae3d7939e86c71e346da4329996a5de4648431f9f6e3ed2187c3bf1ab50bd639c83ac859b2fd427642c794d21dca162c619136d0a66422881a83b7053c0ed41ef85ce07ba110c0b117e10386070984e80b7023c02d401d8b6200720eec0ef13910616318981282ef1ebc7ba41538f6e3c0209ed28d120a4a4a08bc03d0771040e3888932817f045c20740af82ba26ba04fd0df0399024e01d8af4811305544d9406b81de5c9202dc0891475012638e83fa803b1e149a04015849e498a003cec3000e007400a807700f6170c0039833002a222402b805500a6192475c8dcf1c925554750401d800e015c02980150f221e742f4801d24164c8c53a401d8bd20054003888900ae014c03d86470c5618b444d9833003a2a446048ac7142a2b4a00ed833002a222402b80530c8e192454a8acd15ba3a1c6044007803a012402d8007002a024cc098dd9002a027c03582671a55027e00a80af1425024e02481a302a501aead780af18d1016e02d8049003a001c00a806b007a) (ReplayFast.packedGroup 6 0x68c8668f8b06962d5407181751e8a0a4c0df83c5219d0196873806d06f60192191d5971f8904264578108858f013c01e845b25cd045e8739029022e3c2401b849f21ba013c036824302b603a416390e10972436422d88eb1fee06647bb8f8a858f03a401b90dd009e117447594ef1fee4b64b3896430c3e2cac7a24117893e437403684bf0986438486c902902b603c40278463007a090c41188d11432022c04781632cfe59c408b8a8e80db022c043808f21923584131826b214e43ac814806d058e0c8c2b690dd1096127c87384c321b21034356484ba1c209ac163826320e6021c047808b1ac2429c8738243033a3fdc425815503463e2a425c0f100760134415882310f24b64b7c8f452902068c0d382931f16579c866456da19209ac03682c704c641cc01d8087011e022c6b090a7009a40a419190e101e2090c425816325ce187c31090e921ca15b4bc5484b829e05740aa8fc521ca3e2c08880608d5b101c9db961886474324036823b011e058c8148323157e439a21ac1951fed0c8e131826b081a436416390730076021c047808b1ac2429c02690eb0486058c3a789bf0e7e0c8cb2d817529023fdc7a29473108e231446a882f2c321ab40a7815d21ba1f247e2955f21c908ee0b192970e7e08ea163d0eb02c611ac233846121c2436486e929708160b1a036d0c92052098c839803b010e023c0458d61214e013413590eb1e12212c0368a8921d207147a28b2308d6118421a90e0964703a41219536951343248148f0901d2098c839803b010e023c0458d61214e013413590eb04862cd48728a8908ce118486c90dd0816058c13582630116023c2e187e32d012a2612190c904d6021c047808b1ac2429c026826320e600ec8148f0901d2212c94f806da05201b40a7815d02aa3f148728f8b036a04447fb959300c2153c86e92dd164e51ac222484ba0523c24074826320e600ec043808f0116358485381df009a09ac875824302c639548678b231e8a2a247e281c1036643a47fb8b3521ca212c59f81551f1621cc2068b27107621ecc5d960a909711ac230884a967f03a4853804d253d2cd60ae846d0c3a4b9a544c243010e023c0458d6104d6098c83990a703be40a478490cf16463d1407490eb029e2a24872944f10be0504a3b85571fee2cae0dd90e89513053c78480e904d643ac043808f0116358485382630486058c5448f8b1026074a544d073007601340b18e5510e6436423392251056217c43c94772d923fdc0cb8a88964f3c24aef8a89034a439a591c0e9214e0254b0e8847110a541256eca5321b92b563df87eb233e24fa432c34b2199212e56a90e08ea715dc38fc56b06b50e8e071967a82c7439c0b1902882eb03a40718f0929023d120b1c5e910963f1430c8e550ea606cc0df8ff7219e2b747c5803902aa041c59183bb034e3c2407480972b7656e4ac781d52c061c7c1a1886910ca05d41d1833308020dec0b1932f03fa07e4593804f009a4374853965729e664dc2d68d1d0fc61e7a593c1d510d64b9c40f8459083e101421990d89647212c7e2875315eb06fc1ff4add90963f143a981bf128706941ff475390963f140298f4512863fdc57a875321c218c44db475383463c244258fc52452069404e87530c5643a4506815b01c22b74864475389ee3c244258fc500a6186487281e502ba51e43b995b90ea62a2257acf4512863fdc07186191f160554b3d494390963f140cf8af49097439c59190e10c62439431690e90aae40a430c884b0332068c4a18ff696472c8c87381a31e122c8c81480f1029e439c30c81d510d221ac42c8ecf1656594c05b90d9093e595c86e8b3521d217245934b35a1ce06643158ff71a6a4392595d0e7012e2c9e0cc8ff6964740a4078814f0c323e2c580c1d515fb21a442c8d089097075c4258f8a95eb06d41ff4add86ce2a2256ac4db21b92a9e9f88813aac221a23d4c0f101c6438474d8f4485635b4c1584753893e1294a4190d88d831174b1d443589ae4372158c56b0c9508ee25d84772e6612ec23b843b1caa03f425d8477086a204c14082af20e60ac48668753303a0a4c32795790d8208ec85387a910ee4b64553919928ea014c7a28fc51d6e3e2c0ca90291fee038ca394aa79caa03f425d8477086a3954157907305624334c0e8293154e3e2c75b8fc502c62ec2553ce55056260740b38bb0886b029c3908434946706842014a29ac7257dcb1c95f494470924125910c91a73c9477a861d1e41133e4b28963123e133a465c74524ca1934930976c902318ac4db45898ed218ea2b3c94b121223c4cb1834f2a9114ee2fe85ad319514de5538aab14d634bc40844eba71e13ac94a86c9254603144b044eba52a1af42f48a3281e715ac2b485390a7614dc2b387990b621efc2d985890b5a153c2758707091a28a42f5918121ce45d48b48fe72c26232c0798a53007a234c46d8ecf1446090c038814d02a23eac88483912e59288e2d982070b6251d451195e91e4501a603481d495a726dc31a4a7184b629c2566d2bb07860efc5934acb936e18ca563c71d24ea5c0c1514abb80a64d2254bc96311e2259446f89210a5a1c6c211944d259e5524b4e94490a8e09442358cc895231d3c2cf449d8a6e12749244a7d99be5634130980291f31ebcaa044d3921a209c47c959f0c4a188c269929894eb)))) (q (q (ReplayFast.packedGroup 6 0x68c7b14221af0a03bc0ca806501423d241fa987683bb3ce40508f4900aa3cfc0298f2d07e20fdc7a981dd00c902860298f2d070e0acc05094571e510286159838700aa014c79f82491e5a054405081951e723cc45c9978c81433b5c01b838700ae3d640128221057a118422d8f671eaa52e4b2f8f3d0c9e028215ec2b300aa014c79f82491e5a0544004961085670dec01180790686109479e821b05660af415a8402856701e41a18023084a3cf410d838700aa014c79f82491e5a054402b8f5900123b5c01b84f31e5224dc1a5885f1e9e0acc03280eb24aa10e422d8f672d763d52279c343251110961a683491e523d3c0d28f62870f014c79680571eb201dc03d854f0ab2157c7b08f652c1e014c79680571eb215647b0854f00aa3cfc124815100ee01ec21288ad0b7e1f241c34435a9723d52212c0571eb23d7402a805312f23cb479f824902a21f3c79c4265a5123ca2050c0551e7e09140298f2d02a20994794928906860282132c34d28ad04c623f82430262091c1228f4900ca3cf407f80811e5a156413285451eaa3d8c25c948284cb11fc07f8081293e3cb2098c45f1e720554110803700120924912882b10a63b3c43c81310a8a3d541328f3d069a582c2fc864f001a59b4a96426584ca1974a4194b9093e00c4a5b8948826300241108f3902aa00dc41588c71d9e48944298131106257545628f3d001a0d0c24f8265016a0a4c52182231eaa193c21443858a8a3d847b1816b0fca18c4b6c4323869e00d2186c619080e00f4027825100e2236c46197ab09f2024cb2787c90477153c2dc41db809a4e5a0bac9ab0351058e1038abc80db53eca39406990c62164481886900d25d42032c30d1e8a01b487084db00ca43942128fc5061a3d1411d8ff7037643a42ab90290c3a076c78480e902c605d486e423b861a3d1403690e12052076c78480e900ca43942128fc5029e043426d90dd15f20e12036c06521ca10947e2830d1e8a40a40b1823b1fee3cac0369644847701948728469205218840ed8f0901d210947e2830d1e8a058c0dd90e90aae02ba0edc32300ca439481484251f8a053c21a885910d2076c1868f45086a217c46b823b09b62b7486c4435884a3f1481489372f1a10d47c54323884a3f1403290e5061a591c7a241dba1c203c4b314065861a3d140ed902900ca438430f90e903763fdc07884251a8e3f12032d029084a3f141868f4500ca3a6c0b4816b1f1643240828d0910b6216442788692bb6501c27990cc83b710947e2830d1e8a01940ed90e11d3605a40b58f8b1a1210947e28f8b020a4324814885b10b2213c43495db219a0c8c07484f38d5a3c22191c4251f8a1a0481441dba05210947e2814f01e213cc7c58323084a3f142798f8b020a40a407881db219205ac36090e9029e058c2af90dd03aa11cc40946c1884a3f1481480f1061a3d140dd960d1fed13ce81480f1084a3f140a7830d1e8a058c72a84f321d206ec0e28ff7021a076c864887303aa21ac76797712be513ce1868f4509e63fdc0cb937e89e705a481484251f8a053c0b184f31e126114adc854f094a486486c44f3884a3f141868f452052019407a94751d2611e486e90d90abe58c4279978c884b0c347a281bf084a3e2c4a190e68d7f154c0574425861a3d140e090e92052109435f86c121ca18740eb46c1a05201940b287a88d7f10949f89028884b40a40aa8125061a3d140e090e903663fdc0b1886b10da213c96f9623084a4394c9b861d2a4e439c4c890dd2cae127c26195b91e1110961868f4503663fdc814884f2c463b3c0e090e900ca058c0b28e9b21c2187c2488c69084a081c2dd84792be61ab60d390e6884b0c3457a8f44861b0c347fb86d320520c347fb86ad036a3f140a781bd21d21094071816321ce06640ce8f8b1e12041404a8a0d21c211f435f816b154d1afe866902901c633c486446ad861a3fdc36983fe8adb2be449b4425861a3fdc81490e7033a3c2404a90e502ba32ea186d029061a19547e2430d884a40a472a8111061a05740ad90e521925b4c38f986486bb0d7432544259f1640a4206c155155d0f164ed85c282eb117c0574117829e51da036c5570c36492a032c06530aa01b2032c1751f1601b403290e502be045c7fb81b5037a06e48148fc521d23d142ab861d01c60c8e97a946882eb045c7fb819921cd019608b8ff700da0194784819b3111019603281750aea153c81480e9064505d60b1931a822f40a408b849f00da056c0ba921f1e1105d60ba806d06f60f147e28a330116023c0b18f8b0b864c6c2a7820710ca515a1e2c17500ca058c2ba931a82eb045c24f806d048643940af9029078a3c240ba90e6878b487c8144175893e12fc26181a321c24364c9b8f8b01e2434c212411780ca01b4814815b02ea3c241e290e9081a136c870861f2b72129408b440da052025c65d8f44878b0f140ba8f092052019412184db038243847e286c12c510f16814806d02b63d14186caaf205105d6814806d06f6090c87381a302ea069c7c590cd06960c3208bd65721b1019681490dd009e01b4121815b00ca3c2401b80e9022e32c48704117811e01e4043808b048601b486e811700ca3c240748037009e058c29383c521d61afc206845f08b64394be990d8881b03a401b9950878b01b40ad804f04865ff20bac15b034e) (q (ReplayFast.packedGroup 6 0x156c24b84c1015629044d68739302a35d451640ab80a2015cc76855b108a17b4055981526f22a7a055c3db135100960118499004a015c02892a331da298c2ad89b107b617e451240258932552a011c499004615bc012925d0f261e543f9874f00ee015c02a804700a2014c00d8fd5228e42cc89f80e708ba1a042808f9d11ce00e4082814d10a2076c417812b22a609241a182f121ed009648c93312d3601dc03d802515162ac43008aa30b82164c8a64025923217b4b4d937913f9008e24c805700aa014401192a331da298c242855b0e36272c9bd801b1d0a42cc16c8964804712643a78057004a014403d801b228e44fc22e80231f3a1a0424f8633086644ea011c023068612648a38057227e1174028801b01ce015485980531faa1d3c03b8075008e01e403d803913f2053401a9151109a214c96c88e91fa64894a3985030a02454c123824520022ab424f871b00ca453cc95943f0ebe175c30a8b9f258d008e24c914700ae44fc22e80510036039c02a90b300a63f543a78047004601e429b953d25123e7401c814d0156140441c88e5048e0914767806521125a0c10d82b51e2d02ae02b913f00a63f5422e80510036039c4fc91510e9e14dc055884711ce51cc2819001155a453c2eb926f155502ae38d80531faa053401c80552166011c41781db0492454c05586bd24d22b7a340c0e70a02238c47292d91d9e51ccb419001032a3c5a29bc02500f627448448537086e44ea29bc0552166091401d8057227e014400d80531faa011c203853725123e72319c4a5229e068c78b453788ba039c0a680711072236c93784408933015c02884990bda13b224cc49900ae014442298ed092e0fb49518a63156a4de43098a9e893314dc3a783d9108a4a8c0288057059a1a34c7684970931185652d928d254a20343d692b28933126453f8ab127e6296a24cd4450f5e25c448987d109324a34522449992e2244ca93894d093114de951805712d60f6402882cd31da1a3435e84970a6e295c5268a450e6a652229bc537251a4fcc9528a788adf015c028856e8bf3014402983e5225913ce02a80513079130655a8a2f07b626f224cc5fd152a4a8c9468a488873015c02a8ae50e8a506a21ac9e70b8510a6028805331e5109e2138a7f0b26299a213d5270b1a2a62178c7db1665097e9de87fe83e31c9c4e041ef835e62540d840f38f5e551c4ea4073884e01ccc578165287a5b643e287452f2e50f4240926504be01ccc57816501221acc3ef83592e2e143474d91c32a161be424a84990d9619a41c28033067a07c2039d43d0902499412f87c50e8a5e5cb7181ef2db202441ac87e5040e15ac3d087990f16153c07980ff0a1a3a6c07e80732d6e0b2482a85eb06e21e7486a41ef8ad65b8c4eb816b02d207bca1185eb09a107be4eb8799287a4994b71854f085255c43b181ef176217ac0e4819b21a907be37f82f103dd10a63cc878b287a49943a2976725aa123439384f50c9a0bc446540f38f1603cc2764427a87a1204932825f0f8a1d14bcb85af26da3a0a212d481037206a21e4c3c917550e1e1998b6e870b005c70f864a85031cac140864c846760249328455089608ccaf8814513ad0d6622a86e4800f1c943fa800709810af624b81830c1e14f2132c3c115f5094e0f28632844301949b4901a843b094c12b875684133fb482441df8c2a544a0eec0c114f504c638d97c68007012c0738002814311cc31594ba803f04443a981488037006c0ee8f4e80373ce41dd80571eb2015479f80531e5a008c03c814f003e006c79e821b13a20a4c32782091dae5e149448f290362077c7aa84070142092c12394db1ece019424f84a51eba04c448786311ec1028602b8f591eaa116c14980531e5a053c0508f4900ee01ec004894929da12942a28f5d1ec20e143188d6d0b85077e02b8f5900aa3cfc004865d1ece092c2308949093e077a104c01f00363cf403c80230436015479f80c7056a019412380ef04ca014c796814f00ae3d64004803903be3d5422d929e83bf009403d84328037007c0298f2d029e015c7ac80551e7e01dc03c803b048a006c7aa81df25123ca475b83230526214c76987cf1eb9077e02a8f3f003e014c7968ed7053e3adc132401b80aa3cfc122803b00a63cb40a780571eb2002422d801b1dae5e1414f882b1d6e3b3c7948f632bbe0664798401b80363ca400f92888037015479f82450076014c796814f00ae3d6403b807500f201ec75b83230526214c00d87cf04123d7200fc0551e7e014c796807700ea01e403d82211e52077cbc280ef28e2019400f8f3d1d6e0a4c104801a803f007c8528209897e3d8a0efc34300a63cb41108f29006a214c466883d109e00e40a783bb01423d2402b8f5900aa3cfc03b8075004a01e403d80091fa63d9c0ef8f3d06b2082441594b91eaa101c10e864f281e10a42138385093e3d7400d84a51dad087602a8f3f048e01940508f4900ae3d640118079043a346c1498ed7145204c4b6a87e51ec1082602b8f59004a116c21a41df8686014c79682211e5200d4429887d0072053c02b8f5900aa3cfc03b8079001209140ef8d8b04121f3c9128ed70c9e3d7422d96b11ea908861a180531e5a053c0508f4900ae3d6402a8f3f004a01ec1b38f3d04420acc76b829f1b161e9c43d845b10763d54b3480bc8567) (ReplayFast.packedGroup 6 0xb2a3bfc78509ae16123bac26b01010f2630c83c88ec7175c05542cba4ca50f416c8233295e3f8406182ca8ea7045409c473d8f7a1dfa38fc37b13e507a63d287bd2772481452597310dca0e4cb2b81e88df3144c98146d5878209cc56346d38bfa01ca0a0c14f25ea0502039c45500e51b3e19682d08d83059418546b98e722e82356d6072cce1d6234bc7b319310e1613b830e800300041c240078002001a15ec0010579094e00082528d130004408468780022b2a340c00115a51276000849c8cef00044d04647800229ba319c00114d118b600089c48c530004323450580021412310c00114a1079600081e48c2f00044db40d38002034a241c00109050fee00083fa82470004091461580023faa308c001201918060008f368bf3000435c45d780023cba2ccc0010d2d064e00081928adf0004c42455b800234aa29ec00117b114de0008b568a3300045ee421580020852280c00116710cee000833a8633000418c44f380023d0a260c0011c0d1266000971888730004bc8443580024d92214c00129b9109e0008ed4879f00049b643b7800245aa1abc0010f2d0c2e0008ae685e3000450342d980021eea0c7c001031d0b5e000898a85ab000474b42d180021842136c0011d21091e00087748427000410942458002397a114c0011cad086e0008e4a83e3000428c41e3800238d20c6c0011c51057e0008e18825700046f4410380020632073c0011bcd02ee0008dde815700046ea40918002372a03fc0011b9101ee0008db680f300046d840778002258203ac0011b59015e0008da680ab00046bb4053800214f2028c001242d00ce0008032808f0004048402380022672010c021229618848a240218c3a226200dcfe31f7a18847ef400f8e1e1fe44b1891312ca247c49386410e5e1a4c8f0922b0f625d3cbc1800f043a1d540af84852da21bac43a82d103c608a2007c72f0d260edcaac875480071cf432640018002003c1f486032e41000600786030852281400780010a1227c400786032e420f640288053039205bc000851300360084001813d1566270a00dc01b13f9008600d8003004217d44fe4021940a17b4214400f8036000c0238a0b0046015402b80031416011c0078001004213dc55592a512ea209c8ea8a6a80af01540019567141501565058047001e008400d800315262a2c3da994b14cd011e02880530306183c0e4400f8036000c00084f7157a109c00780550f6e17cc02b8a6b0a5e011a02bc003157a006c213800f00aa1edc02b994b1561015e00084f7000617cc2cc40558036000c00084f714ce2a64545852d0f5e17c4023c6290c45003e00d8abd0006000427b84290bda003c53385991531003e00187b7085217b400d8abd084e000427b800f201e188c02389150e72467440683d909e6271c2cc89b4801f006c03b8001301a179c007401b80ae014c30985810002015430c86310035015602b80530c26160403b807b086a282c309800300a2014c0e4972102de0f6450285f1120d011e8e08808804717cc2f88a8a80431d1402b80552835006e0288053003641947f380e3029e33140ea4003afaa000400180210c5e18b42ff800f153d0086543800300020144029842903922ad40b7987f0a12298a001d7d50005003e02b80530d11000e5618023150e003c0018a9e801f2a1c0118ac300422ad402a807900f6011c0078ad92aa6298c93292a30d9d003e01180470d1a015c8ba80531fce01548608051003601dc03a91892db21f9421c86bd221219dc5758151001e531203ac58b0c262aea023c05700aa5b2c1ab8ae480472b0c0108ab5000213dc03a807b0046011c572807f0a4e2bac25c98710e1e1cbc5438965127a247c57687550d1a07c203fc02125ae0002023c05700aa011c3579892808f2b0c00084f700ea015403d852715d612e425e926530e22c0c54f8967058a17bc9b940238042000427b807700ae0154028807915b21c549f18965123e2b8453192a315d6328457284390e8a1b543434021800200842858a630046181c54f85ed158613dc5438e4326f500860118607000201d403d85270bce2a7c0108ac28047125c000807500f6232429385e7158660d454f8021950e000e9b592b48003008c50b805100a6006c010800100063ef47ef947100fe4b6443481d303ae5ed4ba3815d0c320fc41fa8fe32e8a0c2c05d400380420004028801b00ae014c00193e1302a0fa44dd936b2755000ea3895b7199d0006010884500a2006c02a8001000606f480f86551fe9000e00080510036015c16a806507ea011c82b905b2066117412481510005011e028801b28e2053c012ccc503a50006028801b00ae015402380531fbe3f0c7ee892d01ce117403283f51f7a3f2cba38249000232ea010c051003601540298025025600847ea82db1f85009601280ab108a17b4028801b004601d402b805500f2272c2fc93e10c1e1ccc16b8a4115862ad4032827702060cbca488a63018e3c5c16d8efe8043008c03c802500ea014402a812b05ae019419783d507fa015cc0a93e10bf2006c03b807b043600842e087e507b637341e7913f04da42ca10dc0510036015c02a821b05b60f6c85b90bd0ab228b210dc05700a2412489f914d28e22fe2095c025135102ae30b8844804b015c02896268047126401180252a9617e4028805731da))) (q (ReplayFast.packedGroup 6 0x4d2c1388b8883db2dac04c810b0262167c5c68b3125de5c1a099c09905be3092098c0992db63092085c09917b65b6c04c8bdb16e6303c16f8b0b060606045b9873307ca5c7c1e595870f2a10d4a6287a72bf102665e68099188e14b4327863f0666042c5b58d5515d21c641de82731002358c2a18817040225944b1842104ae20d444788a10f9a018cbfd8354823f17a428498bc821702641cc8c470032127c9778b211df24a2c8f1952b04e6080c3868f1b0602018c234883f11820f8204cc0190132303ca0483d516e62d643998c470032031c39585c512424f5408596012fae5312085cbfd30e2259c413864f0d1a1a3c34c8c0b17961ef43a2943d0d062fbc5f589d90d9a475204ccc470e2a00640638333077e20044b1895d11e2478c085816f013250241ea8bb7246206a4b7f8d4d024a48a41ec8ba93092349a04ccc470e2a0ccc1df880112ba478c085816f12c622844788965123e0064063852d07aa06a4092809882175dbc02140998e56152c1aa84190ca607dcbef82c309ee1d6a00cc0990262006416f8c90813330dc1cd8c37013214b4098811f2e9205bc1ea84230a962b2446e88df119e2594085944c823f108c4858909121a24844788967289a152c085c34f234903b6244848b10390066099809900321944076895d2a2503b609980190ca602640fd8651007604c4149927f186e121c0858a85023e0efc13c85cf26de25940b881730a6603b208fc10b150a02640998131003230dc8f1865303f6194401d8333052618fc08f81ed106a14cc29a85c7090e0ccc1df82790752259413e80ed91be208425384ad107603b405a41ed950a121c93f877904f217444b2817102e6237c25384ad08d603b40f695dc823f042c5428099026604c400c8c37090e49fc32981fb0ca200ec19982930c7e14bc41a82790aba17444b2840902e205cc46f8821094e12b441d80ed2bb9042e04c8133003230dc93f8653066618fc296894b106a042c2aa811e821702640998019186e14b4329810b023f047c2a341ed9076231441084090ce21112085c09902660ccc00c86510ca630dc93f894b0c7e14b441a84870f96042c25388df12ca09e2085c13308da026408587db023f23c44b182788217186c2d3401981320ccc09881ed0dba09dc00c8b91077e20044b188a10e3e0d4200cc34724fe07b413d827d0dd21b7404c833302620a4c099811f150a2a041df827912ca258c49088a10cb20d541a8841b02ae006408581070ba1006600c95e2823f18fc296842325c629b4a268a7732c620d408f89230aaa1f2c47088f5094e1f6c07687971e3d07b604c81ed0a5a309c117895d04f108be0f6852d184e1c5c2438a81150a14d42998099066604cc31f91e312620efc56088010752258c0b988a12b4e0d5412b8157025a213443a881d106619bc16e822e83db0264199863f068e07b441a43478402026213cc3bf234908061df928a83db30dc3d681330c7e121c38b89310cda1c5c31f848712621cb404c927f066604cc34683bf234a174480a896512c605c40b989211142513432c835506a22a14685841b02ae04b4342884d044a079c40e413182660264327863f02621a4429681ed14c2297459d8c870e32080c19983bd04e609e499c934b00c60a9c12a8347040202dc094883b06aa29cc44288a3113e05c449091e3106a1964a95841d104220cc1698566868f09cc1de833304061c64296882f10760d1c23482a7111a228494783510f9a5fea2b3c673045d11a610080b6868f09cc1de833304061c64539904f02e602da13cc52d08da119c08f4201877a025c24586ec83db193c098869101322a8432781310d22108c38b8487026602644cd899f25de0802098c0990c9e17141a383cb026217ac0f68203078609e20f6cb452aa62d8a098c347079602640f68b450262159c2f6851e82631c5c400813112ca258c0b788df11e22b220f6c09907860264101864f079607b21a3c0990c9e2cec10183cb07860d1c0f6d71f0a3e07b43449080868f0f2c2e285eb04f342040f6971e84032004098896512c6248446f88f1289a12b4b4e87db0402025c23580ed25d504ce61b82790132121c3e7852d150627849678133270203b448e892309f211a493f88f52e9255243ed83468b4f169c2fb88fa868f108c3868aa113ea5de4aee83471076155476247cf84f202646b18b45090e1d3c16f943119222e641df970d04ee20a23a8c5fd0da6554213ccc47186e026496788cf12c646dc9678a83123a49fcba4852d13c24e0424381330c3611a407695dd108223b4281409997c22fa4243852d0f9e18643e885ed01322a0c9679381026603b448e89230b1611a427b927f11ea5d24aa487db2f0e214c474850303c31d3c129409997c21f3c5ac8be90e2e108c243892111be5134253944904a203b42358751013209e4a5281e08ea32fa4211871711be512424384a701da2484a26861913be278c3a8850311fe239476787db11de23c493f89632e46200414f95dc8fb714b4211954902b2151a3e8cbe9129624344b393e283c3078413c82048f9f2f845f4955317f91bb6296827306660ea445c890d0ba1061e147818707690bde168851701ae1bb490a82f68f7701cc34047b18b5a1a1a3d4cc63316a31623d3c7453219047e9be8546822b045408f81a88f2f5e7447e42cb8c26) (q (ReplayFast.packedGroup 6 0x3ff401781d510e200e41d1886910de127c9738f4f11a223a4bae82430a06447420384a508823c4c34a9475090244da0f6c071225e18c4038912f0022564c83681ac815f03c4204912880e310342c58681207e05742c58011081a44d42488abd2b265fc4899801f223e117c2a9899111f6240446888e9088a10fc20294a300e244a200fc959233e525cac88dcc802307b488e80112252103489a903f003e44bc30e80f10a9e119421080ae8023007c897903f02ba153c210840d226a18740f6911d08ca5d4496f886d0022447c26d956f1e9d07b6008911f0af215f42069135207e007c897861d0842153c73f81ed093e0abc89484bb097206bc0d88119187a4ca41ad8ad4855f057407885a509223cca0f6c0112cae447a008d03f003e44bc0ae840d226a1874210854f08be5d4447d88fd11a23b3c529843f223a101400881ed225211dc219903f093e12ecbec8f1283db153c00f912f08be40fc0ae8421081a44d430e975111f62344222843f080a294c88e890111d201c607881ed0a0613fc34a849f2eaa44da00fc575223e15ac2bb81650842153c81f840d226a0abc20d82c70c3e44a4899847d0b860ef400f845b223a12e492785ea803f013c0b2903f003e44dc3f280e721e65afc032401f88fa013c0b2903f1cfe01c4879801f02463e6403282551eed0ef607483bd1e2501c612b804f207e01c4b5f88db219a111407f90170cea42c2163c421187a124463485b1207e11a489484891ffa0e8c7a780f9037e0b1c07790cd0917057c1fe42c788d244a40b2903f091210842ba911f0aee15ac1578c3d09223ff41d18f4f1d36090c07c8c69009e4b9c163913308c2447489b84b905a25662244d03f03663d3c8998199033a33dc7cc44698a9e15d4244911e855f39fc01c803b055e3e62210d03f08d23e640aa840d084218e42ba911f225218642a7848988ba40fc206913504f221c4434849f11a259fcb27911d080a5d72234c4212252103431c8575223e1174027856b0aee40fc07886370c3239fc088835b2452068c879889b1e26106c842803724b510862068421088f18d428981e4884318c4899441b82ca40fc73f815b02aa43cc00f8f98881303bc07480e3219a3c4c7a78509081110360e081b71ffa40fc7a7841b081a3e6220dc6132b250c463a781e4860b067489942afa10a226c91440f588120194a4084e11cfe13541579085049a136c88f84df226a40fc077831101ea44741828619058e053c57a8fd0860b0c1420d912e8623019481f80ef09be44d427082930e9e6074392931f083644bca3d831121e5106e30e845f0d7d03d607a84df29d2106c20ec1e50c69106e07a94e90c321024032903f01de11dc26f913509b6447c318841b032a05a47fe8047086617240178fd1027206fca5f441ba6fe06b2204d4811cfe0fea1dece7f01e203bc0719129219a3d3c1de948107f70ab415d86fe877b03c489484bf22650ebe81f90f302b600e4417886d02ca333c7e8439b81e2038c89484df1e9d0d466a194a0868f11fc2868046860312e40f294d685bb127c52142bf9d9e24a2146c74f25a909f63de87c50b7d09ee07e804684f303c4424422f88fa52c210fc39f092507a690286b1071e07a20fdc61308aa0b64b8b823283db03c4b04418b8a7e00ca04cc18b07f500663278019013222dc099c0190132142c62387230a5a04cc0c081ed2fbe10641e581a9024a152c47893a683db193c00c8099026607cc246850b03da130c4ec86c531da07141e58181035a08540c5972c83db006404c81330e46142c95081a303da5c7c09980190132142c246872303fe193c0f987f70e120a343b781810f1a1e543d0833f075e0fec4e787a7088e139c0e3879f00fa2414045814b2596006404c850b091a1c8c0ff864f026607cc3fb870905be0afc3a7849f27de1b445b081fb17de3044a0e94f083f73e0c51a8d3283db04cc00c80990a16123439181ff0c9e07cc3fb870905be0afc0c085c50d8a07ec3c68795067e0ebc1fd81cb08a2111c3cf807d120a052c10f81ed2f364fbc1628d41168e0f0c5f5421f8116193c96586d083f75c7c09941ed8a162d84246872303fe127c3278f8d03da2ff44388d3283e71fdc384828d051e0604285873f0e46184c04886c50c5a276419f81472542331cbf041338c9e006404c850b0e7e123439181fb0266087c309870309e21b1475797f903da5cf406d87012fc2031c49581f3125e27ec3d541338c9e04cc977421f8032026462381fb0a161cfc391821f17de1c54400896512c6257444788f124fe4e2c95584190dd25f8405880c716160a9417f8770843f006404c8c4703f6087c64e8715100225944b1895d111e23c493f938b2556106437497e10162031c78d8b30843f006404c8c4703f60ccc285852d0e2a20044b1928f043e031c1ea83270d69087e38a880112ba49fc4b188f112ca223c285873f0e4614b4327821f0b720b140f685470bda10648d097e10dd202c478d8b6d0f662d4210fd5690ed61a346b18b512f662da20fdcbfd195e616c9778b6304e636020f6c50b091a1c8c36289d903fe3c2a099c0c707aa0c9c10f8402826304a42cd8548821714743b940998266026409881fb04f20f2c0f6810b045e07ea13ccfc1196d08be1e182ff0406193c201956d210907ee08581ed02620f0c8db8965111e) (ReplayFast.packedGroup 6 0x225cc764079a6161af4661402b865a0c9c18e819100f2020c99280450b5203d406494810ba600ac054995f31d903d68e884bb096a02ce39183d3079616a439f9295173e1f4c23d866881271c8c1958075029a11e4ba08ab6810722f48fc8029134a032203cc3d304ca01140298191063a1d3c3e481ab20da0a0c046807901ea47e4041866b134a1acc21d8f690126044c0598be728b23eea089cee51df63c3c082834d14e902ce83b94070166441cb42909a816721b446a86ab08ce43e4b42908a81273db47be8ee11f0a3e7c7d4804b01d2024a03cc045050609940298191035641b47b483d307960fcc1dd832d065601dc18e83270e9e1f2499289692fc60abc03c899726d2044c3b49077058e4c3c79180b3060a43b40ed8f90860b3bc4831904d175e4c420edc0b3280e43b4436910721f242a423381da858f43d482290871e2a26147cd42af811a10ccbe980312dae020a141c191008a0f4c1e583bb065a0cac0298077063a01d40a68e9308f219844b5811284cb0eec022832d0656014c03b8191063a05a490c86cf029a3a4c379896b034258141e583d30227336c03ccc2d186e2ddc5dd8c13287215c42f98c28808b0cb4195805300ee064410a83d3065a0cac0298077063a1fbc3b4929100f24cfcb4892710d7a1b1c3b282d10ebe064410a83f306c616a4193952f008a05b410a8143022606ac05382650382110c2798b5284cb073427184f309dd044e0db81b32ce501161f981a105065ffc0228c2c80f3014c196832b00ee06441e5821480ef01dc30b85890fdd014e195832d04ca014c03b861700f1014e132832d00460e541fa83f703220c9c02982af0226596c0649481004e05240e341138d8e126c2d4870880a7008c363849b0de60e541c785a902721bdc016802702261c2410a85eb0c1e014a157c3f703620cb401186c704ca126c1fb85a90e1217ac13ec183035109961968511004506462d4832b064e0cb429d86470f7e175c13283f700460e54363853716ba09f43b387610a0211c440d81910b0a48a40d49655036109f63df832d0656175c13283950a6e1e3418e8023089a47e436383f507ee4d341938647270e14ec2a7849b076209f40f6935684fb1f2499f8361221e40d4888907d215e44540ae80f10076094402697bc84cb0cb419585d70fde0b4430981452685095660d83c1162d07b60f683c3077e2c32125cb1707862f0a0f6c26517710536073830b0fdd04fe2fc87ef0aea5b2a07ad4af06265632066c36f23ca344410c832e815f1ebc1ed902d2fed01f60b496ee80e31e3c3cc8582803f1efc10387ea802300441de903e802301f400f9357015e3d3c03e912f00223f440388f99027e03d4066911e81eb007c03e912f09ae03d209fc01f00fa44bc0388f9900223f442c88597293d02be03e912f003e02bc07ad1350c3a40fa057c01f00fa137c9ab401f80fa44bc0088fd100e23e6400f911f015e217443f40af80e23e640088fd1029a21b40ea903e803f007c038807d015e5fc489791332cae12e4894849f207e17a415740af80223f44038949f1f31007e81f801f00223f4403896371f31007e03e912f00223f442ac911f0a9e01c4bf8858f015e007c63440af80fa44bc0088fd10ab2447c03897f1192e595a03ec07d207e02bc30c80111fa201c47cc814d160101f603e9129207e03c40f6407d80223f440388f99029a01f47fe9133207e06a425f80f5155e3d3a03ec07d0a9e00447e880711f3204140a6813f10b221a481f8305280e3c4a03ec07d207e0e6c0f6c0111fa201c47cc80a195fa333a03ed133033a3c4c89a807d223e5a8488e819d1e2640fc074847d00e23e640088fd11cfe08bc2dc931b2f161f2487980a1226e01aca2c968f09b201941a1932b0f2224cc48740a1a1e601c47cc80111fa2012c2338257075d01f681f80111fa201c47cc81050abe56d442c8869280d01c681f81ed00fa01c47fe913303463c4c050912f26ae00447e8824b0ab2135c88f424b81d20044ae18fd0814303a4008960d1fa101f60f6807d0c5644ca03ec16900223f4481f814f00fa44cc0cc81a31ffa3c4c074984503aa153c4359219045e3b3c88e8a01225101f6899903f077a05a40f680111fa2053c0258e7f0142447c12585bb243216e41178459090244748949137007a0c34842807d306e43ca125d03f00223f440cc8ffd029e153cbc6885b03463b3c78980970e92524c24f85c50bd507b681f80111fa244d40f686190c3e18748949133225e11f40cc81690b763ff42a7978d0346216c7898ecf0e92127c66541eda07e44cc0088fd103323ff40d18f1301d2583203ec6f729d501c60cc913280231034038807d002207b431c8c3c83db0044206844700fa01c461e401180fa01c4008903f2b2641b47cc8e391ff901f6008903f081a01f489a411d88fa55aa038c011207e103489a807100fb187c30e9129226644bc0b2822e80e3004481f8071225e059403e91e9263616eca8c847908fa120488f911d225244dc027803d20da052420d8ffd005a1cec1d1825504963d3c86682ed216101f6038912f207e02bc0f6805f08e60594008903f1cfe564c836814900fa3e647fe802f004e046c08e86cb04fa3734ac791c92a0200041bc932a83db40fc0578071225e0594008911f009e07b4894845d2b2641b40a4841b1f32))))) (q (q (q (ReplayFast.packedGroup 6 0x10843da82d916350da659087b706d212b458a436986d22c82256d94b16210da62f987b70306183c8e98b11161e106c38d88f7285249ec1ec836888432bbc3999871139a65544ae8b130f6a467458d86b9101e60242108b0c890b1d0416883190ed90a261dd828908a646849bb8c290832121427b872703fd12aeac6952f149d127600c8c04893713f434d8754825b041c3a5812c892750ec0894489a7fa2e3a239cf471e760d247a54469a29a454430e904888cb05943cf445f8f7a0b1a22bc271111e494c77b4453aa4e64c21f7c52d0a5e2f8a133c73112721d520eed8a52a7e08dc22940d982fe03640ee4043890e14b4021880102de25944b188df11e212ac6a7854883b70f941e5818107de0ff413381da887b0ad48d7420d808e111410644278f7e1272204c68d0d32215c08941c184e6070215dca3d043507ae15a8261096646bc2e986ef0ece12ec0f542ad855a0aec15a876908fe4d6c94b921108110d76197870929010ce600b835c85630ac4ac94135826a06a217ccb7918290a5600585b885172c6400c8b5a8507036c2cc420d8672083200ec01d004509060a3874d084e0be42ba857d051602aa0c4c2410529044e1418c4d031231bcbea8c73087a31c43d7811318c617fcc408681185e162c2d7871b2aba1a3428986fa887b5f546398283189a0624637853b0226318a141c2832faa044c639428398c6180c63182832f763162141cc63031231bcc858c730bea4de4c408c2e83130624bea8c728313062421e8c1d178a58d44ae919d0226318c1418c5930ba31342ff845718e2116e2d6868088af062421e8c1d0e1e044c6318bc52c6a25748ce828318b2617462685ff09422e041f48965124e0b6433c8c6c83131cc40898c6304ea0f4c60e81891632607c024888b078225944ae83d9170239ec8ce91d9318631c4242985f0bda0a0c62c84872eee30ba141c7830505062613a8c1d30e225748ce818907b650c45c0443d887a25bc4128bc5236e0b7c58c443d978a06241ec91db16320f0c1e5801085073134cac97bb18c5062639889d52586499c4058c710bda31b43db8c4d2dc631642f88c6305b207ec28a823282270a0c60e811318b2062424b91b9189a30fc2f987b70b1a273420d93d10c4631bc47b84f723ce10f4307854c82270a0c60e83e5050630740c085f123b65f0c5718b19178a46dc1e1895d0226467462692a518da0b64c04428388ae0a0c6174457987e474c62c85f1128a652c95c8c4d0f6a25bc63686b905b22e02141d37b12ba467493f861908ae31643d495670be214a462692a50c260a0c636445783064dec4ae8967233a209c8dc8c3f189a17cc8ea86b909ee5df45c0444d8bfa1132081c5ad020511363698686888f18d410a4445871a0e2c02344438bd60852220c267241910fe0b4821488770b443b944338f6a28421d2c6410e6a1ed41d286ea88430f64571441b92c625c48d5440d91de23c48ce89632355102674a8bd726cd101e771834d1df9101606e80db05210ef60c081ae87631ef48ff439b8e4611e424084c6860b1c8c26542cd82d201d4240832b06160cb474982cc80071fcc00142218e465f7a100c02b0801008601090432082411a0f2c1e50c7507d675185250a46008a03ec07d0dee23620e0c71d061d06464b385ef0f6605b62c984d280e7184c03941138f6e14bc488895d0ffe1b5c36d93b080e7115403996c2820717fc20e40b38c620792054c3332f65024ea9697dd0ee5020e7d1916708b645c203bc3bf0021014e31f83330a5620d410040458946601a015d94f020601dc022802b0322014c193831d0126069c0d280b30fde1b3c0b68083038202a2059c31d064e01dc02280930056142c0d3848d01665f82081c0450796024a07ac1050aa101de015832d0656014c03b8327063a040cb5580f482070c14022802b065a0cac0298077064e0c7417f811300ea1b3c22c8c030de61fbc24d930d1d2611e42f5896b132e08fc111946d06f207d4081839b034e1bc4b1683a3009e0ebc1108ff1206600547bf43afaf4e4a7a027c04f009a42da1d1d06b144642b21cdc04501250de63c68c8a822700ac196832b00a601dc022809307e617ac0c1811306af183c0e54113865a0cac0298077005617ac0b28112861b054ca1c8c54860b011401581a5012501161e9832d0656014c03b802b03220112163c0310f4d0abe30f884284831e6c120428380e65542132c8031059076e1f28ce6829b175c7e6405580aa0d5a03cc4eb0bf50116193832b00f20cb402285eb252a04dc16840458c1e0114089d69528c9024e02983fd07ca00ac196832b00ee064418e83270126071430785eb015316a44d287230a161c24246898131da4cb422b409380a600ac196832b00ee064418e8327012602a4022c32d06560ff439f968f257a011c0b480451762142c07acc0328ca17aa022d68f07ca0c9c4ee8425008a020a054c98d1739024e02983fd07ca0c9c196832b00ee33e40084083934a3972022c73f0b520c74193832d01064c9402284b701824a543628d070521011639f83270ba662e2015c32d00a6011401583fd015207bc0498e8b035a225c0de91d681270cb419381692e5a024cade40a980a600ac196832b008a01dc0c885a9064e005c03c8169243201d4367814d1d26024c4cb8c030f461bcca9296cd035e) (q (ReplayFast.packedGroup 6 0x36c9fd826103da28f410695250b31000630193e11d9607242b98569089e05fc00081ec80bf06fc02f93e08717180c8bf825328a64d4c2df86d32fce18dcc1080f729020ae49fd8e89048609841fe83eb04da06940cf86f11f5e384c0e5962d08d6017c02783af11010916015838b080a0fcc1db8603048a1a1cc5f819f1426072a202c02b06560e2c2028abd081b0cb439f86030d0e2854245440587160cb4015873f0e9e0fd41db8ea30c060914c408a1531725a34023814b02d210940d484ed1c3a13c44f28ed102fe35cc20886af098254bc1368d331f06074c434886b10de4b6442788e90a06118c2398cbb2c8600347868a552bb63b7a1dbc02b15790e2e01585131579043e667810f10d10e262838d48870710342a443678f723262157c02b0f4a265c35e934d32d211e43f4852500450a0e6af937a84ff22cc4b783bf255e4ab48da42718fee5c7c1e5878d0f2a24141fe40cda372314a01ac03506062e1a01ac29304e2033413f80350e9e01947448275314509fe1fa8064806b0a4c13880cd2faa3344008827f17960e2c1c6874f00ca4d4c74494d527f603fc82491472e363c5c7a98367204a3e740d482af006a45440db8fd484ff09c41e1801084e35f541dd83cb19a2049c1e98731179601241388b74819b1d3c149871300ca0ff400883c3179628f414180cd038606d413f868100c24f8427b80b3035e12cc27a872d076d09fe141801105261d3c1e18bcb28a64d4c63485c3173a2b445fd80ff2d5612fc25e84b9093e08341c188d3160e53340ae829f212d0336032828300220a4c3a783fd07862f2ca2993532faa09fc63485c3191a03341c18b9d00364f6c0de8bb3021a29d21c1cbfb01fe127c19794cd04865e140e9886d11560e247a490d71e21033607d80cd032a068c0e486130c2109fe032828300221d3c1e18bcb14e21864c55827f01f603340ca8603039109febea82e30706407c7de920104fe31121c1c1d72e8e21b4455838285c740cc7a48f11057f5d1c86b428380220a4c3a783fd07ca0f0c5e58a3d28a64d4cbea81c5037206fc07b93fb041a098422095250f36078c20282830b7e10742238c690bd62e7425e86fe84e309c439983030e2646dcb8489652e022b1c4478895123e1ddc3da81fd1dee0b8c513875908ae5a0c15f86a8889b0f4c5e5442187a6004203bc3d500ee2f2a1f3c60507cd0f5e2118b9b095207dcbed43b78eb2291c49d43b3904a1ff21d4c4010fde1fac23f92e4874f519c7c48c3c825f192c09793c50ccd030e061982a872f00acb20437fadc630a2118c07f046209020eed7cb301e077216dc20705b50df628d85ea86cb2b8cba683b507661bf4147833f1cd103f607e847d004509eeb5982c32a6261b4c0e847f04f50c2e2b783271b8909a60b4830a82e712040b5804682732b444aa87bf2826100449f8ad52f0204e407382691a1a2aa461e933f02e50b6e3098ad084a3038c6ab929f059e0b6c12890c1295e42721a2c3ff08020f4c1cb429987ae39c41bb418b8fea062c0004173a29244e42a28f9a82631fd43a9410f81e2531a031c26d06660efc29581310f6605cc031810e82e71b743739818821f1df41d486d91169025e199897112de251c412991280c7025c55e989d02621ecc1368333077e14ac14c97d50262163c3d98097157a09b419983bf0a56544cc0c896512c6257437386430c8a39ec44788f1114223dc48991e3061e0e9c8719907129a5cbc1bf816f06fa0d140b88173305e043c40f83d5069a119c4158063001d0d16630954309b90a6636c979482635f54098827f98fe251462f4131812e5eec55e409784da025c1df87fd12c60cccbd9854f18ee04c43d68d5918fe1fcc3a18299077e1ff44b188f1271610644ae91e324fe163419983a72362618c3748b87001e4aac62f9517186a0d94089849704fd0a661ec881482630efc3fe8963066614ac4a386d90dbe264c093d7d518fd025e13683bf0ffa258c4788ba9024e4e2c295813120560ccc48988f70a9e18642dc858d0f660d14353972f0a62641c37386d91cf63ac4233837d061e19140d38d791c02025c4a9426d83b6091ebea8bcc83b72ef45dc81db17961ebcb718bc132964ca430987bb178e09b42c585ab0b5e48ac5e483b70a26620412381130b3a2eea136cbcb0c2e1a1c94084f70a262eec3e18bc883b72efc0ed894517822efc13691d3177509b65e587af0e3650a42f997bb2651076e4a28bc107b20f6cc208b6e801f003c14c97d5164209b458e8421162e2c4cc2e97bb1629003e2108b17001e142458784f704da2c742fe845b163e1f0c58d86d30839003e1368b1d12825f5459081db16261edc1368b1d001e2bbc2108b1730ba5fdc58a921b261d076e0ed829992de209425741dbafaa2c840078421162e113458d87b515de5fdc98794d32de6076a007c26d163a108458b8983130e1154589874d053217f458d800f0f622c7a257c26d30e22c7222ac26d163a2504bea8b2104da2c74c2e977d16290a663a8926508aa17f414c44ad8b165572136c4ad162a108458b97d51642144c4c498bf0b16034c58f87af12da2c4c1db826d094612ba256c421315a2c5a210d7d506d30da458984212dc62c52210cb1108422c7459085f106d22c4c9e787af0f6a2c7c9588b1a88432c842f88369162609640b78b11279e) (ReplayFast.packedGroup 6 0xd41e583d307665b9495f80dd19722f2c48b889104e61b54ac28d3903fa02c4a4894cd21da3d2202dc0570c1e184c04180ad03665f541dd8b8b00b6070410b87b302da32641e58ca6842f0f2c65741c1879632720b6c3cb07a6526a02dc3bb2faa020c05681b31716259c02b860f0c2617b417f83d3157a016c3bd833317de05b45fb405b8c260eec5c5860f042e016c0e08d21032234da10bcbef0d2e2fda0e0c3bb1716259c413895d24fe258c478860f0c2617b40e08d19051233b20e0c60f0f66326463041b380ae5f541dd8c7b1a9a0f545b592750c26183c69381911a7902b602b8083015a184c02b860f027331ec62e896d18a102b602b80830776184c39885ed0e1e5bec634899318a5020e02b83f707e6020c05683d505fe0eec09c8b8b0e1e1cc42f682ff12ca257448f919d0bc21d64cab868d09ee1fbc601931b23d20cbc0d98c2909f2312a0d9d1e9263617b49f5848d01ba5af4a8c98e91366312209cc70f0776081c3f7868d171649142f040ad81060f2c02b85ed07ee0bfc1ea83d31842003c5e491b700b62574089919d240a3c62041d7d500ae0fdc1dd80831a9a0f2c30983d51a3e2d8c1e98bfd195e0ccc17f805b171635144b192051a965ecc61e408387ee02b4902813907a606cc1ea97d50e1e015c17f83bb0106245c5c5896512ba223c93f85ed038209cc1528217054600dc56b8c0503f2184c307830f1a4234dc0b89379255603b469c88372ca1085e02d860f02662fda0e0c60f051506ce1e997d502721c3c1fb80ad240a0fcc17f83bb07aa0f2c9b48b3117b628fc65a97090406020c3fd908920f6406c563893b12ca0f7c0ad86e3111e220c3ac849b043a53bc1504139afaa0fdc056920505fe0f4c1ea83cb16d6355436a8cb6815b5f5402b80ad18ea0f4c60783d507962dac65b83330272183c69e4139a36e184c1b38d26815b1c3cbea8057077602b409c86130c1e0f540e086e10e5e34ec6a98d2503664cd20e0c2ff2faa0eec3ab81c116d234ec6a98d252dca4cd4448895d24fe4aac374934b07a6302a0e0c68f18e504e602b860f07ee1e9400f83d52faa0eec09c86e10e5e2da469d8d2524ea06ce91692aa82730fdc3d2801f015a0bfc3ac875731c613dc34687ef2faa0f5498d91e9065e037461b945d2ea502b649d8083904a472a02dc2030da9015e1f98819010602b402b802b0b71015e04183f300b6072c0cd81cf01ee02b41ea805707ee067c993847d2d5e0464073848d0366170460185d904c21f241bc9799032e098412195ad2bc204e487680e91e4a101c5f5408387e6016c0e581c100ad016e056805700b6020c0e0c19f15a1058e8c7861d232d0476819905f195641a2041c11d033e4c9a02dc3d500ae0fcc0e6805b029605940b08ad1034e046402b8b9d0ed20c7401583f308d20fdc26d83cb19a2234c44e895b01d2487430e886d22063e9c8b894a9231d016e1f981cd015a0fdc0b181492b2600b4176805b010607049fe85bb0fdd070602d83f303820732041c3f3039a020c0e0c0dd26a506de861804d036d020e02b80ad07ee0fcc9fd93fd0b82090c1308ad1173a069c18088d31c26020a02dc31300b601ea0dbd10b20ce430c792815b049200dcc6d416380ae01d40a6c73f0a2228545ce4139a216345483d405787960f5409c805718362c5c635888b01ba2dfa09cc3d307aa0f2c1f981cb02de306c5e181c1162d046606e9452815b0fcc0568119027204fe0a281ca827304e405683f30232073407b83f7157a53440a6413982c602b61db83f30272067c0d381cb028a02b4015807506fa2e74bf782210bd502b61f98139033e073407b81cb028a0f541fb82b9015a1efc103813f07522e72056c3d507e604e40cf81cd0572072c0a281a707960edc1fb85eb042e2e7446984b901ce02b427081b6815b00dc0cf81cd05d202b411383a30105085e00585752db231ec62e8c7d18865b2c0bb994a836f2e7425884bd09b619343c78f4c82732b4410383f307aa04e49939401036703fc19786c1291904e610383f3065604e40e581450d825b6437d4139833604e40cf854f1fce419479180e92b2d04e608c832b0056067c568816505aa4c9a08cc1190366015a08cc3f7063e2af204fc0ff1f71015e1f981cd033604641ea83cb033e065c09c8057048a33d202bc3cb07e607340cb811902fe066c0cf8139063a0c5c18d8ef3011a015c779808d0a4e1d3424698ff036e0bf437a82872b9a102c04f41b79de60234903823708a2027a02bc74d250a13b4b398057046e2a3209cc1b7028a04e410b86b708fa134210bc1b7028a06cc09c83f307ee01d4004842100160184633932701ce3c8c8a78f6322ea46548328217006e02542308250884306dc35b413987ee0fcc10381390fdd0f4659283bf15fd07560ae81d50c1221ba03bc07716da1c7413983c124ea25748f183d1179654ac223830e87a301dc5b683c1084101de03b83d1312d111e1ec981688830f044cc41f58fca07d2216d38f0c2e38f21d2c965074a258a1b1c36309020de2208c80f32924a3461343eb965e09fc5e543b7892e1a721d7c5eb03dd0e2e361842d1381094e0d484bf0359020e0d2819f0a82073426d804f0106636c44e903320363dfcc9a94f480bf092467d4001848a180c129945326a616fc1c583f307ea004402f800101ee))) (q (ReplayFast.packedGroup 6 0x56c00283f300220fd41f2801303da0d0c1b7810f070206540dc88ab2f0a586a009c06102b6004a012c3e507e60bac1fa8a71000a00560f68010800b0f940024013836a06fc7f98aaf1e790016149806107e6004400a80051f7a406c0a88349049e0e0445388a910b221e4102801315b50016030815b002a00140dc831306420a4c1f9801107ea00941a4824f0076495c09d403b80c20fcc008834907da0c4c193829307b20bfc0418bcc804b056c7df8f3d01c6009200ac1b5000b0c94189832105260fcc1fa801506865dcc1b8952524ae0dbc3d08137008e053c0a481bf038600147f8901b203e3ce4a2f887725b25be482d86c108e215fa002c313002a053c0df800907ea0fccbb9836f026e05242a781c306e20c84192804706c61164030925720d6056c0ae929f007a00ec002908d1fe63cf4036846f211d0576bc2947103461b0435b414f8626005403083f506420fcc92b906b06860a4c0a78fbd2036054409d414f864200541f983f50626018492b906b06860a4c0ad810f02770e0445388a910b221e4102945f00262b6c7e1410f82b641ac7df8ff300d32e4c08b4015864e0c4c149806107e600441f683d905fe4d3c03481bf245200540418ff31e7a22c47c3406987e600441f6934f064e0c4c149806107b20bfc09d80831c5a3efc7f98069021e49f40788efd07f64242041c34917922ee45b7873104ee020a09dcfbd1fe2406c0a8810d0692093cb2487c904d9043e7df8d471fe500567bf8ff1002a406a041c24f02b60e0445488790416517c9f1927305c101a680d8fbf1e7a19547f9406187ea020c788815d021e0fd48198ff900d23f2c0df8f4901c6027409d8cbb28e65e9c42392d90222564c462886900c2153c0eb90fd0c32294c43390fa82770fd47fc80691f9606fc7a490331572440a034c3f51ff240cc0a78069038a2abc7a4406987ea40cc0a7813b1ff2043c1f483e501063c44733910b039201a40ba886910b25e342a7855f21fa136c27484e521fe222430f8245235e0004a6c417587ea020c7888e67206609e487f9109097e174c6414069a21640cc0a791030d02484c30e855700d105760ce910881070fd481980e901620fcc00883e507d2043c041815d03ae43fc434886b25b23b3c0d08293053e41ec1308175030a00041228c66830b0a4c1fa874f04560b8a0bac1bf2c3e3d220aec3f507d20fcc008903301d2020c0eb886b1d9e068414f907b04c20a4c1f280ff080a0cba041c10f07d20fd481980e9010643fc0ba832b030a057488541858c3218748849103030a1b047c997a71f9608ec2b6417581fe18640ae910b0c3a4424881818508fa5abcbd3849f12fa0a4ca2985c282bb07140de81c31e923fe4ba38aae810740cc04181c503860afc7a4410f87ea40cc1f483f3002200ac0878f1101d207040eb81d302960574bd397472206564c0da8577038605d4041818f21fd07068198f1101d221a443592d91d9e0684149829f28a64d4c83d826127f6590c7a441a1abba02d47fc809503723d22087c02b07ea40cc1f483f3002206cc83d810f038206847c941c183ae21ac427834f24460c8c7fc81b51f9506ce130843c8343068c884410f87ea40cc0d090ff221203c4041819d038a070c7fc8f49021e3f2a0d0c61900560fd473383e903420fcc1fa87ef055a26320d0c47d157e44220c9d31b047d05b61fe80570801054e4d389e907b6287a099d5ff31d902be7cb8fcf1a26515a02dc3e500560ffa02ac05b2db606043fb82df2e3e09d41e583e507ce1e3419887950f420cf419f83b5086a09bc37e828f03260b1c057816d157a17ac02a81a10352130c4e78153134624141fc82ff061a07040d98cd90be204ca0e0c5ef0a5e07020a9c27507960f940c083b504de5c7c3ca83310f1a0b7c3fb85ed09ce071c48283f905fe06cc29781530383172c05641b398a605dc05689650b96223c29683ef167a510c67441a18302016c1f2971f0f2a0cf41e58435076a0a3c05782750f1a0cfc37e81930bd601540b696db058e0cc41f382df03465f8420c8abd015a258c47881a102a632620d0cc5308a630e20c8c335228105b60c0805b07ca5c7c3ca833d079610d41da828f015e064c383833f0f421e3413a82df02da268c0e384e7082e10641e583b50dfa2af42f58c3b00aa02b44b188f1271631220b6c18100b60f94b8f8795067a0f2c21a83b5051e09c4057d849028a02acbf78494815b128c3fc4083a216187c819405b8d1217a428f4057810605b41e580ad00b6015c18e8327005617b40578af707a60f6c1f540af80560c744458b86810702b4041816d00b60c74193805707760644057861315e2559c3078af2832317b493a895d233a478c95786131116183c5bd95672a99020e1e5808300b505b61e580ad00b6015c1dd8613063a2dd439c85ed005619ec8168808815b0f2c1e997d5184a015c30980572faa016c1938083005617b41fb82ff077616e4162905f2206056c0568bcb1616278c4ef8bef0e3a1b543d9825f049e5014aae40ad805616e41f9914d064e5f5418e930f06660fdc88182ff0daa11041a6816f1f4e0684c3c858681070c9c122405b87aa020c05681b300ae5f541dd86130c1e016c5b18b6d16b62d440c88b8a80b7015c30786132faa02b404181b30e1e17b41fb82ff0776016c6348c531a7e) (q (ReplayFast.packedGroup 6 0x141fe801b064e0cb40468167061617ac3fa80a704f9006e030832b003600a4033401b80c200141fe832b065a3a8c00d816b1d261bcc01b86890a9900de3108061000a0ff4193802b1c7a62a401b82cc80d317ac308406780d2063202fc06700be018404f80a3003600a437991ba8147028c0158abd013e182c5ce40a3813e1fd4030800507fa174c13e832b0ab5027e030800507fa00ac55e832d0bd60c2c288806e806f0184193803680df01841938e3d25224c9c1668037a90200da02fc05f00cf0184002806700de144c206406f805601842dc806f0c2217ac55e8327065a00141fe809f029a074422292ee813f018401585b900de025630880838c1e17aa037c02b157a0184196800532160ff430685eb25221444185406d957a2d3c1e083c880d300141fe832702ce10b2033c01100c30c9c02b83cb0c32091202fc6210df100ee0f68b64806f06ec0d74029800a048c1fe401b86560cb4002817307f900360f68f0a8013060c8de98d3087e177a002c037002e006c00683f3036a001415a8029028a01ec0a3826125c206bc1af80090d8215dc23c85ab05621e2405c85ea806f0034002801b056a06d491492e08053564c0d4401b801a00141f983f50052059401b81890036052201bc00d000a098401486c1037e15d4c0a4029801a070c34081b507ca00141f980110052002467c8b9d245206a412985da801300340e18681037e0024002826100c20fcc1fa834306e604dcac994170d6e2af40d1809f173a234c7e3804701ce00dc22c811d32a6058a014c00d038606d41f483e5000a0fcc3cd87950f42046cb17889b035206cc0568b9d0809006e01696d6801b00a4002801b056a0a4c0308b4b00763f1c0068ef501c23ce2006c2b50526333c434800d05f63b5a01dc029000a006c15a826100c20fcc00881b90076019c02f80e90f823bac0e2811701ea2164771886904d2234c0eb405f800a006c15a803b2c5a0aac15b8e0f0dfe416a01dc1b90052001400d82b50526018401d8ef51fe20434aee92db15b500ee01d8d471dd500ee667800d90d63b3c4348859016a003456d4029800a006c15a829300c22d2c7de8ee701d2074c4358ecf016a577c04a8fb303723cb200dc061005200ec7e18249009a3ef400d8ee701d200dc5a5800504c20fcc00881d331b621ac22c884f07ca017c86b8f2c80bf3ef40dc93fb038a3ecc7f48a591ede05a47f186810c3a04dc67c403b87d252bc002402987d20014a5780610076092412b806700520fa400d8005218a3bfcb5590b900be3cfc667809510d63b3cb2980b705ba42d202fc061007609241f48257218a5aac85c806f0052006c002826107ea03dc19781c507ca06dc30f8244807700a400d80611696017c7e3803b07e600441e1800e80bf001403083f3002206e402f838106865b5ca7c81ec80bf229c455885910da045c90e8eea80530fa400d80611696001413083f3002200a407b81b9065e3fc4086805f07ca2b6c0f6810910c1017e124806d20aa407a014c00500c200a412494af203d00a677a80371f8e00a482d8f39012a012c002806107e6004407a8f7f00be41a4034845d08c6415c828840b297101a601b882b2c223b3c1a1965327ae414202fd05b1dea3ce404a8fc7006e001403083f50d1a11ac5b892272c2220ec44e83432d06594c16696d7093e41449a98cc08053012c002826100c20fcc00883f501fe5aac197906904ae03d47bf82cd20be2274236922680370fa400281b300d200a4015808300c20fcc008805f1e5a374407180ad2a7a47b47e18249003633ec1a1834b0bb63dbc166938f1579006e00d82cd1fce3dbc0ce834b2fca53da034c1b3038a520403483e50a163abc122405f800a06cc04180610052017c052819501465aac05696890f0e60c2051cb4b28e202846678cc51e51017e0d980a3015a51c46a3805f01420b347b8405fa8e2351c80381b30e9e017c1a1900b1766176c24f81d4815b5aac0f540a39b2a19546f7405fa8e254f46a391ed1fea2ecc02f402980560fcc1fa936919ba53041668029214a4e3c0d18137157a1854948408380c22d2c0028e0f1f7a0fa40d9806901463ce404181951fe2043456d8861115e02b49b4905506860aa480f40ad80c22b6c42f800507ea01b4b24889d0cba5aac828817920b5020e00281b300c20fcc00883f50105028e707800500c20fcc00883f5036601a416680839efe3444082855100db095c1249069203e1abc8f6406981f609841ae80a307ca089a009c74f235d0016034801307e600441fa800506de406c007829f1dea068c832406987e60044002803d87ca07b2012c8250159004e1f9802500c2004c12780110692056c01dcce303a5009601282ef00c20fcc0088013069200141f683f507ca00ec53882b925de00ac0ed403b804a06fc17781b901d203c40308013049e0fcc0088349000a01a4b55803d1e4e3b9c77f803b1dd501a60ad8fdf00d2401a01ec025000a520405183e501be0fcc00883f509b65a24283850b023207b4bb98371041a1e84a73402581c601841f9801100260d240028fc728e236541f496ab1ece00f479f80251e5a51641168f2910c2065408b8f30807b12cc12d82e70dde46ba012c1b5000a0fa46ca83f30566009201dc117045a2182012c253035a174c0599353157d004e012806120d6) (ReplayFast.packedGroup 6 0x3ac0778ef480130fc400280f500120e3c2828269003a035428681c927ea060c13d401d8a0a5f54222847108fa141cb6182150bd651940c1848303c63e043c9818b041e0a62004c3e907ca03d41f8800500ca0024059850f0a2a1a04011816b313e1864008854f04da0efc5ba830720ca05047f3400987e203d40048fe53146042416083e52dc2127c008800500ca5f5400e8215012a2af4136827311a60a7407580bd1d9e21ac6679067077e029a00ec48d00e2160426d84d9089e07240be817f00660a0401e4009afaa0e5429e800901f2110c3c28071003a1efc2f587532d4903e629e80fd075d00261ca8393079e125c8dd9465030600243c58793039208bc3f380f905ad03d61ec80f501ee03c408c80fb2faa0f941f483f1088a09e4222801104fa17ac56894ab03ae4bbc56685f1232509f65e18b7f2dce306a13dc5eb0d6d09e6a3281830f161e4c00381c9015a1092139cfbd1fd218747f1404d809a012c7e14271a026037a134c00500ca09841f283e907b2095c5ba87310092003a130c3ed07d20014032825b9712095e181800e84a7135c06f4251b0e24f045d4424f8926003a0b3c78106621dec8f74133800204640b340b58e9e02d2014c1330051015602a802880b7016c01441f583ea00a2000c001005109263a78e88848b09ec01440c3818600a211dc2af005108de255802884671214014422d8e9e1072115c3050051028e05180288403080401441e58e9e0792114c43b0051089e7ff80288127024c01440b38e9e02ca04cc0990051088617b8028800f001c014421d89d600a210bcfef005101be0378028841b18a4014420b9d3200a2102cfad005107ce7d8802883d72f7c01441db872e00a20ebc5650051075651c802883a3146401441c18a0200a20dfc70b005106de18c8028836725dc01441a3900a00a20d0c74f2d5d065632d8028831f1d3ca6a418d8e9e514a0c2c74f26a505e6c53802882eb0b44014417392d600a20b3d91b0051058e9c7802882c362fc014415faa4600a2052c0a500510576c21802882a355e4014414f831a00a20a6d71d005102563a78094828f2adc014413fa63e00a209dc997005104e64df8028826316a4014412f8d7a00a208ec6b30051046e3a0802882331cfc01441178e4600a2088c7210051043e3648028821b1b1c014410b8e9e0cba084c74f0a4d040e290802881ff147401440fb8a2e00a207bc511005103d6285802881e3144c01440e78a3600a2071c771005103863b6802881bf1dcc01440cb85e645ba05bc0b7017f167c1e5805a816f06042cf87f700020f941e583cd23d601540c383b5035a0ef41fc86f50dfa1c1c0c88f1d0bb902d68ed97c307960ff4c518e8907fd02be01a8af6815b059c09840a78c32343a030c61300c102960008ace814711f41cd409f8bfe116a04cc001021502560598abe80f309ac0b9407591e62a5a037c0010bc901b60978eda80cf1efc3b1406185b208ca02fc5ad0ced014619c8be480830f5401b402f88a21a2a014cc432faa00bc63e80290a5616342f98a5f0f6e0e0c9e8841b23aa23dc07880a10ac500a662896e3005100ee0c18426805300ec014827518420f0462e802f18fa17c495c93f312de30cc1b4888728123d6a014c02918a200ec1dd8040805300ec0148051077e2f22028cc5100760eec0178c7d194614b42f893e727e610cc63d8c8518ea1cac165403b80a23144b718bc9005e31f43fe895d233a3174443803b04ea3d6a01dc03b18b9014602896e300a200441ea859f0306637c5a640518022314463e87fd12ba478c028898f26c5014662e8b85007700bc63e852d086600ea020cc7d005e0f940c0822906ca31744f68c7480770b6463a4037801a100a017c59f1842319c01780372f7604e462e85ff0f7631d401d85e3186500ee296937b0e3647c424383a4805f167cbdd802f006f645463e402f8006040c62e8c510f6e17d45e48c2106660efcc8e402b8f6e3a7a014cb2d077e0f04584401b8196518a001d157000a4762000d7d5003600042f4802b00aa015c19380150036142c00085e92d1e1cfc02b832d000613bc006844508ea4a52006c00507f9000e193802b0002015400d85e90bce000c02b80db001a16e4008806d1d75003628580570e460c9c18e802b065a1c2419d9451044e2fcc1bb8445017e0d6c02087c68007006c285802b000201542f48abd00ae0c9c18e80050a9e184c38186c523ae3abc22480db0e1201d41138145027e066421c800d04da57147c18d330c3e07b4057400180360c9c18e802b006e000c02b86190a3a0002001c005003600ac03c8abd00060ff4195832d00520142001c01b000a000c0158079157a198c01b8327065a06c4017802907fa057c01d801109765fa44b9402f865a130422280298a360e6c94840038056006c03c8663006e1c8c193831d06560cb4002802f006210ac247829100ea000c308805f035a06c4030988d071a0dbc01482f080c30c9c00a405f80a20ff201bc01b064e00ac00283cb2b0e0f9cbe1971f013201e4b6b878d2b0607cc308401b80de00dc015801b157a017c305806680bf01bc015801b00be200c030809480df01bc00d8061064e00140e681cb290206bc0d485eb02c20444b71814880df00dc015801b157a060c033c5eb00dd00de01b851100e900de03087610ece)))) (q (q (ReplayFast.packedGroup 6 0x5b8c61e85a10d1a01dc00a8b5d28c901de0368c3d012a01dca3240958832108ca8b805e80ef14a42d0937b0d1a258c9c8951480e32af405f8c1a80db2af4001811300da0b7c075807100da01dc1ac8bc32dc60f5403ed415187a306c1df963518ca315c73d897e80ef2f0c625806d28625f5403887b701d609fcaa083bf183501c6bea8c6a80db01b400780b72faa2f0c0758c6b0e62505460d80490882448499f406dafaa03ac635800f0496312c5e187b700da36acaa08399066611042fa83d9267e05bcc1f8c5680db5f54398870f078655042de83d9016e4cfcc20867e80b30e3c1e9821910ae033c1b786c3026e011c03d8cb2800f060c3078006809b03dc07d8444809713e404a403987a20f0c1e08bd0804f5b6c1e583f905be042a00ac01502d6596401380152cb202f401c801502621f8c3ee816b2cb211f411781230b76019430c814f07220974131919522d24194482879d009a51b423397b52f8100e63ee801502d611e42dd821d04765f4a013d6cf017900560b5965900ee08bc00a85b9218e0164bc7805f0c5618640b596ef2b360d0c1e980392b2641b40a481a9004e0f8c8529203014e488cb8240398c3200e40e5800524065d1403280a7230603bc2e480ca807306640ce803920b63f7c7d287c12b5100e627d803925a64b242528105166e3bd201cd0511f4256a47ec4015952201dc069838f07261f8c3ee816b00ee08bcb2c978b08f200541ea80390bce031c395839f017204542659581082a01b201cc7e30fba01dc2f587f5120a00e4038800506ad00e600a83d507fe05ac03b822f0fba1f8c2f587f5120a5964ba2804b24060e3c056970502aa00e4bc5845907d20a2c0c9806526be630200ad78b08f211648f4838f07261f8c3ee816b00ee08bcb2c80150bd61fd4056890500fa5c14051807131e6072c1f8842481475d14082804b2406055401c915f0bd61fd42e2805f2caa17549a3864b00da4f0c06497111ca2636c2528b55291e07f4184906e80fb01dc00a85eb0e1e017c0b5839323d23a4c11797d52cb20bfc1fb82490e8e0e3c008836125de13e4a8885ed081d0056bc5847908b205ac1c787e30fba01dc11797d52cb2127c2f38f032fea005405c8753120a01f41fb81a902de0044977826525062b3203ed2032e225c14728974502aa012c4be8f790612019200ac38f034e005203bd7d503e601dc1c78a9100fa028cbc5847d0cc209d406383f70315028e3988077072607cc0b5965900fa47a4bc580a31d2611e423e9741264e5e7c2f68941168101f61c7839302d6099c0f88637018a07bcae384c507ee01f408081bb035501de0f9816b06f6162cb6780590b7e11e433097412e4e0a4c03b823d132a253c8ce985f0bda51f211ec1f302d616fc33096cf08f25d04b93829300ee16e4629823d191e2514bdd8ca4847b07cc0b585bf0cc2031c00783c1047901de06385b92faa0a4465c8b6d00ee00d2149d72703e605acb6785bf08f20f7419b893504e90a46063965902d616fc23c94212fea5f541bd858b05224eec3d693e50fa90a46627972b0faa255c4a8882517161a8451d8c73183e1cbc32b423d82d65b3c13a83f7002107ce0b581a12d9e62f42dc41a182d60e4c1c781a108fa3a6c07e85bb03de18bc1f88ef2834309d41c781a12faa05ac00283f7047a07cc189914f04ff02dc99f41a180be18648f481a113a509d6b2c96b884cf16d401140a3acb216e4bc587dd08fa198405180c70cfa07cc02b96b883e700445488cf883b7164c3d98d710fa907668e9805e835f02dc5ba419196ce402a0c0c1d11739048622586e50d620484b9841618c8a190c0ec8dea80bf5f5402f8c3682bf03c406f40eb8232076a02fc0eb00be1fdc0c083cb04ea0b7c1f28187076a016c37a86fd0e0e01540c881ae81d72a4402f40c381a6058202fc0c301d6304c5dd83bf00be30b40af8c2b0ffa2e9c54e85f112ba2ddc614919d05b24a94618415f80be30b40af85f306fd057e0c183bf04fe0bd41ec983f16ed017e02f97bb1855017e401805f07b2502c5bb80f3a37e50c40b78441001d017e1df827f137217d43d787b5185230d402f8c308187030c61683d3182603cc147870f0ff227344ae8c2924fe467401d8613185617ac44385f1238e4932079c3d31826099c61a87af018630b4079870f0812158461340f3986a1ebc60980f312a2253c412919d304a2ddc0af93e3022503ce61a87af018630b4079868d2666309a079d43110ae044c61a87af18260b945bb40c387a6304c0798001154a004410683c11d4607cc06f800f018601e2079c3d3182603cc133cb0f07820042079cc270e1e000c61a87af13d627bc1a184090522287413392430cbe03ca148cc131006502ca188b76851f00048ab428b889650f42dd420b8232082a144c11709990a1e790829b212d0a068ef8b7b1116305a13ec75531ba1ccc39789c884f3194c25442738fda0ec45c74271806e068c9d14253a99e132211ec5b50fc61f7424c81ee844308041ca8228841f00ccbd0823c83c71d143de93b483af50f41ac868d049d062e977801082b3108c2534141823a094c0b94109844204340db40f987822d0a07ac70f19a231fc7b99239248103ae6098333177502f600080de81671ebc61240a7a00e09c4032409582b20d42028c70500a101c60c185ea803b) (q (ReplayFast.packedGroup 6 0x247c9ea875500be13dcc9481e10eee12b2027c01b0d1a002c30180b5006a1c3c0d780b30e661fe44b289632aba247c48980ae8037018c05a80ef00c600d4387819304ee006ca1e818b02ee026c187804f2dfd026e0a7870f0332133c3fc404f8d261ccc1ce8b8b1442259416996dc8037018c01a81010036537c0cc401b80c6002cbdd80bd020214bc0c98603006a1c3c34c8113009e05bc04d923500c6064c39980351126478ca1b82470812098411e801b0399026e0b7806302020e741d08b8b00c6002cbdd80bd0a5e00d43d9816b029e18644b18161128d013ebdd80bd070a47c4123805f07a617a4331804e80c702d401a987112ba46744ea80cd0d1a1a4c031985d013603d40798b7a81eb0f6c1e340f38d261a3414b943d30a62e0a04dd87112ba467401a8063019a1a4c34c868d30be17b44ea83d9001602d4c0780f503ba307c04d811301e6084c3c083a123e2017a07ac03530e225748ce985f0bda002caa18d3120da08b204dd87112ba467401a80cd0d2627541ec800b016a307c5e3833301e5018e031800b2f7630ec1e98035019a02d4349868d30e225748ce985f0bda27541ec8c1918b6280c4ff954d03ba026c6244063806a0334349868d30e225748ce985f0bda275400580b52f7630ec1ec8c1918b6553403181dd1891033601a987112ba4674c2f85ed12c6244c4b2891f0f5e1cc4005870f2aba02be12d97ae813700d43d7987112c6244c478858f02ce14ac4a3972f2ec6055c4b2891f0e62002c30c870f0d461a943568e0a809f005c15d8431043611140be80c50269002e01a80af01360dec027800b07d20ffc17f80cd132a162c07a400b809e00d4057800b07fe0f644a089d4801700d4057809b06f6002c17f801501eb00d405787af0e6200ac387987132aa25942f6891f24662e72027c035015e026c1bd87af0e6200ac38783bb07a6015c1f88b8b2df601944b185ed12260db44ca8a310d461a942c585a30c3a1994568819f034e06940c881cb039a00747bf810729e6136c0278830813700dc0b683bb07b223e2005c00b01360336523895081370044057803506da00d434c868d016a0a5c1df83c10226003c42b826c801700ac05780350f5e5474398870f0776002c5c588f92df625944b185ed12262b444ca8a31033e069c0d285a30c3a2d9c4698e0b1efe46e404d954d025902be057805700ca0f54066837b08020fa411e40cd816a03bc0578295006a0eec5c589631226228402b806507a602d40ef826d06a6438cad3824d0332549c09487d720be05ac35198c0815f00dc1bd8035015e61c44b18913033228c4a9381772fa21f5a057c03706f600ac01a987112c6244c6ae8100806b049c0578c53006a5eec54e8c5e815f00d42ff87bb2f7609741cc80f5239a5d0c0b7805f188a61fc62f4035806a060c06689cd0055025e7c082bc806b00ac01a805f0bd6274c1468ce115a2184c4e68c52806b00ac12e8035306a4fac2f38c530a5208bc3db9959012e113201ac02b006a17c462f403598be097412c816f015e00d4a048b9712821ae201ac25d0e622d0c07c803524ee473467540af82de00ac12e89cd135e314c1ed839d00220f548e680ae84bb308c05ad6db07ca02d212dc58b062108ee11d80c884ab10bc32e86331249092e000828f01be52ac948410f8fde043c0e091a70bd502cebea80b284935f5413e40f5afaa03d211ed7d504b501a6bea806884775f5424e4019afaa0062119d7d5065108bebea861082ef5f540bb421dafaa3f0210ad7d504290866bea8cd083e75f5442a41f1afaa4c3a0efd7d52935075ebea869083775f545d241b7afaa4bba0a9d7d502a50676bea89e283335f546234193afaa2e220c5d7d518f105aebea8a1e829f5f5450d4137afaa2ed2091d7d51939042ebea8ba2820b5f545f74103afaa2a6a080d7d518a903bebea8c2481d35f5465340cbafaa28fa064d7d517ed02febea8d18817b5f5463040b9afaa2f6a056d7d516b5029ebea8b5081475f54690407dafaa301203bd7d51aa501d6bea8be880e35f545a2406dafaa324202dc117023606dc119810301c5014e074921d10d63b3cb3a85ea8057014c01583cb00b62af2015c02b1835014ebea8071005601b405b8caf00a62af461e894527c632544b2891f287a1a3432484f703f5014ebea802b016e307c03b8bd500ea2ca41ea8caf00a601f203bd7d5005602dc03a8b2907aa01b43478caf0e622af41c7982d06ea531203ac06d0d1e00ac05b807516ea01dc17f80a317aa0f4c55e838f1959028e8db8d8525f901debea802b016e32bc39894c480eb5f54036868f005602dc6578731062901c6029802b016e327a015d7d50732014c0368c3d2652124462b8c6b14121c5401583d3071e0a3c4a287f9189601d402f848d00ee184c0384077afaa014c62b8c3d00da1c54994802b051e1fe44ae91e3233a259463583990c7e4cfc5bf89af2fee09dcc64877b075501c6bea8c6b0e6227cc656928504aa326a015d7d500da1c5461e805318ae14b45048c6b09224ca45e183bf100225944b1895d124200ac94791e3189601d43da898f00be31945bf940903ad014ebea806d00e25b8c05180770e3231ac6258a090f6e014c0ef407780ee003a051c077001e5f5455e8bc3051e01dc0388c6b11162dfc134984080ef2af48e9805f00da) (ReplayFast.packedGroup 6 0x7e40f34027836e029c09193ed02090086002800d2db6005c0db8010801b002c1c783d3001a002c1c783d31959005e017801700161efc1ea838f117e016451e8f810c2602ac01985990b6216cc0108495036a009cbe94017802e0014080402f802e0014080802f07aa00d419282c31ed60b7c002800b0f7e46ec05e801902261e94394821105921c14142811501220d043254035802e001408082df000a00bc027803523a602f401c800b0032044c0678f03008e1e941ea85d7028a6574a81982704aa049412393f703ee229201cc00501dd00d60178039009200acc38896511be0f54387805f09f200d401f8112806b00e4015805f09f250c4c388965123e237c00b83d50e1e001400580cf0e7a08fc01a82ff1ed60b0c10880430d1a35b420c969d017a46ec08040438492010c3aa402f80720124015987112ca247c46f800b0162031c02f84f909524f6420c8423005d013e005839300720124a188023089608fc7c0802b30e2259448f88df07aa013c02f84f9006a0bfc1eb82c302260844394838b0d8635b415e80672eba17ac10a404f801600148e98f030226006405e4049800a0662021c733000a50c4085403f8c7e108c1eb815909520bfc37486e124a500e60058017000a027c0804035800a002cc7192f70e661cbc3468dcd026d0096001800a802f005c015800b07aa00dc1ca83930a9e005401240178e1e1fe44b188f112ca247c46f83d5000a002c0cc82512716049420c8017012a545c0c1805f035213e405893d9005f1a346b68112802f0014387819904a204943fc895d24fe005c02f80c725c205bcacf80bc804b0f3c0f24017a6f6257493f9385002702f4002c025139a005c00980051891005e8e9805f002e0094398870f00160a0c3468183005e17b40e580130fea51943c5879308ca1f9a017c0250e1e1fe44b388270e620a0c34684f90016655431187ad0b16283c3f340178016005c1c783d304d222fc04b401787ca0fa401280130e1e1fe44e6895d23c6305c5bd898f177d004eb71801307ca0fa41ec870f000a1cc40058b7d1832128402493071782003c1dd838f00b222fc08989f73012316a009c70f004a001439896e3002e004c02f82830d1a00bcc16943d18b500be00280b709b9004e01296e30c32002c00982070b6216cc01083ff02da2a44017402180f60ffa009c70f004a1fe44b2891f0e6200e401083d50c26004c00296e3002e1372010c039002e5b8c01a40138026008201cc00b0f7e0f2cac38187015500d60028731162a00d4aa68048806b001460c4017802e013c02f402f804a186402b800500160e3c5668010802f009424f84f90c260374a468017005b333412040178c26037458294312db65b8c0128619000a1cc400582ff00ae0c5c18d807f02f6175c2249943159a29944878017071e09ca012c00b0056027cbdd80250006001461d811f00be1c440698ec117820eb46244025804a047c02f4025800a002c04f8a912f76324c61d852b0f6e000c5e980d326f63b044b19383128d004e00584f70a7a49e43ac400580260f640028025023e00ac4a08886804f002c3df8005071e09a451e80c70e5602ecba581a90a720142012c73100161f2402f8411155a17b4015809f01a61a048328065034201ac88440138e1e0094398800b0026017c09e8d750bda17c428f802b0006027c0698681229e18dc2c585b7034216d417c84f7085200e402140138026047c01580270c26018a013c11f005617c412c816f039a0354015800b02da419c29e802322fa16c400a4013804a002c3a28013010e022c1c986bb0c0222f42004013804a002c017802d006a02141ca8061004e004c301816c80271d14005979f0d1a1c3c00984f70d3d009e012802f005a002c01a808500c201b4009850909b600ac0e685f11365004e005844b08be1ef40908437072a0214013848d0026094cbef85e90e5600ac0c685f107f2067c0d2803e8027002c1ca80c700261002036c00b0896009422f87bd005e00b401a808500c2048421b8395004e052c2f6860309ce135c015825902de071cac98165007e031c00983f907760f4c0d391df0772088c1d38c8103e607c4181809d1aae2f9a01fc1a925c20eec1dc828103e100d63a2800b0896011c06a850d123607ec2f681491366071a017c7450016117c3de870f0e6208e40f186852e721a340178601068e0314c7782ff248d00be4ec802f0066036c0bf80c1007e087a017c17d0286072c27381c6804b1cc400583e90e9a00d4ba180d9091a00ac2f88025011601b43de870f1f1e096448f816f2f5a63a40a18033005e1144107944b0d1a18f2036c0352e8600ac0278063a8725472012c035009e5d0c01585f128621cc4005806300fe112c7818b41004a25ba031c3e90016018c047844b2749018e01a806307d2600c0279743005617c4398800b008e008c11a8cad16820eec8164063818a1434bba404f81ba1d341f48613160a073c48d83890462011a01ac00b00be013c04f8034809f017c00d8035805617c409e401b81ba0fa40058603045a16dc779400b80c6002cbdd80bd003600d4031800b28625d0caa1805f02de47c4c3f8781088201c201ac063001602d4bdd80e900da5d0caa1923700bd006e031800b2f7602f40278063006a002c0c982770e66006c34686030e1e61c4a628965047a))) (q (ReplayFast.packedGroup 6 0x3600280010802002400580fb09ee04e402f871b000e0eec00183d31002259446f83cb07aa046400694f30eea0204c0180e104c6044484e8065229e43048ca81f105a60a6c13c8b80801b0014000800b000e35440cb819b117641947d580a11fcd002e00280010012001c1e583d50776000c015800b010a0354c7781bf042e069c9ba929080170014000811901c6201c20080df04d6082c088868d06f604e402f80790eea0824039821903b6005c0804009800a0004001808d011e0d140028001023203dc06f847503aa00a2003c005006e004c006800107fe04e400180070016181c8dc81b50011002e309827a800f001401b801300060134000813900d200440058005000e07b2009c005001a000409c802b2522020c5ce400d800a00041388003800a004c1c9801907e2000c0e880fb0bae0052001c0050026000c00d8395001a046c000802b0496037c10285eb0c0e042200cc0050026000c1c980010032089c00dc005072a000406b802301ee08a2001c0050026000c015801b0496007c1f8802101fa07ba010c00500260fc41ca802b000600045688011037a03ac0d6897b048a00f200fc005016e004c1ca83930056006c12581c100be1c6c001800107fe05741dd8027003e0094049880112c623c4010914f22d2044c21182f8804b001409d81eb08ee330200fc00500020ffc01582db00370014009802b004a006c00a8181000a000400f401b800a02dc0098393072a000c00087bf01d600b40ba8737018a006a016c00501be05e40e091bb0bd500960098025004f081c00a4025800a000409c800500260fc40d383d50006000401585eb004a63bc1104025800a009409d81eb0062528a012d56d00ca003c307828726e2187484f402183ae00b4089401b800a04c40e080df03aa08ac08687e1086e11ec98a4013800a000400d8013003f001409c8082802700140108005003600ac01b819f034a004c1038b9d2a06043a009c00504020f6400d80370776010405b80030002007c09c8012803f00140bc8c032e1604e42f54013800a04bc251880112c6047402f8013287249bc0228b82803700140018131000200ac00d801f021a047401b804104022b4499383cb040e0f143ef87d902ca05a49ae802724e2009400281c9035613540d94027800a00861f48200803f1fbc0108005000204e4002801b0fde000401b80410402007c0d185bb146e05948f4931b02321fc41f481ab047e00960dc80e4803f001400081a30b7605940a580df000605cc3de8151046e276426d81c903361d747bd81d310d23d8c17d8fe680370014000814100361fbc00f8021840e00da00fc0050002006c06f87ef2c424c6c10084df07d208fc072401b800a000c098802b006e0f2c00d801f09ae5974948931d082619a200fc01b006e00ac103801f0af61dfc948401b800a0804000801b09be0fa40e1927101c9006e00280010402071410b4019800a000408e817301be136c0ca401786d64692009c005036e017c346811d0466075c2d0807d014602a403b400d800a046c08b805b01ce051a005c00500aa04aa002c0050332009400980050016006400d802b004200340dd981f0226258c04f81012f66047c0f4818a801b00140068017006d00360068005002f0f2c077400d86f6006c015800b01a6009400680170e1e001454881b703be02e410e8a2b219604940c781b08043005c007401b801a00140c98013004a001400c81130e66006c009852d30e2258c4788965123e001400587a50042638c02f978908324e2c2a3858b004e1efc08040278fce002a010c01704ad006e00b800f0d1a61c44b2891f001a001451381928027003400b800b00265eec0c1801b071e0f4c01d826907fe06340c281890b76071c91084888037004c8e9802712c623c44b280210036004cbdd802b000a017c0898049005b4e340804027802e001454881b71715008648f80132f7600ac005802700421a3435881d9001a1c3c002828325821ccc09b4027b0e6004a010c00b0f4a006c3f380150fd1006eb718012801b002c006809f001a008402b83e901ba184c01681ce801b006c01596db002e001400681b70e1e1ffc4ae927f23c66384017816f004e567c06480e927da02b2017c02b2db6005c002800d036e1c3c3ff8967104e25748f18965111e0fa40108057059e60044af826f001e34e401a802f00ba032c0ce81d32a5621a444183e0805f00d4b6d8017000a00340db870f00561ffc4b2888f12ce209c010805707d2257c13798e13002003c69c9803044a0374666880714fa25748f1927f12c6228401981030246041405f8027066605c401780391f2a4fc48d080ed10d100e60068005020a5b6c0918333002e06dc00583550406028c3d297312d5100ceb6d8017000a00340db870f00561ffc4b2888f12ce209c010805707d2257c1378d3912ba49fc01980c90b9a2d5412880748067008402b83e912be09bcb6d8017000a00340db80ef0e1e00ac3ff8965111e259c4138d3912c622848718333006607f401c859504bd00e638784fd1ef2500c0ad8a2a806b008402b83e912be1c1c403980100565b6c00b8005001a06dc387800b0c4e13dc27c944b00be03440ff403380561c3c3ff895d23c64fb44b3882712c622844b2888f054e569c45280b102ae04940d580530c4e18949f4804a805f) (q (ReplayFast.packedGroup 3 0x3a8c052806e800300140004007800a000c003800102bd002600280c50511001e0018005000e04cc02f40078006001438d80f102321a341a180011d46053409f94ab022200dc1dd87fb12ca24841274003800a001c00480010272017c1dd83d307960f541ec871b000620044ae919d001e0fa400581af18463af4077400bb0c61dec0ef97f7070d00260028009000204e402f871b000e0eec015800307a620044b183cb07aa10041bd800b01f600340cf81a5034e3544a7980813006090c1318065002207c47ce904902aa6352008c065003a3fec9b8932102a608640088f8705363b8a008c91311e23e54044841f2d31) (ReplayFast.packedGroup 2 0x180050186001c0058001006e0f2c1364001800a000c000815f000e002c0028003001a002402f837b0d1a07d45e591f506d900260018001000a02642f480ff02c607540048078801b000c000800b000e0014bdd813f022208ea005c00100060014552820d07a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39080 : (runProg 6 (evenMask 217) (s39080,get4 s39080 0) p39080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h46 h58 h62 h64 h78 h79 h91 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s39080 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7369 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z879,(R (R Z4338 u27 27) u91 91),Z879,Z879⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5404,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u103 Z2435 103),(R Z6329 u80 80),(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨(R u68 Z166 68),Z3496,(R Z7527 u46 46),(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),(R Z4585 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),Z5525,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2659,Z6582,Z2659,Z2659⟩⟩,⟨⟨(R Z384 u80 80),Z3729,(R Z7723 u46 46),(R Z384 u80 80)⟩,⟨Z1185,Z5080,Z1185,Z1185⟩,⟨(R Z2053 u39 39),(R Z5775 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2748 117),Z6821,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4126,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5216 u27 27) u91 91),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2237,Z6022,Z2237,Z2237⟩,⟨(R u57 Z2928 57),Z7087,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3321,(R Z7426 u80 80),(R u65 Z25 65)⟩,⟨Z915,(R (R Z4368 u27 27) u91 91),Z915,Z915⟩,⟨Z1726,(R (R Z5427 u27 27) u91 91),Z1726,Z1726⟩,⟨Z2472,Z6378,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z193 1),Z3566,(R (R Z7566 u64 64) u128 128),(R u1 Z193 1)⟩,⟨Z1097,Z4622,Z1097,Z1097⟩,⟨Z1928,Z5560,Z1928,Z1928⟩,⟨Z2681,(R (R Z6650 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z431 65),Z3780,Z7754,(R u65 Z431 65)⟩,⟨(R u96 Z1219 96),(R (R Z5101 u27 27) u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2072,Z5806,Z2072,Z2072⟩,⟨(R u117 Z2780 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z695 78),Z4188,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1459,Z5282,Z1459,Z1459⟩,⟨Z2259,Z6126,Z2259,Z2259⟩,⟨(R u121 Z2944 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3380,(R Z7455 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u91 91),Z4420,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1788 u39 39),(R (R (R Z5468 u27 27) u91 91) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6446 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z263 78),Z3611,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1122,Z4670,Z1122,Z1122⟩,⟨Z1966,Z5672,Z1966,Z1966⟩,⟨Z2705,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3830,Z7782,(R (R Z518 u15 15) u27 27)⟩,⟨(R Z1282 u91 91),(R Z5153 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2131 u106 106),Z5838,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2836 117),Z6976,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u79 Z749 79),Z4232,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u62 Z1509 62),(R (R Z5319 u27 27) u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2293,Z6190,Z2293,Z2293⟩,⟨(R u121 Z3036 121),Z7220,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3428,(R (R Z7483 u46 46) u80 80),(R u4 Z147 4)⟩,⟨(R u68 Z1008 68),Z4511,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),(R (R Z5487 u27 27) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2607,Z6522,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z335 4),Z3677,(R (R Z7677 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1151,Z4705,Z1151,Z1151⟩,⟨(R u103 Z2013 103),Z5702,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2728 53),(R Z6744 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3875,(R Z7808 u46 46),(R u68 Z574 68)⟩,⟨Z1325,Z5175,Z1325,Z1325⟩,⟨Z2210,Z5962,Z2210,Z2210⟩,⟨Z2895,(R (R Z7030 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z817 1),Z4310,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5362,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2347,Z6270,Z2347,Z2347⟩,⟨Z3093,(R Z7283 u46 46),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3232 u61 61) u64 64),(R Z7388 u46 46),(R u1 Z9 1)⟩,⟨Z888,(R (R Z4343 u27 27) u91 91),Z888,Z888⟩,⟨Z1680,Z5409,Z1680,Z1680⟩,⟨Z2439,(R Z6342 u80 80),Z2439,Z2439⟩⟩,⟨⟨(R u68 Z170 68),Z3505,(R (R Z7538 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u117 Z1064 117),Z4590,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),(R Z5542 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2663,(R (R Z6600 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z395 1),Z3737,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1195,Z5084,Z1195,Z1195⟩,⟨(R u103 Z2058 103),(R Z5780 u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2752 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4133,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u78 Z635 78)⟩,⟨(R Z1420 u32 32),(R (R Z5221 u27 27) u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2241,Z6050,Z2241,Z2241⟩,⟨(R u121 Z2932 121),(R Z7114 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3341,(R (R (R Z7433 u64 64) u80 80) u128 128),(R u65 Z29 65)⟩,⟨(R Z938 u27 27),(R Z4382 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1736,(R (R Z5445 u27 27) u91 91),Z1736,Z1736⟩,⟨(R (R Z2480 u46 46) u64 64),Z6394,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3582,(R Z7584 u46 46),(R u65 Z208 65)⟩,⟨Z1102,Z4631,Z1102,Z1102⟩,⟨(R Z1946 u46 46),Z5566,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2690,Z6662,Z2690,Z2690⟩⟩,⟨⟨Z456,Z3794,(R (R Z7758 u64 64) u128 128),Z456⟩,⟨Z1224,Z5108,Z1224,Z1224⟩,⟨Z2083,Z5815,Z2083,Z2083⟩,⟨(R u117 Z2786 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z4196 u27 27) u91 91),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R Z1472 u61 61),Z5289,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2268,Z6142,Z2268,Z2268⟩,⟨(R u121 Z2981 121),(R Z7168 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3386,(R (R (R Z7460 u64 64) u80 80) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),Z4480,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z1796 103),(R (R Z5473 u27 27) u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6462,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z277,Z3633,(R (R Z7642 u64 64) u128 128),Z277⟩,⟨Z1126,Z4677,Z1126,Z1126⟩,⟨Z1972,Z5683,Z1972,Z1972⟩,⟨Z2710,(R (R Z6706 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R Z543 u91 91),Z3839,(R Z7787 u46 46),(R Z543 u91 91)⟩,⟨Z1299,Z5158,Z1299,Z1299⟩,⟨(R (R Z2159 u46 46) u58 58),Z5844,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z6991 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4250,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 Z1528 96),(R (R Z5323 u27 27) u91 91),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2310,(R Z6218 u46 46),Z2310,Z2310⟩,⟨Z3052,(R Z7244 u46 46),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3469,(R (R (R Z7488 u64 64) u80 80) u128 128),(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),(R Z4558 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),(R (R Z5491 u27 27) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2611,Z6537,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z345 4),Z3692,(R (R Z7686 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1158,Z4719,Z1158,Z1158⟩,⟨(R u103 Z2022 103),(R Z5755 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2735 53),Z6767,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3879,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1329,Z5186,Z1329,Z1329⟩,⟨Z2217,Z5978,Z2217,Z2217⟩,⟨Z2904,(R Z7038 u80 80),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4315 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5381 u106 106),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u78 Z2389 78),Z6286,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R Z3100 u128 128),(R (R Z7291 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3237 u61 61),(R (R Z7396 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z897,(R (R Z4350 u27 27) u91 91),Z897,Z897⟩,⟨(R u65 Z1698 65),Z5416,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u103 Z2444 103),Z6350,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u68 Z174 68),Z3534,(R (R Z7556 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1070,Z4600,Z1070,Z1070⟩,⟨(R u117 Z1905 117),(R Z5550 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2668,Z6622,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z415 65),Z3750,Z7736,(R u65 Z415 65)⟩,⟨(R Z1208 u32 32),(R (R (R Z5092 u27 27) u91 91) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2062 103),(R Z5787 u106 106),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2756 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4150 u106 106),(R Z7849 u46 46),(R u79 Z640 79)⟩,⟨Z1435,Z5257,Z1435,Z1435⟩,⟨Z2247,Z6082,Z2247,Z2247⟩,⟨(R u121 Z2936 121),(R Z7124 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3355,(R (R Z7440 u46 46) u80 80),(R u65 Z33 65)⟩,⟨Z944,Z4396,Z944,Z944⟩,⟨Z1750,(R (R Z5449 u27 27) u91 91),Z1750,Z1750⟩,⟨Z2491,Z6406,Z2491,Z2491⟩⟩,⟨⟨Z228,Z3589,(R (R Z7596 u64 64) u128 128),Z228⟩,⟨Z1110,Z4640,Z1110,Z1110⟩,⟨Z1952,Z5572,Z1952,Z1952⟩,⟨Z2694,(R Z6673 u46 46),Z2694,Z2694⟩⟩,⟨⟨(R Z466 u14 14),Z3801,(R Z7763 u46 46),(R Z466 u14 14)⟩,⟨Z1235,Z5114,Z1235,Z1235⟩,⟨(R u57 Z2097 57),Z5822,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2808 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4208,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1495,Z5302,Z1495,Z1495⟩,⟨Z2276,Z6162,Z2276,Z2276⟩,⟨(R u57 Z3001 57),(R Z7184 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3415,(R (R (R Z7467 u64 64) u80 80) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),Z4488,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1803 103),(R (R Z5477 u27 27) u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2573,Z6486,Z2573,Z2573⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3642,Z7660,(R (R Z306 u15 15) u39 39)⟩,⟨Z1130,Z4683,Z1130,Z1130⟩,⟨Z1976,Z5690,Z1976,Z1976⟩,⟨Z2716,(R Z6716 u80 80),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z554 4),Z3859,(R (R Z7795 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R Z1310 u58 58),Z5164,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2191,Z5854,Z2191,Z2191⟩,⟨Z2865,(R Z7005 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z757 79),Z4258,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u96 Z1537 96),Z5331,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6232 u64 64) u128 128),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7256 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3475,Z7510,(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),(R Z4564 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R (R Z5496 u27 27) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2621,Z6549,Z2621,Z2621⟩⟩,⟨⟨(R u4 Z352 4),Z3710,Z7694,(R u4 Z352 4)⟩,⟨Z1167,Z5064,Z1167,Z1167⟩,⟨(R u103 Z2027 103),(R Z5765 u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2739 117),(R Z6787 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z618,Z3883,(R (R Z7826 u64 64) u128 128),Z618⟩,⟨Z1336,Z5199,Z1336,Z1336⟩,⟨Z2222,Z5994,Z2222,Z2222⟩,⟨(R Z2909 u128 128),(R (R Z7067 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4324 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1633 96),Z5390,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2404,(R Z6294 u80 80),Z2404,Z2404⟩,⟨(R Z3104 u128 128),(R (R (R Z7306 u64 64) u80 80) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3261 u128 128),(R (R Z7407 u46 46) u80 80),(R u1 Z18 1)⟩,⟨Z908,(R (R Z4358 u27 27) u91 91),Z908,Z908⟩,⟨Z1712,(R (R Z5423 u27 27) u91 91),Z1712,Z1712⟩,⟨Z2454,Z6366,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z181 1),Z3547,(R Z7561 u46 46),(R u1 Z181 1)⟩,⟨Z1087,Z4612,Z1087,Z1087⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5555,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2677,Z6634,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z424 65),Z3762,Z7742,(R u65 Z424 65)⟩,⟨Z1215,(R (R Z5096 u27 27) u91 91),Z1215,Z1215⟩,⟨Z2067,Z5795,Z2067,Z2067⟩,⟨(R u53 Z2760 53),(R Z6859 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z685 78),Z4176,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1447,(R Z5276 u106 106),Z1447,Z1447⟩,⟨Z2254,(R Z6110 u80 80),Z2254,Z2254⟩,⟨(R u121 Z2940 121),(R (R Z7136 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3373,(R Z7448 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u91 91),Z4408,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1763 u106 106),(R (R (R Z5464 u27 27) u91 91) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6430,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨Z251,Z3595,(R (R Z7622 u64 64) u128 128),Z251⟩,⟨Z1116,Z4652,Z1116,Z1116⟩,⟨Z1961,Z5585,Z1961,Z1961⟩,⟨Z2700,(R (R Z6686 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R Z490 u106 106),Z3826,(R Z7772 u46 46),(R Z490 u106 106)⟩,⟨(R u121 Z1270 121),Z5134,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z5828,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2821 53),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z745 79),Z4219,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1499,(R (R Z5313 u27 27) u91 91),Z1499,Z1499⟩,⟨(R Z2289 u106 106),(R Z6174 u80 80),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3013 57),(R Z7197 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3422,(R (R Z7475 u46 46) u80 80),(R u4 Z143 4)⟩,⟨(R u68 Z999 68),Z4498,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,(R (R Z5482 u27 27) u91 91),Z1818,Z1818⟩,⟨(R Z2585 u58 58),Z6502,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u79 Z321 79),Z3649,(R (R Z7666 u64 64) u128 128),(R u79 Z321 79)⟩,⟨Z1141,Z4692,Z1141,Z1141⟩,⟨(R u103 Z2009 103),Z5695,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2722 53),(R Z6733 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3866,(R (R Z7802 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1316,Z5169,Z1316,Z1316⟩,⟨Z2198,Z5865,Z2198,Z2198⟩,⟨(R Z2883 u64 64),(R (R Z7021 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4291,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1553,Z5336,Z1553,Z1553⟩,⟨Z2342,Z6246,Z2342,Z2342⟩,⟨Z3086,(R (R Z7271 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3489,Z7520,(R u68 Z162 68)⟩,⟨(R u53 Z1039 53),(R Z4572 u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1859 68),(R (R Z5502 u27 27) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2634,Z6562,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z367 68),Z3722,(R Z7708 u46 46),(R u68 Z367 68)⟩,⟨Z1179,Z5072,Z1179,Z1179⟩,⟨Z2044,(R Z5770 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2743 117),Z6800,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z3914 u27 27) u91 91),(R (R Z7832 u64 64) u128 128),(R (R Z622 u14 14) u15 15)⟩,⟨Z1340,(R (R (R Z5212 u27 27) u91 91) u106 106),Z1340,Z1340⟩,⟨Z2230,Z6009,Z2230,Z2230⟩,⟨(R u57 Z2921 57),(R Z7072 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z869,(R (R Z4334 u27 27) u91 91),Z869,Z869⟩,⟨(R u96 (R Z1653 u80 80) 96),Z5397,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u103 Z2429 103),(R Z6310 u80 80),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7352 u64 64) u128 128),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,(R Z7379 u46 46),(R u1 Z5 1)⟩,⟨Z882,(R (R Z4339 u27 27) u91 91),Z882,Z882⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5405,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u103 (R u79 Z2436 79) 103),(R Z6330 u80 80),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩⟩,⟨⟨(R u68 Z167 68),Z3498,Z7528,(R u68 Z167 68)⟩,⟨(R u117 Z1058 117),(R Z4586 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1865,Z5526,Z1865,Z1865⟩,⟨Z2660,Z6594,Z2660,Z2660⟩⟩,⟨⟨Z387,Z3732,(R (R Z7726 u64 64) u128 128),Z387⟩,⟨Z1186,Z5081,Z1186,Z1186⟩,⟨(R Z2055 u39 39),(R Z5776 u106 106),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2749 117),Z6822,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z4129 u27 27) u91 91),(R (R Z7841 u64 64) u128 128),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z5217 u27 27) u91 91),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2238,(R (R Z6026 u64 64) u128 128),Z2238,Z2238⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7089,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3323,(R Z7427 u80 80),(R u65 Z26 65)⟩,⟨Z916,Z4374,Z916,Z916⟩,⟨Z1729,(R (R Z5428 u27 27) u91 91),Z1729,Z1729⟩,⟨(R (R Z2475 u46 46) u64 64),Z6382,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3568,Z7567,(R u65 Z202 65)⟩,⟨Z1098,Z4624,Z1098,Z1098⟩,⟨Z1931,Z5562,Z1931,Z1931⟩,⟨Z2683,(R (R Z6652 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨Z436,Z3782,(R Z7755 u46 46),Z436⟩,⟨Z1221,(R Z5105 u106 106),Z1221,Z1221⟩,⟨Z2073,Z5808,Z2073,Z2073⟩,⟨(R u117 Z2782 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z696 78),Z4190,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1461,Z5284,Z1461,Z1461⟩,⟨Z2261,Z6130,Z2261,Z2261⟩,⟨(R u121 Z2945 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3382,(R Z7456 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R Z4474 u106 106),Z970,Z970⟩,⟨Z1789,(R (R (R Z5469 u27 27) u91 91) u106 106),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6448 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z268 78),Z3613,(R (R Z7631 u64 64) u128 128),(R u78 Z268 78)⟩,⟨Z1123,Z4672,Z1123,Z1123⟩,⟨Z1968,Z5673,Z1968,Z1968⟩,⟨Z2706,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u79 Z520 79),Z3833,(R Z7783 u46 46),(R u79 Z520 79)⟩,⟨Z1288,(R Z5154 u106 106),Z1288,Z1288⟩,⟨Z2138,Z5839,Z2138,Z2138⟩,⟨(R u117 Z2843 117),(R Z6978 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z750 79),Z4240,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u62 Z1518 62),(R (R Z5320 u27 27) u91 91),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2294 u106 106),Z6206,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3037 121),(R (R Z7226 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3430,(R (R Z7484 u46 46) u80 80),(R u4 Z149 4)⟩,⟨(R u68 Z1010 68),Z4512,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),(R (R Z5488 u27 27) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2608,Z6526,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z339 4),Z3689,(R Z7678 u46 46),(R u4 Z339 4)⟩,⟨Z1153,Z4707,Z1153,Z1153⟩,⟨(R u103 Z2014 103),Z5706,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2729 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3876,Z7809,(R u68 Z580 68)⟩,⟨Z1326,Z5177,Z1326,Z1326⟩,⟨Z2212,Z5966,Z2212,Z2212⟩,⟨Z2897,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z823 1),Z4311,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1581 96),(R Z5373 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2376,Z6274,Z2376,Z2376⟩,⟨Z3094,(R (R Z7286 u64 64) u128 128),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3233 u61 61) u64 64),(R (R Z7391 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z890,(R (R Z4344 u27 27) u91 91),Z890,Z890⟩,⟨(R u65 Z1689 65),Z5411,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2440 79),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨(R u68 Z171 68),Z3527,(R Z7542 u46 46),(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),Z4592,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1891 53),(R Z5544 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2665,Z6602,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z396 1),Z3738,(R (R Z7731 u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1198,Z5087,Z1198,Z1198⟩,⟨(R u103 Z2059 103),(R Z5782 u106 106),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2753,Z6829,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z637 79),Z4134,Z7846,(R u79 Z637 79)⟩,⟨(R u96 Z1431 96),Z5226,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2242,Z6054,Z2242,Z2242⟩,⟨(R u121 Z2933 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,(R Z7434 u80 80),(R u65 Z30 65)⟩,⟨Z940,(R Z4384 u106 106),Z940,Z940⟩,⟨Z1739,(R (R Z5446 u27 27) u91 91),Z1739,Z1739⟩,⟨Z2481,(R (R Z6398 u64 64) u128 128),Z2481,Z2481⟩⟩,⟨⟨(R u65 Z212 65),Z3583,Z7586,(R u65 Z212 65)⟩,⟨Z1103,Z4632,Z1103,Z1103⟩,⟨(R Z1948 u46 46),Z5568,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2691,Z6666,Z2691,Z2691⟩⟩,⟨⟨(R Z461 u14 14),Z3795,(R Z7759 u46 46),(R Z461 u14 14)⟩,⟨(R u96 Z1226 96),Z5109,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2086 57),Z5817,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2789 117),(R Z6913 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4198,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1473 u61 61),Z5294,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2273,Z6146,Z2273,Z2273⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3390,(R Z7461 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),Z4482,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1797 103),(R (R Z5474 u27 27) u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6470,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z281,Z3635,(R Z7648 u46 46),Z281⟩,⟨Z1127,Z4679,Z1127,Z1127⟩,⟨Z1973,Z5687,Z1973,Z1973⟩,⟨Z2713,(R (R Z6708 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨Z546,Z3841,Z7788,Z546⟩,⟨Z1300,Z5159,Z1300,Z1300⟩,⟨(R (R Z2161 u46 46) u58 58),Z5846,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u117 Z2847 117),Z6993,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4252,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5324 u27 27) u91 91),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6222,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3060,(R (R Z7247 u64 64) u128 128),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3470,(R (R Z7500 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u68 Z1016 68),(R Z4560 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),(R (R Z5493 u27 27) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2613,Z6538,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z346 4),Z3694,(R (R Z7687 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1160,Z4720,Z1160,Z1160⟩,⟨(R u103 Z2024 103),(R Z5758 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6778 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z592 68),Z3880,(R (R Z7816 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1330,Z5189,Z1330,Z1330⟩,⟨Z2219,Z5982,Z2219,Z2219⟩,⟨(R Z2906 u128 128),Z7042,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4321 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1588 96),Z5382,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6289 u64 64) u128 128),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R Z3101 u128 128),(R (R Z7292 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3258 u128 128),(R (R Z7397 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z899,(R (R Z4352 u27 27) u91 91),Z899,Z899⟩,⟨(R u65 Z1700 65),(R (R Z5419 u27 27) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6354,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩⟩,⟨⟨Z175,Z3536,(R Z7557 u46 46),Z175⟩,⟨Z1076,Z4604,Z1076,Z1076⟩,⟨(R u117 Z1907 117),Z5551,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2671,(R (R Z6626 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z418 65),Z3756,(R Z7737 u46 46),(R u65 Z418 65)⟩,⟨(R u96 Z1210 96),(R (R Z5093 u27 27) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2064 103),Z5789,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2757 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u79 Z641 79),Z4158,(R (R (R Z7850 u46 46) u64 64) u128 128),(R u79 Z641 79)⟩,⟨(R u96 Z1438 96),(R Z5269 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2248,(R (R Z6098 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u121 Z2937 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R (R (R Z7443 u64 64) u80 80) u128 128),(R u65 Z34 65)⟩,⟨Z947,Z4398,Z947,Z947⟩,⟨(R Z1760 u106 106),(R (R Z5450 u27 27) u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2502 u80 80),Z6410,(R Z2502 u80 80),(R Z2502 u80 80)⟩⟩,⟨⟨Z244,Z3591,(R (R Z7604 u64 64) u128 128),Z244⟩,⟨Z1113,Z4646,Z1113,Z1113⟩,⟨Z1954,Z5573,Z1954,Z1954⟩,⟨Z2697,(R Z6674 u46 46),Z2697,Z2697⟩⟩,⟨⟨(R u78 Z467 78),Z3803,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u78 Z467 78)⟩,⟨(R u57 Z1242 57),Z5129,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z5823,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2810 53),(R Z6934 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4214 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1496,Z5303,Z1496,Z1496⟩,⟨Z2278,(R (R Z6166 u64 64) u128 128),Z2278,Z2278⟩,⟨(R u57 Z3002 57),(R (R Z7187 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3417,(R (R Z7470 u46 46) u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),Z4490,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,(R (R Z5478 u27 27) u91 91),Z1805,Z1805⟩,⟨Z2576,(R (R Z6490 u64 64) u128 128),Z2576,Z2576⟩⟩,⟨⟨(R u79 Z315 79),Z3644,Z7662,(R u79 Z315 79)⟩,⟨Z1134,Z4684,Z1134,Z1134⟩,⟨(R u103 Z2005 103),Z5692,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2717,Z6719,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z555 4),Z3860,(R (R Z7796 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R Z1311 u58 58),Z5165,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2194,Z5856,Z2194,Z2194⟩,⟨Z2878,(R (R Z7008 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4266,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5332,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R Z2321 u61 61),(R Z6234 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7261 u46 46),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3477,(R (R Z7511 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u53 Z1032 53),(R Z4566 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R (R Z5498 u27 27) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2622,Z6550,Z2622,Z2622⟩⟩,⟨⟨(R u4 Z353 4),Z3712,(R (R Z7696 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1176,Z5065,Z1176,Z1176⟩,⟨(R u103 Z2028 103),(R Z5767 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2740 117),(R (R Z6789 u46 46) u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z619,Z3884,(R Z7827 u46 46),Z619⟩,⟨Z1337,Z5207,Z1337,Z1337⟩,⟨Z2223,Z6000,Z2223,Z2223⟩,⟨(R Z2910 u128 128),(R Z7068 u80 80),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4330 u27 27) u91 91) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1634 96),Z5393,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2407,(R Z6298 u80 80),Z2407,Z2407⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7319 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3263,(R (R (R Z7410 u64 64) u80 80) u128 128),(R u65 Z20 65)⟩,⟨Z911,(R (R Z4365 u27 27) u91 91),Z911,Z911⟩,⟨Z1718,(R (R Z5424 u27 27) u91 91),Z1718,Z1718⟩,⟨Z2459,Z6370,Z2459,Z2459⟩⟩,⟨⟨(R u1 Z182 1),Z3548,(R Z7562 u46 46),(R u1 Z182 1)⟩,⟨Z1088,Z4617,Z1088,Z1088⟩,⟨(R u117 Z1914 117),Z5556,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2678,(R Z6638 u46 46),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z427 65),Z3763,(R Z7744 u46 46),(R u65 Z427 65)⟩,⟨(R u96 Z1216 96),(R (R Z5097 u27 27) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2068,Z5796,Z2068,Z2068⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z6862 u64 64) u128 128),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u78 Z686 78),Z4185,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1448,Z5277,Z1448,Z1448⟩,⟨Z2255,Z6114,Z2255,Z2255⟩,⟨(R u121 Z2941 121),(R Z7141 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3375,(R (R Z7449 u46 46) u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,Z4412,Z966,Z966⟩,⟨(R Z1764 u106 106),(R (R (R Z5465 u27 27) u91 91) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6434 u46 46),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨(R Z253 u14 14),Z3596,(R Z7623 u46 46),(R Z253 u14 14)⟩,⟨Z1118,Z4660,Z1118,Z1118⟩,⟨Z1963,(R Z5665 u106 106),Z1963,Z1963⟩,⟨Z2701,(R (R Z6688 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z493,Z3827,(R (R Z7775 u64 64) u128 128),Z493⟩,⟨(R u121 Z1271 121),Z5137,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z5831,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2833 117),Z6951,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 Z746 79),Z4220,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1500,(R (R Z5315 u27 27) u91 91),Z1500,Z1500⟩,⟨(R Z2290 u106 106),Z6178,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3026 121),(R (R Z7198 u46 46) u80 80),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3424,(R (R (R Z7478 u64 64) u80 80) u128 128),(R u4 Z144 4)⟩,⟨(R u68 Z1002 68),Z4504,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R (R Z5483 u27 27) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2600,Z6506,Z2600,Z2600⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3651,Z7671,(R u103 (R u79 Z322 79) 103)⟩,⟨Z1146,Z4694,Z1146,Z1146⟩,⟨(R u103 Z2010 103),Z5698,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2724 53),Z6734,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3868,Z7803,(R u4 Z563 4)⟩,⟨Z1317,Z5171,Z1317,Z1317⟩,⟨Z2200,Z5867,Z2200,Z2200⟩,⟨(R Z2884 u64 64),(R Z7023 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4292,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1568,Z5339,Z1568,Z1568⟩,⟨Z2344,Z6254,Z2344,Z2344⟩,⟨Z3087,(R Z7274 u46 46),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3491,(R (R Z7521 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u53 Z1041 53),(R Z4576 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),(R (R Z5503 u27 27) u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2635,(R (R Z6565 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z372 68),Z3725,(R (R Z7711 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1180,(R (R Z5073 u27 27) u91 91),Z1180,Z1180⟩,⟨Z2046,(R Z5771 u106 106),Z2046,Z2046⟩,⟨(R u117 Z2744 117),(R Z6802 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z3915 u27 27) u91 91),Z7835,(R (R Z623 u14 14) u15 15)⟩,⟨Z1394,(R (R Z5213 u27 27) u91 91),Z1394,Z1394⟩,⟨Z2233,Z6010,Z2233,Z2233⟩,⟨(R u57 Z2922 57),(R Z7077 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z873,(R (R Z4335 u27 27) u91 91),Z873,Z873⟩,⟨(R (R u96 Z1654 96) u128 128),Z5399,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u79 Z2431 79),(R Z6318 u80 80),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7358 u46 46),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3230,(R (R Z7382 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z885,(R (R Z4340 u27 27) u91 91),Z885,Z885⟩,⟨Z1659,Z5407,Z1659,Z1659⟩,⟨(R u79 Z2437 79),(R (R Z6334 u46 46) u80 80),(R u79 Z2437 79),(R u79 Z2437 79)⟩⟩,⟨⟨(R u68 Z168 68),Z3501,(R (R Z7530 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u117 Z1059 117),(R Z4587 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,Z5528,Z1871,Z1871⟩,⟨Z2661,(R (R Z6597 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z389 1),Z3733,(R Z7727 u46 46),(R u1 Z389 1)⟩,⟨Z1189,Z5082,Z1189,Z1189⟩,⟨Z2056,(R Z5778 u106 106),Z2056,Z2056⟩,⟨(R u117 Z2750 117),Z6823,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4130 u27 27) u91 91),(R (R Z7842 u64 64) u128 128),(R u78 Z631 78)⟩,⟨(R Z1418 u27 27),(R (R Z5218 u27 27) u91 91),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2239,(R (R Z6028 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u121 Z2930 121),(R Z7091 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3331,(R Z7428 u80 80),(R u65 Z27 65)⟩,⟨Z917,Z4376,Z917,Z917⟩,⟨Z1734,(R (R Z5430 u27 27) u91 91),Z1734,Z1734⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6386 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3570,Z7576,(R u65 Z206 65)⟩,⟨Z1100,Z4626,Z1100,Z1100⟩,⟨Z1937,Z5563,Z1937,Z1937⟩,⟨Z2684,Z6654,Z2684,Z2684⟩⟩,⟨⟨Z440,Z3784,Z7756,Z440⟩,⟨(R u96 Z1222 96),Z5106,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2076,Z5810,Z2076,Z2076⟩,⟨(R u117 Z2783 117),(R (R Z6882 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4194 u27 27) u91 91),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1464,Z5285,Z1464,Z1464⟩,⟨Z2264,Z6134,Z2264,Z2264⟩,⟨(R u121 Z2974 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3384,(R (R Z7457 u46 46) u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R Z4476 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1790 u39 39),(R (R (R Z5470 u27 27) u91 91) u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6450,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z269 78),Z3620,(R (R Z7632 u64 64) u128 128),(R u78 Z269 78)⟩,⟨Z1124,Z4674,Z1124,Z1124⟩,⟨Z1970,Z5680,Z1970,Z1970⟩,⟨Z2707,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u79 Z526 79),Z3835,Z7784,(R u79 Z526 79)⟩,⟨Z1291,(R Z5156 u106 106),Z1291,Z1291⟩,⟨Z2151,Z5842,Z2151,Z2151⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z6981 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u79 Z751 79),Z4242,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5321 u27 27) u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2295,Z6210,Z2295,Z2295⟩,⟨(R u121 Z3039 121),(R (R Z7237 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3441,(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),(R Z4555 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),(R (R Z5489 u27 27) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2609,(R (R Z6530 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨(R u4 Z340 4),Z3690,(R (R Z7681 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1155,Z4708,Z1155,Z1155⟩,⟨(R u103 Z2016 103),(R Z5753 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2731 53),(R Z6760 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3877,Z7810,(R u68 Z581 68)⟩,⟨Z1327,Z5179,Z1327,Z1327⟩,⟨Z2213,(R Z5970 u80 80),Z2213,Z2213⟩,⟨Z2898,(R (R Z7035 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z825 1),Z4312,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5375 u106 106),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u78 Z2378 78),(R Z6278 u46 46),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3098,(R Z7287 u46 46),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3234 u61 61) u64 64),(R Z7392 u46 46),(R u1 Z12 1)⟩,⟨Z892,(R (R Z4346 u27 27) u91 91),Z892,Z892⟩,⟨(R u65 Z1692 65),Z5412,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u103 Z2441 103),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u68 Z172 68),Z3530,(R (R Z7545 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),Z4594,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5547 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2666,Z6606,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z398 1),Z3739,(R (R Z7732 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),(R (R Z5088 u27 27) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2060 103),(R Z5783 u106 106),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2754 53),Z6831,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u79 Z638 79),Z4135,(R (R Z7847 u64 64) u128 128),(R u79 Z638 79)⟩,⟨(R u96 Z1432 96),Z5234,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2243,Z6074,Z2243,Z2243⟩,⟨(R u121 Z2934 121),Z7122,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,(R Z7436 u80 80),(R u65 Z31 65)⟩,⟨(R Z941 u27 27),Z4388,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1741,(R (R Z5447 u27 27) u91 91),Z1741,Z1741⟩,⟨Z2482,(R (R Z6400 u64 64) u128 128),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z213 65),Z3585,(R (R Z7587 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1105,Z4634,Z1105,Z1105⟩,⟨(R Z1949 u46 46),Z5569,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2692,(R (R Z6670 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R Z462 u14 14),Z3799,Z7760,(R Z462 u14 14)⟩,⟨(R u96 Z1228 96),Z5111,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2089 57),Z5819,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2806,(R (R Z6916 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4200,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1479,Z5295,Z1479,Z1479⟩,⟨Z2274,Z6150,Z2274,Z2274⟩,⟨Z2999,(R (R Z7171 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3412,(R (R Z7464 u46 46) u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),Z4484,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1799,(R (R Z5475 u27 27) u91 91),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6474,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3637,(R (R Z7651 u64 64) u128 128),(R (R Z303 u15 15) u39 39)⟩,⟨Z1128,Z4680,Z1128,Z1128⟩,⟨Z1974,Z5688,Z1974,Z1974⟩,⟨Z2714,(R (R Z6710 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u4 Z548 4),Z3854,(R (R Z7790 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1302,Z5161,Z1302,Z1302⟩,⟨(R (R Z2162 u46 46) u58 58),Z5849,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6997 u46 46),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R Z4254 u27 27) u91 91),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u78 Z1532 78),(R (R Z5326 u27 27) u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6226,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3061,(R Z7253 u46 46),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3471,Z7501,(R u4 Z156 4)⟩,⟨Z1018,(R Z4562 u106 106),Z1018,Z1018⟩,⟨(R u4 Z1838 4),(R (R Z5494 u27 27) u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2618,Z6542,Z2618,Z2618⟩⟩,⟨⟨(R u4 Z347 4),Z3696,Z7691,(R u4 Z347 4)⟩,⟨Z1161,Z4728,Z1161,Z1161⟩,⟨(R u103 Z2025 103),(R Z5760 u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2737 117),(R Z6779 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z595 u80 80),Z3881,(R (R Z7817 u64 64) u128 128),(R Z595 u80 80)⟩,⟨Z1334,Z5191,Z1334,Z1334⟩,⟨Z2220,Z5986,Z2220,Z2220⟩,⟨(R Z2907 u128 128),(R Z7049 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4322 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5383,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2401,(R (R Z6290 u64 64) u128 128),Z2401,Z2401⟩,⟨Z3102,(R Z7295 u80 80),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3259 u128 128),(R Z7400 u80 80),(R u1 Z16 1)⟩,⟨Z901,(R (R Z4354 u27 27) u91 91),Z901,Z901⟩,⟨(R u65 Z1703 65),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u79 Z2446 79),Z6358,(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u1 Z176 1),Z3540,Z7558,(R u1 Z176 1)⟩,⟨Z1079,Z4608,Z1079,Z1079⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5552,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2673,(R (R Z6628 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z421 65),Z3758,Z7739,(R u65 Z421 65)⟩,⟨Z1212,(R (R Z5094 u27 27) u91 91),Z1212,Z1212⟩,⟨(R u103 Z2065 103),Z5790,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6852 u46 46),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u78 Z683 78),Z4166,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u78 Z683 78)⟩,⟨(R u96 Z1439 96),(R Z5273 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2249,(R (R Z6100 u64 64) u128 128),Z2249,Z2249⟩,⟨(R u121 Z2938 121),Z7131,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨Z35,Z3359,(R Z7444 u80 80),Z35⟩,⟨Z950,Z4400,Z950,Z950⟩,⟨Z1761,(R (R Z5451 u27 27) u91 91),Z1761,Z1761⟩,⟨(R (R Z2503 u80 80) u128 128),Z6422,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨(R Z249 u14 14),Z3593,(R (R Z7611 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1114,Z4648,Z1114,Z1114⟩,⟨Z1957,Z5576,Z1957,Z1957⟩,⟨Z2698,Z6678,Z2698,Z2698⟩⟩,⟨⟨(R u78 Z472 78),Z3806,(R (R Z7767 u64 64) u128 128),(R u78 Z472 78)⟩,⟨(R u57 Z1254 57),Z5131,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2102 57),Z5824,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2817 53),(R Z6940 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4216 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1497,Z5306,Z1497,Z1497⟩,⟨Z2285,(R (R Z6168 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u57 Z3010 57),(R Z7189 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3418,(R Z7472 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),Z4494,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1808 103),(R (R Z5480 u27 27) u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2581 u58 58),(R (R Z6492 u64 64) u128 128),(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3645,(R Z7663 u46 46),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1135,Z4690,Z1135,Z1135⟩,⟨(R u103 Z2007 103),Z5693,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2718,Z6725,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z557 4),Z3861,(R Z7799 u46 46),(R u4 Z557 4)⟩,⟨(R Z1313 u58 58),Z5166,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2195,Z5859,Z2195,Z2195⟩,⟨(R Z2880 u64 64),(R (R Z7015 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4275 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5333,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2322,Z6238,Z2322,Z2322⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z7264 u64 64) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3483,Z7516,(R u68 Z160 68)⟩,⟨(R u53 Z1036 53),(R Z4567 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1854 68),(R (R Z5499 u27 27) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2623,(R Z6554 u46 46),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z361 68),Z3713,(R Z7701 u46 46),(R u68 Z361 68)⟩,⟨Z1177,Z5068,Z1177,Z1177⟩,⟨(R u103 Z2029 103),(R Z5768 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2741 117),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3885,(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R Z620 u14 14) u15 15)⟩,⟨Z1338,(R (R Z5208 u27 27) u91 91),Z1338,Z1338⟩,⟨Z2224,Z6002,Z2224,Z2224⟩,⟨(R Z2911 u128 128),(R Z7070 u80 80),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z859,(R (R (R Z4332 u27 27) u91 91) u106 106),Z859,Z859⟩,⟨(R u96 Z1637 96),Z5394,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2413,(R Z6302 u80 80),Z2413,Z2413⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7331 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R Z7416 u80 80),(R u65 Z22 65)⟩,⟨Z913,(R (R Z4366 u27 27) u91 91),Z913,Z913⟩,⟨Z1720,(R (R Z5425 u27 27) u91 91),Z1720,Z1720⟩,⟨Z2461,Z6372,Z2461,Z2461⟩⟩,⟨⟨(R u1 Z186 1),Z3550,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1090,Z4619,Z1090,Z1090⟩,⟨(R u117 Z1917 117),Z5558,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2679,Z6642,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z428 65),Z3775,(R (R Z7747 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u96 Z1217 96),(R (R Z5098 u27 27) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2070,Z5798,Z2070,Z2070⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z6868 u64 64) u128 128),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u78 Z687 78),Z4186,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1450,Z5278,Z1450,Z1450⟩,⟨Z2256,Z6118,Z2256,Z2256⟩,⟨(R u121 Z2942 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3376,(R Z7450 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u91 91),Z4418,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1765,(R (R (R Z5466 u27 27) u91 91) u106 106),Z1765,Z1765⟩,⟨Z2507,Z6438,Z2507,Z2507⟩⟩,⟨⟨(R Z254 u14 14),Z3603,(R (R Z7626 u64 64) u128 128),(R Z254 u14 14)⟩,⟨Z1119,Z4662,Z1119,Z1119⟩,⟨Z1964,(R Z5669 u106 106),Z1964,Z1964⟩,⟨Z2703,(R Z6690 u46 46),Z2703,Z2703⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3828,(R Z7778 u46 46),(R (R Z514 u15 15) u27 27)⟩,⟨(R u121 Z1279 121),(R Z5148 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z5834,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2834 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z747 79),Z4224,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1505,(R (R (R Z5317 u27 27) u91 91) u106 106),Z1505,Z1505⟩,⟨(R Z2291 u106 106),Z6182,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3027 121),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3425,(R (R Z7479 u46 46) u80 80),(R u4 Z145 4)⟩,⟨(R u68 Z1004 68),Z4509,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),(R (R Z5484 u27 27) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2602,Z6510,Z2602,Z2602⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3674,(R (R Z7672 u64 64) u128 128),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1147,Z4696,Z1147,Z1147⟩,⟨(R u103 Z2011 103),Z5699,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2725 53),Z6738,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3873,Z7806,(R u4 Z564 4)⟩,⟨Z1320,Z5173,Z1320,Z1320⟩,⟨Z2206,Z5954,Z2206,Z2206⟩,⟨(R Z2885 u64 64),(R (R Z7026 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4303,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5356,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2345,Z6258,Z2345,Z2345⟩,⟨Z3088,(R (R Z7277 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3493,Z7522,(R u68 Z164 68)⟩,⟨(R u53 Z1043 53),(R Z4579 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1862 68),(R (R Z5505 u27 27) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2649,(R (R Z6566 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z373 68),Z3726,(R (R Z7717 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1181,(R Z5078 u106 106),Z1181,Z1181⟩,⟨Z2047,(R Z5773 u106 106),Z2047,Z2047⟩,⟨(R u117 Z2745 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4122,(R (R Z7836 u64 64) u128 128),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1409,(R (R Z5214 u27 27) u91 91),Z1409,Z1409⟩,⟨Z2235,(R Z6014 u46 46),Z2235,Z2235⟩,⟨(R u57 Z2926 57),(R (R Z7078 u46 46) u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z875,(R (R Z4336 u27 27) u91 91),Z875,Z875⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5402,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u103 Z2432 103),(R Z6322 u80 80),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7361 u64 64) u128 128),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3231,(R (R Z7387 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z887,(R (R Z4342 u27 27) u91 91),Z887,Z887⟩,⟨(R u1 Z1663 1),Z5408,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2438 103),(R Z6338 u80 80),(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u68 Z169 68),Z3503,(R Z7535 u46 46),(R u68 Z169 68)⟩,⟨(R u117 Z1062 117),(R Z4588 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),Z5531,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2662,(R (R Z6598 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z392 1),Z3735,(R Z7728 u46 46),(R u1 Z392 1)⟩,⟨Z1192,Z5083,Z1192,Z1192⟩,⟨(R u103 Z2057 103),(R Z5779 u106 106),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2751 117),(R Z6825 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4131 u27 27) u91 91),(R Z7843 u46 46),(R u78 Z633 78)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5219 u27 27) u91 91),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2240,(R Z6042 u80 80),Z2240,Z2240⟩,⟨(R u121 Z2931 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3337,(R (R Z7430 u46 46) u80 80),(R u65 Z28 65)⟩,⟨Z924,(R Z4381 u106 106),Z924,Z924⟩,⟨Z1735,(R (R (R Z5444 u27 27) u91 91) u106 106),Z1735,Z1735⟩,⟨(R (R Z2478 u46 46) u64 64),Z6390,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3581,(R (R Z7577 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1101,Z4628,Z1101,Z1101⟩,⟨(R Z1945 u46 46),Z5565,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2689,(R Z6658 u46 46),Z2689,Z2689⟩⟩,⟨⟨Z450,Z3789,Z7757,Z450⟩,⟨(R u96 Z1223 96),Z5107,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2082,Z5813,Z2082,Z2082⟩,⟨(R u117 Z2785 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4195 u27 27) u91 91),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1469 u61 61),Z5288,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2267,Z6140,Z2267,Z2267⟩,⟨(R u121 Z2976 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨Z88,Z3385,(R Z7458 u80 80),Z88⟩,⟨(R u4 Z976 4),Z4478,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1792 103),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6454,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z274 78),Z3621,Z7641,(R u78 Z274 78)⟩,⟨Z1125,Z4676,Z1125,Z1125⟩,⟨Z1971,Z5681,Z1971,Z1971⟩,⟨Z2709,Z6702,Z2709,Z2709⟩⟩,⟨⟨(R u79 Z532 79),Z3837,(R (R Z7786 u64 64) u128 128),(R u79 Z532 79)⟩,⟨Z1294,Z5157,Z1294,Z1294⟩,⟨(R (R Z2157 u46 46) u58 58),Z5843,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u117 Z2845 117),Z6984,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4244,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u96 Z1527 96),(R (R Z5322 u27 27) u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2308,Z6214,Z2308,Z2308⟩,⟨(R Z3050 u91 91),Z7243,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3445,(R (R (R Z7487 u64 64) u80 80) u128 128),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R Z4556 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),(R (R Z5490 u27 27) u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2610,(R (R Z6532 u64 64) u128 128),Z2610,Z2610⟩⟩,⟨⟨(R u4 Z341 4),Z3691,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1156,Z4718,Z1156,Z1156⟩,⟨(R u103 Z2021 103),(R Z5754 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2732 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3878,(R (R Z7811 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1328,Z5182,Z1328,Z1328⟩,⟨Z2216,Z5974,Z2216,Z2216⟩,⟨Z2901,(R (R Z7036 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z833,(R (R Z4314 u27 27) u91 91),Z833,Z833⟩,⟨(R u96 Z1583 96),(R Z5379 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u78 Z2383 78),Z6282,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3099 u128 128),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3235 u61 61) u64 64),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z895,(R (R Z4348 u27 27) u91 91),Z895,Z895⟩,⟨(R u65 Z1694 65),Z5414,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩⟩,⟨⟨(R u68 Z173 68),Z3531,(R (R Z7551 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),Z4599,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),(R Z5548 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2667,(R Z6614 u46 46),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z404 1),Z3741,Z7735,(R u1 Z404 1)⟩,⟨(R Z1207 u32 32),(R (R Z5090 u27 27) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2061 103),(R Z5785 u106 106),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6835 u46 46),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u79 Z639 79),Z4142,(R (R Z7848 u64 64) u128 128),(R u79 Z639 79)⟩,⟨(R u96 Z1433 96),Z5249,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2245,Z6078,Z2245,Z2245⟩,⟨(R u121 Z2935 121),Z7123,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,(R Z7439 u80 80),(R u65 Z32 65)⟩,⟨(R Z942 u27 27),Z4392,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1744,(R (R Z5448 u27 27) u91 91),Z1744,Z1744⟩,⟨Z2485,Z6402,Z2485,Z2485⟩⟩,⟨⟨Z225,Z3586,Z7588,Z225⟩,⟨Z1108,Z4636,Z1108,Z1108⟩,⟨(R Z1950 u46 46),Z5571,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2693,(R (R Z6672 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨Z464,Z3800,(R (R Z7762 u64 64) u128 128),Z464⟩,⟨Z1231,Z5112,Z1231,Z1231⟩,⟨(R u57 Z2095 57),Z5820,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2807 53),(R Z6928 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4206,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1484,Z5298,Z1484,Z1484⟩,⟨Z2275,(R Z6154 u46 46),Z2275,Z2275⟩,⟨(R u57 Z3000 57),(R (R Z7172 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3413,(R Z7466 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),Z4486,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z1802 103),(R (R Z5476 u27 27) u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2560,(R Z6478 u46 46),Z2560,Z2560⟩⟩,⟨⟨(R Z304 u39 39),Z3641,(R (R Z7659 u64 64) u128 128),(R Z304 u39 39)⟩,⟨Z1129,Z4682,Z1129,Z1129⟩,⟨Z1975,Z5689,Z1975,Z1975⟩,⟨Z2715,(R (R Z6712 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z551 4),Z3858,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1305,Z5162,Z1305,Z1305⟩,⟨Z2189,Z5851,Z2189,Z2189⟩,⟨Z2859,(R (R Z7000 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4257,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u78 Z1534 78),(R Z5330 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6230 u64 64) u128 128),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3072,Z7254,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3472,Z7506,(R u4 Z157 4)⟩,⟨Z1023,(R Z4563 u106 106),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R (R Z5495 u27 27) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2620,Z6546,Z2620,Z2620⟩⟩,⟨⟨(R u4 Z351 4),Z3707,(R Z7693 u46 46),(R u4 Z351 4)⟩,⟨Z1163,(R (R Z5058 u27 27) u91 91),Z1163,Z1163⟩,⟨(R u103 Z2026 103),(R Z5761 u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2738 117),(R Z6781 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z599,Z3882,(R (R Z7822 u64 64) u128 128),Z599⟩,⟨Z1335,(R (R Z5193 u27 27) u91 91),Z1335,Z1335⟩,⟨Z2221,Z5990,Z2221,Z2221⟩,⟨Z2908,(R (R Z7052 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4323 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u79 Z1593 79),Z5389,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2402,(R (R Z6292 u64 64) u128 128),Z2402,Z2402⟩,⟨(R Z3103 u128 128),(R (R Z7303 u46 46) u80 80),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3260 u128 128),(R Z7401 u80 80),(R u1 Z17 1)⟩,⟨Z903,(R (R Z4356 u27 27) u91 91),Z903,Z903⟩,⟨Z1706,(R (R Z5422 u27 27) u91 91),Z1706,Z1706⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6362,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩⟩,⟨⟨(R u1 Z180 1),Z3546,(R (R Z7560 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1082,Z4611,Z1082,Z1082⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5553,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2674,Z6630,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z422 65),Z3759,(R (R Z7740 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u96 Z1213 96),(R (R Z5095 u27 27) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2066 103),Z5792,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2759 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z684 78),Z4168,(R (R Z7852 u64 64) u128 128),(R u78 Z684 78)⟩,⟨(R Z1444 u91 91),(R Z5274 u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2253,Z6102,Z2253,Z2253⟩,⟨(R u121 Z2939 121),Z7134,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3372,(R Z7447 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨Z956,Z4406,Z956,Z956⟩,⟨(R Z1762 u106 106),(R (R Z5453 u27 27) u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6426,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨(R Z250 u14 14),Z3594,(R (R Z7617 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1115,Z4651,Z1115,Z1115⟩,⟨Z1959,Z5583,Z1959,Z1959⟩,⟨Z2699,Z6682,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z478 78),Z3823,(R (R Z7768 u64 64) u128 128),(R u78 Z478 78)⟩,⟨(R u121 Z1268 121),Z5132,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z5827,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2819 53),(R (R Z6942 u46 46) u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z744 79),Z4217,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1498,Z5309,Z1498,Z1498⟩,⟨Z2287,Z6170,Z2287,Z2287⟩,⟨(R u57 Z3011 57),(R Z7191 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3420,(R (R (R Z7473 u64 64) u80 80) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),Z4496,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,(R (R Z5481 u27 27) u91 91),Z1815,Z1815⟩,⟨(R Z2582 u58 58),Z6494,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u103 Z317 103),Z3647,Z7665,(R u103 Z317 103)⟩,⟨Z1137,Z4691,Z1137,Z1137⟩,⟨(R u103 Z2008 103),Z5694,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2721 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3862,Z7801,(R u4 Z560 4)⟩,⟨Z1315,Z5168,Z1315,Z1315⟩,⟨Z2196,Z5861,Z2196,Z2196⟩,⟨(R Z2881 u64 64),(R Z7018 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4290,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1543 78),Z5334,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2325,Z6242,Z2325,Z2325⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z7268 u46 46),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3488,(R Z7518 u46 46),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R Z4570 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),(R (R Z5500 u27 27) u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2632,Z6558,Z2632,Z2632⟩⟩,⟨⟨(R u68 Z366 68),Z3719,(R (R Z7704 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1178,Z5070,Z1178,Z1178⟩,⟨Z2030,(R Z5769 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2742 117),Z6796,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3886,(R (R Z7831 u64 64) u128 128),(R (R Z621 u14 14) u15 15)⟩,⟨Z1339,(R (R Z5210 u27 27) u91 91),Z1339,Z1339⟩,⟨Z2225,Z6006,Z2225,Z2225⟩,⟨(R u57 Z2920 57),(R Z7071 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z864,(R (R Z4333 u27 27) u91 91),Z864,Z864⟩,⟨(R u96 Z1643 96),Z5396,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6306 u80 80),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7342 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,(R (R (R Z7422 u64 64) u80 80) u128 128),(R u65 Z24 65)⟩,⟨Z914,(R (R Z4367 u27 27) u91 91),Z914,Z914⟩,⟨Z1723,(R (R Z5426 u27 27) u91 91),Z1723,Z1723⟩,⟨Z2463,Z6374,Z2463,Z2463⟩⟩,⟨⟨(R u1 Z192 1),Z3563,(R (R Z7565 u64 64) u128 128),(R u1 Z192 1)⟩,⟨Z1093,Z4620,Z1093,Z1093⟩,⟨Z1924,Z5559,Z1924,Z1924⟩,⟨Z2680,Z6646,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z430 65),Z3778,(R (R Z7753 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1218,(R (R Z5099 u27 27) u91 91),Z1218,Z1218⟩,⟨Z2071,Z5801,Z2071,Z2071⟩,⟨(R u53 Z2763 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z688 78),Z4187,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1453,Z5281,Z1453,Z1453⟩,⟨Z2258,Z6122,Z2258,Z2258⟩,⟨(R u121 Z2943 121),(R Z7148 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3378,(R (R (R Z7452 u64 64) u80 80) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u91 91),Z4419,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1787 u39 39),(R (R (R Z5467 u27 27) u91 91) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6442,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z262 78),Z3606,(R Z7627 u46 46),(R u78 Z262 78)⟩,⟨Z1121,Z4663,Z1121,Z1121⟩,⟨Z1965,(R Z5671 u106 106),Z1965,Z1965⟩,⟨Z2704,(R Z6694 u46 46),Z2704,Z2704⟩⟩,⟨⟨(R Z515 u15 15),Z3829,(R (R Z7781 u64 64) u128 128),(R Z515 u15 15)⟩,⟨(R u121 Z1280 121),(R Z5150 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z5836,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z6970 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u79 Z748 79),Z4230,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u62 Z1507 62),(R (R Z5318 u27 27) u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2292 u106 106),Z6186,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3028 121),(R (R Z7214 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3427,(R (R (R Z7482 u64 64) u80 80) u128 128),(R u4 Z146 4)⟩,⟨(R u68 Z1006 68),Z4510,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),(R (R Z5485 u27 27) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2606,Z6514,Z2606,Z2606⟩⟩,⟨⟨Z334,Z3675,(R Z7674 u46 46),Z334⟩,⟨Z1148,Z4700,Z1148,Z1148⟩,⟨(R u103 Z2012 103),Z5701,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2726 53),Z6740,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3874,(R (R Z7807 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1322,Z5174,Z1322,Z1322⟩,⟨Z2207,Z5958,Z2207,Z2207⟩,⟨Z2892,(R Z7027 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z814 1),Z4309,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5360,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2346,Z6266,Z2346,Z2346⟩,⟨Z3092,(R (R Z7282 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3495,Z7525,(R u68 Z165 68)⟩,⟨(R u117 Z1053 117),(R Z4580 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1863 68),(R (R Z5507 u27 27) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2658,(R (R Z6568 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z379 68),Z3727,(R (R Z7722 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1182,Z5079,Z1182,Z1182⟩,⟨(R Z2052 u39 39),(R Z5774 u106 106),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2747 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4125,(R Z7837 u46 46),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1410,(R (R Z5215 u27 27) u91 91),Z1410,Z1410⟩,⟨Z2236,Z6018,Z2236,Z2236⟩,⟨(R u57 Z2927 57),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z877,(R (R Z4337 u27 27) u91 91),Z877,Z877⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5403,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u79 Z2434 79),(R Z6326 u80 80),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7366 u46 46),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39080 ok39080)
