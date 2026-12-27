import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s29400 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 95666437472284) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 9297996769550045495326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489772093574) (lf 9298185947122674466894) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449927759) (lf 972865490509299734) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403029131) (lf 126452763508790) (lf 10403029131) (lf 10403029131)) (node (lf 792728653582860428) (lf 963864884029325356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100948774286038799349235726) (lf 1022431474555158548) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8121147495) (lf 1044931881311469616) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1144001175226662940) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 7600896326860307644468) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901705) (lf 1022424880303865918) (lf 8120901705) (lf 8120901705)) (node (lf 3195149) (lf 7969849224932702535736) (lf 3195149) (lf 3195149))) (node (node (lf 1946378253) (lf 1035941170838618140) (lf 1946378253) (lf 1946378253)) (node (lf 4228309039) (lf 1144040757645852726) (lf 4228309039) (lf 4228309039)) (node (lf 9003074083391570215076) (lf 720658413281001486) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490127))) (node (node (node (lf 1204363) (lf 126452897726492) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 86869472346142) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012103) (lf 138546787582036) (lf 15638012103) (lf 15638012103)) (node (lf 17248936145) (lf 1153022669743390742) (lf 17248936145) (lf 17248936145))) (node (node (lf 112711552868493) (lf 1135009369605242938) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122137102) (lf 1144008871808794668) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465229) (lf 124805308432410) (lf 5436465229) (lf 5436465229)) (node (lf 13872496543863466164312) (lf 936856485370658884) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 810731505810817156) (lf 95663149137948) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407757334) (lf 98964100251700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14094516378) (lf 1022435876628267088) (lf 14094516378) (lf 14094516378)) (node (lf 3326231) (lf 1153040264614051902) (lf 3326231) (lf 3326231))) (node (node (lf 52231030431767) (lf 1135032458745249820) (lf 52231030431767) (lf 52231030431767)) (node (lf 140200551866543) (lf 9371873833230728282170) (lf 140200551866543) (lf 140200551866543)) (node (lf 8781695141208057757862) (lf 7969849201842958352398) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490145))) (node (node (node (lf 122887) (lf 918828890909671468) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 6862972516317008347180) (lf 11879653541) (lf 11879653541)) (node (lf 1663171) (lf 9372081023002843512934) (lf 1663171) (lf 1663171)) (node (lf 1153052362329948336) (lf 828750302701617178) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 113811198697611) (lf 138547391594580) (lf 113811198697611) (lf 113811198697611)) (node (lf 7010555477762724118670) (lf 8486340039101441851438) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972369477) (lf 127558583844968) (lf 48933972369477) (lf 48933972369477)) (node (lf 140754468831452) (lf 140751985180760) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 1253401) (lf 1135006070465789980) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 1026922976333217846) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376054815) (lf 7010438364923710062604) (lf 6376054815) (lf 6376054815)) (node (lf 3506479) (lf 140751447769168) (lf 3506479) (lf 3506479))) (node (node (lf 855771900802187414) (lf 6641611579735509680158) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13624713411) (lf 9371981919621785370682) (lf 13624713411) (lf 13624713411)) (node (lf 614443) (lf 855771900063236116) (lf 614443) (lf 614443)) (lf 3285391))) (node (node (node (lf 1646727) (lf 98964972421172) (lf 1646727) (lf 1646727)) (node (lf 11745452171) (lf 837764094328520748) (lf 11745452171) (lf 11745452171)) (node (lf 130306960662733) (lf 1044959917515800588) (lf 130306960662733) (lf 130306960662733)) (node (lf 1728691) (lf 792723705108496420) (lf 1728691) (lf 1728691))) (node (node (lf 11879456911) (lf 138547525812344) (lf 11879456911) (lf 11879456911)) (node (lf 3691421747) (lf 9298122879135705120814) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1044959919260631078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204243271870) (lf 855775194974240806) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14564139161) (lf 1026922976333217820) (lf 14564139161) (lf 14564139161)) (node (lf 8389091373) (lf 1135020364117164086) (lf 8389091373) (lf 8389091373)) (node (lf 193520221225040) (lf 6789194529629104635916) (lf 193520221225040) (lf 193520221225040)) (lf 3547567)) (node (node (lf 8338730055520019054755) (lf 810734802398773278) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878649892996) (lf 9298122895628379537484) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315693613) (lf 1153022669609173012) (lf 7315693613) (lf 7315693613)) (lf 3391869)))) (node (node (node (node (lf 548875) (lf 8925921308) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 7896125284738862252062) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 1144027563506466894) (lf 5436416071) (lf 5436416071)) (node (lf 7449731119) (lf 738672808569372694) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 138547525812278) (lf 11476787339) (lf 11476787339)) (node (lf 1062944631225090188) (lf 1135001672419541036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858300559) (lf 1022407285433204758) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523800663) (lf 972878685319921720) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 837764092583575580) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 9297996781644673400884) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564376728) (lf 1022425980218163268) (lf 14564376728) (lf 14564376728)) (node (lf 3211535) (lf 8117450199120411656248) (lf 3211535) (lf 3211535))) (node (node (lf 51129237020685) (lf 117653516222492) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341871) (lf 7600977394952135344186) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798886) (lf 720660612304289806) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424597))) (node (node (node (lf 1597587) (lf 139647037456412) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 963857189729648670) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 1026938370838528086) (lf 14564335817) (lf 14564335817)) (node (lf 15906709713) (lf 1153025968278323222) (lf 15906709713) (lf 15906709713))) (node (node (lf 918828891648401540) (lf 1026932871938015239) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524510351) (lf 810743598491795502) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448521) (lf 124805711134758) (lf 14027448521) (lf 14027448521)) (node (lf 1024123) (lf 140750643003460) (lf 1024123) (lf 1024123))) (node (node (lf 47832447049751) (lf 95665565057052) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524279136309) (lf 9298122882434240004148) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241820701) (lf 118753900347480) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 8117540277710028996676) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572064459407374) (lf 1144040757645852700) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139650796044462) (lf 1135009369000935482) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731273498697) (lf 1153040261392826382) (lf 57731273498697) (lf 57731273498697)) (lf 3424613))) (node (node (node (lf 1171591) (lf 1026915281966759980) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 6862999537914772619308) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 1022399588180606988) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 990879889287249946) (lf 974931) (lf 974931))) (node (node (lf 7600842263877932630150) (lf 1035945570965700694) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 918829987132964910) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995510293) (lf 1022424878559035428) (lf 51132995510293) (lf 51132995510293)) (node (lf 14093884496544902529086) (lf 140753058922600) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825410069) (lf 113254932594716) (lf 3825410069) (lf 3825410069)) (node (lf 104466155454634) (lf 1144016568389681206) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825364418639) (lf 8117261023746805940236) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424567) (lf 140751984640088) (lf 3424567) (lf 3424567))) (node (node (lf 88521290481808) (lf 783713202218582046) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161633475) (lf 927853679062138956) (lf 14161633475) (lf 14161633475)) (node (lf 1941707) (lf 990879888884596756) (lf 1941707) (lf 1941707)) (lf 3424627))) (node (node (node (lf 1646725) (lf 98964972961844) (lf 1646725) (lf 1646725)) (node (lf 1417261) (lf 837764096744439852) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 1022418280012775438) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121131109) (lf 140748495519780) (lf 8121131109) (lf 8121131109))) (node (node (lf 14026940557) (lf 774706000279355420) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 1135002771931463726) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 1022425978875985968) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326211) (lf 1153022671488221232) (lf 3326211) (lf 3326211))) (node (node (lf 10404098780955983101962) (lf 1144016568389681180) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1024053) (lf 8053751862) (lf 1024053) (lf 1024053)) (node (lf 1892579) (lf 7231952416195958210572) (lf 1892579) (lf 1892579)) (lf 3162439)) (node (node (lf 88255274378863047984037892) (lf 927828389891850270) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 9371981929517390020684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 855765299369590804) (lf 1941733) (lf 1941733)) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 112159246352412) (lf 1138821) (lf 1138821)) (node (lf 96218610196643) (lf 927828390294700062) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286981) (lf 117655797940308) (lf 5973286981) (lf 5973286981)) (node (lf 1958063) (lf 8117360108436166410262) (lf 1958063) (lf 1958063))) (node (node (lf 7453250302387237781643) (lf 927843783054671879) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 9298122878036193493036) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 1022421579084578838) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986667575) (lf 140749837697080) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 94566053412892) (lf 1220629) (lf 1220629)) (node (lf 1098979476296204436) (lf 918833288083767348) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832787659) (lf 124807723860036) (lf 14832787659) (lf 14832787659)) (node (lf 3178773) (lf 1153035866164822072) (lf 3178773) (lf 3178773))) (node (node (lf 17044242358287) (lf 138546787287068) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705591) (lf 918836586618650682) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805324288199) (lf 936836692953399310) (lf 135805324288199) (lf 135805324288199)) (lf 3408215))) (node (node (node (lf 172037) (lf 86870344761374) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 9298185920734395400222) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 1135024762164019286) (lf 5302231115) (lf 5302231115)) (node (lf 15906513073) (lf 936831192174034966) (lf 15906513073) (lf 15906513073))) (node (node (lf 43433863667727) (lf 113258758340686) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458762415) (lf 95665565122606) (lf 131404458762415) (lf 131404458762415)) (node (lf 941365585509941392) (lf 101165808181304) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 14020088513050675347548) (lf 972891879459455056) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 84023517546408279781031942) (lf 837768490630152220) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 94300641405253634983526424) (lf 1035926878395613236) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725718556749) (lf 127558583386206) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260709) (lf 1153035867104346182) (lf 3260709) (lf 3260709))) (node (node (lf 88521357582479) (lf 6641602572536254922782) (lf 88521357582479) (lf 88521357582479)) (node (lf 516153) (lf 963872582892437562) (lf 516153) (lf 516153)) (node (lf 15638257833) (lf 6789077440436839301140) (lf 15638257833) (lf 15638257833)) (lf 3424615))) (node (node (node (lf 139271) (lf 810743599364210734) (lf 139271) (lf 139271)) (node (lf 3959791659) (lf 9371756731943835041836) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939107644646129676) (lf 1022413881831981068) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007267) (lf 1153022670011826202) (lf 2007267) (lf 2007267))) (node (node (lf 1140973581) (lf 125353252028516) (lf 1140973581) (lf 1140973581)) (node (lf 3288702993) (lf 927837186387722286) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 1044959919126413348) (lf 1761367) (lf 1761367)) (node (lf 115457101795695841518534718) (lf 7969876235535350530084) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805780631) (lf 126450682740764) (lf 10805780631) (lf 10805780631)) (node (lf 855786745484361882) (lf 1026932871938015286) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6376104025) (lf 936836692819181580) (lf 6376104025) (lf 6376104025)) (lf 3277113)) (node (node (lf 88521290481808) (lf 783713204634501150) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926090784102505085681668) (lf 9371873843126332932172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958059) (lf 6789149498030877360148) (lf 1958059) (lf 1958059)) (lf 3424633))) (node (node (node (lf 1384601) (lf 102263507337270) (lf 1384601) (lf 1384601)) (node (lf 3020201997) (lf 7896125292435443646508) (lf 3020201997) (lf 3020201997)) (node (lf 8707854107422429315212) (lf 1022399588717477908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566549) (lf 1044926383753330726) (lf 8389566549) (lf 8389566549))) (node (node (lf 1204243) (lf 837756396002066460) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 927840484519755828) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 1022421581366280248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 1153029268558086192) (lf 3547567) (lf 3547567))) (node (node (lf 10671579275) (lf 1026932871938015260) (lf 10671579275) (lf 10671579275)) (node (lf 3557138461) (lf 1035945568885194806) (lf 3557138461) (lf 3557138461)) (node (lf 57731139018789) (lf 7674701295563557027852) (lf 57731139018789) (lf 57731139018789)) (lf 3342663)) (node (node (lf 125905692565667) (lf 1035914782559354910) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 963883575726997582) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484325) (lf 140747421237268) (lf 16980484325) (lf 16980484325)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 9060384796) (lf 1138823) (lf 1138823)) (node (lf 783718705347707014) (lf 9298086841542593069086) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047159881) (lf 1144039658134208596) (lf 7047159881) (lf 7047159881)) (node (lf 17114718415) (lf 7674674279463350894614) (lf 17114718415) (lf 17114718415))) (node (node (lf 80999653353768227677749252) (lf 1035930177802911802) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91276186993368266130636814) (lf 9298185928430976794668) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071971074416656526) (lf 1022435872735952918) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139654554501334) (lf 990896382364319806) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 83418980840614172431630340) (lf 95661135872028) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 927840487338524724) (lf 31339772698647) (lf 31339772698647)) (node (lf 14765670602) (lf 1022435875957178438) (lf 14765670602) (lf 14765670602)) (node (lf 3211543) (lf 990893079400251448) (lf 3211543) (lf 3211543))) (node (node (lf 52228882915343) (lf 1135024762163740700) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823216672815) (lf 7896134307331279798330) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143297191) (lf 140748226936846) (lf 131407143297191) (lf 131407143297191)) (lf 3375457))) (node (node (node (lf 1220741) (lf 783720902088310828) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 9371981904228622581790) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 1135032458745413732) (lf 13758980235) (lf 13758980235)) (node (lf 17248690353) (lf 1153042460952985622) (lf 17248690353) (lf 17248690353))) (node (node (lf 81605370723245044590043142) (lf 117656804573268) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015105904783) (lf 7600896323561772761134) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134467) (lf 124808529707088) (lf 14430134467) (lf 14430134467)) (node (lf 139104664527069) (lf 140751448309840) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7895918115861830975622) (lf 963869282075574300) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716906541208) (lf 918836583665713206) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980353229) (lf 720657313635139596) (lf 16980353229) (lf 16980353229)) (node (lf 3227943) (lf 972891875030270032) (lf 3227943) (lf 3227943))) (node (node (lf 105014032031895) (lf 8412490003615593103390) (lf 105014032031895) (lf 105014032031895)) (node (lf 175926021652528) (lf 9298185936127558189114) (lf 175926021652528) (lf 175926021652528)) (node (lf 892971) (lf 8117261028144852451348) (lf 892971) (lf 892971)) (lf 3359083))) (node (node (node (lf 79791760605869320014184452) (lf 1135002772535476270) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 94566053494828) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 1022425976460066828) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 855768597904474138) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 1135033558995271782) (lf 5435957261) (lf 5435957261)) (node (lf 11879686313) (lf 9298086850338686091310) (lf 11879686313) (lf 11879686313)) (node (lf 52232641470487) (lf 1022421580158320678) (lf 52232641470487) (lf 52232641470487)) (node (lf 140754603131118) (lf 7674674288259443916838) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 12416393365) (lf 918836583665713180) (lf 12416393365) (lf 12416393365)) (node (lf 1024059) (lf 1144026463994478646) (lf 1024059) (lf 1024059)) (node (lf 1585318752055656528) (lf 1044923083876270092) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3473723)) (node (node (lf 11476967587) (lf 6862999530218191224862) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 112158239785036) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071986468854513834) (lf 7231952420594004721684) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3539321))) (node (node (node (lf 1006739467) (lf 8926167094) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 8412643133699505373228) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784527) (lf 1022413882368851988) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980549813) (lf 936845490254381104) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422740499) (lf 1026907583170199580) (lf 3422740499) (lf 3422740499)) (node (lf 3557072917) (lf 98964100005940) (lf 3557072917) (lf 3557072917)) (node (lf 5973401685) (lf 1022435875017654328) (lf 5973401685) (lf 5973401685)) (node (lf 3227913) (lf 1153040263674527792) (lf 3227913) (lf 3227913))) (node (node (lf 837756402512576650) (lf 1144026463994478620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341815) (lf 125352379449398) (lf 4228341815) (lf 4228341815)) (node (lf 128108474179749) (lf 7969876222341210996748) (lf 128108474179749) (lf 128108474179749)) (lf 3490125)) (node (node (lf 125906229502117) (lf 7600896314765679738910) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 8486466157483194499150) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484269) (lf 855771900197453846) (lf 16980484269) (lf 16980484269)) (lf 113258623778823))))) (node (node (node (node (node (lf 286727) (lf 98964972404764) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 9371783745845017919518) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 9298194954321929224270) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927727) (lf 990879889018814486) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 8926462006) (lf 11476770955) (lf 11476770955)) (node (lf 1062946280693907620) (lf 1026915279752036396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929432590) (lf 1044959918052671508) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147479) (lf 140749300826160) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 783720896249823260) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 837768492375031860) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901657) (lf 1022431477373730878) (lf 8120901657) (lf 8120901657)) (node (lf 3244301) (lf 855785090578890808) (lf 3244301) (lf 3244301))) (node (node (lf 51129237069837) (lf 113257751363612) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309023) (lf 138546787582006) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 6124994650483552600078) (lf 1892455) (lf 1892455)) (lf 3244369))) (node (node (node (lf 1335435) (lf 8926461980) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 1134993975838146590) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 139646433427540) (lf 14027399365) (lf 14027399365)) (node (lf 17248936113) (lf 7674701301061115166742) (lf 17248936113) (lf 17248936113))) (node (node (lf 774698310208405636) (lf 1135009369739460666) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943849737030778894) (lf 9372080991117006307372) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396576851988690042896) (lf 1022413882771505178) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13872496543863466164280) (lf 972885282389688388) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 98966046916740) (lf 963865983540641820) (lf 98966046916740) (lf 98966046916740)) (node (lf 93696104730988573316399126) (lf 1135006070466052148) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810525) (lf 972891876976427088) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 990896377935134782) (lf 3162395) (lf 3162395))) (node (node (lf 52231030431759) (lf 1144039658134208540) (lf 52231030431759) (lf 52231030431759)) (node (lf 140200551866527) (lf 963872580610719802) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870067985174806694) (lf 1153030365788028942) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795))) (node (node (node (lf 188423) (lf 918828887084204039) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 7600842279266732589100) (lf 12416524453) (lf 12416524453)) (node (lf 1663115) (lf 1144052852273938552) (lf 1663115) (lf 1663115)) (node (lf 1153052362061512880) (lf 855771900465889306) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 113811198828687) (lf 138546787287047) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651750) (lf 837765196256067630) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133264076869) (lf 17181728928) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104597410012) (lf 120957017243740) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1677910037) (lf 1144013269854748700) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276715) (lf 1035930175722176566) (lf 105015911276715) (lf 105015911276715)) (node (lf 8523604047) (lf 8117243009348296425484) (lf 8523604047) (lf 8523604047)) (node (lf 3522863) (lf 990910671586295896) (lf 3522863) (lf 3522863))) (node (node (lf 855771900802187406) (lf 783713200205316126) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14161584323) (lf 1135009369001230394) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133264657432618) (lf 882793497827508244) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3482023))) (node (node (node (lf 1187973) (lf 837768495663366196) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 7896044227642150830124) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 1022399588314824718) (lf 121510062301325) (lf 121510062301325)) (node (lf 1108019663920054450) (lf 828752502127525924) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14026940559) (lf 139646903238776) (lf 14026940559) (lf 14026940559)) (node (lf 3959873587) (lf 9298185929530488422446) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 140752723427366) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249067261) (lf 1153025969352065062) (lf 17249067261) (lf 17249067261))) (node (node (lf 1269787) (lf 1035930175722176540) (lf 1269787) (lf 1269787)) (node (lf 8389091357) (lf 1144027563506122806) (lf 8389091357) (lf 8389091357)) (node (lf 827491) (lf 7010555458514021908492) (lf 827491) (lf 827491)) (lf 3195205)) (node (node (lf 1351717) (lf 9297969747952281223198) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9371909871923351961676) (lf 1630279) (lf 1630279)) (node (lf 8389501005) (lf 7674701299961603538964) (lf 8389501005) (lf 8389501005)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 9060139036) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 918821193455861790) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 9372081009808703979598) (lf 5973286983) (lf 5973286983)) (node (lf 1958119) (lf 7674593214670058078230) (lf 1958119) (lf 1958119))) (node (node (lf 13624270987) (lf 139646903238710) (lf 13624270987) (lf 13624270987)) (node (lf 1062946280693858444) (lf 1144008871808499756) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858267791) (lf 1022408384944848918) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523800631) (lf 990893083829436472) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 94563637493788) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 9371783757939645825076) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311374549144) (lf 1022431477776384068) (lf 119311374549144) (lf 119311374549144)) (node (lf 3244303) (lf 1153029269094957112) (lf 3244303) (lf 3244303))) (node (node (lf 6241361941) (lf 125351037141020) (lf 6241361941) (lf 6241361941)) (node (lf 8523341855) (lf 918836584202731578) (lf 8523341855) (lf 8523341855)) (node (lf 108203214755541699262988326) (lf 792721504877281294) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473749))) (node (node (node (lf 1597603) (lf 86870344515614) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 9298122870339612098590) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 9298185951520720978006) (lf 15638077641) (lf 15638077641)) (node (lf 15906709681) (lf 882787996645490710) (lf 15906709681) (lf 15906709681))) (node (node (lf 1171471) (lf 1135019265209892940) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 837765192095285294) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448465) (lf 124806382223408) (lf 14027448465) (lf 14027448465)) (node (lf 1040507) (lf 936857584882286662) (lf 1040507) (lf 1040507))) (node (node (lf 84022336846697872777953286) (lf 1135002771930857500) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120639543) (lf 9371909858729212428340) (lf 8120639543) (lf 8120639543)) (node (lf 8389369933) (lf 124809066037336) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 972885277960503364) (lf 3522847) (lf 3522847))) (node (node (lf 88521357615255) (lf 138546787581980) (lf 88521357615255) (lf 88521357615255)) (node (lf 139650796044446) (lf 1144016568389894202) (lf 139650796044446) (lf 139650796044446)) (node (lf 66527500738633) (lf 140747018584078) (lf 66527500738633) (lf 66527500738633)) (lf 3457381))) (node (node (node (lf 1237127) (lf 1026915279751708679) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 8412526040109193527340) (lf 15637881001) (lf 15637881001)) (node (lf 51132458639373) (lf 1022401787203895308) (lf 51132458639373) (lf 51132458639373)) (node (lf 679987) (lf 87971265757210) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581174406) (lf 1035945571099918422) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959233624260750) (lf 7896125293534955274286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632900) (lf 1022425978070679588) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 14093884496544902398014) (lf 6789194542823244169252) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972893717) (lf 5637586972) (lf 5972893717) (lf 5972893717)) (node (lf 104466155454618) (lf 927853678659469366) (lf 104466155454618) (lf 104466155454618)) (node (lf 52232641437727) (lf 792721504743063564) (lf 52232641437727) (lf 52232641437727)) (node (lf 3473719) (lf 1153049062452035672) (lf 3473719) (lf 3473719))) (node (node (lf 88521290481808) (lf 7895990176750040891422) (lf 88521290481808) (lf 88521290481808)) (node (lf 8338874188302428700867) (lf 8486430127586663841868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941675) (lf 87970863104020) (lf 1941675) (lf 1941675)) (lf 3252619))) (node (node (node (lf 1253521) (lf 98965107179572) (lf 1253521) (lf 1253521)) (node (lf 3288703013) (lf 9297996777246626889772) (lf 3288703013) (lf 3288703013)) (node (lf 8707854109071898132676) (lf 1022421578547707918) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121131093) (lf 792724804620124198) (lf 8121131093) (lf 8121131093))) (node (node (lf 11879587985) (lf 783713199668314140) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1144009971320422446) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270019068102) (lf 1022431476434206768) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3416479) (lf 7969849220534656024624) (lf 3416479) (lf 3416479))) (node (node (lf 102815008776339) (lf 927853678659469340) (lf 102815008776339) (lf 102815008776339)) (node (lf 368669) (lf 138546787287094) (lf 368669) (lf 368669)) (node (lf 1859779) (lf 7969822179145682452492) (lf 1859779) (lf 1859779)) (lf 3211591)) (node (node (lf 88255274414891845003001860) (lf 86867056181278) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 1135019264605880396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2072813) (lf 1153025968144105492) (lf 2072813) (lf 2072813)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 113258623778844) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 7896134291938117009438) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047028805) (lf 1135024762163740756) (lf 7047028805) (lf 7047028805)) (node (lf 17114718439) (lf 792716004097916950) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 102263507550266) (lf 1155085) (lf 1155085)) (node (lf 34637770743847) (lf 9371909854331165917228) (lf 34637770743847) (lf 34637770743847)) (node (lf 1071971074416656582) (lf 1022424877619511318) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114783975) (lf 882809991307231294) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801187861) (lf 1135001672419213340) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 9371864822732938641460) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832787611) (lf 1044959921273897028) (lf 14832787611) (lf 14832787611)) (node (lf 3195157) (lf 8117540271112959230008) (lf 3195157) (lf 3195157))) (node (node (lf 34636696870935) (lf 139646433132572) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576082975) (lf 9298077849736501100602) (lf 34638576082975) (lf 34638576082975)) (node (lf 135805324288167) (lf 972865489972428814) (lf 135805324288167) (lf 135805324288167)) (lf 3424599))) (node (node (node (lf 303109) (lf 963857187447488517) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 9371972897029367824414) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 1144031961552978006) (lf 13893214411) (lf 13893214411)) (node (lf 17248886993) (lf 8117540252421261557782) (lf 17248886993) (lf 17248886993))) (node (node (lf 81604190059559036492267526) (lf 1135020364721520718) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 1135002771930923054) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 124807321747518) (lf 1728595) (lf 1728595)) (node (lf 141304224719085) (lf 990906277968969808) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118207768879251) (lf 918833285130780700) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716906541208) (lf 1135006070466347060) (lf 101716906541208) (lf 101716906541208)) (node (lf 51132995575837) (lf 140753059471464) (lf 51132995575837) (lf 51132995575837)) (node (lf 3309861) (lf 972886377472131142) (lf 3309861) (lf 3309861))) (node (node (lf 105014166282391) (lf 7600833264370896437278) (lf 105014166282391) (lf 105014166282391)) (node (lf 516145) (lf 9298122885732774887482) (lf 516145) (lf 516145)) (node (lf 15638241481) (lf 7010438369321756573716) (lf 15638241481) (lf 15638241481)) (lf 3457383))) (node (node (node (lf 204817) (lf 95666571755566) (lf 204817) (lf 204817)) (node (lf 3959808043) (lf 837764092583657516) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082885) (lf 1022418279878557708) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 7674701303260138422298) (lf 2007251) (lf 2007251))) (node (node (lf 3288473615) (lf 1135032459349426276) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 7896134300734210031662) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775721031) (lf 140752723410980) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358953199) (lf 972867685774458916) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12416393367) (lf 8053506076) (lf 12416393367) (lf 12416393367)) (node (lf 483381) (lf 1035940071326974006) (lf 483381) (lf 483381)) (node (lf 6376104017) (lf 972865489838211084) (lf 6376104017) (lf 6376104017)) (lf 3309881)) (node (node (lf 10805772432) (lf 9297942726354516951070) (lf 10805772432) (lf 10805772432)) (node (lf 97926681079912863791333380) (lf 963882476215369804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859787) (lf 7010510426915794632724) (lf 1859787) (lf 1859787)) (lf 3449251))) (node (node (node (lf 1646745) (lf 102263641554998) (lf 1646745) (lf 1646745)) (node (lf 97318390292645) (lf 8412634126500250615852) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 124805308383252) (lf 1695823) (lf 1695823)) (node (lf 7852564565) (lf 140748629737510) (lf 7852564565) (lf 7852564565))) (node (node (lf 1543675923) (lf 927828389891653660) (lf 1543675923) (lf 1543675923)) (node (lf 3825639461) (lf 98961684086836) (lf 3825639461) (lf 3825639461)) (node (lf 1108004270018969750) (lf 1022424879901212728) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3383707) (lf 1153030368069730352) (lf 3383707) (lf 3383707))) (node (node (lf 12550660251) (lf 1035940071326973980) (lf 12550660251) (lf 12550660251)) (node (lf 8389042221) (lf 117655797940278) (lf 8389042221) (lf 8389042221)) (node (lf 107598678076773038304280644) (lf 7969849200743446724620) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375437)) (node (node (lf 125906229436579) (lf 86869472100382) (lf 125906229436579) (lf 125906229436579)) (node (lf 118211393151171) (lf 113257751412814) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676941) (lf 720660612841160726) (lf 15906676941) (lf 15906676941)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 117656804573212) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 9371873817837565493278) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 126451891093588) (lf 13490512069) (lf 13490512069)) (node (lf 17114718383) (lf 7969822184643240591382) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000833945388945089052676) (lf 1035930177937129530) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169894) (lf 9371972904725949218860) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416623758) (lf 124804636852246) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 66528440295513) (lf 104464342827070) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99516071190675) (lf 837765192095219740) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307581975) (lf 9371873829932193398836) (lf 34638307581975) (lf 34638307581975)) (node (lf 14765670554) (lf 124807858077766) (lf 14765670554) (lf 14765670554)) (node (lf 3227927) (lf 1153042463234687032) (lf 3227927) (lf 3227927))) (node (node (lf 52231030431771) (lf 1144031961552699420) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216672799) (lf 8486430117691059191866) (lf 69823216672799) (lf 69823216672799)) (node (lf 135805189808295) (lf 1153018271159943182) (lf 135805189808295) (lf 135805189808295)) (lf 3408225))) (node (node (node (lf 1351813) (lf 810742499852582956) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 1134993975838441502) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 9372081021903331885156) (lf 13893198019) (lf 13893198019)) (node (lf 1153052362330144976) (lf 1044917583902130198) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 113810124972175) (lf 8926462036) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105872015) (lf 837765193840148526) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 124809066578008) (lf 14430134419) (lf 14430134419)) (node (lf 1153060609204256988) (lf 990910676015480920) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 963853893275631750) (lf 1026919677798285340) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416516248) (lf 927843783054671926) (lf 12416516248) (lf 12416516248)) (node (lf 16913244364) (lf 6789068428839538032652) (lf 16913244364) (lf 16913244364)) (node (lf 3260711) (lf 1153040265822011472) (lf 3260711) (lf 3260711))) (node (node (lf 105014032031887) (lf 774706005379743774) (lf 105014032031887) (lf 105014032031887)) (node (lf 1597507) (lf 9371972912422530613306) (lf 1597507) (lf 1597507)) (node (lf 909411) (lf 738678309751390228) (lf 909411) (lf 909411)) (lf 3391851))) (node (node (node (lf 1187975) (lf 1135002772669693998) (lf 1187975) (lf 1187975)) (node (lf 11611234443) (lf 1135001672419295276) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849485) (lf 1022431474018287628) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023603) (lf 1153025968546758682) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 1144040758115811430) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 1035923578652622894) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 1022424878693253158) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061708850118846) (lf 1153022670817132582) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14563877013) (lf 927843783054671900) (lf 14563877013) (lf 14563877013)) (node (lf 3959857181) (lf 963883575726948406) (lf 3959857181) (lf 3959857181)) (node (lf 193520355475544) (lf 140748226920460) (lf 193520355475544) (lf 193520355475544)) (lf 3522875)) (node (node (lf 11476983971) (lf 7527082316872943042590) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1135019264605585484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 7969822183543728963604) (lf 1941613) (lf 1941613)) (lf 3187075))) (node (node (node (lf 1812045835) (lf 117656670355510) (lf 1812045835) (lf 1812045835)) (node (lf 130304007577765) (lf 927836089292013612) (lf 130304007577765) (lf 130304007577765)) (node (lf 43435743043599) (lf 1022418280415428628) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443547829) (lf 972874287273410608) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570224147) (lf 1035914782559158300) (lf 5570224147) (lf 5570224147)) (node (lf 101716973740197) (lf 1135006070465806388) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882133) (lf 972878682836893752) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 1153042462697816112) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 113255335444508) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341807) (lf 1135032458745249846) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229124) (lf 8117540246923703418892) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359055)) (node (node (lf 6641602578041397330052) (lf 837756397747126302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7896134315035445444742) (lf 963883578008715342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906480301) (lf 882793497961725974) (lf 15906480301) (lf 15906480301)) (lf 139646903238663))))) (node (node (node (node (node (lf 155659) (lf 98959536390151) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 7600977379558972555294) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9371981930616901648462) (lf 1646665) (lf 1646665)) (node (lf 8523735119) (lf 87970997321750) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624254603) (lf 8053506055) (lf 13624254603) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 1035922479140995116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644899552838074382) (lf 140752723279892) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147447) (lf 855785095008075832) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 810742494416699420) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025301) (lf 7896044232040197341236) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564376776) (lf 972881979761164350) (lf 14564376776) (lf 14564376776)) (node (lf 3260685) (lf 1153025970560024632) (lf 3260685) (lf 3260685))) (node (node (lf 6241361947) (lf 1135020364117164060) (lf 6241361947) (lf 6241361947)) (node (lf 8523341879) (lf 139646433427510) (lf 8523341879) (lf 8523341879)) (node (lf 57731273252903) (lf 6789077437138304417806) (lf 57731273252903) (lf 57731273252903)) (lf 3375445))) (node (node (node (lf 1597579) (lf 9060679708) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 1144001175227105310) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 1144052852273938516) (lf 14564270277) (lf 14564270277)) (node (lf 16040730801) (lf 7969849206241004863510) (lf 16040730801) (lf 16040730801))) (node (node (lf 918813498284261508) (lf 1144016568860000314) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524510375) (lf 6862999539014284247086) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448525) (lf 1022424877887946778) (lf 14027448525) (lf 14027448525)) (node (lf 13872496543863466033208) (lf 990899680899203140) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 98966248267908) (lf 1026916379263352860) (lf 98966248267908) (lf 98966248267908)) (node (lf 1515577) (lf 1144013269855010868) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 124808529166416) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 140750239809598) (lf 3277083) (lf 3277083))) (node (node (lf 10551960982613777399822) (lf 126451891093532) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551768223) (lf 1035930175722389562) (lf 140200551768223) (lf 140200551768223)) (node (lf 1908841) (lf 1153035863346249742) (lf 1908841) (lf 1908841)) (lf 3375461))) (node (node (node (lf 319495) (lf 94566926155820) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 8412499018511429255212) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 1022395190134030348) (lf 1679437) (lf 1679437)) (node (lf 1153051262549885104) (lf 936836693758705690) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 6420178585566483398790) (lf 138547525812308) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 9297996778346138517550) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133264076821) (lf 1022408385884373028) (lf 51133264076821) (lf 51133264076821)) (node (lf 2089087) (lf 140752253616220) (lf 2089087) (lf 2089087))) (node (node (lf 3825410071) (lf 102258474139676) (lf 3825410071) (lf 3825410071)) (node (lf 105015911276699) (lf 102262634922038) (lf 105015911276699) (lf 105015911276699)) (node (lf 6375989279) (lf 675616916227932172) (lf 6375989279) (lf 6375989279)) (node (lf 3309873) (lf 8560280160873489334360) (lf 3309873) (lf 3309873))) (node (node (lf 855771900802154638) (lf 6862972508620426952734) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13624729795) (lf 1144016568390189114) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 936836693356052500) (lf 1958125) (lf 1958125)) (lf 3359091))) (node (node (node (lf 1253509) (lf 98964972666932) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 8412553061706957799468) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 124805308334094) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 855774099891798052) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 1144052852743716988) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 9371972905825460846638) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 1022421580829409328) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249059068) (lf 8117540261217354580006) (lf 17249059068) (lf 17249059068))) (node (node (lf 32437673631771) (lf 102262634922012) (lf 32437673631771) (lf 32437673631771)) (node (lf 434221) (lf 125351037141046) (lf 434221) (lf 434221)) (node (lf 843875) (lf 1153018271025725452) (lf 843875) (lf 843875)) (lf 3293509)) (node (node (lf 55528894341157) (lf 9371756724247253647390) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 1035940072535146572) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389500973) (lf 7969849205141493235732) (lf 8389500973) (lf 8389500973)) (lf 3441021)))) (node (node (node (node (lf 548899) (lf 102263507337244) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 9298077834343338311710) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 1026938369496236116) (lf 7047028807) (lf 7047028807)) (node (lf 2089199) (lf 747680007824130070) (lf 2089199) (lf 2089199))) (node (node (lf 11476885643) (lf 139647037456438) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 8412679162496524402732) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 1022413882503069718) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986798679) (lf 101165807943736) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 963864884028997660) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 918833285667848244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 1022435875822960708) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260687) (lf 7969885253729721565240) (lf 3260687) (lf 3260687))) (node (node (lf 6241361933) (lf 126450682986524) (lf 6241361933) (lf 6241361933)) (node (lf 34638576148527) (lf 7896125300132025040954) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563297027211302) (lf 828750301896310798) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490133))) (node (node (node (lf 7158066364012550996100) (lf 86870478733342) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 9371909846634584522782) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 1035945570093285462) (lf 15638143177) (lf 15638143177)) (node (lf 17248919761) (lf 891795195900248086) (lf 17248919761) (lf 17248919761))) (node (node (lf 25840603766799) (lf 113258623828046) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524477583) (lf 963865983540707374) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 101165807984696) (lf 14027432137) (lf 14027432137)) (node (lf 1007675) (lf 972886381901316166) (lf 1007675) (lf 1007675))) (node (node (lf 84023517438318590189256710) (lf 1144009971319816220) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120639541) (lf 1026919679140855860) (lf 8120639541) (lf 8120639541)) (node (lf 6241755165) (lf 1044959922616074328) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 1153040265016705092) (lf 3178789) (lf 3178789))) (node (node (lf 88521357615247) (lf 139646433427484) (lf 88521357615247) (lf 88521357615247)) (node (lf 1144019321196232862) (lf 8412679170193105797178) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15638257893) (lf 720658413683654676) (lf 15638257893) (lf 15638257893)) (lf 3506533))) (node (node (node (lf 1368199) (lf 94566926450732) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 810742498980167724) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 124805308317708) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 111830139851395718072385586) (lf 140748227035162) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7600842271574514024582) (lf 117656804851798) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1450033) (lf 8412634127599762243630) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 1022431475628900388) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093884496544365527102) (lf 1153018272636338212) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5973155865) (lf 117653515976732) (lf 5973155865) (lf 5973155865)) (node (lf 104466155389082) (lf 112155823800374) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825364418591) (lf 828750301762093068) (lf 69825364418591) (lf 69825364418591)) (lf 3522871)) (node (node (lf 10805821592) (lf 8412499010814847860766) (lf 10805821592) (lf 10805821592)) (node (lf 1613893) (lf 927853681478058060) (lf 1613893) (lf 1613893)) (node (lf 1958115) (lf 1044923084413141012) (lf 1958115) (lf 1958115)) (lf 3375481))) (node (node (node (lf 1384593) (lf 1135006071070359604) (lf 1384593) (lf 1384593)) (node (lf 26941055082509) (lf 9371783753541599313964) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 1022424877082640398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121131061) (lf 828753601639153702) (lf 8121131061) (lf 8121131061))) (node (node (lf 14027071633) (lf 810734797835190300) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 9372080992216517935150) (lf 12550824083) (lf 12550824083)) (node (lf 972895731106496662) (lf 1022435874480783408) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3449251) (lf 1153025970023153712) (lf 3449251) (lf 3449251))) (node (node (lf 10671579283) (lf 112155823800348) (lf 10671579283) (lf 10671579283)) (node (lf 1024045) (lf 139646433132598) (lf 1024045) (lf 1024045)) (node (lf 1859747) (lf 828739303558807564) (lf 1859747) (lf 1859747)) (lf 3260743)) (node (node (lf 88255274414894044227608580) (lf 963857187447685150) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821735768226848774) (lf 1144026463994839116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941709) (lf 8117540251321749930004) (lf 1941709) (lf 1941709)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 113258757996572) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 8486430102297896402974) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352521) (lf 1144031961552699476) (lf 5973352521) (lf 5973352521)) (node (lf 16040911055) (lf 1153018271696814102) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143965709) (lf 963872583764852794) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637770711055) (lf 8486529189186280128556) (lf 34637770711055) (lf 34637770711055)) (node (lf 936862535504150670) (lf 1022425977131155478) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114783959) (lf 936853186835775550) (lf 17114783959) (lf 17114783959))) (node (node (lf 83417800140907063963435012) (lf 1144008871808172060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638441930791) (lf 927840484922605620) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832722075) (lf 140752723673156) (lf 14832722075) (lf 14832722075)) (node (lf 3277077) (lf 972878680890736696) (lf 3277077) (lf 3277077))) (node (node (lf 52228882915351) (lf 1035945568885194780) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823216705583) (lf 9371864826031473524794) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108608413863) (lf 990879888481943566) (lf 128108608413863) (lf 128108608413863)) (lf 3539287))) (node (node (node (lf 565253) (lf 86870479274014) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 1035914783767707678) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 9372081014206750490710) (lf 13758980291) (lf 13758980291)) (node (lf 17248886961) (lf 972859989193064470) (lf 17248886961) (lf 17248886961))) (node (node (lf 81605370651179753903570950) (lf 1135020364855738446) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105904807) (lf 1144009971319881774) (lf 105015105904807) (lf 105015105904807)) (node (lf 5839167571) (lf 124807724400708) (lf 5839167571) (lf 5839167571)) (node (lf 141304224719069) (lf 114359947477072) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 118208171548823) (lf 927840484519739420) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416614568) (lf 1144013269855305780) (lf 12416614568) (lf 12416614568)) (node (lf 68725718556701) (lf 720654015100207116) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162407) (lf 1153040265150922822) (lf 3162407) (lf 3162407))) (node (node (lf 105014166282383) (lf 774706002963824670) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228325425) (lf 9371909862027747311674) (lf 4228325425) (lf 4228325425)) (node (lf 1049465172316979368) (lf 8117243013746342936596) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506535))) (node (node (node (lf 335889) (lf 837765197128482862) (lf 335889) (lf 335889)) (node (lf 11745468587) (lf 963864884029079596) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301387) (lf 1022421578413490188) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007219) (lf 7969849208440028119066) (lf 2007219) (lf 2007219))) (node (node (lf 5435957263) (lf 1135032459483644004) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526737) (lf 8412643134799017001006) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232775720983) (lf 1022413883576811558) (lf 52232775720983) (lf 52232775720983)) (node (lf 141304358953151) (lf 1153040262869221412) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14563877015) (lf 138546787041308) (lf 14563877015) (lf 14563877015)) (node (lf 483373) (lf 112158239719478) (lf 483373) (lf 483373)) (node (lf 6376071249) (lf 990879888347725836) (lf 6376071249) (lf 6376071249)) (lf 3391803)) (node (node (lf 2617548835) (lf 9371729702649489375262) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 1026932871938080844) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859755) (lf 1153018271562596372) (lf 1859755) (lf 1859755)) (lf 3473785))) (node (node (node (lf 1646761) (lf 113258623778870) (lf 1646761) (lf 1646761)) (node (lf 97318390292621) (lf 9298077842039919706156) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784583) (lf 1022407285298987028) (lf 52232238784583) (lf 52232238784583)) (node (lf 7852433461) (lf 828759099197292592) (lf 7852433461) (lf 7852433461))) (node (node (lf 1812111379) (lf 86867055984668) (lf 1812111379) (lf 1812111379)) (node (lf 3825639445) (lf 963869282075590708) (lf 3825639445) (lf 3825639445)) (node (lf 1108003719927611542) (lf 1022431476971077688) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 1153035865627951152) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 112158239719452) (lf 12550627475) (lf 12550627475)) (node (lf 8388976669) (lf 1135024762163740726) (lf 8388976669) (lf 8388976669)) (node (lf 107598678076773038304280612) (lf 8117423153333391573004) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391821)) (node (node (lf 99517413531813) (lf 1134993975837900830) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486173379) (lf 1135020364117213262) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906676909) (lf 792721505414152214) (lf 15906676909) (lf 15906676909)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 125353251864604) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 963857187447930910) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 1135033558256894036) (lf 14027399367) (lf 14027399367)) (node (lf 16040714415) (lf 8117396137233185439766) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000834017453136398098436) (lf 102263507845178) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91277957880799342247591950) (lf 9371981911925203976236) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071970524325265550) (lf 1044959918186889238) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528306077785) (lf 1044939577892864062) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 810731505810817156) (lf 918829986595848220) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 963869282075836468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14765605018) (lf 1044959921408114758) (lf 14765605018) (lf 14765605018)) (node (lf 3277079) (lf 140749837156408) (lf 3277079) (lf 3277079))) (node (node (lf 34636696838159) (lf 1035953265466703900) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216607263) (lf 927843785873408058) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076870068535266394310) (lf 7010591488410552565774) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440993))) (node (node (node (lf 1613957) (lf 94566925910060) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 1144001175227400222) (lf 12416524455) (lf 12416524455)) (node (lf 1695947) (lf 1135033558257041510) (lf 1695947) (lf 1695947)) (node (lf 1153052362330144944) (lf 140747555454998) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 113811198713999) (lf 9060679764) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384938639) (lf 7896044228741662457902) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 124809335013468) (lf 1728707) (lf 1728707)) (node (lf 140754468897004) (lf 118757993988184) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 963857191877664902) (lf 1035926877187244060) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 101716906541208) (lf 102260219002934) (lf 101716906541208) (lf 101716906541208)) (node (lf 6376054863) (lf 8117234002149041668108) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 990906273539784784) (lf 3309863) (lf 3309863))) (node (node (lf 105014031999119) (lf 9297933719155262193694) (lf 105014031999119) (lf 105014031999119)) (node (lf 4765294659) (lf 1035930176930496570) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 792721505279934484) (lf 909387) (lf 909387)) (lf 3457387))) (node (node (node (lf 1253511) (lf 1144009971790233646) (lf 1253511) (lf 1253511)) (node (lf 11745452195) (lf 1144008871808253996) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301381) (lf 1022435872064864268) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859795) (lf 140747823890458) (lf 1859795) (lf 1859795))) (node (node (lf 9731956877) (lf 1144040758250029158) (lf 9731956877) (lf 9731956877)) (node (lf 797232803100295312) (lf 1135002771931168814) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 65427317907479) (lf 1022431475763118118) (lf 65427317907479) (lf 65427317907479)) (node (lf 140754603131070) (lf 7674701309857208188966) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 12416458905) (lf 102260219002908) (lf 12416458905) (lf 12416458905)) (node (lf 8389091381) (lf 1026933971449659446) (lf 8389091381) (lf 8389091381)) (node (lf 193520355475536) (lf 1153011673955860492) (lf 193520355475536) (lf 193520355475536)) (lf 3350935)) (node (node (lf 12013854883) (lf 7600869293167915466782) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 1144026463994544204) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389501029) (lf 8117396136133673811988) (lf 8389501029) (lf 8389501029)) (lf 3219847))) (node (node (node (lf 1812062219) (lf 117656804573238) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577741) (lf 9298086849239174463532) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 1022424877485293588) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023543) (lf 990888685782925360) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 86869471903772) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 1144013269854765108) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901719) (lf 1044959920468590648) (lf 8120901719) (lf 8120901719)) (node (lf 3293449) (lf 140749300285488) (lf 3293449) (lf 3293449))) (node (node (lf 1946378261) (lf 963883575726948380) (lf 1946378261) (lf 1946378261)) (node (lf 4228341791) (lf 1144039658134208566) (lf 4228341791) (lf 4228341791)) (node (lf 9003074085041039229092) (lf 140746884366348) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408207)) (node (node (lf 8412490009117514285188) (lf 8486340030305348829214) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 9298122896727891165262) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 891800697216483350) (lf 1957999) (lf 1957999)) (lf 86870478536732))))) (node (node (node (node (node (lf 286731) (lf 98965106622492) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 918821191039942686) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 1135020364117508174) (lf 4899528773) (lf 4899528773)) (node (lf 8523735087) (lf 140748227002390) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403045515) (lf 138547391594550) (lf 10403045515) (lf 10403045515)) (node (lf 1062946280693907596) (lf 94566053740588) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912858300615) (lf 124805308399638) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523800679) (lf 936849888300892216) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 94561624227868) (lf 12013723795) (lf 12013723795)) (node (lf 828761849185206420) (lf 837768494790950964) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311374549144) (lf 1044959920871243838) (lf 119311374549144) (lf 119311374549144)) (node (lf 3162383) (lf 7969876246530466807864) (lf 3162383) (lf 3162383))) (node (node (lf 1946329101) (lf 1144027563506122780) (lf 1946329101) (lf 1946329101)) (node (lf 4228243487) (lf 1144052852273938486) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563847118798918) (lf 675618015739559950) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391829))) (node (node (node (lf 1335443) (lf 138547525812252) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 8486466131094915432478) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 8486529212276024311894) (lf 15638012101) (lf 15638012101)) (node (lf 17248919785) (lf 855766398881218582) (lf 17248919785) (lf 17248919785))) (node (node (lf 918828891447050372) (lf 112159112200268) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155307) (lf 7600869301964008489006) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858316945) (lf 124805576917028) (lf 114912858316945) (lf 114912858316945)) (node (lf 13872496542763149099064) (lf 107762877710404) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1237015) (lf 1035923578652311580) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 963869284357554228) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 1044959922079203408) (lf 8389369941) (lf 8389369941)) (node (lf 3359007) (lf 1153035866970128452) (lf 3359007) (lf 3359007))) (node (node (lf 10551960982613777367054) (lf 1135033558256893980) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015844126878) (lf 102262635135034) (lf 105015844126878) (lf 105015844126878)) (node (lf 66527500755045) (lf 972855591146553358) (lf 66527500755045) (lf 66527500755045)) (lf 3391845))) (node (node (node (lf 581639) (lf 94567060373548) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 9371729710346070769708) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921925) (lf 1022398488668962828) (lf 44535388921925) (lf 44535388921925)) (node (lf 958515) (lf 972865490777735194) (lf 958515) (lf 958515))) (node (node (lf 7600770206283894702214) (lf 139646903238740) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959783715651726) (lf 9371783754641110941742) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972254741) (lf 1022418281489170468) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884496544902529118) (lf 17181179998) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972893719) (lf 112155286749212) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 1135009369000722486) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523603999) (lf 720660612170072076) (lf 8523603999) (lf 8523603999)) (node (lf 3359031) (lf 1153042465382170712) (lf 3359031) (lf 3359031))) (node (node (lf 855771350710796430) (lf 7600842271570151194654) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14161600707) (lf 9372080998813587701818) (lf 14161600707) (lf 14161600707)) (node (lf 1941731) (lf 972865490375082004) (lf 1941731) (lf 1941731)) (lf 3391859))) (node (node (node (lf 1384581) (lf 1026919680013271092) (lf 1384581) (lf 1384581)) (node (lf 6862972516324592599178) (lf 8486340038001930223660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793800333) (lf 1022413881966198798) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389599349) (lf 972867690203643940) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879456909) (lf 1144052852877934716) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 9298194936729743179822) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 1022424879364341808) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 140748629196838) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 1135009369000722460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434205) (lf 126450682986550) (lf 434205) (lf 434205)) (node (lf 1876195) (lf 7010591487311040937996) (lf 1876195) (lf 1876195)) (lf 3342661)) (node (node (lf 88253503491431971867082756) (lf 837756396002263070) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 9298194953222417596492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315497005) (lf 8117423157731438084116) (lf 7315497005) (lf 7315497005)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263641554972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 9371864810638310735902) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416069) (lf 1035945568885194836) (lf 5436416069) (lf 5436416069)) (node (lf 1958095) (lf 1153012774138593302) (lf 1958095) (lf 1958095))) (node (node (lf 13624369291) (lf 927843786745823290) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994343) (lf 963864886311043116) (lf 34637904994343) (lf 34637904994343)) (node (lf 113813078204559) (lf 1022418280549646358) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986798647) (lf 1044936279357980728) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 1026915279751708700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 7896125296833490157620) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564262040) (lf 1022438074846249028) (lf 14564262040) (lf 14564262040)) (node (lf 3326223) (lf 8117504242315940200504) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 8053751836) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 8486421110491804434490) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407277777063) (lf 855771899660582926) (lf 131407277777063) (lf 131407277777063)) (lf 3359063))) (node (node (node (lf 106501) (lf 837756401035460638) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 8486529181489698734110) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 9298194958719975735382) (lf 1663051) (lf 1663051)) (node (lf 17248919729) (lf 1153030366324899862) (lf 17248919729) (lf 17248919729))) (node (node (lf 43433863553039) (lf 113258624122958) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155279) (lf 1026916379263418414) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432081) (lf 124806919094328) (lf 14027432081) (lf 14027432081)) (node (lf 2072701) (lf 108862389338182) (lf 2072701) (lf 2072701))) (node (node (lf 84023517546404981246148614) (lf 98959670804508) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120639529) (lf 9371972909123995729972) (lf 8120639529) (lf 8120639529)) (node (lf 8389369885) (lf 140752723837016) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 140750642462788) (lf 3195173) (lf 3195173))) (node (node (lf 105014166282395) (lf 1144052852273938460) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650795946142) (lf 8486466146488078221370) (lf 139650795946142) (lf 139650795946142)) (node (lf 15638257865) (lf 6124994653782087483412) (lf 15638257865) (lf 15638257865)) (lf 3359079))) (node (node (node (lf 1630343) (lf 1135001673023848492) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 9297969755648862617644) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 1022408384273760268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023669) (lf 1153018271965249562) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 1135024762902249558) (lf 1187857) (lf 1187857)) (node (lf 3288719405) (lf 918829989548884014) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400518164) (lf 1022435873675477028) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884494345342271550) (lf 7231952429390097743908) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10268893333) (lf 125351036895260) (lf 10268893333) (lf 10268893333)) (node (lf 102816283967642) (lf 963882476215304246) (lf 102816283967642) (lf 102816283967642)) (node (lf 69825364353055) (lf 855771899526365196) (lf 69825364353055) (lf 69825364353055)) (lf 3178809)) (node (node (lf 10805821584) (lf 8486285987109820284958) (lf 10805821584) (lf 10805821584)) (node (lf 55531042086981) (lf 9298086866831360507980) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958091) (lf 140748226986004) (lf 1958091) (lf 1958091)) (lf 3408249))) (node (node (node (lf 1646737) (lf 1144013270325116980) (lf 1646737) (lf 1646737)) (node (lf 3288702989) (lf 918828887621337132) (lf 3288702989) (lf 3288702989)) (node (lf 8707854109071898132620) (lf 1022431474152505358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389566565) (lf 972868789715271718) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027202705) (lf 86865042718748) (lf 14027202705) (lf 14027202705)) (node (lf 837768498751226002) (lf 837768490630168628) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270019068054) (lf 1044959919931719728) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3514795) (lf 7969876242132420296752) (lf 3514795) (lf 3514795))) (node (node (lf 102815008776331) (lf 963882476215304220) (lf 102815008776331) (lf 102815008776331)) (node (lf 1024029) (lf 1026938369496236086) (lf 1024029) (lf 1024029)) (node (lf 1876069) (lf 1153022669072302092) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 99517413499043) (lf 1026907583170396190) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393167559) (lf 9372081008709192351820) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941677) (lf 1153040261795479572) (lf 1941677) (lf 1941677)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 8926167068) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 927828392710619166) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047094345) (lf 1135032458745249876) (lf 7047094345) (lf 7047094345)) (node (lf 16040911023) (lf 7010591492808599076886) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217805837) (lf 1026922978548154426) (lf 42334217805837) (lf 42334217805837)) (node (lf 61027123585063) (lf 1026915281094344748) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781587041621250719886) (lf 1022431474689376278) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16577781975) (lf 972881983854805054) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 810743593928343580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638441930775) (lf 7896134304032744914996) (lf 34638441930775) (lf 34638441930775)) (node (lf 14161633435) (lf 1022431477910601798) (lf 14161633435) (lf 14161633435)) (node (lf 3162391) (lf 1153040264211398712) (lf 3162391) (lf 3162391))) (node (node (lf 34636696870927) (lf 117655797940252) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705567) (lf 927843783457488954) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805726941351) (lf 87970460450830) (lf 135805726941351) (lf 135805726941351)) (lf 3318163))) (node (node (node (lf 1155205) (lf 1134993976576671774) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 9298194927933650157598) (lf 7046897705) (lf 7046897705)) (node (lf 1679563) (lf 9371981942711529554020) (lf 1679563) (lf 1679563)) (node (lf 15638077617) (lf 1153040261929697302) (lf 15638077617) (lf 15638077617))) (node (node (lf 81605370723237347941498886) (lf 117656670355540) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 96218744414351) (lf 7527109347266800336942) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761491) (lf 124807858618438) (lf 1761491) (lf 1761491)) (node (lf 141304224653533) (lf 1044949473497514064) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 711652314142883974) (lf 98961684070428) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416614552) (lf 9372080995515052818484) (lf 12416614552) (lf 12416614552)) (node (lf 68725718491165) (lf 7010402336126691033100) (lf 68725718491165) (lf 68725718491165)) (node (lf 3211559) (lf 140750776680518) (lf 3211559) (lf 3211559))) (node (node (lf 87421577519247) (lf 7895981169550786134046) (lf 87421577519247) (lf 87421577519247)) (node (lf 466993) (lf 8486529196882861523002) (lf 466993) (lf 466993)) (node (lf 909421) (lf 720660612706942996) (lf 909421) (lf 909421)) (lf 3539303))) (node (node (node (lf 598033) (lf 963865986829303854) (lf 598033) (lf 598033)) (node (lf 11611234467) (lf 1026915279751790636) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 1022424876948422668) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 8117423161029972967450) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 1135033558861054054) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 8486430111093989425198) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 1022418281623388198) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304358887615) (lf 1153018272770555942) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805780629) (lf 139646432886812) (lf 10805780629) (lf 10805780629)) (node (lf 483357) (lf 1135019264605519926) (lf 483357) (lf 483357)) (node (lf 6241853521) (lf 87970326233100) (lf 6241853521) (lf 6241853521)) (lf 3440955)) (node (node (lf 11208532131) (lf 810734797969588254) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 1035940071327039564) (lf 125907840344261) (lf 125907840344261)) (node (lf 1663147) (lf 7010591491709087449108) (lf 1663147) (lf 1663147)) (lf 3506553))) (node (node (node (lf 7379454317793767374980) (lf 113254932594695) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 7896134299634698403884) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 1022408384810631188) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549861) (lf 855780696961564720) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812127763) (lf 963857187447488540) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 1026919677798301748) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 972878681226281016) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 8117540266714912718896) (lf 3211529) (lf 3211529))) (node (node (lf 12550627467) (lf 1135019264605519900) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 1035953265466703926) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 855760901323079692) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457357)) (node (node (lf 125906229469349) (lf 1144001175226859550) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044291) (lf 8412679181188222074958) (lf 127008023044291) (lf 127008023044291)) (node (lf 16980484301) (lf 828750302433181718) (lf 16980484301) (lf 16980484301)) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 125353386082332) (lf 1597575) (lf 1597575)) (node (lf 1035923583082487942) (lf 1035914782559600670) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270279) (lf 1144040757645852756) (lf 14564270279) (lf 14564270279)) (node (lf 16040927441) (lf 828744801116946454) (lf 16040927441) (lf 16040927441))) (node (node (lf 112711552835723) (lf 102263642062906) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 1135001672419835948) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 140752723296278) (lf 1712209) (lf 1712209)) (node (lf 66527500640313) (lf 140750240350270) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83572884127876) (lf 927837185984806940) (lf 83572884127876) (lf 83572884127876)) (node (lf 93696104730989123407855638) (lf 1026919677798547508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120960373571738) (lf 972891875365814352) (lf 120960373571738) (lf 120960373571738)) (node (lf 3293463) (lf 8117540274411494113342) (lf 3293463) (lf 3293463))) (node (node (lf 52228882882575) (lf 125352379449372) (lf 52228882882575) (lf 52228882882575)) (node (lf 105015911243935) (lf 9298086856935755857978) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076870068535266394278) (lf 1153022669206519822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473761))) (node (node (node (lf 1105927) (lf 837764097616855084) (lf 1105927) (lf 1105927)) (node (lf 15637749927) (lf 9372080983420424912926) (lf 15637749927) (lf 15637749927)) (node (lf 13893197963) (lf 1144040757646000230) (lf 13893197963) (lf 13893197963)) (node (lf 1071986469257216176) (lf 792721505682587674) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 113810124955787) (lf 138546787287045) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458745999) (lf 8412553062806469427246) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728659) (lf 15235022942) (lf 1728659) (lf 1728659)) (node (lf 140754468896988) (lf 1044953871544025176) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 963857191810515078) (lf 98964099989532) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1531963) (lf 963872580610506806) (lf 1531963) (lf 1531963)) (node (lf 8523604055) (lf 720658413146783756) (lf 8523604055) (lf 8523604055)) (node (lf 3457327) (lf 8560280156475442823248) (lf 3457327) (lf 3457327))) (node (node (lf 720663361889681550) (lf 9371720695450234617886) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13356277955) (lf 9298194943326812946490) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 828750302298963988) (lf 909355) (lf 909355)) (lf 3506539))) (node (node (node (lf 1384583) (lf 1144009971924451374) (lf 1384583) (lf 1384583)) (node (lf 12550791339) (lf 7527109346167288709164) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 124803965763596) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 747687708834709540) (lf 1859763) (lf 1859763))) (node (node (lf 10805715087) (lf 138547391594616) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 963865985822670894) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1022435873809694758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754603065534) (lf 7969849215037097885734) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 14563942553) (lf 963872580610506780) (lf 14563942553) (lf 14563942553)) (node (lf 3959791645) (lf 113257751363638) (lf 3959791645) (lf 3959791645)) (node (lf 193520355442768) (lf 7010510422517748121612) (lf 193520355442768) (lf 193520355442768)) (lf 3522881)) (node (node (lf 12013887651) (lf 7896017198347805163550) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878448541828) (lf 963882478497087564) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693645) (lf 828743701605318676) (lf 7315693645) (lf 7315693645)) (lf 3375485))) (node (node (node (lf 9597722763) (lf 125353251864630) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 9371873825534146887724) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 1022425976996937748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523817079) (lf 96767761432624) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 1134993975837704220) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 7527109350565335220276) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901717) (lf 140752723574840) (lf 8120901717) (lf 8120901717)) (node (lf 3326217) (lf 7674701319752812838968) (lf 3326217) (lf 3326217))) (node (node (lf 51129237069845) (lf 1026933971449659420) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341883) (lf 1135033558256894006) (lf 8523341883) (lf 8523341883)) (node (lf 8707908163813707907236) (lf 720657313769357326) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457359)) (node (node (lf 8412526037914533249156) (lf 837756400163045406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 9371909873022863589454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735143) (lf 936836693490270230) (lf 8523735143) (lf 8523735143)) (lf 94567060045852))))))
set_option maxRecDepth 524288 in
private def p29400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110c58c80cd0162365a3bdcf8d0ef5408e3078e5ea04306a4191901f839a3a6a80cc68b0d951e861c18af88ddf1bbc3d05003839a3b0a773c39b15f11426082813e8353400c2eb8ee70a1240643728173035140662eb85c9069a0d2432a900b8a2a1b0a284cee72006173c36f85089dcf400c2eb832307462be419a900b0dca3c747738323035e3b1a805c32306ee0e8c59a86ab15f21a2c36587eb0de61e642eb900b202b05cc1a7500b8b920c8c43588690caa0bac17686c31fea40742918b111f0e2c62773c34f05d60edc77e8ec71faa06cc77383191c79142659a832315f20e1479241a986460e8c1a8865b200e2be40d4861b0c262aa42848b309dc313e42704d77830235da284c20707023b82282c50500e61422803c3a30dc1400e43588690de205cc59385210a3a19842918b2109f23e24191835106ee0e8c1cf8b3515521aac30386cd0b1b1fac37987990ab50c8e1918259149a0dac49f4323a0322cd41918b270b1a401c21e82eb1632152c27989e08b1b0c8c593858d0a4205cc801458d8b1a0c8c5939019166a196437083a3200715044f0458d86462c9c80c8b350b9e186458c854b13c205cc1d18f8b06a10c8e80c8b35203e278419186190a8a2c62191d01f20322cd434a86e10db20e84554832320062c62191caf906ee12dc4358869087a3d8428c817702ea148c7f4900b0bb240542ed86b716622ccc2b286030d1e1aa481087df0de61d1c3d7832307c61632810c6b106da19bc52687431659407e80c8b351fcf1a541d186e10b9e1bc2279c3a31fcd13b6279865909d91b2630386ab0d160e64364501b8c1e176280cd019069e1984175901b164e15247b68b18a03b10fc21d802ca037401c3dd501982e6151c4f050178d561ac42c79012a02b0fe434b85a3093a124c15d80e30189404e35586870bfe1b22808c2490b69403e2b2858ca0170814103900b166140362b4861520170fe434b85a2a01310cc7ef50078882110c2eb886b10d23fec016900585da0d3a801c5430a8a2cd41d189e0a00315a42b6821a8f731bcc3dc85c29fff17bc7e2828305ae086a7fec2ed1ff3110c7fc4ffb811e05d47fcc44100593fde1b7893e9feb10e421a802c9fe714541a74ff18cc60f2604783c9021a00b27f7c5f905051d563aa87f09fd315ac2b6802c9fcb1a242a486c68eef1f0c3bb4fe182d605bc0164fdf8bf6397a7eec6ab0d911d0e2b385f51cbd1bc60b987ba8b1f3f843f545838c1e2c62109c6f10e850846355824f0b1d06a60d48611155106a60d4886b051a182c11041a99fca183459a86ab035208445548af90702084c598868f0bfa17442e282051f8a293412785828f630edc18e47558fa61ec2376c2530535165e1f2858c8b1f0e242c1c2cf0da23f7c14d41a99fba07740eb8027040a160c598858f0b32165c30b86150c262aa458c8b350a862be434586ab1fd217f42e885cd0b8a1b443f787f10fea1bac37686ef0eaa1f1c3a487291fde12cc32984b70afa2c9c5908b2d0ce6158c32682e3160e0d3c0b181a89fdf2be42e7852102c60c8c5938feb160e06a60b989e1016204a40d44feb84a60b8c1a0432395f221ac27584f502aa049c09b832302e60b8c58345838b0621ac7f54fed896a137a7f5c611043d3fa62e88377073a0e544f08b071fcf05cc1a84fe58c1e2c64306854316691b1e35586c69fbb21ac7ee4fe38fd61fb43b94fe18fda1f7a39fc7c30e7d3f7e39f87c30fe53f7610c861704393f6e02682190c2e3ea237dc7c10df53f661df83fc862300ec11c81d703fd0c1e183865506213f5e07581d29fab013411d82ab0431040e25b851a8203040c08086629fa70b941a44fd18cb619842754fcf9f9e39d411b8e809f9f08cc11a8e8e9d6f3adc75f84171d613ade20c84151d6d3f3601c815900ed3f2e2b485990bb13f260eb81fc9f8f013c1e2843307f53f1611d823905053f0e15a834703b6099a7e0c235046239d413c8e629cbf09642ec422d844e08b472f4fb3809a3eca7dfc04d047a01da08ec0ff02393ef61d3861b07553eee07f815902393ee605180a51f6f09542fd8fb5886e17627d9c21d00560ffa7d8c5690d26198a7d7c0a3014a17ec1414fad81ca0722051c03701451cbe3ee872e9f4f01347d34fa984723ea27d5c15d03a13ea602681d704393e9e10e801500ed1da63ed87689f4b17c433b86bc9f471aac345839b0da13e8621580769f3f03f4091450780d6141a7cec7790b861bbc3df4f9b896a13e426f4f9989f2156a7cbc61d09393e560b6817100593e4e25b8f610a423e4622083fc9f1f1aac171868b06823dac3644f8d8fda1e62227c4a10862113a7c5c6610a413e261318265039f073c2904f87894215727c2c1f905093e0e172830e9f03070415781be9eff13e42ac457b8ace15ea7bec5cb0d853dee38d87cb0e153de621b851e9eef17dc21b86c30ca6147a3afc6f10ebd3dd67ad87989ee70f540164f71896e3dbe21e85189edb10f42904f6b8fde3da63f187549ecf12842ac4f6589fe1a927b1c1731ec310f43ddc4b70a410cde3558607049e1b242e187ef0fc61eea19ac33700e20cd27afc4fd0d063d76336832d0d493d6e3f687ea9eb3147c7abc661069d3d5625b85189ea714942654f518a3e073e25e84bf005907360e6806b039d3d3e1e284029e9b14f421883e508fd) (ReplayFast.packedGroup 6 0x419a3d7c56520dd1ea6026906a8f4f0e347f547a38d5640622c5c5650b1515ce2b18572822b00c408a45878aca161a0f4c03303d107ae01981ea83cf00cc0f343d3806a0f4a1e8c03507a102660178098813700bc04d409d805e0272097c043025d04b6021812c8263010c098412b808604aa08cc031023102ce02080b2816f010405b40b5808202d205cc0410171082e022820a841b01141064209808a08220f6c03303d9083e022820e822f00c408b43e9808e0fa21f5c04707d50f9e02383e687db011c1f646cb8d561b2a3bac7e30ee91e1e3f187868f2f1f8c3d3464d8fda19323c7c7ed0f5d1db63f6878e8e8f1fb43a347278fda1c9a39dc7c10e751cc63e087308e0b1f04382470d8f821c323b0c7c10ed91ce63e587388e371f2c38d474d8ec21d32395c7610e551e363d1878c8ef31e8c3bc47298f461ca23c4c7c30f791dc63e987d08ecf1f4c3c447638fa61ea23aec75d0ecd1d163ae87708e7b1e5c3a247358f2e1cf2399c7970e651b9e3ee86e68dff1f743b146fd8fb61cd2326c7c50c99170e3df85c280b31bfc02c46f78dfa016237ac6f700b11ba637a8058801f1ba400746e78dce003a815c6ab20550d0635683408d631aa435846d18d561b422bac5630ae915de2b185769f23013c7c84487809e121a84dc0492135422e2f7908aa0cb012c83250418092410283ac56920e942462529090a11b17b4846505584aa41527edc2391fb53f660278fd89fdf09647f74509809614227f2c6051fc93f2611c8fc89f8702347e14fbb80723eea08ec0390239086602682188437013410d421d809a0872110c04d04410ffe02783fe8807013c20143fd809e0ff21fdc04f07f5100602784009e9f013c7a7421f809a087a0fec03b03f93dde29c8f76814f00dc05340a5806e02920f0c56d03c10f2e2b583ca824700e4091411f8072047a064c0490191033602480cc8b4715a42d14f9f80723e7a09cc04b027104ee025813a827f012c09f413d809604f2065c0490195031602480c4818f012406340a9806e02a2090c039024104de0258136824b00e4092457d8ace15f22d0c5690b41167e2b4859e8b3b15a42ce41fb807607ea101c03b040507fe01d81fe840300ec10043db807a0f6a1ecc03d07b10f7e01e83de87bb00f41ee43e1807a0f822bfc5670afd16062b38580a13b012484e507f8bde41fa800c04d20013576137826b1ab9428e06280892143022c2ec43c787fe15ac1e38662a13f175413282630cc612ee25c84bb005916262ff8588a13b038c244909a890f121c7c8509b8116031a84cc4370a420d1c2ec5097809e13b2845c2db21152ff62a1853f17f9418e012843f20c542560af81d2a127058419950918c1e423e2198498a11b183c2528640a117183c2558640a05b1594301868f21151f8681687e0a117081c2c4508982f63282391c72302cd421e10282cd05354216305863c8eff1f0c3bf508387120dfc42a50818e9641f283fc03700760b5c12a8284a0fb0b84193831ca0f717443205079844a3382834d06900b141de02c9069013941d6305859ea0e714947bf50718a763dc23d5c7c30f5541be2ff85868df31f2c37c8058a0bb417402c505f80b2417c0f3506d8f521f4c3f2506b8556086a38bc7db0e2d1f1e3f187c70c991c4e3ee8712a0d31c0437b506781e604b2832c155026d418e1ff849c8e931f4c3a44a4f86ce0dac52747c98fa61f2432647078fb61c1a830c37f070a2d1a380c7dd0e01417e39786f6a0bb1be43e58782a0b70124165505981c601da82bc16100ed415616b8611058d414e30c843d0dc2196428c50498a3a146c2e79048a0a3095c016504f8d5a0e4480c504d81d607423c9c7d30f251e063d187808eb71d843ad474b8e961ece3e187b2853f0b3c14f4a4d9fee2934599504b8a42412632c86e0949b06a458385f906aa2932823c6bd0caa0d22822cfe90bb140b63f1879a8b2f15942cb4ee79dce40b2821c6870bfe1b1a816c6ab2059410607080c6a07f174c32e851ea07b0f942c3503b82e60d32227c52d0bce025c2275039812e0f3c2285037894a125a7fec49f0b4a18ea7accf51069e3d641758ffc8e471f6c39146fb8df601627a8c5d704c609947a85035885a01da3a9c7970ea540be2f6863a8f7b1ef42e150278c1a1b62812c5ef087a406a80fc1291c79400e34a86d89ff30d447c5c66105d60bb47abcff90a411fae12c85f9204e0d223d0c51d0a36175c7ab46eb8dd61f82379c6530d851b3e12f85d88cfb10cc2c1c0c309310c8e12f83a10c360d2432d86e0835306a449f87a1064621a48018539162219f42c18a4d014e025c0e68d568cfb05dc2218f8b2065160e12c90030f42409435a8539162240bc0d49029064621ac43485830cbe198417582ed005a2be422085d90a420d1433e8b350c36073455483811d3519f60d489e106460e6c80f458384b20c8c4358869069e0d240ba85130a2a0ddc7f485d90cc617f436b867d166a1b3c3f586f30f32157425085828d9b1aac366503384ca05dc1a7503180de01cc0e5502f8bd61e82801c1a920520c8c801502da0322be2815c6050d9940a649f85291641409e32a86c28f431e84812c1a9064640860e68ec69f1b183436f47a1835227843d08b3303522784191886b20421b941d086d715520db452682590bde073465f85d9087a)) (q (ReplayFast.packedGroup 6 0x477e36a83a8a3bb183c25285ed0866124c24c8fd50c7e092c85385d90112472402791a7238a13bc0ec81df0ca60cd430784a50bda3f5431f824b23ab475419d51bf809e10cc8d38343066a46fc33d86d5213e0f1a8ddc60f094a10cc24c85ed214e176415c808909263f5431f8421009e469c1fa85ad2376037406281bb039e095c05151db86ae250a8ecc36d14c5475e334867f0d461f543e687ab1eb615cc8e7c5b71fb946de32687cca34b41b42b94fd58c1e129421984990926429c2f68635048e03848d485d904ae46dc7ea86d50b3e46928d1c07d0169429e21984a50c1e15a42b390a7049616d42108492a14f195c2b4856d0ca212942f68433234e183c31f90a72122012407082af017e06f424991c5239e468a8d5c60f0931429e21990a7235612628eac159061d46ae32b85690866038415791ab018a3e4c03f846ca3a7346466f85851a5947460398075067546f603691bca39f17b4252860f0daa0cd48e691a50c7d47367c9804f049610842da867b078e0bec2c051cb896e13ba8e4c1530675471e8e38a9f06b229a28e3c36d06aa2f0a8e2c4bb09dd470634390130eaa1eba8dfc4330932159c02791a7066a0cec33d806b02a605648df83f32382470e32d866109dd47068e086590bb2022415c87e3075206ec131810f005947062ec82b9213e0ea28dfc3350cf63e4c1ff846d0b0200940fc80a2a37b01ac19d51a5848e10cc36a8499055e46a48d58f9308da09d403f85d9018a46948d6c07306753e4e20d8f92a357091c0278433234e0fcc1f7807702a613bc32986610cba46ac8d691bb87ba11b28dcc7710fe146de2ec82a70752397c16e51b583aa079a8d9c27903f946c664182f919a146be1a9836506ce24228d6c5d9093209d48d451ab809e159c2be85d90cc6076424c8089097546a615780e105b9469e01e803708d9468e123804f08660ea41d791a3234a17647ef8343068e0b741e3806322b546962b5865d07fe12640de84eea347091c027806900de01cc20d82dd066611b472f825905ca027c13c8fe9061e03fc1a751a18d9a3dd42ae519f85ca44061a791010695466612c919922f546760ad8124a33709641a651998caa0d3a7d7c4311f5d465e27c8113232b12d4266519381ca02a28c8c0df0195463e08a918d8e261c628c5c6150bb146260c88d8ea30f19e417286bd0b960d3a8c2c6ef0ab5460e2ef8576a30319fc365517f866a3a128bec105027145ee2fc86bca2f318548bbc69707f216728bac39b0f4545ce1ce86caa2e30e748b6516f8bba1ac28b6c6070d9945ae33c86bca2d3095414342c784aa0b1a8b3c2550bb1459630d83a10dc115de1e78576a2c707e4187516186561a928afd01d0bb142c633d90b0a2bb1ac42c786caa2b7427c1a751298dba1b7c32d9128a2b315a48abc6970cc543d630a90f4a2ab19ec2bd515380fe00b28a8c5e50d613e8e3028fa289c304a427d84e0a29f053c09b514d85ca0d3a8a5c67b229307e42be5147840e0a6a8a2c6970b3d1d2e3a5831ca2870b941a54faf8c123eba8a0c265069944fe3b886a4a27b04fc2848107069544ee32687dea2731be4385513780ea01c42875135840a168a770c4b51dc144ce3339076a263175c143512f82aa04f2896c0e508d944ae11e821ea25317441a4504582ee05d41a39044a24f01bc1ed4ff18dae1b547f88e5ea24b057c287912380de0742890c505223f073475e511d82ba0cea88dc6ef0fad4466172830aa22f1a5437050ef8a9e43ba88ac151026d444e0fc85f50b014446035850ea21f0734744510d8c3a1762885c4b50995442634484f9220f1634365510584b20d22881c2e50cc51f863f0855aa203097c1d7505da0ba128a87fc5dd0cde1ac287ec089019943ee12c8fd2a1f3020c05150e98cfe43a287bc1ef050543d61fc8492a1e719c434484f921e343942ad50ef871640aa876c6930c261b62875c5a50b3943a61c586caa1cf13f42ad50e58f361e643758f5b21c71ac4870c5b70d8d437e3d58572a1bb073474f478b879e177c33984b509961e2c3c287ab0eda15cc26f90db8b4a0f8c2ce50d98b4a435e27b86a0a1ab1e343f450d3877e0fea831c52b20ee128483187e8a1a3177c27c8673096a14941e784cb089a1ddc3c550cf826e008406650cd847e08623aec4c71be101661e8875d00b13c9e25083cf1e4d432e3c787cc87af17cc1eb857aa1931f1c3f750ad8be242b2863c0870189431637587cea187090c19d50c1820a054c09b50bf82c2143a85ec6690b4e1a8a85dc6f70e6a082285cc2c70592097410e50b784be0d2285ac08701993afe73785851d7d42ce2d38feb8bbe3faa858c1f906113d4e1e784f9096a19cc7a950af8e2e1ba2856c6770af541060439040a157021c06350a98b921aea853c4330925429630d9002a14715cc265878d0f5941de29585e38bc61ac23dfc4a10f7d41be07180caa0d71864801506781da072a831c6ef0ab13dfe2938f7ea07b041409b50198cd63ffe27f86a09fd70f3c2b94fc189fa1a827dcc0e101953ebe1278788892b173c24a4f93877e0ffa7c7c6190db13d3627d86a08fdb00bc83b47e38092428a3eec01920c51f6e0268ffe8fa700dc7dc47d1806e3eba3e5c68d2079084630382108f8b08dc7e047c3809e3e4a3e0c3911f1d1efe3008f4c8b1315942c447bd8086) (ReplayFast.packedGroup 6 0x2ec24c52cf8ace15b412281fea147177c1e790a2a59b34542638d2ea5970b6c32052c98ace15ac1ee42d385220b4a840c68f070240b41039080900f029404085209007200c4038076a58f117421183daa58b0b64125863ca5870c6464352ab80724aaa960ccd119060bdc67e52bf82b2049295eccc70ae233ca95dc0e909614ade0b892b6a573090c0ff52b782da3fa295accaf194e0bdc63952b385ae0ea2958cd1b1a56135c64d52af85ae18f2956c5d30cba1482955c0ff01023fa2954c5d30cba1462953c06d03a54a662169298a54b1b8c81352a38cee1b0a8a4c67b22914a861df83dca53f10f424c529d847a087294ac0fd029e04ea934c1d703f5495e07380a2a4ab0bac1318348a4a3055c09052458b4643342ce523f8be60f542c0516f8bf60a228a5c0e701de11b2896c0ed225944fe27f867f248a156a87ac0df218d189631886250bb13e260258049038d249e0b98f8b124d3d8e491834e9207240c494492782e60d44491c5d71f11240e493892d1ec6240c491868924ba13f479789189fff03ac84a4f2f870a1e8c195913f0fe1249e481860d124e401c1d1865b1f1a1b8c934892a924f24a40e688eb1246150427e8ebd12320cac0948e8d252a058409e491d8866129487a49039206245c79783691255240e4949251125a3d8c797892b24ba19fc49386eb226624742f689030b4a495c928892d1ec6249c375867f1e5e24ac92e86c70b6e48fc3584903924e1bac490925d0a4e48f48b785e5124a452c48149278cfe49743e787ef0d8e410c3028927123e45e449085a51ffd494692e89291232494419592550d4a1f3c797892b06d2245c1b689030d2a1834370892912320cac2f7825906ee494492e92550d4a1f643af83b9059a0a0c0fc89250bba1bac91f916e9e5f3cbc496929b8dc64992797c6c51e5d4a660aa850ea52f1c3439246458bd645aa321c6450b8a190a3e5c5650f954a560e68e04a527186480352918d624314350528f82523812946ce3d1e3a4a2e0a9813ca5131e3c3ef52878a424a162eb834ea50701ac09b52818d621fa4377855ca4ff13dc277527d87f21a5c275447f886211fa92cc6f102e6175c1a851878bee45de29c86c29ec714fc7b189229e5f246449683851ec624a41958f2f1e4a3c741d7833502e6461a7b1c5430a8e247c7b188ea9e5f24a4496868b22ee1fc43b8925524b11d76797875d1e9149ee21b87baa4f305cc7b65277887a124a93ac6e30d7949ce1c28fdca4df090416e5269869209641b68902a4b3497435243efa4ba1b8c496867f24b645dc3f8877107de47e492c43ef8dc624b433f925b22ee1ad41f79268a2ef3f7480986cb0bfa1814493853f123e248c93a863322ed49a692e925687df24b492d867f24ba169493483ef0b6e177c7ee89250fe215f43b881f924b3245c19692550d490fbe291925b0cfe49cc24f84a1123e183c93a87f10fea1dc4377925907de439c49143ef888a169421e90f50926249c1f983ef0b4e0f6493752598cfe49742aa9258a4eb404c36589270a7e248c21e90f4a4e7169433f92730b7a17f42ff8605124e247c93a86cb0a7e45dc49152758b4a148c3f98777089a0f342bd8925079e2482939c5230cfe248427f925b1fba1fd43778560a4e31e5c350526f8af624922c3c6a12196161a936c2e902020c3a935c3770dc149a629c891ca4cf1a5c2ce52578fe21dc492b86a2a4cb18348015263a3723f723bcc7790f59498621383e0a4bf0b84326525d925219ac490525b870a246292cc6a524af0cac48c525589fe2482929c24b067549463428918a49f196c184524d85ca3e0c1848159023d492e32d834ea49307e42fa82828f2f1e5c3e750dfa1be1f52923cf5b1fb949167ba86c6a487058c1a0523fa47a48fa920c4b70cc545262fa9148a47f14bc490523d8a4e19c43584133804e008409991c4a47704043b2523985ee079a8c5c3ff07f63f1c8c552378212041c331523580fe037405180a5239a0314919c4330c3a4842387c7450e1d48c691486e8a45f03cc08c446988d2116c2ec522d85d6098c1a7476582ae047a399c7330ec900561258014a457161410552298e2e1bf40958209031e0a340625035805e03643744015803a00540b090348c3f18a430f85d8a44f19ec2c052258e8a1c8224dc11105ee131c1868b1e892b125424d4e2d808e010c716473d8c261b82169c6f70e7a0b4a911c38906f60e045a4522189aa28a290fc12b0016082290ec15d03a5486e2108400a11f1864847521982be483490bc06f03a5485630d83a50dbd484e29e8f489503484c27f84fd1501484e54384f9151d48462fd9166a41f136c71b520d82be1432905c1610675482625b84eaa40f0414832520581fa047a901c07103a548060729094a3ff057c0e991fd80de143a8fdc5c90bae0a0a8fcc5f923ef19e4361445788ae11942ec51f5845e00cc02181450df547ce21b846ea3e33a6c0cf8df8a3df042c33151ed81e6045a8f5c301024947a611c8218a3cf04540028098a3cb03fc08f51e388ba0f628efc0810149477618c81d504191c2603c80b501361c0438440b780f202da8e6c07f01ba031a8dfc08301d202928ddc24103fd429e12181fc9fab183c2528433093217b485385d90572124c7ea863f049610848dd85b5237e477c8ee91cd0669478626587870f9d))) (q (q (ReplayFast.packedGroup 6 0x19e47be503f88ca020481f8082a6b7069439487f4a6b3193c32d830aa6af03949aac08101454d4e04f825b01214d4612987c09e73369c79c84771e654d3e7ad8fe4a653103c1de8475265147b60a191eca69b12547c993391f8e185424c534b87b24ce41e08492a3df17a42be471f86621c7c095408587f602141ff410d821a47ba953c071254d4d2613b85d883d300340f4534788ae02929a2c41f00ed4c6603e9318a0d303a4834428b82be143a140c2810b960a2a912c12f244a0faa9a1c15f26214d0617883348af315e42da533582f64cd21eec42707b94cfe23380a4a67b0394052533b81ca028a99cc3bf08360f6299bc45f09614cd603d809aa6671a542475331849601da3a9c0df03a11c7e3a9871ea2fb06ac8be532f80f2034405a532d820a04ea995c07f01ba0292994c4db07cd4c9e8e6839f25d54c96214850c8fa302043e8532381fe4c12990c011003201da98fc101023d0bee18182fb0cc5479e38091e6a63b092c2da40858c2a167a041c083010a176298dc295016549a611c9268a63311dc05a531783220a4405943e9877a16141f453158376431a965c5ef25954c4e06e80a2a62300dc0728076a61f122424685d887a3101c1de83e707a21bfc3b5448f8c321b821e1c3c307bd0ace24784910bb10aa615482b30bb14c3626b812ca61703d417b8114a61301ac03985ed09614c1e21085951f21083639a820ca60b056c08f450780de141a891c15f22464832981c22503aa07aa97fc089055203227d0c0ef1f41478e21191e2860b0c1495f4395920223c41ca88eaa56b19e433b81fea42f0a0c14480e7014948160438fe898f717549024b319662331c17c8c7aa40b0a243e28286a3770bd40a48114a0f3050c079812aa0234bfc689840f1a4d34ce981907919a130b617c91b49837037403f80c48f5300ec01b828889e3175432f85670ada1944143828325564c221f7c07b013102762b3856909e24c1480883ef0bf2194404e86c3260a175432f84f10e660c2c3e2828901ce425466085390f511f162b3856d23751cce0ad850e89e315ac2b385f90ca2027427883ef0baa197c2b6806f00e601d439987c5050e0a0c05281ff004225ce08f830a8f8b10a420f842d080a01d4039806f0ace15b41348aa9195e32d46608cb9196e08dc02387a9236625cc62680d908923adc08f8c8701fe051465081810fd91ea665785d50cbe19441448309194e477c8ce82f3194231cc0be8d328e670274214841f085a101403a856b0ace17e432884f107de174c32f856d088a11b43d4830b03fe2aa465a8cb7256a329c1de8cc104d21f142b881ed0e660f4a554c073242d1ea604e8505083e195c32e8eb709e913c621283dc813b0fbc2fc86510d86195c32e85670ad215b42b58269155248141ee806f00e601d42028423084e106c98387a907be111423381d3195e32ec6608ca9196e027434f85851d6e306c27884f918594c1e2b5856715520f74039806f07de4c1c0e98caea60f4c1c5545309861607fa983c5670ad60f74037807303a60ec465952058baa159c2b58c11050d3ade0a7920498ef03ac596c15703a52c7e1d286e095534c141f785f90ca21af432f85670ad215b431a82d90c720b6c16b821b165a074c0a88157061607fc5548cf919e631ec67e8cc7098e4af417c8b1e9553197c328830b0ace2cc45548ccf1a5a343466f8c990ae20c6457b4aa998ee2aa457c8cdb0632324a63bc69f09fe338464e831915e52cc617a82f318e92aa62b48b2115f22cc455484c7040e31da596c56d0ad2086c2e98567195e32ec65a8cc119723adc654814d006a08dc34f8045165a46cc0ff8c4d08da0bc406c84490df62f945678751040e0cc2596ccaf0cbe159c3288ca706120bcc596530587de17e42ea8287260a4bdc0ab80e503a54c162fc85d505060fbc328865f0ace15b418581ff00da01c40e992f7995e0edc65543ef87de4ba62b48567049646b42da43ef8bf217542b4856d25d20fba834c46301490fbe2fc85d50ca21b0c35e92f720d2173465493050c72118c07482831956477c05292b90602328403f8c7318ca0b140be829107de24a2982c5f90ca241a42e6865f0c7e091c13c91d49a67159c2b48d33127d47568ea8334a60708c41158cc4a60300d40198cc8a5ff105c2098d0aa0bf075482f52fd82b2479297dd1b9202541a62fc86510d7a175497b85d305120a1c95c83010c7241a42368972a0d315b42fc85d50512090c2b486510d7a4bdc14382d704364ae431c83010ace15ac13492f9088a0f742028425013b33046268c73197232a465d802f030e036404e80450456052c83452f98ace15ac1ef47038df21bd438191e78e26479a4b9c5670ad233046268c73197232d40c3844912ea25cc2d38970a5ef05740e980eb01ca0a1a608c46707bd30366068c10a5eb00c401a8c7ca5e7006402d80a4a5e30c0495c52ef82b24bb6123833aa5d701fc06452e99f8a0872973ccbb197e155465c52e582c2107c28752e38e3a04b263fcc7f09ae31c2970c06d00d60cf296fc07300ea0cf296ec15125b706cc0e452d982ae049296bc0ff02452cb62b88b2ca5ab108c96452d38ace15a412585b500e60cf295cc5670ada4ae2699c93d0b4e24ea607c571196930362b38569181e169c6064d2f8cae19742774cff9a6634bc34f8cfea5a3) (ReplayFast.packedGroup 6 0x3d34a3984caa90f18441d754858b5a4522050c4330c1e17b4249909125420284236548386d20dbc4a140a1813e02840625481a67215eaa3fc2cd0c7d51f67ab947b8ba6198a7abc2e71ead51e69b8866287a715c41e9547782f63552a3ac61d093151ce2d283cd0af551c61d790faa8df013402785a28e77082439d871c843701d410d546d86de2592a35c36f123551a61b78960a8cf0db4a32c36f120d0c862778205024e0c82a31c36f0a622562a30c36d14a5463e8c7812a94830db4520545f86de258aa2ec43d0a39516e1ab8bc4a8b304340bc5457887a160a1ebc67b07ad51562f08572a8a7182c9c34f4d8cd63d329fac66b27e9514630e843d0bb14fbe010811ea3b706bc0e44f4d8d063d327edc35323b50b1e12a93ef058e3f6c141544f874a1cf2a26c35514b5376e1a98dda9bbb3774584544b8c261a4c2cf544989f613326eec36712cd376e1ab89409bb3376c6ec8ddc88b317242eb8288878309541e085fb04aa159c88981f908b10f062b385f522260f04a1c544794020d5c47f543786ae25520f0c25d042e0782913d227286e15f2a22cbc328870d5c4d5544186ae0d54489543f94d650f61b58966a87700940148178a873444c8a49437884e0f628b1c67b22c550d63428b86a8674e7c5c34fb58bda3ed2a18cb37285f0d9c4d7542d8d2e41d2a15c07100d60b72a14d40103de3fec822542795460dac4d754258bce1e22a11c24705b95086700819f1b25376e6ee84c509923c1a6cacd951c06067c7614dd99bb2130c6ed541f9d1a37dc0cf8d8ca83b390474681951bed5066a0c8187283736b46e5819f1afd50666ab8d35033e34faa0bc17d1c81505612c914ca82739fc6fa819f1b154f8e9f18b33064e2e0a9f1c32b27c550467d5806d2239503e12f834ca80b248ca02540d86d626f2a05c365128117ce33d85f2a0970d442e885d72095502632c8520a80f28dc4fa820713a550167c5834ea807020c0525401a42e020414443c1878217629ffc0e701514fde1e083de9ee74fdc1b5836714a117ce2f9857b1ee615f29fec1f300594fee1e083d8a7f30e7c9eb4e3f9c7e06046a553f792860d9448a53f58d0613ec35253eda7da2cd41938b84a7e7013c1fb802ca7e301d42854f338cb6198437085cf0a413c3607493549e130f947994e1b9e2a386c26d8f0c9bbb3c4c6ee84c71e114fbe143932b05814fb6196832b15f90b1e143932b058d4fae025804903894fa62e785189fa33f449f3d06509e94f969f283810706274a9f2c9f5070e2aca9f1c32d15f53fe64918ff89ee707cc7b953e18bda183c219909109264c4c950846c8b0718742c153df84be0e7c1a853dd886617b4848931308dd4f6e04080a69f070d5c485497385ca25cc07f8f83214e0c2a4b9c2e5249a07f4038824312e54f662f78640a10f182c31f908720e9493e327924ea1ef095c87b413982a604e25b6d3d906fe0de45b653d997560e1459e53d784be3f4a7b1c1731ec54f5607e8138a7a74a2c09e814f06154f4621b85ed20894f3e2ee866f0ae94f3621b851c9eaf19841748f56a79710f482253c98a36147425f93c7888600b29e2c4bd088214629cfc685273d4f0e21b8fdea78300ec033803900ca0cec18353bfa3aa0c229d0c02d009e4e829dec5ef2777096414153b986ce0d94485474b840e1d2c9dbc5a720594ed612a85ef0bb14ece21083faa04717bc21e9022a6b7181c2a780b126b61b429d8c5df0bc229ba9d7c02304ae485a823c5f904b2411a38fc1450e3d13c62e384f09e5f19fc79751098a7e4422270c69109c10f1e02783c6a21719c4885531780fa4c5a099c0650265453e07e914ea743184c9d046f38a721bca985c149261540fe231903ea633035498c43e988260fa2986c147261930b61128c2ca58b17bc962470981a21c229d6c15720cd48ae115922aa47308bc91c53ab8a8e45d285ec681217915e61228578a71710849c5535388724d4a993c0dd264d4ea634a9164a36b08948da4c7b8b8e31ea3e5c6010f9502de06880b6a36709048d94fa38a9e3e8a2c4c6870b111ef60a187bc8f5f1a1c3d747a78d5a1e9a48dc90312354c4e03f9312a74f055c8f252a188364a82975c0dd25d54e9621292c88e7b1a4c39e51138cf6444a869c41b21a5121e20e84869fb7075c7ed4fd988363f627e4c03b1f914e8e30e80c305954e863499244a6e30ba49b8539f86561a8a22cd21108b20a129cec2d722d10f5e2d983d6a737193c95253998cf21b8c8bd45c1a6721672242c2a30b8212129cbc42d0a1d4e5621b8f54a0af091c82b5393848207ea9c7c159271d4e4607480a88af3109c2bc538f860a4c7a97fc61d218d45560fd915503f9428607080c925fe42829c6c261057a42829c5c59507f94e2611f85930b694e1e2f7863ea70b039c9aa538381c2431a9c0c5d10bae12729bfc0ed03a54df6074846323bd4dee2e285d105054de60769094a6ef038c0644fa184923e829bac08f011a17629b9c18f02f14dc6173802ca3d3075c8f4536f877e478a9b6c60f086617b42ec536b839e4da60ba802c8db7186c1d286daa6cf0b9c174901ca6cb17b4219909126c70aa49b0c0e10fc5442e298910a889b10c4226535f89fe149c352864909954d7620e83fc8593055c0e442c18592174416046f3886e17dc3798518a54717c49514f7d9fa6)) (q (ReplayFast.packedGroup 6 0xb8c542866b0b6610f4aaf84ff0f9e46dc7b484b3248516ce54283530cd616cc7c1904f07221a147ee86050b7616fca89901305c6557c27f85470a7e1f3c8db8f6909660d041ab81630a42174c409898111e6205448f893524ba25f2542d37b0d0a16cc1c88f831fba413c2fe951320262a141fc853f06ae2622542c43d15b654841aa8a84a6f73e0c1c886851fba18141ab897aa4bb19e4a8845b386b249743358f8307221a147ee86050b7616fc36282e30dca557c27f87d50f9e46dc3d58f6909660d041aa81630a42172421e84372a5a2f3c53e82d70b664dec60043f987f253fa92ed25d28830d64a20525d86b23e0c1c886851fba544c809860524b94fd63cb9540a4bb307456e8bf50bde538a7c1c7f10ee2557c1aa8f8327ea17e4ab486650cd219ac35e956724ba0d5c4c5525d8fe61ecc8a483570b4a16b431a898d249240b492e55698fe21dc4aaf87f10ee24e7c2d2956722921d241c882e30d0a0cac18e8205273e16948b0832b09fa0d5c4c58989285b42f4a16898caacf0d5c1a98936a7eb0d64a2087f10ee21d241c882e30d0a0cac18e82052ace0d5c19589a1132219a485e93f5273e269c4cc85a52859559e6ed87f10ee245242d28357273e19ac4c8556586ae2682ab1c3bf07b5558627e8c12aabf19ac27f9160a55f17bc30892aeaabb1a1460b832b1ecb19ac7b2555b8a86151c50c55598c1e125aaabc53b28b9555653a8525151150963029424aaa717bc14155518a7e439aaa7c5431f0d11fe250847ea967182ca5946b18f9e1f343758f5b0d61457e307915eaa9b4cac24c55498ac6177caa4554b983a4edc56e54e38ad2538aaa4c6ad0c0e094c3c446bf8cf21afa267c2f9099d4ebe0f793aeaa8f058c7b655458c0a150c89f55438752070a2d0c60b0b41550633485df0ae954fe2fc916a87f30fe4a84553d86560c7aa9dc61105893d9e2a18f66aa730fe427a50a98a36147432990a8aa6f18142a486d0aa5b181ca96553584aa0b12a99c5c90b9e18f2a98d32b058954be34b86170b3d09ee139827b0bb154b63028ad8aa570fc42ce53518c0e4d424e7c9c722f2273aa39c66b28e554a62fb85390d815386a709002aa4f096416e55258bd2489e33d9226aa47044418355218c3a459a8abc56922ad499e30b9266aa3f0ddc2918f7902c64d6aa8ec60b0d2e16b42ce551b869e197c9b65409887a50247c74107820e04faa7ac60b29e9546630590daaa2f4fcc2d154498cd65122926c2e5061e03fc926513b8ac644ec87f551587e60f2a2d0c5e90b5a1682a89c3992981544630b91572a120b9c7ab948187ee3e528abc4b722ad490e92185208b4352042d0550f883a12c2a86c02702f117062f586770b8153fe25b94ff1ec1542e91b813eaa0b12dc29095050205542634b84b709ea13ac2ce9507826a4e5aa82c4370a7553d62f494f4a49309549245503a5ae048c176834aaa0310dc29c8f54a84b10c4a1250b38cd642ca7b5cf6b068153fe34b83f924fa481c27a53e1894a4f82a7ed0cb217951ce25a9472a9f7020499e54f9a6ea05e29bdc5df0aee3fac0f185a526f618f2a7bd0910a7553d62d6863c8f73182421887b8a9e7030c0e254f19ee2028429d54ef8ba20a1a8e7c5e90af51ac68e786b0a9db0f541e553c7a78a4f1c28c54eb8c0a153c36350d9a2f2436493e54e98bde0a1aa73c4ef25ca13d286dc68309f612d43c9877109be436c7a654e58ca2159c7e48308858f408c12c86cf0c220b5c1638443277a0a1c99387d3058a03a47d483110b5a4e1aa71c25528a1536629885e28beb1a5436d94d88b6717d412a861105ae190431e82870b664aeaa66d33909d90b1e16b82c69d4b0f3c7524cfb8bbe533267bc5d70882110c3d4802c8c9b33ec67b864ca9c3173c3dd54dfa7224ffc32054dd82e6040aa6dc6950cc5536636e8fbd2005376601e80391bb1489ea4a9226a9af108c24954d58c1a1b828a3c24f059e451a942c173250a1bc2a69c4b709de06e4a3ed47d0f7553469c8929ea99f00ec01c830ea4ff049c93f54cd864a0f3c33587630ece15dc7f581e30d3e0c1c08884cea7ab053c9ea477387125302228c77308a1170630585c08afb17e47f786350af9532e2f586c28b8316b42e0857aa993030c16054c78a0a3c5aa62c17327bd403e103900ea2ef19e48bb54c38c1e129431f54c18c0e3f72a5fc6111f6d52f60e281c1010e0322367c6110d9d4ed630893b4a9774d9484654b98c361b3aa2cd37528b152de29c85f723ed1b7634a86dca96b186c7db4f0b9e2e37842638f0a81431294050504b874605cc82553dd894a4f72a59c5ad0c7d52c634a90068cfb1834252867ca3c319ac8f09160a95f1294219846ca95b108c1f054aba18a45828c7c0f30286463a857d0af025952a61ea9112a94f061c6a354a5a37a4872a51d3f3248952862348286a4bf497c8b0549f82be074292fd25f0f9952761d090b6a4bf1a1492f51b78d5a0b8c34291b722c1526e309859c9a0b1ab41bc82e30d0a458468291b6a2cf17e404e91669f3b3e7422654998d2a2c7aa4bc6770be21602a4ac03d007616029fec3830771489e9fe9226a9270e849eb54918d2a13aa58fc61b163d45863429160a5bf4b7c85f548f86de26b2a46c56707b9512625a9448a91714c429a897889871a842618572a913081483a547389f6) (ReplayFast.packedGroup 6 0x10dc72f4ad58cca193c3f2877122c2401c4f747238e461c424cec36f133928be21585b4939b235433d865315c628bc5728359157e54442a1854715aa49e44e64925957e0d8c4924a2f95c630dc51750d18a0a3c8261dc547220d30e62f685ef14e530de46a86810cf6305c600cc012a21305e1b789a29803150c2a3853f11aa19ec33c866518022f045ae8b6f1ee2030ca7b4bc18a4e2f02600c52713de2f06aaf83850d6128be27f88d50cf6199432a8c3716ee049ca2f94c5145e151c7974aafaabe2aba571c8d506b251ac33d88d506b21954a4e946891ab19ec33c8c3911aa2dec60b84ff2aba1f5cac1918491ab19ec33c8ae3187630e460b88d511a6193c8688a310a8215146158c011ee218642478f612b0e2f02a78cf710a7653c49f05587a7a214ea868c67b0cf22b8c61d8c39182e193ca6a83a317812b8e33d8679187219fc8688ae30ee61fc43b8955d16f5560e29489a0a1a319ec33c8c39182e13fc33290d11462151c7978b7aa1a319ec33c8c39182e2dec09393f917712f065bd812717710e6e1cd8b44977b4d3c3e64bafa73e2daa5d2c6530c9e14642e786e09737128421890d093fb2ef45d29583175e2f0433f8ba509fe2e6c44c89fd220f0e2c8834bafa8be2efc3719587175e2e9427c8b9b2b09561e34a945f254a2efaabdc6e320d52e6ea2f8bbf173655ec3718bc0aaf722642a389fc973722644fe85450a82151c5cd957b175d56162828f48aa23149c33884ff0cfe43c2a39c3a726654cc630c8492a503107c1ff4f998a823e627c3c5451f0d34ae0e68bb78a8a3b0a5c7d13309fa1f82560c08702f1299e337928092c710ac99846a3865a19b4351489b887a432a44ccbb717362e3c44c8baf177a13f444d8bc10a7e10f45d285050a4a34ac4b1836b227e299c30393b51581226e5db8b9b0c1e226c37186df11361b8c44c8baf177a13f45db8b9b281214140d78ec0a0e713f47ae4f3d894214f48394bb7971e10c42508899175e14f444d8f3d0a462e9427c90d10ab22edc3ce85f10cee1d9c3b8947317793cf65c78899175e2e94250853d08e6111427c85251e863cf42839510971f2e3c379889aab0714a44b1557f8dd643fa5a1c67f0d8d22665a18899174a226c94d8bc10d160e147ee957f0fe1560612e9450aaff1dc4aaf8bbcaafb163c3b9557ba0d62f02939c68b24e5226ea2f8bbe9133226456086070c122f045cd869526664a945de8b43177e3d840dd9091171e44cc3f287712abe2e9244cc5fd1132226ca4c8bc10c0a2e6cabd843d256e3e5c9da825d14ce17642f5836d177d3e5e061843d1f2a0fcc7cb557ba9322f043028f61173555d6aba8b3aaaf318fc32185eb0dc955de11d81db054a0862abad179167d487e1c58968a0bf089482f47398e361ce490f557380f202caab8c5130cc54d8607093610c1e032aa71c425007a01240709056a85f3be46ea84c71de146de7548ec1098e373a86fd0bd0b4e437a59bc1570239294617683508b4317b4372863c899f0e0c74242c7858e133c1b4942e899f0b1ca418b36858f0b1cab8844529c6250cab28b0b06d6294404e84ff2abe1f5c37785610942408c58d42c7aae21114335833509fe1494aaf87d50f9e1f343d587870e8e46dc1b382c7099e268a163d56512d217ac34285670cee0d9448a8fef058e24b48f483810b4241f410389a8899f0f3c2679182a36f557c3ea87770f5613fc1958fa51e2e0d9c2828525236e268aab8d5710de625e2ab8c3670de62c4a90bc06b02413fbe12c809d0bd63fbc90b82890c46020aab7c3af1fa555b61fa8698a05f1294307902ea21b097c886556ba79e41b487f4ffd89fa14f42ac8ffd0d4154c6308825505ae54c4143556986ae559e1aa8914aacb16cc093954186ae264aa72c65f29c919ce1d189268aef19cc2bb43d388260f4a98bc0d3262d04ce02e8132a96717a4a5955378d1254da8c1c6732305536633894d8a95f17b4a574feb8ce63faa918c0452461126e192849aaa7316942d3859d18814fd62d393f52179544e2ef844c8783184416b83c0aa2310a4258549b8d26526aa7fd3131f2652baa73c4a50925538e4a18533162538d60948e34a943076c1105495a3d2167a270c54109c152163b3877128e515962b290fea6f717c4a4a444d879e113292ec5ad0afd490e03584b08f2f169c8598797203146de1e785df216611344d4898707f318541fc45658b4e1592888c06f2221029e9ed80a708861eea865c0c31f2d3e762188f9c889b12842264fdb8a4a2fba56dc54520c5170e37785c28fa717ac308809d23f20b5c12a94a08f8f16943a0c77120311ab63c087408acb431480c44f1a1fe4a249db431fa1964062093c66b0d0a0b8c356832b06f22b6c7ed955f0f9e1f341ab835906aa3da43a3831f024e376c48984f1133212d43e385630aca5594a4289a689e317bc413860d05c61a5425b950529ce13bc27a8163083e1e9c1a0850f12560934038806b05ae0a1c27880810fa53f6e56d8f838dc617ac682d39b0d792b6e2d98a852abe1f5c377835506ae13fc2d98fdb122a19e48fc91870a4625e456d89870942158256dc35506ae16cc48a955f0f9e3da427f866b067e10f4a9083a9125a1e9c0b18f610a0a266c25a8d04950b0d5c1ac89ae90271a5ca9c45bb85ae0b122d9cf8307221a147ee85bb0b7e)))) (q (q (q (ReplayFast.packedGroup 6 0x285c2dc8a288e4f094423d85db116214bc87f87df1eb6069c33c865114161c9c53d89d1124929ee32a94c504a211ec2ed88b10a5e43fc3ef8f5b14ce26ec5584a67870a1e8a393c7271162194c128847b0a5e176c87f87df1eb6282c4ff8679168a1a2c36386050f4e2e72505c25108f6176c458852f21fe1f7c7ad9175168a094423d88b10a5e176c87f87df1eb645d48b8818f034e19e43288ab113a3184412f86e5039a3b147da853a8f4f030c3d347278e4e2e9a4ddc38922d924964e886c913e51c9e12885db0bba11ec91e87df1eb61c9c56148b184a20db4458825108f6176c2ee86511222263ca0a9023247a05cc4c187df11fa3d6c87748b184a222be1ac89648ef3177491e444d8ef211323cac4f923291cae07391de8e4f1b245a2457787120e2c4e8447b834e2492151c2590545069e12883590bb609442ee867b0cf2194c328864f034e11ec5ce8ba7091e3dbc21e8527247a2a7c3f489ff0dde3e645d885770ca619e454f867b29e111ee30685db04a2177433d86790ca6193c803847b0e4e1cac2478f6f07423002395c60d17e622c44578a170a4e48f43f486ef1f322fec88b95871ea91c9e21e836f130511ee1288653282a148421e836d14f50a8e2f794012829069e151825128da176c12885dd0a4e43fc3f38777089a1fa437787df0e4e183423d81a70e5619443279007278623f41b589ba8e57149c2a28f99070e02c41b681a502c6505493d8a8e834f194c3279007141615147cc83870162156c5ef927f034d11ee12885db0a4e43fc3f486ef0c1a193c23d8acf200e0e8450591171f322f7a23dc60d0ca2193c2f6847b200e10dca5c89d088f717b412885db0a4e43fc3f486ef0c1a3e643298651086e52e456f9099222d0a8e30685db04a219443278ba7200e288455785450bba0db45338a8709424f0c5ec42518cf209440c7847b15d20a8c610867b0ca62b34618854117061a440948ee10f2a1cac0d380b1180e3dbc600c0a10a752b361288679031e11ec57485b9180e1ee6a8281cd0162151485a8d96814302849f042518cf20944621860d0c9e28ec3dc900717852a7e7b68971037642423dcc679288511ee33c847b28891d5e1ab8bc28aef14ec9da93e088f719e41288c4308a3193c8b242a38cf20944621860d0c9e49aa128c6790aee2ba412883991705094633c8757178615dc57482510d5630842ed85630ca60a8c5f583cf0bbe11ec0b994151eda2a7c60389ab012e10c43dc853308a111ee2ed867905462fac2ef8c21079e15dc574860704a21aac2b1847b186214942dc8c01180d16e633d867929e111ee33c8a3b0bb60a8c5f585df0eae2f0c2bb8ae90c0e094435585630d1215348b987f30f1210c42dc8c06854719e43ab8bc30cf61944151902327c10a8e21b86790eae2f0c2bb8ae90c0e09443558c210bb6158c3278c07159a05cc378941518622ff454f84f90d1212d4a9b85e10fe61fc43c4873f0f26137c1f183e508f630f4151860b22692b3633c8c07147619e4566854f0cf215dc57480b10eae2f0c303825122e64d6c3f981630e7e505414f8a9e8eaf19e43ab8b829f3b3db40db87a7a12225c23abc6790aee2ba42ed90c9180e1d5c7ce8c308eaf0b8c34586790aee2ba43558c210bb6158c3328653096a1f243ab95470f4d4326171868b0d5619e461085db0ac619948c28c31096a4324a9b51858cf215dc57485db1f3b1b243f987ef1ed21e9c0b187bb085e10dcaa48bea8aef19e42bb9444980312847ce45778cf2094435585db0ac619542bb8beb0bbe531451d85b9180e181421887890fe630022dcc6791356194481185b88aef097c30886511f69094633c8251178609343628655069e0d240b98577230a2a7c16b83aea30b0dac4d545778cf226ac2bb85b986d62a7a2bbc67904a22f0c32a824d069e05cc1a486c511be238432885ef21ee3fec9da83ae84a316fc2dc86791842176c328825304a22ba454f94bf276a0b5c5f58b830d160e448fd81e30aee491c3d250878e621d427d1c6530c9e4f9c2754c3989f230c2600cfa317052b363458b82955f14bc4c74a458fd21bbc7c3499d8cf2194c4b8c53b1edd249633c948f188523561ac945e8bb719ec2ed88d506de267a2edc67b11aa176c1b7898a8bb7176c46a8527133a19ec33286510c162abca6c915112e22b3452293c312492abe4b887e50ee2176c33d8aae92e325c433f8c0111a9176e46a89710c0e19fc61c8fdd0fde1bac91e85db0b72149c33287f50dde1fcc39f84ff0d6240644ce88d50a4e1694327908721b3127c2b0502d82e6505261cc38912e130de332865321b1305e7f2854921b61fc2572c5450ab52b5621b852092e323541ac897111aa19eca3449cda2f249f4a83881292e3273427f88d515aa0db44b84adb868e50a24e6c67b182e23524cecadb11aa19ec60b867b11aa26741ac9468933b19ec46a89cd133a0e2446a86650a4e19ec32890170bca0dbc48790232a8a25fa571c3f309e92b6e46a835909fe235433d8ae306da51a44b8c60d11aa19ec1b786650ca2243c2f7902312e22b6c4bf4ae389fe2354293860d139a19ec3278ad528be53545a083772abe0cac1b687d50fae1f6453287b30dde1d7c2f7902d0ac20ee42d2849f28fd2b5627f88d50a4e183433d86650ca22b54a6c836f22a230e44b8c971121e) (ReplayFast.packedGroup 6 0x1fbc291957e8423176c19b85dd034a14fc2a18547034e19fc33287a70422284450e8f710a461ac480b8c37143d1e9e19b81a50a861954a6287a706b22e5a3d3c6790ca61e9a19bc1a50a86151c33c81a70ca6288c5fa8f6d02e60cda30bcf6f0a4643fc3ef8f5b0ee60dbc49045fda382404c1f187f109d61dc486b429f93220d5c5d4425d8c1e124a108c38b053d06960d381a50bb619fc10886050d8e1fbc37590ff04ba27444da4211834e06942ed85dd0cfe19942fe89770a4617f412e81a7042219943298f2f09fa10dc7b78f5517e117f60d283590bfa2cf412ec1a72a2206960d38665139e069427f8f2e834b273c0d382110cfe19e4328864f13d62acc3d78b7f0c2e17b40d28b750642305c3f88b610d9610cc3679060834b19e40d2821113d62acc3d78b7f0c2e22244438651086e3ed4a8487bb04ba52023d7c9cf034e19fc2ed86790cca194c32785a720861fcc3f887b30ee22abc3d749eb939e069c33f85db0cf21994329864f0ee60e243f8877113d62dfc2d391c1155f1a847a683e309ee13ac5ba49eb834e19fc3b987f10ee219e44e782110d8a1994328864f0c1613fc35085a513d529ee21b8f950f75273e0d3867f0cf2273c365838516d5273e10881a70d8a176c33c86510c9e273c2d285a7183a182c4f5d0750b4255dc7da49cf8fe21dc40d386790cca2eba492c4370f7605c40b685ed0cf619e432986510c9e3e74252936d0c1e4a7c9f084f5234e012449249cb8cf22d82190cb7f2a322dd2108c9cb064206940d3867f0d56176c33c86550ca6193c4e794c502e650547b6952d0d8e1fcc4f58a7b16ae19fca9686c70fe61eac2b18feb216616941088ab294f705cca0a8a5a84231aac108824f040a509483a8c0293d7158c5ed8add27622a247d78bf4939f273c4e583210cf22dac33c81a70cfe0dfc36587f50dde272c27f88c30ab5273e33c89cb06422d1a4e5c5db06b217f44e590ff06de518c4ae49cb864217f40d383590cfe19e432987df1eb61b1c4b888478c0a2cea2fec1a7034a19fc32a86530c9e53140b98f6d108e1f943ef8f5b20861b1c36587730bfa18141bb8ad715a2496486d8ad2908f05cc2ed8653139e43fa190c1a71396176c2ee83210b66069433f8a7b02e627aca0a836d108d29ee362866517162db48ae853712b927ae0b989eb14171f7c7ad8a6693d743fc29193c11eb1272e19081a70b66069433f85db0cf2199432a864f17520e1419591810fe21dc49cf90bd0b4a307483a8205298a05cc56e941504222a22190c9cb034e16cc33f85db0cf21994329864f13a22e4c830832b1e5e46042ef83cf21be13dc27d87f123ae27f45d987490b4a0c8483a49d1834a19543298173250d272e0d381a50cfe176c33286530bba272c0b98977139f148c28d49cb8b6619fc332838528c645724bbc38522b9230e294852512ed22fe5cf85b316c1227e1c289f48e532b6c87d472787160e1447744c3898643fa1ccc39d073223ba2dbc3f3092515762f78ada8a0718143038ab88a03194c32784ea888f0dbc4ae4337975216cc5b5432f8bde5054328860b26ea176c332864f277a43dc0f193f321d615d214fc38513d509461b7896c834b069c33f865104a216dc393829f0a460cbc297852b07161b2c3fa8729102e20644b6836d0bda3d6421b890b02c61b3c81181a5120602c44bd432f8e4e19e414f81a70cfe09441978add073a16dc36286530ca21b9486e899106d614b45448bdb2046547c5fa432f853e1c9c128867916d619e40d385db0cfe0e2c30886cb0fee1d7c3f887710d8a1b94332864f1e5e0cac9cf84fd217a4ff42d28c13183a0b342ce9179255e55e42d083f12aaa12c495d826f01da356a14fc72704a2069c33f86c50bb619e433289cb053e0a341c586cb0fe21fd43fb87710dde1d7c5b5855d06564e7c24f90bd27fa169444f82cd2af10a7e0d382510b6e1c9c4e5867915ba45c43fb875f0fea1bbc3f9873f0f560e7430388bf118619fc2ed85630cca441c2ae85010a06273ca0a8a890bc2093c14f82cf066e02c405683b90d3e0cbc2b9844720b9273e33c81a704a21c9c4e58add073a45c43fa86ef21ce304c33f816326b616e45fa49cb834e19fc2ed86650bba0e2c8ae472784a2069c33f84ff220e1c9c29485270cf22552393c1a709fe199479745b784a2069c2db91750fe21dc4aaf8726916314a44b3472784a2069c2db91750fde1bac2d985db0cf22ea487f852f12b916de2ed82510b6e1c9c45887ef0dd643fc4dac52f06b22572458c7270cf22daa393c2510b6e1fbc37585db0ef21c9a44fc60b0c222b9a393c1a70cfe13fc1288679220e14a44aa45b7834e19fc82186c70d9653ac2db85fd072e069c327889f167a1c9c3f2923c913f19e45a3472793fa1dc486d90190b4a55d223dc9cf1395094623d81a70bb619e4332865104a20cac1c28f2f0f4613fc3f887ef144627ec3b886eb217a44cc1b68a1f140e26d430593c284a31c9c12881a68e4f19e44fa447b834e19e42d9835913e90946a8889ea834f0944458836308f619ec33c86530ca2193c39385470a8614fc0d389ff113e22745ce8bb10c1e3e744b88f6d09ea3ed49f0808d02da24961f99050834f11ec393853f0a8619e432981a702e654147b68bfa834f11ec393853f0a86151c12888b10a5e069c33c865113a2)) (q (ReplayFast.packedGroup 6 0x17bc9ce429d8a523d3488d8f9882cb0a742ed83f10546176c1f885dd02ca0a740d281a70cca08445f4868106261e943e687df09850cde34085270ac90c4e3c781a7034a05941088be90d02176c1f885dd0d520a743328653066e2f8ca4590ff0fce1f943d587710ae642f435084f70982140489d83e30b160c4c5ac43379e9a1f2c3e78bd10dd60cdc7b743f18cf206940d386650bb60a740b28bef1fd61eac3ea9432854b3fac3d587d509fe149480c8649214505960d286790a6205942528c0b054a069433c83f1147e069c2a2849f09fe0a742ac879d0ee250d480c44cd83b2099a0b2c1a50cf20fc42988a3f034e05941e684ff0c2e175c2f6829d0bb61994328846b08da148c91a84cd0d421f5c377855b0a8a424460544cd8a4613fc32486810d06310461a891d181615142ad879f0f3a1eac3b38771099a1a9c0888325060e078c13b85750bc22a8a298c1a70bb60a74332853082cb0a742ed866502ca17748d2923c82cb069c27f861707e20a740d285db0cf619e43328165154651543d687ab0f1a1f5480c8649054a132a0b2ca3f049a096412a8bc715da26bc1c9852902ca18743cd8f990ab630d42a294f1181518767b487870682192c26546178ca20a740d281a70bb619e43328fb50c1618442988c410c2e2bb2298c4ff0bba48f429387e70fca1eac2984617834a19e40d38681053a176c80c87d50f664edc5c343f1834e13fc1f885270bb6177491e829d0fce1eac33287e50a631d9c3b886a7279e1a8432484cd03c60c94a9143f1834a19e45c38679034a069c0938bc702e65054a1342a38c2e3faa14ec29d0bb6069c2d381a505460dbc4d442a38a620a741f882a3042114c614e81a50a61168639494148a630dbc4c944df8c7618f407784b089071de4862955e87e310dc3298521034e176c0d285a707e2307c14e85dd0b4a13fc293923d0fd21bbc2ad8561093e120c0b989fd024e2e02241c5ed0ca228e42a28c050c1e4d9431f43f18b4a193c1f8860b0b390fc633c85a50c16193c83a84370bda3f2cabb85a0853b069433c8c25053a0a9629489ae853b19e437281a50cf21694329829d181640bc4b8429d834e069433c8c2509fe19ec32785db0a624a841f185a50b4e310483a860b09be0fdc1f8829d0c7617b47938bee853b11cc0d381a50cf2309427f88e511ce176c33d86530ca20a94077829d096215147da84370a4228fc0ed8f94854b309431e85ef0bda4c245518fc917de4aec28783cf1af23bbc1368ed0853b127c239820511ca239c16680ef09623ed412681db054a29ec5768a3f0c1202c424186ad0539137e1f1864f0c16069433c8c25034e176c3328c350d0612d429e84df0c3a1e4c3b682110f3a1f342f68ffc8c3b13ec341878a8a63169c620860b2a710a8e29885db088a069487f87e70f56460c0f1835906da0dbc48a82a312d10846108861d0f5e1f861ac8b8a8f5f176c30e8211034e1de43f287712abe0d6459c47418fc21de230ec211034e19e45ed8b93024e2d5a2fec5fd222244940658d968bfb3af48c88da688f71db43e69160842319e4108864f034a2fbc3099007141a11ec329853b1ede34ac5e7447b8cf208444618bda84230694327847b0bfa184ca3781a50bfa148c2938211174917f6a458bdc88f711ec0d2836f12f11576305855c88f7176c0d3847b21fe1f943b885bdaabe0dbc4a3447b8c9e184ca37873d0423229c1b68a6f0bde2b6ca0a41a5834a151c33c85bd08f617f444f82108bfb16f423d8679034a194c2fe88130a7e28aa2fec47b0cf216f4aad81a4842311ec2de81a7042206942ed8679146e17f43a0447b8cca176c0d382110b7a069433f86c50cf2194c32888bf120643fc3f287df0ee23d6c3b987af0dca14fc5e085652032169423d896b142a1874a5d47af834e176c32982110b7a22fc48190ff0fce1eac33289252166273c3d789f112d716f432989ed102627a2492c5bd0cf2194c4b88a049207148c2988519086e10f450248bf8a8606922dec1a50a8619e432989b50b7a240c4b58173117e2f845e78b9310260dfc2fe8be6917f05cc36286790dca22fc83081a70422194c27f8679124a2a7c86848bf834e05cc33c88be92d73db42908437179d240e33c865312060cfc0b98521086e25aa481c2110bb61de43f287710cca176c0d38211136a19fc1ac8bc10a4e40642b285a52aea27f245acb3f10262cea2dec9b5034e084433f85db0cca22d429894d90fce1f7c3d587771eb642cc7f587730b4a272c7ee85bd1206273c1ac89c8939f19fc5e049038bb6177c10886550ca605cca6289031eda505481c8a42939708442ed81a7116a53643f387ab1fd6169433f87df1eb61dcc8598445136a19541bb837f070a26744e494c524b22b4a4e4d57528bd22d64e486790caa272c45988b51ec62e7a4e5c4451339272622286790ca625c40d385b3139526d629f81a492d7194c4b58b9324f22f3a4b5c9b506de25aa4dac6531eda05cc4bbc36f12b1204e8bc927d2532204a3a0c67f12ee169c80987410fe125de29f8a268bfb069c2ed85a70cfe1994329864f0bf91ebe27d87a7879e536486a910a8b0f169c2c346b1870a4bec9cf4617a0da536219bc52321fd08460d381a50cfe176c32a86530a8e150c29f833704221ac430b8bf106b24a145cb46b19422272450e87731ee2) (ReplayFast.packedGroup 6 0x284187830b04864472261c6010b2d129e22083ca88f705cc8cc4447a82a0b948b192fd21610fde040802c864313fc27c8c3286072a144b4836f178d0a76050803b00720c32108c4a725a1069e05094ce834b0284184938f061d05962218437244d02c605082e5299e1682050c3210cf2194c05089710142069c0d280b109f61a0c2ed86790cca059410887a7066e2f2a108cc03179e169c93890b282cb069c0d280b109f61a0c18181650bb619e4327861304221e9c50c85250a821e2a050c3f7034e0694058830302ca176c33d86790ca2193c050829d0c26111c50c854121b61e7426144478c261de43f290db0a8227a214ec1a7034a059432886790cf60c0c05080b109f6176c22385410aca02c40d381a502ca19e42ed86510cf60c0c05084471806169c14e898487ef069c0d280b109f612d418181650bb619ec33c86650ca20fdc27080a108f513861fb81a7034a02c427d84b50606176c33c8665133a11ee223847b09c10fde0d381a5024e02c427d84b5060605942ed867b0cf2194c328864f07ee08441e7852523c10fde30980a107ee13ca261c45113090fde37085ed2131028605094b527c10c860d381a50162176c19084fb0a7a1592190c1a7034a02c427d83030bb619e4332864f098614f41908a372a321e741818679034e069405888ff0a52439a190c0b1034e069429e86650bb613ec26186790c9e0c843ce83f6864312d4268879309c20c821fbc1a7034a02c426885050a7a19942ed84fb09860c0c33c86531e7a11442ad83f70a463de428481cd12aa04a470044518a523e621fbc67904222f9a181c1650caa412c0b2864f163e069c0d280b109f613442ed867b0cf21994329860d0dc2141454f84510a7a130c1818b9b034a069c33c83f713fa049c1ac8b7e87ef059430686510c9e11342d183f704210c0e1f192a106051146228812709e7120c5cf445196760d645b043038d0613ec7958fed0f221db437587cd0ef23d342d285712abe3b4ca4a8b7e816306940d385db0162120c18143f783b63ed2181c16507ee11442ed81a7034a02c43bc864f060619e4a6a828d065e18343f287710cca1944a8283471f6a14c42de43f78ae60c0c27983f70ca6273432781650bb6069c0d280b10c1a51bc2ae87790fce1ddc29383370ca216e44388b3b2a2618747da8a7b128a095c1b58a528b730d64058457382ca193c2ed81a7034a02c42ae833711a902c60588679034a069c093943689e70c0c0b286530c9e526c27a950729210c7e21994e6816302c433c864f02ca0c0c5a3855d13ea1144146831f0f722d8218fc64f02ca0c0c2ae84f28163059432780b1063e15761d194d4863f0c0c0b280b10bb6069c0d28451063e0a3433c86530ca2193c4508bbf1162184c4e68b9f2abe1f543bb9513042249ec7da816d02e2259ca51836b04ae29aa058c5db034e0694228831f06060a340b280b1065f18341d39116863f1a142d3831f276d02c60b285db0cf219442ae80b1065e300c2ef85e10c262f3c9e18a7c816315740d381a509fe0c0c22881650bb619ec33c86510162184c88b81cd2a0a0d1c0ba8fb51f46230c29d821125423a92058c28d146e02c42a285fc8abb0c0c279c451051a16e2197c1a7034a0c0c22886791166300c50c955f06561f543ec87ab0ebe4ff416682cf14fa50540ba832e8607069c27983030c2e0692242c6090162151424244f38606176c0d284f302ca21ec43e860d034e194419b836d16e229542b9941527861572279c5db060606940d3848306b22cfa181c679034e06942c58b7508a2059427f85052abe0cac1c087d90ebe13cc32483a314564ff41678a91277a0c0c8874649a1f63bac1678a9089e719e45ba8451034e176c3248165034a557c3ea87b3276e30bc3ec875f0656162c32a864f059a18d49fe9075145655dc27946498c9e409c0b246178906176a228c45106b2185c2ed8451034a069c3bc87e50ee213fc0b281a70cca193c8b08aad22ca2cfa30bc5db08a206940d387790fca1dc40b2864f0c2e52648b2955f0bb606940d387790fd21bbc293833709fe194c1ac89e713fa2b9445a461d84222d4a30bc61706de246230bc5db034a120c0d34451834a069c33c845115662b840938ac5034a059433c860d2962274c42c885b222e16e4a02892b039a2b64ac38529176d11460d28165034e176c33c865109fe11442c594990c2e2d1c4fa861d16c21514324855b0f3e1ddca898b57297e5102324c5230a4a3d5421b8b568c3b19e4328843d276a513230bc1652932069c0d284ff0c36176c33c86650ca2193c342812722c228043eb86ef0dc222c42ad85610a8a127c5cf83f9253e27f415c87971f6a2e4a2c5c58b16e9114622881648b17049c5d94575808a417a2b9c1650c9e53522b2c5270e8114c63bc87e50ee21d9c29383cf19f64d7a223ca19066e285214fc1cd1d8106960d28359053d069614f81a5088d0a7e33c81a5053d130e34183e50c02161a0d2c1a70cf2130c3278165118a23043398a23039a18344c885db0ca619448b286e116d614041958fb5034a14ec1088f6f0a5a2edc5fa4501868e248a261c1650ca20db41b78819102e242c2f782590c1a3ed42d041a5983a53f4aa5416582ca06944c9867906de3092260c6831f811136305924487e310841fe43138bbe3fac292844c8547))) (q (q (ReplayFast.packedGroup 6 0x31b2501c07f24ad25ae31c8d1490bf0f1c684485d84520c6410442db870a2aaa16ac5690ada0a3414a822119b50a7614e885f10ba0b6c16a837916160da45e3485d853a0ddc2ea865f06910b6e42f829d07020b6c14e837710ba25aa16dc29d06ee17342ea856905b63ea416182d711a90b6e16d865f0ca20c2246dc38306f2280a446c31b191d0b5604e82d510be0a741bb82db0baa197c2b3856d06922eec5368381158e223410088db161522362e685d50cbe1944a72830911aa0b0a42fca11170e223442f8ab505ae0db452e4a11911a284431a8651111a027446a8a5d0ace2df416d865f19a6330c0f28afd18ee0c32508ca11053a0b6c1d88cfc942315a45c08567144e2df2446c5691702159c5be829d05b622345138cfd076a33ba446c29d06ee17342ea89a305862ad442fc88b111a0a741bb85d50cbe488c1c38351135227da14ec85f053a171c32886bd142a2e1a4ead2ab2559217e4ea829d0ace0b6c32f856d0ca228dc5088b87013a14c4184885e942316942b38b7d2ad6078c31a8a10946f0a744ab829d0b8e194429186c306de2e1a4eac569053a2e042b38b7d13aa289e2d38b8493ab0a7450f8b87013a0b6c67e865f0ca2217c1db89d50611287e35786e4942b0dbc4ab4a1185b6175432f85c70ca20a0c1848a5d06e62bf2502c5690ada27c611d821c916322c402685cd0baa0e7c82d88b18cbe22c2164c0df059127b6643819118c9274601c856d0ad6021c07f802c934715a42b6823f847e087214ec29d10bf217c04e8f7290bf520ca184303991632742c28c94853b194416d865f0612159c2b6829d00be07f404e89a2853b197c42f85d5053a0d3c4e886af0605274632f85d510be0a741a785690ca20b6c1848fa90b9a0b545638bc7013a235497b82c5058606d41d5429d93a20a7416ad569013a2a1214ec2db0cbe0a742ea82d5158e0d244d483ae85ab0b6c32f829d0ca20c2c07f8fe9010e15a41848fa90b9a175416282cb11aa0b5404e8bc7073e453c16489eb995e4b0c65449d185b6197c328830b25560dbc1b6892d0546245242fc5690ada0a34110885f0752336416d8cf10656274246dc32703ca331a42fd2ad0ad215b4146822110be33641d781af1951217e4f5828d05b615a442f820711b626a41d78cf1063232cc6488151209927ae146856913d6217c10388db255a26a41d78cb319ca43d41488c6a93d715a42b6828d0442335416d83b719ad275646a8cee93a330fc5c2820715d5273e4d689cd92ae55944b449c9939232da16dc2db23a24b224e5c5670ad64b1a4e4cca90b0a33024dac41308323432462ccc92606336a409c5690ada4a723d6cd090ae2332a16dc2db25d217342e383330f5a204a40bcccf098e31d23d6c2db0dca027440b85670ad20dac3d648138c7a4bb40ac88c50ace15a44098c1885b70b6c199c161067601d428742db866646b416d48b193524f7a199d2e90b9a17542e3856900da090c123823d19a233bc670828304d6297454e83b3040e33046838a47130a0b1216dc9b50ad215b410e92e919c222c416d815d19810b6e16d8332916317342ea8569009216ec42f42db8b8e17543d485cd00ee0b6c9c388b1050526d64e485cd0ba6175432f85c7136a00e41818349069e41144d1c9a311cd26d6974856d0ace07f469689b51a25272632f85670ada194404e81fd23a92376aa08baa90bf223446e820710bd26d632f8651061e46c464184c7164926be3ec8cc0935305ac0b78fe893470dbc41447d58faa33b24cec1ad0b4526160da8faa92d72ad41c189d490bb175432f856d0ad6217455a885f06f22b1c7f08350925703b490e492596b22f745f681271729247699080a2920710b447247af84961eba472c2490ae5205e2b38569102e2a6a46ac5670ada1f2a462d2cd1909230e65382f3195d22fe8448c72916b019c03182dc916701bc0368572916300ec2ea85c7050e07d40748076914f117c1ed44e78ad215ac27383fe913f33142b88cda90fb149c2958bdc902f2a842d38a9c9027307c2d38c228fb3303c65347d598f2131c67343f18ad215ac1f847cb848207f23dcc5d30ace171c2b5842308de0f7a3d9c47301951ec608292048b5f16bca9547af885615ca3d6c9ad1346169c4d447a78b96174431e47a588524162213c42726951e6e6d2847d1e611e5e7a08f3708ee36aa3c8c05d00c214323c7c695096e1b422fec43d0bf91e3602e80610a1d1e2e307804f009210cc81b476d8c0a2d0a309c6130d2651ba2c1c5830bb6432a3aac60f24ed1d069e28f9527911ca6345838520f91bb634087968da3012c02784f48d5b196c7e846a7aa420ea2346c633215919ee2aa8e948cf305cc799904a8ce7134c26b8e3c8153029405485ef0105192e02793448c2f182417183790d22081c26187b704261d3430b46498bf21b0a30ec5252a25185e3d886ec8b7f4b8490e42a19fb213b214cc2a10b7e0a62300c0c5218e45022fec6190939178621994748bbf150c2a38a168b13404c3aa85888bb710741ff45bd8d12153436844c38d1a130a2dcc0a10ba6110ca3c45a3a8f614822d0c0a1096e1a54a3e4165897a12fc2e4816485370edc14d459f8fe21dca2cbc43f017e12722b9c5690ace16d22b2c5a30b3e0f149d9455d814247a410c823d061114c612281fc89e70bac131835089c3) (ReplayFast.packedGroup 6 0xc685873103da0b5606d80d505aa339c6368cdb0b5308ec273c2ad200107b601880031a1601ec0068cf302921bec0228cdb001a33cc2b381ed0622332417b880483db044432f85690ca23ea4186407b880a105420484e71a19000e0068cf302920444018865f0ca216ac3d98ca501ea000c178830d022a1d3c38a8ce700f631b402080d30df632d407681d302be054442f407b801a044432f865100060c343a78ce719e60ed45138cb4800732d40068cf30292000c1078a0519b5000e4098cc90f66329407a800d19e605243e281150e2a1c14673800318ae09b403d400381da17340019391207e028a001cce7102633243d98ca501ea003467981490f8a045438a87310e2616ac2b4826903da46d491c8cdb000624f42d489a31a2516a60068cf3029200c42d48a370de9204e0068cf302221d3c50a407b80f6035c04c47c5801a0bd467947b3801a33cc2b3856d196a03b43d982f105ee332490181fe8f670034088865f0ca21f1418687b319e6204c104892e9027332462b85d50b8e339c142826d12091f1665a87b318ae1f140068cf30b56052401885670ad215b440992cf04020c44689826919b6479c02286f5127a16a449d4813801a197c088865106151ece00681110cbe194418587b28f8b0034679814901ae03446738c6d041e06b466d82ad21e91ece65a80ed26fa343c9aa8937013a149c4a045ab846e08cc689863719cd00360068cb487db01e404c400d92560032161c065036e04da056c2af2629003665a921d0f8a339c4098cdb015a340414785cd0baa0b0c006872f05aa1c04031805b01ca037c62b8c6d07da01e404c817b194a4adc6368d0b0b9a174c6888499034611e44e340ad8b5602b4072818718ad02b60ae881319b61f146738227001a1cbc16a8045015a00c48ed81c9194a06cc0da8c9318da050c89c93168b5705743e28ce7001a1cbc4098cdb05aa1c042d58c5701ca339c66d8d0b0b9a174c2ea81c9036a31b41628d1109320a4423c891e8dfb03940ae91da8b570fb404c83ef00f23294636840d835e037c7d543ed8ace15b4134826d214e3322192c15d20990b5668585670ada036c06a80d919ce31b462b91b3140633241348c2c815b101437e400d90261c640188cdb008a16ac6498143064a103437a800d118a342a006c00d19b616ac6498143064a00c40228719081a1bd406780f305aa0a3406787190ed610a420e842b1a1a3424689930d09ae16140c780ad07da1ecc636400d99b616ac6498143064a00c40228719081a1bd406788c5001a342a462c0db19ce1f1665a87af848e4472006c7190b5610346498cdb0e6e1dac16a8429083a10ac6868d091a26135c9158585001a0faa16ac5ab19261c6407986570cbe15a432887af1a1a34bc1e38d09261a063c16a47af8b56324c38c88c502c21ef40c787c4881b324c2b4856b080a1bf43d78d13081a34241fe83ff091613446888c6d033e1ef242fc4050cae197c2b486511a1a102c697885e8dfb159c2b486fc918b0b6468847c583a232d22d5c7c50b5634040a992db19691f160a9806d06751bf698e90108b570ddc2e685c70dfa1f142d5863e8f8b24ac65a46fd9a2a091c0a98cdb008a00c431a88c51a26482c1158d0d02961bd437e86391a151bf606c80d5196a315c63681b11f5916ae6888d010cae173468a8cdb0ba619742ea85670ad218cc98e86351a1610842168ce70586342424984eb1a1a0a3c269847515a50c96113822b19ce239468942d989a215a42b584d509b634349408d0885ab3eac65a42d1808a08ac37a420998fa281466d865f0ad2194419282090e9e081c664830d05ee24f2107c20901d6083c18c8c9302a20b540e4420f85a22394689869f041d0b560d981b11a020b5463642d185a216ac66483250cbe159c3288b7905b229640f2830915f116ae16886fd199207540758209051a08a416e82690f8a0bc409285aa8f8b0cc484381e68b573324192865f0ca216aa37eccc9064a197c32881570b5731f418682f715f10b4611480450ace15b48d987c518ae0bc419887511a2a00bc31a86391a16404406c86fa84133454104814d196a083e7ff8d0c841318d468982d10b56284411480450ace15b451c88d523661f14134809d18ae0bc401786f50dd21bec38086fd0ea208241078331000e169c04c836f16f528e60228cc92602075485d45ab8b560c6464980fd147232d2508cd150c6a18e480849b58b4e344a2d5c5ab1969231646286351a25231620289b5081a139e2738d088b570c943a785ab062a340418c8c9301d64b723a7c65f0ca20c2c3e245ab98fa052497a8229040a011466481d505ee082439b86fd0e5e1d3c462833105a2239437485ab1a25239631a8d1490bb1014472901085a308a40678a111992075451b8ce705a232d437e885d0412324c18a815125b6340251bc0d3076a32d46368a279a0206d40e642d18e5a0b443a78a111992014c1148cb5144e31b40688c57146e495c0108a3906620bc417b925118f928e618c8315192634040a881b3026d28de13482f32369289e65a80cf144e0ec46804a278cba06d41578fb9218e3db2168c2d11423284450ac3b719cd2846192865f0ace15b432891b30f8a315c18583b101a232d46808c6d02ae25ae0da904c85a30cb466491b504d20b44673896b1a16036462b8a0301aa)) (q (ReplayFast.packedGroup 6 0x1d1462a8721057604bc62783191f56314a16cc4db00020ef41f18c4d0cae197432f8651031e1bdc16c899d18891cc6624875100020ef4624873118b603546228111189603dc62f8475032a1bda398c7b1188a034c6288c5f0c6e318462283e30cae17342e9865d0ace15a423e84f5093a2fdc3988bf88f63195c32e865f0ca21eb608885a28ea3136c62f46f780a6015c37b473589161cd239dd37d2551161600083cd0f5a161444f451fa0d2147a39ac5690ad64d7237bc6f702591cb61de83e68e231cec09546f78e3a1d841f344eb9ef641e2273c0e101590f764c4898d07ca25ea168c223200234ca0e5ccd7111a33c2078c94d0b66257a000c00109d6072c00085670ad631941ee92d509ce4e9465d8cb90ace15ac07880d9189a30442ab8cbc81e30b4465385a9195207540708711274a32ec6608cb9082e08c40198049007a15b42b586f7189a01fc01680f101fa321c0a3923106324bbc65746f7995201146608cb9082e329c11880330e5a1bdc39a8751195e32a466082310ace4a8475b89c923ba321a3a8ccc1082e329c1188ca9008a00cc39686f70e6a024c0ea85d5048e3f3420d8cb724564be4146916f05b91cb69d28cbb028e3adc6434711998232e420b8c730ea2313406c84e70e2205240a58caf29c632ea388c2d1194e16a465481d5008a33041188033007a159c2b586f50e021cb4650871126691cb62d48ca901c201242b6856b010e1ec40168c8701e248c418d80ad19651c4622283de86bf32cc65385a919520754078807f01ba31cc2ea865f0ca2321c18d9229061e0d24388872d05f230b408a835f15dd1d469958cb908ce4e9465e855719750b4666082d1195e08dc96a8cb9082e159c2b6856b274a32ec0a684e70e9e46cc46a8111189a09a41ef92a1194203642228cb70302011c3f644e78b9a171c31f42d199824b5465c85670ada090c95c92f103fa0bc463993a51976052c3a882d108ce4caa168c03104d2105c2ea85c7189a0a1c06c818723ce0b442738ca88ea317342e985670b8e15b497c846f23664e1a384c24b1f991bee2b6856b009201fc01682d58cba197c0d881ad021d072e0008569039611cc7ec92c908460b52275caa92591125e49785b312610f6e40788250b66202a16ccc5908fa317a0e5c2d9000213ac0e583da87ef17342e9849887b7159c9508cb6839700042b3856b092e108c07683f707b6111437d8c590e12063c0e546fb8ace15ac21183db0ad212947ec44978ace15ac00083dd015617342e98751092e34742b385690f6513ae16c80ab000217342e985670ad20f8c27586fb25aa125c69387b3930225fc2d389828df715aca4641cb8df6072a275c3e305b202ac2e685d3093e125c275800107c6159c2b583dd0ad226042e685c71392281431f44eb80020b642e983e30b9a02ac24f8497255a4e9432b865d09d616ac2ed897c8ea701740e947518b9a174c2b484991fb11bee03992c885b30b6495643f78ace15ac21188a685b30b6437d865d0002174c1fb85188df7000437d87b925911bee05580010b9a174c2b489cb09323f6437d82d585aa349423b8d1a8df700049d285691fb2197432b84eb0b56176c2b38bf717f21bec398c5a717f51bee00093a50ace272c2b583dd1a62349c2aa8d2c8bb74ac42ed84d309aa32522edcd1909b632622d5c15122f90b6616c800118e64aa41fb818718990fde2b3856b0102119c893933e8663012c08282c285b3000407f92c900e6047a16ac47908fa345a0b4d29702d10b4e18d8852845f01248a9420f88c614ea104c15b264907b64fe8bb107ca2e7203dc463272100060008c7d00f632d40f5c15726fd044602489d0813315a42b585da801b195c32e865f0ca2003203dcd0b1a22000463e86570cba197c32885551a1a003699185a2800706c43a94001996a01ec673800d19e602640008c5701ca01ec673800d19e605242b4856d039a063c0d781b3036a32946498c6d1a2203d416c812d0e3a074c3868071043a4c5c66d4001800600040bd8ca5196a04440f3c1af03990446006807b19ce33cc04cc3b51a0101ee0068cf3029215a42b68cb5041e27c466d4003801a33cc0888233045e339c3a78cc88003000c685800d19e605240008c9301e61f1408a871500f61cc416a407b81e6010c685800d19e6052401885690ad61c4438a87170df6101480884091a120ffc268812f0632268c66d40018006342c0068cf302920444018865f0ad21944025807b03da1d4438a85ab000231b402086f50e5e0264664830d05ee4c2c08a8ca501e2002c0f381eb0586315c1368ce7127a082419888e513690b0e2b6856b006e0fda04cc0031a1616ac018807b001a33cc0a4800118da010437a870103da1c5402581110b9a159c2e3856d0ad600ec3a782c305e20454078800501ea00b4652808118ae026413485310c7d0b0e00681110e9e339c0208cf3029200c42b3856d0622080466d826905a500060f687150096003467981490002332401d87b1194a03d417a8114800307b438a82c319ce000c68585ab00f6012c0068cf3029200c417b930b022a3294000800b0f621bd401b872f18ae09b40f342c380960034679814902221d3c66482f72616045465280f105861ec22d5c00d19e6052406780db01aa03646738c6d18ae32d4107807f0362336c15680c483db) (q (ReplayFast.packedGroup 6 0x2f620d9562807f01046c380451c1a38b464d803f01c2038c0e582b7057a02f42ec93070c7d072e0208d87007e038c070806d008a3834716821f0b32165431f403f8082361c0228e0d1c5a326c01f81cb0566076c10c8e2d008a38340ea85950082361c01f81cb0922122c11d863e83ab38b40228e0d007e01046c381cb1936528415941cb81920094011808901163f2c10d83fc807f01046c380451c1a38b401f8c9b056e0ab415d82bd271a0acc71385d9018e10bc98383c50c7e127c20e848707f6166c10a82170e7a072c3fd8077238a057c70241cb9c5a072c43b87f907224fcc04f88908397010402384810c0a1dfc3f986c70eda1a2c442409f82d60bb49ef409987160df45634055a33a028498f405380aa257c04f895b0132259c0298f70815b1b94817405580aa13f44b2405592ca02b44b486890a7e199402a89fd20861fc43b886a10b4e258433b8967025f54444ae4055815a25a404f895b0c1e02844988665025e25842b1805512b904be05689690d1214fc327867712ce257486d87e50fe2438491e409f813e2592057c27521f1027e05780ad12d2150c05089310cca19fc3b687f10ee2027c35240af815e2592088c68b128902be27f895c815b0284498939b00ad027e194894480ab1aac25a8054813302841b4893080af0da44b3405589f6497c4a2405380a601544b2895d09fe1ad433b89610142193c7a585a713fa182c83a859d06224a8476a85711e59014e02a86b90d6a25944ae867712c21994327850500a6169c4fe91790c1616bc29c84de80ab19dc2d2896512ba25843328053854a14e44ac400f95aa14ea005c00f190e002c0678053192e0354631932b2626074c0ab805480a7003c643800b2552118c8c9809d0a75003e00580cf0ba61974403800f019e074c0058053001e033c02a93552559015602e865f006e197404f8fe9021e05b40e64053801e1d9407f92ac801f002c32e85d50cbe159c2b6811100a6003c65c80d501b6319465585a900ae46cc087834f03964afc46189eb00a32bbc1b1892e801f014c65080f70016174c32e820d1942002c01b80cf00020f342b3856d00ae31944f680d300fa32ac8d98637194e26bc502800f009e026420e8d2f037e415c4f589ee801f000465b83bd1982014402a8035195227240ea800f0dce1d1439b83e9015e082a029c00b00a61cec65c40538016014c02a80cf0ace15b405641118016014c02a80cf0ace15b4097822f197202b606a80db18ca32ac02b8111236602b41af422f8016033c0979355013a00049be8cbd045e03fc63984c903162642117c5690586015c026804f11b231944e480d30c6e32aa097c00b00020f342b385c70ada1944097822f00ae31940698cab236618dc4d7829d013a4e4423186c2853b32844f68567037e28c2117c12f0016174c32e820d8042147a097c00b0cba197c2b3856d1972035406d8c65195616a402b93132366043c04e812f0397197c328830902364bb2097d2bf13d6230c57d4057806e15b42b5822e801704bc06b82d5053a34bc04c800b19d2323406b8ced09ae034463386570cba197c32887ad01ae03446338cab019e00041e68c790faa26240bd809519460f440d684732155002e14e82d51a5e026409780d1019e00041e685670ad218dc0e5800b140a1ebc6438c651976330465489c9196e0c6c26b8cb3184e0abc3ec931525e222fc4ca400b839604bc06880cf001616a490e8c648017072c14e863705aa34bc04c805300ae015400082d90f5e32ec65489c9196e0ef426b83eb244a1dbc005820c85b30a7431b82d51a5e02642b483030bb62dc20e5c29d05aa04bc06881cb0c6e34bc04c863919fe176c5b941cb940a27ac16c81cb0c72327c18c8ce283972814634896b03950b66502863702ae34bc3a7809905ee1614000865f0ace194464c8c9d18e2322464782d9093516162c286f70e62338418c8cfc8e63176c60646f78002159c40b84c709fe320c63f85711851161667c831919bd0bde00085670ad2161440b82f723a61bdc69645858cbe194418685670ad22d945b38af30b0a4b0217bc001098e13fc63f8b72853b0b5409780d701a2036406780010cbe194465c8c9718de33ac69085a919ba1cc467a8319053a055c640874f061a131c66682f715e50a766908c970cae173432e85d50cbe07440da81ad1a4a13bc370829d1a051cc62d48cdd1a42325c32b85cd0cba175432f815d130a074468181ad0636349427786e1053b0d4426a8b3f06fe0a7216ac12f05aa036465c80d71ffe33aa37bc57116ed0b56067909505a90b6600083cd0ae2227c95e831919110b5609780d701a2319465587350c6e16a44e48cc1196e01246438429019e00041e686570cba159c2b48cbf09ea136c61388c90fb2415c120874f02b61e92097c2d9025e316462686570cba15a42b5873109de1bdc20f83fd05aa31140698fff18a10b560278c4d0cae17342ea865f0ada15ac0da81ad05aa02fc0618c5506a21b84016908305391cc662f86570cbe15a43288099078e316c20f855518b91bde6268157019e074a16cc12f18b2313406786570cba0b64a4f84ee85b3195c32f85690ca240c41e3412f989200041de8731188e03cc62f84db05b24ab40978c45033e11f437b412f89b600041de8c4d00a6015c06790f5215611cc37b83e70342) (ReplayFast.packedGroup 6 0x3fea2c3c0111fe9073e00881ce8b0b00447df402d802200b203bc01100ed160656582cf14e115fe30694868afb197432c86532a1515d630286890a7a1b1c7ba8f3c8acb4ad435e42319b320674703412b828a04aa0e5c231039500ce01985748ab71a14a9e44918bde54c21e8c66f09210dce29483d0811b02341b9451f870a236a21fc5cf0ac90846219821087f719dc1fd43e98a7e0fa208ac14302290d6e07a835a84c3038c1304407880e1cb2032c43f00c912e625c95148a170344ab944fb8142446226fc0a122050c3e050830e807f010c01f44d7835a43d2261c66d24bd126e050897289231aa489d44818d1e1d2a238c0a127a5116630793648617028418544498142493220dc5c919ed0fee2be917a87d7028493643e98a4e43ca08ac0f302290f4e13c93848013067c0a180f309b6002497142cb86de0b2a1e8c675232d0dd62ab8eb486e70044131936886e30b5c9894361820a4a0c863435b82fa46ea186c0a106190ce619c84ff09f228a219cca1d09fa2882184c5b121090b56008896285970da415ec36d120900263868761016a00241f342b7805e034437442618916031a117c4870c490796008825f24aa0d240f2802d077e1ab202ac15b00a90836050830883cb004492a90b705da4074008865b0cc21b44a8a802c834f06e486040c181420ba41874067828e04b2032c2610182024201ec5f905020a1c0ec81fe80770c5c83c4011a782004201cc3a30cf100de4fe85a52895004601c801110de18340d3886d006e00ec1b68359107631ec22c88630bde397a008c369034e004401d803d10b2019446985e9045e15fc46b85a521020ada032c1a711be0cb40338065067a004442c81e5109e17bc0d38353114209643d441e5802200ec13482cf03ca22d476541a78bd6069c1068d04857735941388ecc841b1b8c0d3420b822614a427f8dec834f00e41064069840e130a031c17b1c9d00e60348063007101a61b28039834e0aec2f593c10072082c3d4825900d2218a105c20b278220ec426867f0ee61fc43b88f5d09fe211201cd3c106a600e443442bb909e17bc3d493c104b221b41a988a084174f040d3801110b221442f5880100220dc441c801106b61ea412c8854834f082c15d81a710ca0dcc42241a78576069c15e8359107d0af61b0837510190aee9e083590bde1ea412c836910c508be2f4822e8417082c1b78808845f00ec01e925c84170dbc34586711782208a0f4c2070e5101a61b3880c802714b42ad401180220db4008907f002601a441e8127107e069c1b4883a80d3004483f836d10990046008820b045e07a44208069045f082c0088037007622ac427825522dd082e1b2806280d317dc01b803d0415018e032806300ce01a49e0836b1005082e21b853908e100e62d98860802308bc008820b00ca019c19d82bd11a221fc15d832b034e219c0f48849103a00e401b8097022634ea15ec2bd059607a442642cb857a00441e7806700ca0cec01d803d05960b5443481e51d9d0b2e01c803b060d0af600883cf00ce019419d803d00d241fc15e883d0656143c27f8f06857b00440338065067600e401d8307079e019c032833b006e00ec01e82bd10c20cac76782711ad10af601d803d03ca0b2c7674011802222ec43c85b31126069c432907f06ca2112117c8c111be11140328067057a069c19c822f00ca01a4287853b1bb10f16181858f2265069e17281a686bf3d9c7ba876c8607150c3b642f98bd216020c8c1990322381217bcd97032a360216cc2f91cc50b561658869064e220a165c32b065a218214ec3591bb5086e72191891bf107462a0928e82773724a3b8e48802f150475e4011853a086c14e801111260d54009d07f1089004614e813b002600449b982d9105601a403294990a160b64165829d03a213ec033806506760e94a4c8063002e01a458f873d0cb63e9c1ff81a705aa218443a832d0a7a3c5216cc2cb053a0194034812703a220bc268850b09f60e94268806500c6005c03380690e7a3e9c44c83ff05aa223c29e8f0885ab030c9c093a285970a7416542a58d2a472a0e8c1d1024e0b620e8c895293220ba09dc29d054a074485288b710f24854418812900ca004c09d88bb00ce5024456833b0a960cac70f41d180ca018c01c8017007a01a428782cb28120bdc26883fb05aa049c43a830311021a4c36d81d0860713fc18142d589fe0b54438430387ca3cd216ac06500ce0b5217bc06500c600e401e82f7112a52640e8c1d1236d0bde30d8127200621ea16ac33b06563c5a152c29d054a0b2e44e907f06aa2132152c29d054a41fc37182bd05aa0b2a16cc82b293221ea16ac12706da20fa165c36d10790af6443812711410aee15b8127112e082c45042b790fe082c44342a591261b8c1ac88c0853b0c8c106422f910e21b419488de841b231c44588e3041a0b1a10dc88b118e238c09388a4842b19a42c3420d91c6222c0d3956505ca2292105c67726f507a612a85f90f51075602680490bae173c16541cb8ae207a41e9403f807e17b401f8e2d0bd2072c1068e31008a3834105803f0bd23f2470481d51a8a112442188a904da15c4709862b1c7508360228e0d041600fc2f48fc91c1207546a28e2d083a18c431495631c2638ec715826d0ae2212a105c5ef007d075601f85ef00824c4c6c341cb9c56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x90c18747638d2e3ea23adc0d301ae34d23accb1f01911cd60a9932c87db09bc1f6470f8296050c70046d783721422355c7bd231a47b202cc03500b116de06f81d28993171c2e9846c88ef11dc98c870f080d11fe6a981811c8d11d66ab81811c9508de05082ff0cc508ae11582371cd9112e73882291d1d106e11d82188813450401643a7a35e24c41aa890485ef05f40c08d388523086c0cb81931b01001e1488006801311f40044191874e064417b43a79b1237cc0cf8e4a8727102423a8008871f1324225818912d90d063cb847908ea368a15dcd5d0575018e0318d64853718642db425384a600dc1d3953f23f217e41c782e705d20b9432f865b05be1b8c1a0956507b61a2c4c783931306183c2ca874f22ce093412d8929005a181ca60829b040e26941fa844c8727148c302854320561fcc3fa85390efe1bbc4ba8f3d1ece11fc4cb84f707c64822129c037074e54fc8fc86e3068214e44a389530cfe202c2918037071e0b9c17486610cbe0b7c1c9841b06be4ed44a489191eda094ca6081631ed51956093897a874f0e9c32a85e38bd61af21d3c0370dc60e9c01b956506aa24421d3c355120d079601b86550bd61af437181e50683255cab289ac83cb19542f586c30a46078c01b838f05ce0ba417286610cbe196c16f83db03ca254c29c894712960e4c1af89490e9e3db4126816306821d643ad87ab0fee460c809894f0b8225420f2c6550bd61b0c29c86550bd61af437180372aca07943b181e312ea0e9c48881f9133e460c4c743a786aa00da0f2c68b05ca0f6c01b838f05ce1fc482793ab298214fc2a181e512521bdc4cb876d130500de172894512ca00dc4b385eb071e0b9c33086550d7a1b8c4b483a70fe21dc42c3d55f12b90c7687689fc806f198417282e7071e251401b8969074e1fbc37587f10ee20ba439a858685371fc43a487f30e7e0a6c18e458786da43fc4848961229216944b28667273d0e9e34594c10f464eac48d853f11e220d44af4037908a0e9c1d2891b05ca198417482e70d561cd436b8945101e0e3c32f82df12ca199c01b836d0fca242483b90ff0bde25644b08587222617641ea8848874f0b9433088450bc6256c4a2865f0cb623c41d381cd0a8a2594195836d1d1a242417d82d704aa554a355c65b204d178e33082e505d20b9c39a8619101e1aac4a2838f0cbe0b7c4b2866706da24249da85ef1236176412d802d006e1f942f190ff12b252a44b0403786561a143a48771063a4e7c1028207006d212e338895c9093096c3504735901e148c39a48458cb6535241ad49912d2203c2a1895b0eda3db21c7c2e5071e251441a865b07020e1448d8b1f12d10e3e41a865b071e2c7c1bc837b12310e4e4a984ff12950e3e1bc837f12ad0e361c68393071e24621c6c8eb071a23ba41ac83506fa0de4477483585ca23c41c18944894f129c01642fd85fa3eea2efcec5031a356a2bbc8010605130e27e84c285ab057407682d483cb1fc40f289ff06fe404c51a857714521a2429f86ca8aef0fe44f985df209d07963f888450a7e177c5148f61096e0fe40ba8177146a404c1bb8577106a0792422c7f114ce27ca008c049002107ee0ec81fa9087052c0a68dbe8e0700c4381484181d2108c99b4139820a04e241fc0270042099a0eec1dd043920f60a48dac907738f418b8f1c907305ec6e043e19f12071c0e080df00ed02f605e94d707c120c60c38dca905f353c0c38dc0905709c42b88686904715142a08bfe9027151c2a1853f14250bbe014802b05dd203615c909d0bb1201e298820c8d0f1a1c54148058c1e4a7a400c7f50dde553a343c90f1046243c294868714e614e44068377100e2a6c8848a8d1ee229e4aa28a968d0f14944028a65101a0ddc4038a9b22122a3440987f50dde553c53c843d07f21bc454a89b90d0e2002409c8071536404c4098a950a860fe453c481785ce07f2406ca57102e2034172925509360d2a411c36f153120364038a9b101a299240bca4b06ce243a403c8070dc6205a40ec4b729b5201e4038a57152e0cac9328f8d151a0e8c4dc81290a824a3240bca9906de243a409d181152d20362d98a9690130284a6545b9888216e2403ca65100b2a0c52b8127152d200654b84ff18750bb6176816b06951fee301900e8ff3061c6a647ed9f921ce47d447d9848a092c18647398b5a473a388c24704860a0213bc0e904ee116e041934687df03441f7435f8a860d7a113c5c90b9e116c041933c800f089c39c870b0166001400387108fab0e8c89447c5887a3dc49be954c8f73090410647b389564b423d8cf7b265d164e2c98fa88f5f10d41e547a5810205e2008c0110f491eb600888b08f5300444d446fb80221bea2d0c0110b4116e600885b88c970044325476f80223fe23a0c0110e81140600885008edb00447cb47518022561a3a7c01122bd1d2e00895168e770044a02473780223e5239ac011278d1cc600894d28e5b00449f945f3802217ca394c011124d1bde0088f568dcf00449e846db80224f2a35cc01127411ab60088f628d5700449b346a180224dc233cc01126d519d600889228cdf00447d0466980224ada318c0111f1518ae008915a8b6300448e244bb802212ea2d7c0111fe116a600890448b3b004484f43c980220f222cdc0111ea116660088f588b2b004480e458f8022) (ReplayFast.packedGroup 6 0x3a48ef487d9cf6034c6c947f39d2e154474c47c590fa3f6c6124649828a38021cec4cd04ce077c1064395872a0e5c1ce891a8b33176404184cc8aeb049c5bf443f97d6149461043dd847a22a21c7c5cb0589082e954820a86eb0dd4452420b93a21bcc10585990786274495185eb299647dc327865325ae0f749ed843f06420ce42a393c51d86372c6ab83df071e3a9a21fc9d12996194c10583c30a3210f43e28ebc870f0e241c3890087bb17ac8fb86c125463fbc81183110f8a4f1428c843f1d863af44618dcb080613141ee8eae878705cc2cc420b93a24a8c2ba8649176a2eac1e191871eee028496b8b0b178a082c4b443c3975613e45dd8b95173614941e78ba11e520f0c7b746498aea55a48fc8649176a2eac5e28b0b0d0641cc3e7878706e625a2324c6490ca647e495186f31ede0d4c5958b2f16362c4c5cd8b248aeb1bcc2ba87f31406298c1b5895e940714fc50184f91e8614942948958940729841b5895c8fe71bcc95194cb0ca602847b787f3140915d6951864923f2194c7b78a030de615d45cc8b8d175a2e8c5d883031fc618722baca1116062c042ba8afe9423284c27c8a110a4a3aea508c689172228445c44a138d122e9c5cb8a11977a41ca501c6f30c92194c7b791f9140628161a98b0f164e2c744fb8b169407192432991f925461fce29f837f0d121b2c3fa86ef0fe61ddc7b7835306ae280c499893b0c3a24d2501c53f161a2c5459084a109fa157a4fbc52509fe0d7a190c321182a13f427c8c2293972a241aa8ba89157272c762488d911a22aa452cebb1d8615547594553914a39fa1bac55306e927c625784ad00ed27b6039924293a327443728ec49027095c01647c58f8a204c516853d143527ae4f583b3076239d24f5ce85076e39da4e8c6e513950dd61ba8ebc9397272c76345538aa2154c75849cb8aa23b024e3cd97033a38124c2c621130926e650d844f137d26d62f7901a935f17242e7864093534c4ca68458d8a86163418149a3912641bc320499f9cba35f40bd8df0933b0c44a8e8fa8931b379c72b817b1ae9261631685d8930310b4214863e893b183c24e497f885a10a4321497d86560cb457849738ba619a43dd496b8092013c24a496387163a6a4a8c1790435252e1d186dc84db09b473b41138226372a4a3c4550c8124ae2f694c2924f0fcc18f45e180465432154c43305521782491c37b12d1247e1f9802c921f06646c7406380c63752483ce531ae205ec6f148eb930e260c4ad85b3129123963dd8f610886032215ac2b51151238e9899355038d237e219933091b749ec29d48d7a15622da468c8f30a8e261a411c8fd120223c42d988ee8d0314cc46842158d0208523b6c76d1ec1062689581888f8b151c41147b38c1e1eca21dc7c51ec110d60a1922e853710ec14d4361886a53b218fc60f063d06de0db836080ab196402a45a18f1e168225cc43b097116be1a285ae8e630284398474b8d2e1d2a469c95d0a4e259a468c8ff1193149c47a48c787020dec4f34099870e0262462c37d243d1ec648889090b66241a29ac7b10f7909b66a7826d1cc914ce29a8a0d0a66288a461cec30316372a1edc3db105122961db8e8c88cb473460d932b262610cca9041e5860e07941854189a3d20884173820c83071194452413b8276060c6a381891b6d060e0c1817f1a71230640b82028f37038c8634797835e1e8a1a0c3410f361e5a45fc18b1b9d22ee06a80db1b3522de7038ec7033e366245ac80d0fc521267c786591edd1d6e3ad816106151d6e18590c3061d14de3ad88488a6b14dc29a8a069163091c84948af8d420c3a175c2eb005922b647e88f511de049c47848aba88224241b689669153076c10c48a78286052471048a58106028a450c5fb04ae0a1244fc3a7053a22768d7836b1491226618d83191e09225e7148e0f062a388244ac61b0195224e1578fb88f471e8c74148918636463a447cd4b030e36f2003c145000d024621c8090830b06140c68d46911b0d5c1b7836b14d5205e40b830a91170b2ca058912881349541768408902f205c18348878d420c2a442c30b060e197c13f48839a960edc6a640078632001a440c2e70619011e02380431bf921fe0b093f124152186041886090f7095c0e748799b8a061c6a842f785ee529c6db487786ae0dbc500423b9aaa060472441dd8476077243ac5c70baa0a22438cd510302391213ac27504fa1762437c5c70baa0a1a436c5c9226121a62e294ee90cb219469c818d1b91219e45789aa90cb062c0c38d54838b0e8c0e248639b9a061c6ac4861886e029242fc32716bd216699681c485e7147c4f3837f13ed09fe13f934885b30b646dd82f31b7d215675a8d9108fa3aaa429ce771cfe06846fa4759868a198a383c7071dfe388c18c8edc8e0f1c1c70c83151c151c1e18b831b1db1037618b831b1cd901fe06e807f0eb247322b8c04310a50a4624c849508760ffa10dc21b052236240ce8df2856f021c130426b8ae209ac34340b7856e1c1c05b4853808a01046c148518086214216cc2f505b108c61188e9e90a301046c0444ba2aa0302115c22b0895036606780d9009201da427c2291cd5213602680769093362c0688d4a81b3212406c80d51a6921266a880d11b2121161d281c4907b07f418648358e5a0f2a3d5c14510791e8e1db8e908eff)) (q (ReplayFast.packedGroup 6 0x16fc01e849d02063d542219501014a229488883748ca71b0c8ff86528c5721940c2449d807a16fca6e8a4888b74334a2982208587188410ec0e908b5029e27786530cc218aa01ec0a715c622742df81730a2a08743078439087626742f5828b07522b5c95381ad093212743199339215a00f4344428b92e656043b6421d814e05cc2df84b715c6148c44e833525ae0b0c57a92a7155206bc0d681ab15420a2c27684ef07c61a5c1fe802b043a0b043448a4f0f86288438393ed08d208ec2d284a105b6150c302913f23822f9257ac33515e719a43fc8af1a7da150c23442c3913a029c0b983350a2a05b457193db25e653ec16193b5075227aa4cec0a702e629223e1c99d149e061c57740c99ada061c6ef40a78b7e3d843dd80a715c621b406482f70ea618c434443f1896e13b41f884ee8193173c2e492d9019204944f68a3487e31a5c3e140c99f3e46740df81c109da10841f881330d2e3e441fe85d9004a00a415c9217019126766b383b31ac1029e57192f3113a16fc5788631014e1eec4b98f61088247ec1138add09224e2c4ce4af18b7e1eec221906914692bbe6d88dd10636375a575d4171b7d2b9ea8085be95c716fc44e95010dc92b7e0b983a895af0cd44f548618f7625cc43040a7a4f6029a116c04f077e1cda112c22d1cd608947304aaf95be21e2209c41908263a8a513c5d310c1270e01684bb15c5247e4b5891f092916c6276804f0b61194e327865309dd25f606a84792345105e51384171e8908ee5578ad7164106160c2823a90bf390c0bf8dc088d311a44be885e8e1f155473d41478e1e270c0a38dac806300c401a8dc29087105475884111d41105620a840f1d451a7e73d869f1d01052642181488f5b1eb45d04ae58192099c15941499d1205246e34adf8cd215546a981871b8d2b769759542949f0d9c1ab8aee85970b2c52747f98ff236fa56cc09d15b10b6e1bf82da9567095c25d489d8b7e3f9c3718a4890032b745598127158904ce0928123233a04ca344c357113916fe3448367100216fc5238aa78a0a3b022dfd0270cb23e3487681af0a423db421b8f4f1f1a06cc0da92190b7e2a841a08b1708d22a9c70d4adb886a463483c480186ce1a2401c86e310012b6612c85f910d221b42ec4ad786562bca56acaf506562c9a234c97d163102be07380af08d12b4e0f581571fae19022dbcf9f02ae16dc0e34ab19bc239440bd8d6e955f0c9c1968b68954f3e3478e81b309aa3882552cf191e2615547874aa193da4dfa54ec327065a2dca344c689153a0d9c3448aa106de2ca2550c36f164614a4884838515f529261b3880186ae0dbc58446898d120d9c356475380b61d4a365d42b1fad1a261b386cb100217ac04f8ad10d122c3c5938acd162d1a265508ad30d1213f41c4858d154d200655886cb86ce1bcc4008aaf154a2a84344c6890a7e1b2c3fa86ef2212439c59048018de60d9c557836b06ae292457f8aa1013a4ed4400843d16012b4e588880116312a961c4837f15492b4621e92790c1e1ca421c865d0a02176204fc173013d20064008fe4959f284c04b8a80959b14b42bb4ab182e63dda557c35716092ab630291a094af13e452b4a8995122e32551c78b0c1e096480487a92a352a86294852d16192a7e294852d17b911ae061905488730124027849c8147434c23584391f8e01bc0514865a5ae21924d4c60f262642444d44a9d86de50c254dc3810c06451a356cb2515fa0b1c59a463182e618c43564a9985ae29ba54bd2d723be29b22c5cc310b16304a536ca6d1b9d2a5639b81ce817b4fdc05e42db87120b6a546cbcd0b662d2a544cbdf0b662d3a3d6cc092aca2d8a279c6e321d90756a578f93063d027e3d6809f073e1b3c27981d4950b0e7c39441d5888611040ea802c8e5305cc7c48728950717b484894ff063d29f639b8f6c8a37003c28d4a7b84be549a1e3c699078d29e622a898494e70ea474f4a6d830e356a532c61105ae4f6241cce431072353a05bc65d0cae02da42ccdbf1a9a05ec7204831875220ba334c8311aad070e42c81c2816f197c33485a28083010405b400781a6001a430c5c90b9e21820c9c1931d35298e26a84d31bf906560ca8e43034237ca530cbf109fe2fea52ece7d0aa239fa4e1c70f1b8d132600083cd0991231e46389c294b30cb419389f2938727141bc89c29183296427f8c388407230417d820290df21bc11b828094b355846104a5797e613f45f84a558cbe23541874a4b94d213f4531443f942614942958c1309fa10fa509ca131495294e5d384fd1745292e5e984ff17bd291e52384ff09f22c9a523cb1d09fa2c82521d40f0c0128e674b83b11d1128de388828106020cf250aca151d810d0e21193fa821f48b41a18265021e00b251ac5c90b9e18fa04cc09905e5124e24992ff0929289e20c84151e7d28864349386943b172c2e8863e942b3b1c2aa8eb8832b06540cd8df8942713f427c8bd890f710f443d89b482570c5c0954a118dee0c2a502c4ff09f2265a4e8c9d1131d05360a3814c940713fc4e8c4fd1311060e0748183272105360a68df690fb21f473d8d931d1238040038e6e918709d498941939c96064c70244ab895212ac7e641fba4d207ec9d148bf9d7e3ab23f9c8bf1d890e363f98e9a870f0e341c345f78bee47ca078c0f1132d0e1e1c3891a914b) (ReplayFast.packedGroup 6 0x19742b486d10f22176c4e488ca8003002c0008c771986002c31c800c8017000400581eb0b8e00d42e6863e806b15cc005c00b013a003403d803503950036973800d000100d6000800b016e1bfc0ac8034816f4b4c97b40358002174c32e8864801702dc0058035039700043e084c6806b002c6618633100d002e4ea8001816e0804000828708d2002c04e88d514aa00d459885670ad224ec49e893f120a169c3e14035813a295443a88b125cd002e1008001198618e440340018402159c2b691b30cbe0c3c00093850eda175432f834f074d000610085670ada46cc32f830f0a46027419a8b3109e208042b3856d2366197c187820f050e0b5c19a82d10ad217543ed8001079a217413480350eda32bc39583310f56111400587a91982329c0e586f4850f240c31b92e6840317542e384c90a620a1c10084c68a6313242e685c7041e18fa264ccc30c66168c26485310a75168e66186330ace15a42d182450b6a10b497345a39166195c32e85d50cbe19443e885a290eb171c328887489e3159c2b48941127e24ec49e892f09e20b5c48b48758c721af23e1ccd104e23182100c65f0ace15b43e182008ae72aa495385728a63027429892f690cb479429045318cbe159c2b68531061e4b4a3e1c7c306152186976820c909f21dc47f835911e120c64978127127d02de32880b6900f132429d44c790ea00042b384c6900b26841ac89608f8700041e685c70ada090c8aa47c1a5e24bda397c24504191bfe32f85670ada027440344c7994e31344158cc0816f02dc0e64119898e0462107c20f013a01ea0e5c72f0dfe072a3d4c0450086322a3b6cca102fa31ca2ccc27f0b3108ce119884e8e87006c02e811e8c93285c32489e888c703a423180a88b23164434c47078bd649d237dcd7f030e34d236ec06100be15ca2abc611217105ee4c689070aae05ea10cd1e911020862353cb8506f22f1221ad18d08690ff644b831707f919264fc85b3143516fe30685ed128e17622d8c5e91f9114d6266888104cd13be22e853a88f7295c53040dd81ba3a120ffc869050221b43a181fe88ef29644eb832b13c1037606e8df688d331340c38c728813008c00c802104b61d3a1f8d1bf05850dc62f7860d280603a496542b39dc62264714424d8566373a11dc4f916e5089e23192ba82f739546b9817b1bc905be32086430c1616d20a6c14d0c923a22099c40902de00b2053c67f24c61a9201ec335044e00f42df813320d611cc05384d1031e08ec0d58b37035a4d5c12684ef06e21a22126cdf11b5638f429a8d7c847716fc7b08132844f00f4053823b25ae09345364133844e029c09981af0e521a22099c5bf007a089c96c875315524a9c05383f10dba04cc0729311026a238a1f8c2270b7e47fc55481b307e1089e053803d0b7e089c01e84768477029c01e85bf08d2089e4a58688814f029c2df809d0b621d4c8ff86a7035613b411383f3087a1cdc12b89b4844f16fc01e80a70b6247fc35381ab09da089c23d86dd208e08eca9493390eba2bc478546a78b7e00f42d8822708f61d4c36e813301ca21822dbc5551e2116c62df803d014e17e411386dd208e4fac23b828b1d3e1db47484469807a16fc74884691d8d13be6f08d6f1c4214d46cf447b966e16da113c0a7013a00f42df847b035e15aca7090a90f76089c099447b814e00f423d85bf007a029c277906b087a1a9a277c5bf014e00f4a9484b708ee1a54a7081b909de444454b456b9f3e4b5c8ce812500e60fc223bcec715e23a421fec31b1db508ee5b6823b1e090fde32186410842182c1fe40a7814e012c23b437182e611a2099c03d0b7e267c2348ab0814f04cc3a983f71ffe4a9c07585bf149229ec2b580a6826704cc1fb85bf007a49945368a4902e60dc2099c3f718ee16fc01e83f7233a04cc27686570d2e29241658259045e28522b5c1af02de49541a4865b0b610fde1fb875308ef18c45244469a7da150c7b0846887ef00f43d14309a6fa29b2159c17d1c9908861108ef4800f38946d08f011dbe001c775424da6aa3c348888a1484433bcc6cd8ef108ee393a064c0c9043105ae2e5907a81cf34dc6af8d41000e359a064c309044100f619a803d0b7e0acc0738fff035613b406484b71ee24f14277869715520ff2064c5bf007a039c7ff82b3035613b402781af035a2cdc07581630c5e18e4311889d0a462aa495386e507ee05ac573851512e620142ec824d2aee03249f684690476150c302913f149e1c1c3e084a1172105ae027816b02de1ea492a8a7b123e1cb47c885d8819303245278aef0e0e061c2aa8d6a81cf15ac15988650ad60acc01e85bf01ce4e548ef456b8ad60acc37d919d0ff2227401e863902e62bd4a2b876d10611bee2b5803d0c722abc96b82b28ad70acc01e862f0c4622749c286e5013a1272159c5bf020616fc01e82b301d63ffc9538753155201dc09a83f0814f29ec92580a687ef12742b585690df60fdc1fe42b385660bdc44e803d06e2012c3178623093a194405b449d81ce12721b8cf8103820dc40df42b38b7e227401e8f9f1f0207040df919d09da18bc31183a90266195c85082b304b250ac092437186e24c4c9958aa307511db616d93ec86e30dc497546539a7e06046f9449d815e500a161c5eb058500f601e85bf093a17ac081876d0356194a3b6c03d0c56))) (q (q (ReplayFast.packedGroup 6 0x3be40af80791c9e03dc04d8d9b0092037c00881b50c9601dc77a8eed1de6109426d8ef126521d14390812b0f7a04c47748dd506361d941828ed7004e040494e86970a09026e0338ef900c6385404d84d109b63bcc20f920c813702ac03c80671df2063c04d8429084a107c110409b80c6385403c8e4f00ce3be40af8169031e026c03b9379019e3bd423c91a30e161c6c3de814a813701e40318e151c9e03dc0c7804f00b63bcc23e809b0e3a051490e8ee881371c343b0932f2632101c6b28ef503623bc203cc95f035a366c03c8ef508f222ec0338ef902be018c70a8169031e050c07983931de6013c20f864b26863594997870b0e3604b4268850680f306bc77681ad1b36019c77c815f00c638540b480ed0852213403b8ed705820a54169406780c638540c784d500ce393c0d681af1b3604640ab815d1baa1ef42aa87190e3a3bd4380870d00f215446b240799baa3bb470a8169031e01e4068932f0a160674239828d1dae27b4222809b043200f208cc0670232393a033c0631c2a13540c785551dea018c70a80f700ce1c6438980ed243a07ac774835b1ba904669d381af1dda06b46cd80631c2a135427b81691baa03cc2aa8ef501da046403b884d12363b5c160829510ad05160318e15028a063c09684db1df906c6420860f08bd05a69538e8282971ccc6ea41199baa10142148423083a3be4778942f1de6052c1de847d09a60f9c3b58713022e046407ec2f1007902d62a3894280c705440e681d301fa37540d58e4f01ea3bf407280ed00c602d477a400382a2000a07ec0fd0ec902d60c781b11b3622ec03e847902d202d24b1c105035644524afd3a71ba9252e498894326a224ba3d8c7b11229117e074845f0151154603982270aa23bea113d06900f6089c4a4c5ef081115462a88efc928f141450a492d8bd61b3a494c35712e9248e188953489d717b4219860f211a020c13a9256833b067418d84eb263512762ea906484fb1274057827c886b10d43de491b8096425a48cc5d5027d230e17292848f5329d41ac8a5e8b0312dc2dc87ba87430b943d441fb83f649a412094c886e32f7c4b783710b020d9c58783a117c6282433f8523142630ea2c0c37117c62a244b7803d06d640b453843a190120e821b8c96f06e20e861b78be086e30dc456588c307420d5c5c6437b835e50521b8c60d051a1b8c2f5891912362e341bd8353161e4e642c086cb12de0dc40e68ad31dda06bc031491b92321b8c3228b4f04020cd41c08f050746073248ccbdf169e0cac3718645066a3a42461c8c312de0dac1ab8a7121f62e32461cb0f06ce25ba066d0fd123203322a7c54d0c0e029a2a6c8c312510b6e91182da850f0a1c2a6854f14ed0ffe39e933307fd0b6e16d891a9027096c40949218326433c0cb491f8cce4a42430c4f1124624b21bcc96906f2255a148c60f0521159e05093be873717bc2b34397a8561f2c430405186d20142168c2d1072e0e6c4ff491b956a0de456349198116156a48bc3a71359243e5c5890597b255945a64903867613ea471cb072a7e29a21b8c60d06e2537a46ad16b00690c26184824c919726944a989651306185c4cb4655929219544ad48c39242246c0938918916b265c4a68989024e257a459c65d111922c61ac89fe913b50ec220489994f6176215fd06f057e1f421f8c0e32155000600083f08813000420444638002118a10ec001043916fe00085be86e300041b84897800229e2440c00115c902be00080ae893b000424e42c380020b0a43dc00110f5080e0008202846f000411b48758002560213ac00104e9060e000818290cb00044c2485d8002409240ec001118516660008598901b0004a7c42a980020aa2403c00128051f8e00088b48fb70004a2c427f800209fa3e8c00110191f0e000881c84ef000413b422f800208ba3e0c001221909ee000827a80ab000402a40a9800202a23d5c00126c51ea60009240834b00040d2476d80024d823acc0012ae11d3e000874e8dff000480446cf80021b3a37ac001297d1b7600093748da300047db4689800248ca331c00128a1197e0008fb48cbb00049da46578002408a328c00127851896000938e8c3f00049b644598002116226fc00109bd020e00080828bef0004987410d800204322edc001263d0bee00082fa8bb3000431245d5800248da1f5c00107d5174e00092348b9b000491d45c78002462a2d7c0012421168e000861e88af000422b4573800216ba2b6c0010fc5040600081008ad300047ef45678002397a2adc0010bb1152600086628a63081c73944f18712496a264c1a11bed131e00086d50eb11106012802b0882073a198c331105d11c63938fdc8267495409944698bde43ec2bf80b088b70dbca0644538706156a092ceb7024a048c96b806b004212fc7b680c70321106ea108ebc882f0d4c4ae43a793260b1c4ab4331866219a21c8c43d28e90d0e1bf8944832b23b41b488fe832706540c9433183461bea168c9ff072227ca143c9b70a9226ca0cbc287032e066c0d18d88832f0a1c72581971b2d0a1e74d890f1c8509f613e93fe841f504c1db941e84032a7456a40c9883603220e5c41b08b5041e2a38962816f041c238409d893e105a01ac689074d003629c85f68017114c1a140018ba6197428c800b0ea60002005c0010dba013c026804b0cae) (ReplayFast.packedGroup 6 0x376024804b01ba1d4c0b981be81bb037402e805f0e86240a06ec05d00b6017c030824901ba4bcc48e85390fd50376124805d0036048402d81c9009a012c02f833d04b611dc06e882c84b7007402483308493017c02e833d00360074090805b03920124025857f0492064423b8aea849317ac00e805b00320d1c32f855b014a145431542219112228c2d988e0843f3d243398f368437016c0308f7728ba12c2108c8cf09fa23820f1c85b11b2081c44441d58cfe30ea0e2c05d00c2143c48d412b825622f427e88b8825713fc27c88cc803b07541bb81c5104e017402d804f003a017c030880b03c617e410d8fa522f654fc2b286c1103e193c412880302560844170854d09021134410421b83c60714413804d00921b8c1ed8259043618442dd421b90160714413882506561b8c414868b0a9a1b243f887711eca2062108c25505060a24158827c83c71ffc02e805b00be01840f183651005078e02f805d038a209c19d801b023e07920eac05d00b6074c0ea801b0032012402593eb12a21ff20eac1d50e521ff20eac1c5104e017402d80490096017c030818f03aa086c0f18f7d1006209419e832d099e202a0f1c1c5104e016c027804900c2145429c84391022205425884a110a907160e286af0092012c3a981e30ffa07e637288b683c71d4c024804b037e0d640b9880e83ab017402d81c8838b078c02e805b03a6012402581c503a9078e3c7881b00ba016c0e986131042013c02487fd0a8217f440a83e51d5d07561ac880e837b458445841318d1e1fea07bc10b05d605e206dc015074a11aa04ecf83007205040228f830c321b7c8358051002a027419585ef2116201c06d8e9115a606bc558409d808a3e0c01c92150c321b7c36c865b002a014419583770139036e962911d24160c14455409d8a9a052c0c4809d05c6036c858880509020d644d340db8bde4b148e8856703f24c7431e843d04f502764ac89fd040e3b6c962856703c607e49fa880480a302743718050813b0c7c3c586190866005416885ef0812036c07b831f0f16005421986190ad20b4416086890bde102413f8131037a3e4c1df8695013906f600a85ef08121a2430c843305a20c7c07b827f026209d4495842122264c742da820d110a01c4174811e8283219c1b7875682631a4c1fa83eb0d7103de00a84330c3215a40a540dba95e0efc54a40cf8b5a512a00ac619019e084433e90910bda187c18f80bf01ee1b8c01c888103be005406d889e82570cac193812c802b033c33e9091017e1864108831f0bda03dc01c88810056508c8e88015125503de0678051a1da014200ac3ff002a3f5206dc4cd0419033e7c180450072033c8e38359024e272a067d07101b600e402280cf0072476206dc03914d600e4a1e40bb89fa02ea067c4d1238e0db41ac86670f52292c05dd4ab20ed009600f8025005200ac13380ce815f297473d40ab92a62d149eb803c813b0b4c35081a504b61332028d0910866186481786df211a41ac12491a904ea0752022cf83008a00e4a1b8b46808b1abc022803900a20e9401c80c320aa0d64a30405186b22aaa022c04500720d6459e4045808a4ccc34a822106b6177401c923d0fca1d9c0288633094a45e404e84f709fe246c0554051808a4ccc34a80390c320a6c02840ab968a0d74398812a80a302ac21e896b04ba126427180bf05a60142055c43d093206d40dd88db06e90116110835b0bba19c430c85050476149c91e87e70fca1fa439f87670dde0114349873d21b2158421e83770ade11cc0c7825d09324a8405581b5037606f475188431c02391c1e780f7015e036c25187830e3604c483c8794815f39ec14c86352911011611085dd247a1f943b3823b008a129404e4045851a08842b785dd247a1fa437787e50ece1f9c293823b0a0a1aa401c861912d601141ba809d0866075430f831f0bda166454180af05f24e1c2478421263a493c0a5409d8a4e19c44b884b309960f3c5aa833716a5011611d856f0ac615844b58505051a18640c78aa9254e0a4405d821f0b6a01dc88e81b509ae000c0a08157091e19640078f1f1dca02745528e331bda00ec0228293051e08a414b87170f123bdc81a842f103a35ea1add06b21da141411d85271e8e0c1629d84eb03a908ee27f823a844300e41ac8b410bd200e44398619087a08842ad946105f305a412b81bb29ee1d02110c43d0c32123c39e933320a6193c32c897103aa2a0c110827f05f10b0621982c085a70284350854885a317ec12b855a858317ec2ad425b8bf6156c12d8ab2852b17ec2e340bb81da02ec14842219f26117446f41b1809e1104201414b853a052a0cec60d0cbd05a62f7840910f5052e6ee814394920da41ac8930825b24fc0d48357160d04ae0968b33127e00f44f08b21028604ac3cc8451164e15ac81481cd1d86372c334853902fa0cd40a2ce4b0e56154a096c12d143d050e49f803d13c2293443585470a8a150459a8b19164e10f47b886191ec24ccc34a86dd0b522c1c0bc8363021a1ad4599412b927e04ac59a812d9fee1b8c599412b807a3d6c77389e08233150480f410185a21a9a068c38b1691020e47e832d11d901960418064819f17ac3a7409b8d2a175203cc49d09d244ba033c26f030e1c0a008ce83039a3a0c0088efc80c700f42a6401180c638540b4818f00ce)) (q (ReplayFast.packedGroup 6 0xd740e2809d20d62f4c5a68a0702522f5c1518ac9040e09445ed8369161a02dc0c48e0e84a317ac8b5832883d302c458641c5838a09445ed41c585462b245ee838906ba2f5c80987f10e92071458681e9169907161518ac917ba0e241ae8bd717b2404c3fa86ef038a2e2c2f591f70a4655441b882e512da0dac942830514dd0a8e1b28bdb06c62c341b082a317ba1b8c5a6832707250a8e1b182a286cb0d8c1b48b0c86c70d8c16a8b8a86c70b94a62949306c62f6c2f591f7125a14548cf4363a9262f741b08bd305ca5314503838b06ba2f5c2ff85bd0fe21dc45a6836317b10d861b08b8b038a2f7494d835917b50d8e333832b0d620db485e85a514de45245ea436197b20d849d48bdd06ba2f5c2ff825f05ca2d3419592730fe21dc485e8bd5078217a453786cf06da2f6c7f9880886c30a8c5ee869506c245945c5436186a62c32151cb0d0c220d745eb8b4d06d22f6c2f582a3125a2f6433686b10b4a169c5ea90ad001618fc1b28a9886bb0d741b04329961a2f645a6832906c60e4e19a850514263c5a1b1c6e306d22f6a1b0cb0d06ce25b21aecbd906ba2f6c2f5836117a61a0c1b18bdd038a2e2c8fb8523142630ec1608a0686c70d742798bda86c30d745ed836125362f721b0c697014207141d08b8a86bb1f84050835d0d2e0e821aec60b06ba2f740e28b8b06da29bc2f780b086bb02843498a130a0a2f4c1ae8a070a82281c5e98b4d123238d21aec0390fc10b561ab896c85471b1448741c58d8a24120b2d033097a05940e2423f82d60b543d341f18a1207420cac61127ae0b94050825f0bde0e6c16b82a3277643dc02e8061264e15243b182c481ef17442e580e30ad9020e25f8f6c80df23bc03788ff01ee24040418a0b0329020e04188fb00de23fc0ca87df1eb603dc48081f111e6181447e867f08e107c607b890107f214fc47b408380de23fc0ca87df1eb603dc4808727202501be07b890100de07c42a6823f11e6150c1cc902b0fe21dc447e80830cfe3d9447a423f91fa03dc48081f10a9a181c1ae83990d9a1fc43b8806f11da19fc3518f5f0b4a23dc8bc823e86bb03dc480853f11ee0fe411fc0f7120223ec0f8854d00de23b41cc90130fe21d240f488ee83e322b41ae88e906c23e9412f8611125a0b5c15183fb058611940f88a35296608fca9a436186ba23a40378611125a0b5c15191fb08ca248a1aec06f06ca23b2037c35d11d254fc2fc80a106c21f4c12a82a305ae184424882c3100e49249c3806f00d646f49c485db03c90d861ae88e901ee51c4411435d81ee240439388ef0bd60d7405083550d8623c447e919f0656145447a892d09fe153a1aec8fd0cd623d20cac6af11920db487f88e911f20654223884e832b1abc0ca40f781ee23fc1b68195109e23a41adc01d060903de37192a50d2a23f447b88ef09fa0cac2828f170c8a0cd2004c00901ed0b4e00482d282d300240b443378012160218fc00910250c26004889c860b002423442f980121102099c00902650bae0048a1085ab002416a428b80120a2a171c00913850b460048a948583002431842b1801229f2087c009021d0a6e00483c285330024255420b8012082a14bc00913e10a4e004888685230024457428f8012129a046c00901190a26004934284ff0024384427b801216e20b2c00902c9096e004876e844300243a040b1801202c210dc0090a010846004875084130024a9241f980121cea0f9c0090e6d078e00485f2839f002437b41c980121b6a0e2c0090cf104ae004931081bb002433a40d9801219ba064c009097502960048572812300242d4407780121672030c0090791017e004859a80bb00242ca405b8012163a027c009039d00b6004802c809b002403b401d803a1834370804b8012140432f40499d1a0c5c702401d8c1a197c004801d0d2a141402486d521f61a4c32c86e30bda098c0258a83001e023424d83d708020d82025c2650bae11bc1ba90fb2675012600e86930d2a196425284ad08020124004845d08aa225c1e5826504c619e2024c659033a175c28c401f81421f0a00ec01d05ca02843e18f8d0012183484685ed0c7a190421584af05ca527405083a3016e268c00f8fb124360124025824b223a1c2498e8361115616fc1a3810e8097002421582e50bda0c2c10682450af227c42da91130f5e046c0f9802d03061b741328090809321fc104830a803f1964813401d80120b94a4e860d0bda00749169415069e0324a1583970bae4bb4067820d04820b744f8914b0af218ea00ec0091f1a1834373401b9cfe1c3c73c401986121fca004c00906de0072004c049009600243a98019106e006c3c6878f0422106a00dc01900961d4c024800903f220da00cc0090032239c0248753009606fc9f58adf073e088200cc0090ea60134024804b0c2621143c6891b03c6084473740098036037400c800902f2016c02e81c9003e040c02e80610a1a086c1ba401f8032007402d8539014a006c06e800902f201740e4874305ed002612d8753038a1e4400e801f00c214e41ec87430032016c052805d009e0124025805f025606fc6c98515087212c406c866910f210546e38e0100123ab212dc05d009e012c030825b0a1e13b212dc01d007a02843a985eb0d76063c02e804d0092012c02f80610a1a0dd431c812b067621f2124c60d0ab5) (ReplayFast.packedGroup 6 0x17141c741ffa4aa07fa192c1f903ce096481d81cc85fb3c5c2db8f1c857b22dc037429b84b253a213ad20b060d07ee2f6846c827b473c09e41e1831e172c2e881e104360cc20f0c83f101905de74b867b1d3503ae3d080eb02ee139c15e40eb81d605de3d0817702ea49549e2802c81d71e8414d81e105fa36d407593851a86061c03781fb064a3652075c1e105fa1e8414d8e03209a03ac0ae81fb07ae350c51382750c4638e217ec2fd0f4107863d081e105fa0a6c0fd94111c0507863d083d71a86078470143d7830e36d417ed3a71c050af63d08e11076e380c2068e1c83f738746da84fb05ea02b20f0ce110dfa0edc70e413185fa385a05ac19100dd02b609881bd025a058c3578667016a3dc449c81e10fe21fbc3b886eb098244cc2d280ad126507860988943037a02d47b889390a7e04b433f843d2302410c3638377127a181c2a6865d03c20af403741e19ede08840fd866103c102d609681630cce04c44a1867f0a4602d449c84fd0a7e43c215ed175125d02d6291812d02c6199c09889430cfe0f5c15e806f016a43c215ec131128606f4096843d05790f5e09684ff126d0af6378849682c725040988943025a19fc0de843d057a148c29c8937126613fc1eb8f6107f2058c49e86ed127617c461d806f0de20a2c4a5854c85630fcc15843d7825a04c44a182bd126e24e42f584ff0a4619fc0de8c3b00de2b44498837f22110af60de843d0c1e04c44a18f71127214fc09684fd126e14147a18525126612941eb93dc837b24d40988943025a0c0c3f88771125e557c49b4131926e04c449c84f9106224c4282803900de050e0e68016813b3e3c349809c826349940988935028601bc3718941025a06f4499852b148a44ca0dec60d222e012c0a54143807224c41ac86e3128104c609889332a0225040a181bd057904c6abd813102862502098c3f9127a12dc7b0906b2666186434a929303924ea426381750d66153449786651f4625041f19077251204c21ebc5af0a9a19fc006877304ea1fc43e3938687270e4c1e7c1ad03990f2625294ac8787032c307856c878312f41e541658cc205921dec8d51119019636e806482871abc0a1410f868e043a13bc159146d060e13b8182863320ec79242b387fa0aca18bcfa52a7e205a18acaef062a374c18c8db2862b0c5c18a8dae8743396c0be8dea86e702842e682ea827b205c08f80270f960dca04dc137013604f21c9c393279a4caa1ccc48d0fa203dc2fb43938726061406f8b2c872f19642e6439387260e5c0c08d3c872f05f41c9cdb9030e35221c4c6370f450dce174820c86cb055c026431d9d3637e46a7819f0ba6363a156c2ad27050bf6781819f1b390bb60358920853f0dfc8d041ed89be0eaa0e8c03900dd06f630c86fe81631944058413385da04ca08cd4b7122d036e25c956c815307b41b28b4701522ecc1b98119063a13f40de8b9f01b628040e681d1225e3af20dec119053e0d940f680a917660c7427e8373168e12840de82fd13fa513c500429f86ca07b414f42fd865613f434881290abe1e743a4877108a6191c35240a986e607b41b28b470232186ca4c831d065611140e689671d1a46f419a80a90b42007c17e866886e70d940f68373176652645008545173e10f432e943e86e7150429e8a0101b62e7a1b2c6e302310d8e7b08f710d6a1adc3ed431d8dc62f0a14fc52d12cd07b635781ed087a22ca0f6c52b053e44cc3f486ef03da3e1c1b2429f8d5e05020f6c1ed293227fc89987e50ee252644ff89e72abe27ea0f6c1ed176244cc3f287710cce2cfcaaf8a5322c107b61b7852b03da256c06d806f0a822e3c4b241ed86c6259208cd215023106f625087bf0ef615620d8c4fd002d04660e68119053e134428284fd1d81046614f81b102322e720d8c1bd03622f0c14f89650f0e1dd422788e306e62e9a0dec29f0efa1efc18e41b1837a0a7c08c8b9d168a134430d92150db227fc34981290a9607b471e8f370a1206c208ccb4509a2036ca0489ff0a1204621b2c36f12b506f690a8667053e134427e91330fca1dc4ac28541037a279a1b1c66709fa0d8a14fc5f517622e8c27f8505242a0a7a1b1c53d20c50d86561836306c22af45638abb0a7e13f4335838886c70d945618361157a13f455d84b506c62b142938aab23c2120c1e68abf222629021b1c36501420d8c1c99187156d0e4e5618abb0cd60d8455e84fd0726458455543938a4a2b0c3358361157a12d427e87cf0fae1e1c37784cb1ea63cf41e68abf1572444c00a436580c60d8e4e28361157a150456184fd223e27141b08abd0a82448c1b1887f1d190d861b28ac706c24a6c56243899e5e2aaa1b2c39315720e242ff836487131b1416d8ac30cfe3f743f8877107122aea1c9cabb15860c0c3f887710713557c555436587f227f21b1cac306562aaa1b0c36f0a990d760e68e9086530d9c0964327940a2742141c85f1d310956721817d1b8107760c48fa904aa0a0c7e281dd0acd0a8e7448e870aaa3a32128c67f230246e47b24213807a40820f4d1f906aa2a1a0e2c0e30fc501a60e2860d00d21b8c5ed835906da2e2c53785ef06d207a2034c35d17ae2d341518ac9038a18341288bc900d2400c1b840698d1e0e04103806907ca185c3da87b717161e04109874d1536121483e8a6f140e2c341d190fa84a3)))) (q (q (q (ReplayFast.packedGroup 6 0x1d403b8b6f096e54045a8857716ba49e405a40b380ce2dec03b929b16dd01de059807713de15040698b7d0dc6408203bc0d316fa1b8c0228b5d0a7a253c109953f00ed034e2f58b65129e2de427e86830a5255148848c3b16ba0dfc4f78ad1168102ce0338b7a80eb14bc2968b7b00ea2d42036c18f039a2de40368b6f0a0a06c2036cb7900da3d845ae8b6509fe14a42c6929b16f901b6059806d0d2a12dc26f80b586ae2d02059c18f039a2df42a3838b06ce2bdc2f58e9b075e0eac3678515101101de1b5868680eb52dc01e406d86ce2bda033c36f129d01766e585551b8d010e03382e500160174321897f0086056c03a806d241601743d14075809a09fc397404385ca002c02e86430fb2010a02ec05d05ca091c033815b26460d3c8fe8a7a80bb0174033c00b14290176172824705ca010e905830a80170b941fe800b00ba036402180ef048e043c44c82bd069d010e06c8075000a191402e800b07fa0b9405087a300ee1e9c1a7804306024ef48f7806700223b24734826b1d51019e277820a80871e8c94582f1028e082c008937d1d923b046e78e071ab608d420c804301ae019a03bc00501b21e8c03a805d00160ff431480e300ee0c043d182e505e2082c00880191b9e36649458e07022a1c5438280b31ab64df488040b381a60fb203bc0750c52038c00280d90f46092c215805d00160b9418793bd27aa09fc14c80e9116e3b1c15d828700ed01d600282e5073e043c3d3842b016603b411f84e100ea0832059c39f021e00143d3842b04c6096402e800b05ca02843d191bd04fe092c18781fd29ea1a640b28548800b036431686330c72017400583fd016a13ec16093d501c6154c10780f7023605344288fcf1d1237dc6568d8d19623a3c20c84d501a620cc5148a2d215e1be434e869b000a03ec07c870b0f92167c059411b87fa002c31c863301b202d416084fb27aa18b40718553041e39d407bc3b71cf637d434f922081c7427407186cf078502d602e82e5016a0b040ac91e5220102d6160862d0c420b9418781830486036407b834b05ee07148e480b481ef18b431082e5061e060c02e80d900161b9431c813901ee046c0998865068e023c037882f0766223a099c5d72add046e06c805d0dca0ff4005820b0a2a24b207bd09d125a1e6a06cc2e501da07ac063d21d061501de15d89be80eb09141b2405d80ba01d436a807680eb01d400e8039060a0b94a4e800b1fa6043c07b80b701421c1c1fd808f90a60ecc8f88d8e80eb00e4172807480ef01dc00e80a10e0e0ff429d88aa80ef0b943ea8075a75a138202ec2e50142152425e902703f2023431685170491002e17280a10f86002c1728075069e017403b85d9277a53a40fa80e9052e477a03bc0770016111c1728075069e3f4c02e83fd0b9e023c06384fb041a03fc0fa8195075e06e415081ef23d21d2c51740c7a58a0cea005c05d05ca01dc46180c7001608342b392ed049654ca005c0771186031c1fe82e500ea0d3c02e903d03923f4c1d7857f05ca028400587ed058a036412392ed0279031e03a85d905ca0d3c7e9805d07fa15fc1d7903d0ab607241c78239018e159a03bc07505ca0d3c31688650142402c3724075821e230c12f83af118601741729143026601d4060806d04ca098c016805d1186419c8a1903d04be03dc12c807702360fea099d067067627aa03bd1430142461c03b8448818303fc06082430615046e3728230821f0b94077824714f501de02684b103ee0f2425c405d85ca0284038806b00ba046c132826304be01dc0648697029e04d409983470ace29ec3d3857903ae05640ae810f09724ddc0df41d784b20e22099c13505ca028403b869704be09640358133045e13ec106815706f2075a117c1350d2e01ac03880a102ba4754a1181d78f4e15e425c94bc829f046c02e814f02b205740a9825f01ee08f20a7c11b04be0b9412c805d09f608340ab83fe82370b941a781732ade0b941a7805d00e20ff430893f90ace031c08d822f029e075a117c11b0c220c2c0a981d783920b1411784ec8393021c13084ec82371844806952f07e218dc16240c785ca0d3c7e980a10556075c7d494f50d2e07f4086819480bb01ac1fe82e50142188431c86330c5a046c0ac8153061e01740e4834f10ca1b7415093f9018e0b140eb8fa901924562150d1e9228a10220e4c15300e20964131825f07ba45548a282a080bb046c1728159061e054c252862d0c420ff47b081c902ea495402e411b8c5a18cc310807107fa0b9405084fb041a053c08d8183080610148bc805d03b22194204c48709d9017631686330c4201c402e839b299a4552201c62d0c42060c319863901421b943618ad90805101631686330c721884038829b09da4ce48aa87ed005645149ae4403912e11741319154857b1454105423d80320af211cc23d047208321ffc3790f450ff621482e50e661d6a123c2470f710e7e1729014848309048d4438985ca08341cf83790f2e0d3c172820d06f213ec3d381eb07110de6077926e81cb0394403434386f20e141a143818a9a13c41c0895687f7116c03743eb89be0c2416943e78fca1fc487143e58f0a1d9c7ad87e521c5042e18584fb102e042c2f4880c87b700f405640bf818602fc13340fd886a03f435543d9a3520abc2f7876c87af0b2c14d8a48871f) (ReplayFast.packedGroup 6 0x7347c1853901ba14148888f6123be19a401892df0ff21ab42a384768063000489b8505000e482c27d830b062e196c3078362804b000406e86af02c60ccc0f24001804a001c0e68031003200c402f8007039a0094000860f08c6010417b843d0bd6156c06e8639111e00d412f80e303c2046a01ac05f004a00c4000860f08c600d4020c007039a3e0c21e86572a4204041d6882e800310f430785eb00be001c0e68f830a72028400586bd061218cc8f18041000254841d78099105d010603d82f7101a178417480c1089500c635780dd02c60794003806f004a07340188327008207e400b88b48083017c01286af01ba058c0f28031064e001c03781cd087a144c09c841b0f36122c043952107d6196c1878243125a017c003806f061222d42f091e30a82087c34681fc80633e0c003806f0d5e03740b181cd1ec243040e488b7001618e41d5808e804b017c00381cd1f0614e421e80251ec2285435b860f04ba10ec2ad83f3006202341a183ab02ed009602f86af01ba001c01284650062058c0f281cd1f0610f450a86b70c1e0974129855b0f560c3c0ec80892af2013c289859105f500c600381cd155d00961c880071f060ebc0e68025070205da012c007039a10f40598498800f0b0406e805f07b602847c18539087a001c012953f0bf24ebc307816903e6094c0688759017a036c1e04025800e009406e83db1f0610f42f5860f0f6626a42ad80311ec20a2c0b887b106860ea41ce84cd284609b2018c505116a0c9c75e853f2ace25a2012c05f1f0603741ed80a10a7210f455492a70bd6183c3d982530ab6074c90e8157061a07640fe80bf27024ce439c8025096e0ac2012c3db01420f1a011c2db14e5001e003805f01ba0f6c7c18539087a17ac30787b31352156c01180650dba05b4018828b004a13340b282db075208246a78e6507be3a4c0209305226e482c29a404182ee3a7c319882b1d3900c6003860f087a1ecc2f5855b004601940b686dd01ba0f6c01881ad035e4a9c0b284990bd6155c31c83bc8063017c28280070c1e10f42f5855b0046019428989a901ba0f6c0c78f830a72039ca2b889b018621d411680311d6e4bf4a798fc3054e220c567887c806312a428280a1006212a406180411f863ecc03881c2808314140a480c3051a17ac23986bd0ff21bec31c86330466220c4318413008100c601880c3051a063c239929d0e6a1a642b894f3028e0bec15394970df6089429b931d0172218c38584130df1039e2f5860f0dba009434c82d280cb03741ed843d0f763db417c81cf0cb2160c0ae80890b2e1f7420e8498804710f42f5860f0ab6001c02f89a90f6603741ed853900ca20fc0738f6d039e19642e0815d004602240ca92a70eca487441e4195837e3adc17b415d899a0692073c43d0ab620fc02f83f90a0a3e0c29c86dd02ca0b6c1d48d4f159e3a5a003c0dd00be0f6c7c18539087a54fc2fc93af0c1e25240b482d10a2605b406880bd000e0fd414740d1a22645243198426800f183c2fc87b3100e02f425c85050c1e54842fc953f031e0b6c1d481dd0d32039c0d685ab294a034424c8639000e0d5c11d8b3c81cf05dc417863910dd03460c781ad0b561d94a528499062a18e40c380e6810b147c179837d01a1017e042805f087a17ac307851d0a3212fc406408580be05747b880dd087a0f6c7b7945d044205c49e286bf23f2196425f85eb0c1e1ecc43a855b0a0a076c0b28375095218cc0429381262a0b6c1c641658eca487429a405f887a17ac307855b00be4f14046415d8dc6212206ec43d0bd6183c2ad815d039a0bc40b2865704c6086c06e92d7066a0bc44f5939305b1060e086831e82cb3e0c0ae81cd05e20eac08083351d363a1452c854727d90576178803d01f217ac568814f86a62592087c327002e265a080c101021e27941be8b0a820303e408040a5814243ec052941481f3053c19682f101f213f40ae414f81b203e4371926505e200f40a788b482bb1b8c9328335298d03e607c814f8582036207cc2f101b200f433680f9029e22d4501853f06a63cbc4a2414f81f219fc19682f101b200f4a80835312ba25647b289f70f9a256c7ad877306c217ac14540f985e2036401e89cc81b34d0406c86e3065a0d72074d29b067103661b380d905e20e9a06cc32d01b203e42a3838b04a24ee206cc0f90a8e0d9c1c5825121d21fc43b8867f0cda1a9420b87f70ebe0ee416686a30b4a0bc42fc93bb15b2280c06c867713160c44a1640d988ca073412c917b058603a406c83ae827b3c5c78d84c51bc104d65fd8bf11732049c5ad4133807a1abc1a98162823726c416789c0821f0dfc0874115aa5e499c10b872c821f0e2c4ec410d804e0084086804e81f726bc0b585eb049103e61b3806e819300b40648834814f0e1419580a681cf039c6b140f79b1a066474640ef85ca1382076c457114903a687d917e81b3184431f93870b620e3a02ac0550a35035e28984de8167035c0598fbd02ed02ce06b80d90166174c1bb819705e6186c46340d78ba215fc06b834c81b315fc06bc17701a71bcc1d883b305464bf4557872b003502d6406834700ed02ce23f88710aaa11d203bc5150ab501d6991875a80cb185421e8875113601941fa82d080db35dc72c406780ea27bc4a7806700da2dea03ac0b316fa019c5bd8b79129e)) (q (ReplayFast.packedGroup 6 0x45fe411380021b92087c00116e9041e0008a2a8203000457040fb8002286207cc00113a503c600089f481d300044d540e78002301a071c001186103760008a3a81b700045d940d98002244a069c00112a903460008998819700044b340c980022642061c001144503060008a3e817f00045b040bd80022e0a05cc00115d102ce0008aec8157000461740a78002278a051c0010a75027e0008a0c813300045c9408f80022a42046c0011379020e0008a3080f70004615407780022ee203ac0011839015e3dd86f105de07ca01ac1970326063c02b8035014202dc04d8695266601ac44a86e0806b065c0c785d3006a015c8a18193229e0bdc4628e9a806b015c0c78193006a3d8405b403580ea065c0c785d30326453c17b803480eb065c0c785d30326453c17b8075069a503c89e933321f901d60cb818f00ee01d430d82ed019501d6370869500e901de99980758a8222d202bc197031e174c0c9914f05ee0004056829d1116466c02b4035831e00d2034cf3b01aa36a2032c1970f4a0cc202dc001280d0106000946514b500960008c3d0aea27f2009c0011119003607a8723022d001e1cc82be800b0e8c8824001804a00141bf833f0d8a001c0c7804100ee0bc400680130cfe559400080f10a7e46043f887670f263b848c794490a462022000c04100020014006801309fe14a42c68025067e0dfc8848134802700340028077008200941bf8001002647e429185391252442402d8bfa802700340028041004a0dfc009852322120d545474013901201da006c00500ee00941bf80130a8640ac3fa86ef001a263c03282d50a7207a2006c025000a0dfc009854320561fd437780770082003419384fd00ca0dc429c91f906aa2a02006c077001a01a48fc8075121501a600980050a4614e41af806880eb0d54012400d804a00141bf80130a8640ac3fa86ef00ee010428285eb000201942c6855f05aa148c24f91f9001a4c4c0518f388027001403b80410a0a00941bf800108f625ec5f98bf10a7e46043fa86ef002655442af82d50a46127c8fc807506e901de00381330049010601280070002010401e8353037901060128001000a1b1419f804106ae23aa020c001000a0094a8088090a46010402dc5430c0a128414f404185aa24a4aa28a8c804b009402080050002016c4ad895912ca27dc4ae405baa020104002800112b603c44b2860509fa257433580a7128901062f58007007a45dc0208001004a2cec012805b0fea1bbc020800516720196296954e80b7000400380050082211c59d854306061b344dd837701560d82020c007007a02840028001070a1a2c02090131fba299c302853f004a2e644fe8503096e540434b915704f60cdc08682e702e2045406485c124c10106003803d0142461c0028001004a01045c480690a52551402d4041800a1fd4377852d2a9e1fc43b88001172e557c5ce4005808201944e7804100ca255c0038173008201944c98005122a505403d4005808201940008987000e01dc4bc85eb013e153430484310942264c2f3824f0106094c3229285000a266c19085051a46347c2e18f3c81070104032899300f70b1c4d6407780820464032c065000e00e400086e32a52485487689ed0a9a4a6c99288cb116a0c9c909865480cb019403b8007007200040de80f9029d01de03b800680bf055c75b93a707c1010602f804080ef1b8c9cc80fb242a1b2a03acf7726ae0032032c6e32536251a02fc007007a0284383404186d6001c01e8001008214e4a8091f90a0a0c845458a7f152614a429e8f428083001c02082c11249010654f8001004a1eb446e945b094213fc2b0879d0ee2557c1ab8b48804b0b04003c05f039a01040008065000e03e40de80251d864e54296852900d100960208001000e03e40de8065039a009429c81250cd20cd46e5817d0289001e032805f000e01d403b807b0a4614e44ba84a125362ab44d6407b80ee0734032805f1d864e544ba8525131d01de020832880eb01040968065039a00940008983024a044c5f9406580820094000854500ca04b41b3898280cb00942a3854500be010400080f925362c6a02fc041004a000402f85410a8a2c5c07c8bfa80bf073402080250d5e017c0b180f90a0a043a02fc041039a14141b38a471d79016e4948b90808317ac01280070002191437181cd00820eac2bf880903f205d405a40419d36041c2a289870f5a43ec1b58a7e806b151446840318a2209ea012c1cd004a1b8c074929b154d0096000806f004a286c51e80d913ca02848c394cb141e148c2508a2509fe15843cf8777137218745199439088e0c22012c1cd004a073400381f900620b941a2847722fd00c60008007039a01bc01881f90de6086c1b58367006a01040d48acd13b501062f588090afe01da01ac9b3060a2772018d10506d626cc2a18e9a804b001c012854307563a6a012c0010c91001e1bb8007004a540c0fc92550bd6016c36781cd1f061bcc0008335070e27ac3958af2804b001c005837705ca07e42f5925500b61b3c0e68f83070e01d406940079f060212000c05f000e10f4000802525ae479407f80a100d6178c35b860f101a1f0400590c7235500960038f83004a467c7b0850500023adc00381cd1f06020c08f81590756064c19c8a38804b0004041812280030094000805f000e) (ReplayFast.packedGroup 6 0x144c01a879b04c205f412f83cb00120d24273800b035900d604380ff02f200b499182c9005e174c0418177012e0a6c0ca81ad03424f5c01a4097a646285404380ff0a2a05e482093830c5e1f02041c02d010e03fc0bc8083018a01ac08e80d7000a0eba04acd571aa215546a940838592021c07f817926460c8c0898a1480db0edc151402d8592174c0c2802d26460dd2016c2c90ba6061404380ff278a00b40bc82630bbe4274432402f8592453c2e98d3f0ba6453c32992fd005d011e273829a805f453c2e98653031a380c9918e01010e03fc28a802f02f238140a680830f360fc4130817d0392097c3318473008e37f45318dfb08c2102c1b884070b4602543b4806d0dd1020e32993231c0238142aa8dfe80db174c3298fcf055a08aa02dd35907d5010617b8044806b306c01a860101c2005a01acc1b008200d4463806d00dd010660d9383002f020c00b89eb23a246f402d815904ee47ac2c283b31a9637d47308e6b04e20c6c020405b80b601144f5833505e2020c02d801724aa4f5c172855d006e0ecc08c8df51b7a39ac0c78890811f0074060408380b627ac0a98083067a1c440de408393d6054c022800b1fa6494c50e405b802e27ac1d98e3f25fa223a00bce771a9e09bc02d803713d6020c06c80170089020e73b8d4f04de016c01b80d921f6011202dcd4f13d620bc0c092fd1c85007606e80c30cd613fc0cb80050c1a03c434291610f9a1d1c00e8107096e445c26f832300960ddc053809f20fa081402d944b07f2033c2d2808d0626020a00ec19701ba030c27f866b01e245843e684d1096a1414047801d024a028c0e68eba811f037407886850656029c19a82e10c99023601b80fa80a707347624037811a014c1b4836f015a40b41ac8037220a17bc2bf80b080a70dbc1b6805306de0db4485836d06de02341b480ad06b200dc0478915012e2434942891100de13fc0ea409786da0dbc0468369015a0d6401b808f07d22452047c0a1000a00e43e184df00de02dc020890d025207e448585130a4e03aa046c36f008901e62f78012808b011403c80e880af17bc0c18248808b0d6402240538a4e242a022c965011e1344022806f0a82025a022c08f00ae014c04689690196011402880bb12b1023e046896900a622d40e1808d12d2014ca39933301520264252861f0572423a02bc84b0195014e4b280cb00a6256489987e50ee2161c4a2405392b602344b48053086e023c2a2853d00de22d43e1803700ae067204bc8b509fa4482047c08f116a13f406586a912ba04b428284b51a52251424184c323c22584056836d079a444c484408f886e02344b480530d2a1f0c7aa927b021a00dc30685ed033a445c05a805783be015a046c0cb12ba04b43388111011e22d429f84b509f243941f28f7f07ce132c24f8793079a3e6c1f18097013217b421b808d08da242498991512ab21f7c9a7895a812f257404788b50a7e04440658671025a0f9c3c98f9b07c643947bf849f1e7a1d544ad408f92ca032c4ae8671025a023c4ad83c5060602643f7808d0dd64544484408f92ba032c338812d0d8a0fe47b889fd014617b404684a512121794047901705522182046c9650cfe032c4ae86f50a9a02344b0957d0ef1023633f895d0dea153421b812d0bf61b14029954512b6187c4a48257012e1fc4a60808d072a249c1684097886e1dc4a429019116a1694495892705a21162047c95d09fe04b433f80cb247a247c3ef85a51eb624ac181895a811b22d429f812f019501e606580c9024e034a024c0a100f1005e38881fe800b00140468049011e074401c8005011a012404780170329023e0c781428093012400284fd09f22da200bc08d0092001401c808f002e13f41b780bc802f00e404681cd1d8200140468039039a1b5487d8335002e11dc744408f839a01bc0d88952811b1a54282404980920dbc002869500720734037808d0a82096c36a8ec6811b07340f8806e8093001434986950092150429e8039039a01bc06e80fb065613f432b808d150626a404f80971a9a21fc6a94049800a1a5404786d50072073474d80ab09fa3af443f912f009102ae1c180dc811f3e341d1902080f72fe41038b5a800b1a4c34a800501c6043c055832b031200e40838383039a07148e880d1011e111c87d807b263a1b542d38ec881a31a54002836b01a1062634a8005031200f40684189866a1a54002810f01c60cac0eb8106800b1a54002818906d20f6c4ef4189831e001419a8695040206240ebc383039a071674886d51d09062634a800504020cd432d946704b22534297803d039a3a4474586d30daa0e6c28a8350800b071434986950cb652740c4836f03ae43ec00286d50a9a26540e6853083af0dbc1b686951219071634a810f06de25320e1c695002a252442e8f612666095c0b681b905c502664bb8098833f0dec87d4001a64600020b0c19f1b1d036e2168161009901561b7835701b500060008054837b000444541ad80020f5a0a5c001029506a600093e2828300040a041978002511a0cac00108b505f600084ee82eb00042994165800220020b1c00105950576000858a829f0004aab41498002146a0a2c001118104e6000843e826700043e2412d8002234a092c0010d01048e0008876801f0004007411f8002084208dc0012a09046600093e4822f))) (q (q (ReplayFast.packedGroup 6 0x1da012c60d0096002c023804d000e047c2898b1f014606ec0b8819d00a2052c02282d30056099c01f80550056072c0a580a1008a17b430686d90a26050427e803323ca189411b807300da48fc31a827d289600bc01b88bf004900ce27e82690a26052c050854905be0bc428a8523028e017402c82fb030e364c7338eb11cde025406a803308ce105202cc14b110a07ec1ea8066807f052c050854905be0eec2f684450c1a1b64291937d0c7218cc22e84ad10de14dc2bd87af028e1004a2582b507ba088c035806700e214f401f8ea71d7a104427c805880e3039c1ac8b9c80cf13f475e8e890656380403a80668097002c023804d000e183408f85150a261a4c36a8a1500960274051817102da067422e84ad029610041e5828f03b2493c97e82908097012c035c03702b9012e00e8a150a8222dc15b821e800f079c9e2804d008e002c30688ab06ea1b5431686dd000e0e8c110814b05ce0b4c28b886503b20692003c8ab06ea18b400e8007083636540a281390a5e012c022404d8dae011e005860d222e0a940dc804d00d6011c030404d8c1a445c00582a5037212dca4892dd009a01c428c811f065d01c628a8437087a543c1ba404d809a002c15281050c1a445c0dc84b7292204dc0398071088610f408a8f9080e3002c15281050c1a445c0dc813700e2069c8a7865d02160182026c60d222e002c15281b920064b7408286270c6602d41ba400b8c1a022c28291110d2a445c25b804d0c4e18cc04b939702aa056c0af84f500160e8c58f8093011a028c36e8515033a052c1698535077e2214236408d91ca06fa005c4b7003a002c7b687bb21360642005c627096e183488b8695001602440a5807781421f6a005c01d0a2a10f413d909b0015013628284b70d2a013413d8060809b141434a860d222e013403b84b7226e1464124811f264617a42f78203011901de08d8504809b172c3068505096e175c29086dd0a324c8c88b821b0d2a44dc88884f7011e260431f804d217e055427a83e326de026c58f80a302da22a40a581e32896050401b802502ca180c0228357042a01da04dc4b70d2a052c05083070af602dc101408f8a0a12dc2eb85212646183488b821b226e444415382dd04e6023613a814a81171834801850480db21bc9be806d003501d626e853d09b20f4405f406f801201bc04781c701be1ca40a5800f0142073c32c85cd018e052a037c0751cb23c8c047806f003a071c06f808b02fe2cb46f4408b84b6011203ac103209201d49e6945d0266045c29f852b06e101d6047806f003a071c1c98075003901be0c7800880c3052c0018098808f028404d4009808e148425b857d03f2073400e819100120112023c047039a10f42e785c9003a023c0c885d3112603340fc91690025011e02381090291011e08d813e805b01bc0548df8801b271c74d400b805a506c03080ac8007000c00687288007003400583350166029400e8003039a011a001c259014a002c0598335001a023400e8003014e066c72081b70646022a053c259014a002c0598335001a02340018e84811b007404680a71d0a068c6c640a792c6294488a408d8262068c0d08d84808f1324742400d80160cd4059800d1f3e023400e80a70592011ca0e40a7811a0074005800d1f3e0cd405981cd283d0236005800d04b202340d78157200a0482006c0bb001a06d4046c03900160cd4059808b82263a4203ec08b09124dda006c0bb017a0294046800b066a02cc1348039031e0cfc0898e511bc2367c07a807d02ce1c943868705014e0fbc7888d6f1d2206cc55492a70512229c113813d001902ee046800b066a02cc00e81cd0176002c19a80b304b2073474881130afe17bc1248323087a0332046c08d0376011a046c2c1003a002c19a80b304b20734a0f8509240e0a8c046829b0c723a42046c4b7011902f600583350166096401e801d039a02f402387f9283e142490384b7011a0a8a05ec01d10b2174c05dc0f71c81029605280bb0072044a05dc00b066a02cc78e40a5839a002c19a80b31d1901860c58d94808f174c023400b84b250547e980bb0bde002c06094e9277a43dc052902d0ba6030c1cd938700c202f40f685932a75030e12c857f1fa5030605d82591fa60b5c05e83a3022502f612c8fd306b60eba05dc325008502e62f7816e81271a547aa84b704f6052a047c19303820072032c01d00ca0cc4082809306390236076937d27d101be05481a31b01014e1f18673241e087a00ec0370186065c078801d0bda02343f887712abe037200ec06f02ea007408980a300a5023604783850d1649cca60860501f2023421e86ce816f183432e839b065d02ce01b81a8816305cc30780b080c700dc03140b18e52012c0a7406380c600e405c8101016614fc27e81132b09018e4618062815707bc45040a983420582027c513009d029e0cc897c813f063c07e409982c606f204bc24b01b5020e0b9811a80eb1ca4022405d80ba371201ac153237a0cd48e8877f009900960128074805f4a847e3846c805b507c17a941a803f4c8c50a40098ba60bdc8a785d30592002400f8017032603845218122803f007c07082af07b2031403893ee803f174c00482c9005a000423f802f035a07e4009886d10d20a0405182ff0b5e11d41d684d5003e0152004c02d0ba6021c07f81790a2a) (ReplayFast.packedGroup 5 0x2401e94150c22028c0104007800a0044004803d282a000c30f80250c222b7400340258006197a00dc011001200f4a0a82d70035008600082db07520a0a00dc0050022000495982db04a900460018011229a004a008c03d0011001e00083a905b620e2001c5d70022001c001801100420262001c0030cba001416d4011800a000408980610022093407780128023175c0018010800f001c1d080018012006c01e802500020cdc00281131d8200dc0a2402582ae3f5c0f5803d014200140128027822626ba012c3970a4100868a18012803f04ac00ac5ef02d63e1405c400f801e127c0038015142a44dc9058a150a0a046c0b884b70002002c01e801f05261ebc2338a6c803f2854282811b02e2002c01e8083096e10dc27282d3077e004c2fd846d060e0f4c3d14015800e003c21b849f0012144c50a801f22220184024802125ca0052010c01d0926235a00bc00b010a0eac03285d3105d005600e800b00b602040439418802319741d4400f800a044c0078aa9241a002c0e6803d000a127c0088377035e06d40d982f90292005c10d8a85033e018c36585ed01620fdc32f860b0c8600541a08bf90b4a2ffc03d8588802f12fc17c8013063e0a5400a849500490046010800b039a00f4178800f155248340c78437093e1ca400985fb002e16ac1e78027225a11b490e82fd0022155471e8df106321d7456d4011893e3c8471b80691bde3cb401d840f0e3a0ed48fa801104f23b52013d34d21a60054012c3410269005e0e6872900262aa4953802501be487400b40258292002c01e8437038e4d4c0a8804f1fae04ac0554021839a10dc3b28029004e00841684017802e0522007c43723fe002c0e692a715521eec0d7803d0356017c8e184e08017001400580250226073400740258006011200ac053043e38bc26a8f34801f0184021801280170b040224007822600160028009000a18340038039000a0094005814b0b424a54175400b804a0014007800b002a006e32c8148802b06fc1d280150c1a00e417c86d900560dd4151814b0142073c106803100ae09041db801a805701f49bb808910c900960028335039e168400a8025005500560b480148057001400781490cb206fc01c807f0c4a0102012d2950069005e32c83730295003e00784bf0eca19842708060801f00140a440078dc2412432c800e800b002c30680070dc23e3432d8005002e00941ba838d0c720ecc057400d805a003200bc60d000e1b8432d8005004a028c009860d0dc200140a580790056067428a86d10b3209cc00b402b8cb6493c97e830e804b4e9c270814a800f079c003860d023e012c012814b00f2)) (q (ReplayFast.packedGroup 3 0xeac0018001000e03fc560914f001a0072003c001002e000e089804300c100060018011000e073401e819f001217bc002843707520b6c000912d0036074a000c011000e073401e819f0012001416d83a90042000c007800108ce11744834021a79a000a00dc15100dd000e051801b0022001c0e6803d033e00240018001000a217408183a905b62a8490c817a8037004400381cd007a067c9538aa9001217bc09580e52656054430683a9038d002600886f5000e073401e80030c22004416b85ef01ca0a140f780a30441001e00080070012028c09d40098022001c2f780030012156c002801b043a009a004c0050022) (q (ReplayFast.packedGroup 2 0x4a004c009000e055c0a58aa9254e044c0f58fd7003e004a004c1130002001c4b1814b05e20f3c0e692a7294a004c0c781af20aa0b6c10c8f251bd63c847828e2905663b8c26a80f3013e08a427f871e800f000400281130026001c45580230a2a1972003c0012646001408980190026299401140038006) (ReplayFast.packedGroup 1 0x16001c00081730012001400140098002001c0b981cc800f0014003814b0012057c9bc8aa9254e044c7eb9201002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29400 : (runProg 6 (evenMask 217) (s29400,get4 s29400 0) p29400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h48 h64 h78 h91 h96 h106 h109 h111 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s29400 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3982 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z915,Z4977,Z915,Z915⟩,⟨Z1816,Z5741,Z1816,Z1816⟩,⟨(R u53 Z2818 53),(R Z7197 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4350 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1123 u94 94),(R Z5148 u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1999,Z6146,Z1999,Z1999⟩,⟨(R u57 Z3001 57),(R Z7432 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4750 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z5329,Z1328,Z1328⟩,⟨(R u48 Z2259 48),Z6570,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3373,Z7700,Z3373,Z3373⟩⟩,⟨⟨(R u30 Z660 30),(R Z4854 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u32 Z1558 32),(R Z5502 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2611,(R Z6902 u16 16),Z2611,Z2611⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4032 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R (R Z5018 u106 106) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1854 68),(R (R Z5786 u106 106) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2893 120),(R Z7247 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z270,Z4414,Z270,Z270⟩,⟨Z1154,(R Z5191 u124 124),Z1154,Z1154⟩,⟨(R u48 Z2032 48),(R Z6234 u16 16),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3073 u64 64),(R Z7462 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4774 u78 78) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1366,(R (R Z5379 u106 106) u124 124),Z1366,Z1366⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z6654,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3430,(R Z7790 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z724,(R Z4892 u78 78),Z724,Z724⟩,⟨Z1594,Z5541,Z1594,Z1594⟩,⟨Z2662,Z7004,Z2662,Z2662⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4142,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z5059,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5868,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u120 Z2909 120),(R Z7296 u16 16),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z323,(R Z4582 u106 106),Z323,Z323⟩,⟨Z1176,Z5230,Z1176,Z1176⟩,⟨Z2138,(R Z6342 u16 16),Z2138,Z2138⟩,⟨(R (R Z3208 u94 94) u125 125),(R (R Z7482 u16 16) u64 64),(R (R Z3208 u94 94) u125 125),(R (R Z3208 u94 94) u125 125)⟩⟩,⟨⟨Z546,(R Z4797 u78 78),Z546,Z546⟩,⟨Z1473,(R Z5425 u91 91),Z1473,Z1473⟩,⟨(R u48 Z2408 48),Z6755,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3542,(R (R Z7841 u64 64) u111 111),Z3542,Z3542⟩⟩,⟨⟨(R Z754 u111 111),Z4921,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1692 65),Z5580,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2735 53),(R Z7073 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4254 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R Z5105 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1964,Z6022,Z1964,Z1964⟩,⟨(R u121 Z2944 121),(R Z7399 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4724 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),Z5283,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z6442,Z2212,Z2212⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7602 u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4820 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u30 Z1509 30),(R Z5462 u91 91),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),Z6818,(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,Z3620⟩,⟨⟨Z859,(R Z4949 u124 124),Z859,Z859⟩,⟨(R Z1764 u106 106),Z5678,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2760 53),(R Z7127 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3990 u78 78) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,Z4993,Z938,Z938⟩,⟨(R u4 Z1825 4),(R Z5751 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2822 53),(R Z7212 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4364 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1127 u94 94),(R Z5155 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2007,Z6178,Z2007,Z2007⟩,⟨(R u57 Z3011 57),(R Z7439 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4754 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u94 94),Z5338,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6602,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3384,Z7708,Z3384,Z3384⟩⟩,⟨⟨Z670,(R (R Z4859 u78 78) u106 106),Z670,Z670⟩,⟨(R u32 Z1562 32),Z5521,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2635,(R Z6917 u16 16),Z2635,Z2635⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4048 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z5026 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),(R Z5804 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2897 120),(R Z7264 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z280 u78 78),Z4491,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1158,(R Z5205 u124 124),Z1158,Z1158⟩,⟨(R u120 Z2062 120),(R Z6298 u16 16),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7467 u16 16) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z512,(R (R Z4781 u78 78) u124 124),Z512,Z512⟩,⟨Z1398,Z5388,Z1398,Z1398⟩,⟨(R u48 Z2361 48),(R Z6677 u111 111),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3465,Z7808,Z3465,Z3465⟩⟩,⟨⟨Z731,(R Z4897 u78 78),Z731,Z731⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5549 u106 106),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2669,(R Z7030 u64 64),Z2669,Z2669⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4166,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z5074,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,Z5962,Z1937,Z1937⟩,⟨(R u57 Z2921 57),(R Z7303 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z330,Z4602,Z330,Z330⟩,⟨Z1180,(R Z5248 u106 106),Z1180,Z1180⟩,⟨Z2154,Z6370,Z2154,Z2154⟩,⟨(R Z3233 u64 64),(R (R Z7488 u16 16) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4802 u78 78) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5430 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2418,Z6775,Z2418,Z2418⟩,⟨Z3575,(R (R Z7847 u64 64) u111 111),Z3575,Z3575⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4927 u106 106),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1703 65),(R Z5653 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2740 117),(R Z7078 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4302 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1076,(R Z5112 u124 124),Z1076,Z1076⟩,⟨Z1970,Z6058,Z1970,Z1970⟩,⟨(R u57 Z2948 57),(R (R Z7410 u16 16) u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4733 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R Z5310 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,Z6466,Z2225,Z2225⟩,⟨Z3327,(R Z7642 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R Z621 u45 45),(R Z4825 u78 78),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R (R Z5470 u91 91) u106 106) u124 124),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6831,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3642⟩,⟨⟨Z887,(R Z4955 u91 91),Z887,Z887⟩,⟨Z1788,Z5701,Z1788,Z1788⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7142 u111 111),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4004 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z944,(R Z5002 u106 106),Z944,Z944⟩,⟨(R u4 Z1833 4),(R (R Z5758 u106 106) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7234,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z225,Z4379,Z225,Z225⟩,⟨Z1135,Z5163,Z1135,Z1135⟩,⟨Z2022,Z6198,Z2022,Z2022⟩,⟨(R u57 Z3015 57),(R (R Z7443 u16 16) u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z440,(R (R Z4765 u78 78) u124 124),Z440,Z440⟩,⟨(R Z1340 u94 94),(R Z5360 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u109 Z2326 109),(R Z6618 u111 111),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3412,(R Z7722 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z716,(R (R Z4866 u78 78) u106 106),Z716,Z716⟩,⟨Z1566,(R Z5529 u124 124),Z1566,Z1566⟩,⟨Z2647,(R Z6940 u16 16),Z2647,Z2647⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4082 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),Z5045,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),(R Z5814 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2901 120),(R Z7280 u111 111),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z301,(R Z4544 u124 124),Z301,Z301⟩,⟨Z1164,(R (R Z5219 u91 91) u124 124),Z1164,Z1164⟩,⟨(R Z2078 u112 112),(R Z6307 u16 16),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z3179 u64 64),(R Z7474 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z519,(R Z4785 u78 78),Z519,Z519⟩,⟨Z1418,(R Z5409 u124 124),Z1418,Z1418⟩,⟨Z2365,(R Z6702 u111 111),Z2365,Z2365⟩,⟨Z3493,(R Z7822 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z736,Z4905,Z736,Z736⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5556 u124 124),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u120 Z2699 120),Z7042,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4190,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),Z5087,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1949,Z5982,Z1949,Z1949⟩,⟨(R u121 Z2932 121),(R Z7352 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4682 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1196 32),(R Z5258 u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2189,Z6394,Z2189,Z2189⟩,⟨Z3237,Z7541,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4808 u78 78) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1499 u125 125),(R Z5448 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u48 Z2455 48),(R Z6787 u16 16),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3585⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4934 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1734,Z5662,Z1734,Z1734⟩,⟨(R u117 Z2745 117),Z7096,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4314 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u30 Z1093 30),Z5129,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1975,Z6102,Z1975,Z1975⟩,⟨(R u57 Z2952 57),(R Z7421 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z387,(R Z4737 u78 78),Z387,Z387⟩,⟨Z1288,(R Z5316 u91 91),Z1288,Z1288⟩,⟨Z2239,Z6498,Z2239,Z2239⟩,⟨Z3339,(R Z7666 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u109 Z640 109),(R Z4843 u78 78),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u30 Z1517 30),(R Z5476 u91 91),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2576,Z6850,Z2576,Z2576⟩,Z3651⟩,⟨⟨Z897,(R Z4961 u91 91),Z897,Z897⟩,⟨Z1799,(R Z5708 u106 106),Z1799,Z1799⟩,⟨(R u117 Z2784 117),(R (R Z7171 u64 64) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4012 u78 78) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u91 91),Z5010,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1838 4),(R Z5778 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2846 117),Z7242,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z249,Z4402,Z249,Z249⟩,⟨Z1150,Z5181,Z1150,Z1150⟩,⟨(R Z2027 u111 111),Z6214,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7457 u16 16),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z464,(R (R Z4769 u78 78) u91 91),Z464,Z464⟩,⟨Z1349,(R Z5370 u124 124),Z1349,Z1349⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6634,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3424,(R Z7727 u111 111),Z3424,Z3424⟩⟩,⟨⟨Z720,(R Z4874 u78 78),Z720,Z720⟩,⟨Z1571,Z5533,Z1571,Z1571⟩,⟨Z2658,(R (R Z6945 u16 16) u64 64),Z2658,Z2658⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4122,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z5050,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),(R Z5860 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2905 120),(R Z7289 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z306,(R Z4556 u106 106),Z306,Z306⟩,⟨Z1169,Z5224,Z1169,Z1169⟩,⟨(R u121 Z2123 121),(R Z6326 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3201,(R (R Z7478 u16 16) u64 64),Z3201,Z3201⟩⟩,⟨⟨Z541,(R Z4790 u78 78),Z541,Z541⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5419 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u109 Z2382 109),(R Z6733 u16 16),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3501,(R Z7834 u111 111),Z3501,Z3501⟩⟩,⟨⟨Z743,Z4915,Z743,Z743⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5575,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u53 Z2725 53),Z7064,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4246,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),(R (R Z5099 u91 91) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,Z6002,Z1957,Z1957⟩,⟨(R u121 Z2937 121),(R Z7367 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4704,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1221 120),Z5266,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2202,Z6414,Z2202,Z2202⟩,⟨(R (R Z3258 u111 111) u125 125),Z7582,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4814 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5453 u91 91),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6791 u16 16),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3594⟩,⟨⟨(R u65 Z843 65),Z4938,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u106 106),(R (R Z5669 u106 106) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7120,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4330 u91 91) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1114,Z5142,Z1114,Z1114⟩,⟨Z1986,Z6122,Z1986,Z1986⟩,⟨(R u121 Z2979 121),(R Z7428 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4745 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u30 Z1305 30),(R (R Z5324 u91 91) u124 124),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u48 Z2243 48),Z6514,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3353,(R Z7681 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z646 u78 78),(R Z4848 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1554 32),(R (R Z5496 u91 91) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2602,Z6858,Z2602,Z2602⟩,Z3677⟩,⟨⟨Z908,Z4968,Z908,Z908⟩,⟨Z1808,Z5720,Z1808,Z1808⟩,⟨(R u117 Z2788 117),(R Z7193 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3986 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z916,Z4978,Z916,Z916⟩,⟨Z1817,Z5745,Z1817,Z1817⟩,⟨(R u53 Z2819 53),(R Z7198 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4358 u91 91) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1124 u94 94),(R Z5151 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2002,Z6162,Z2002,Z2002⟩,⟨(R u57 Z3002 57),(R (R Z7433 u16 16) u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4751 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1329,(R Z5330 u106 106),Z1329,Z1329⟩,⟨(R u48 Z2261 48),Z6578,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3375,(R Z7702 u111 111),Z3375,Z3375⟩⟩,⟨⟨Z661,(R (R Z4856 u78 78) u124 124),Z661,Z661⟩,⟨(R u32 Z1559 32),(R (R Z5506 u91 91) u124 124),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2613,Z6904,Z2613,Z2613⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4038 u78 78) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R Z5019 u106 106),Z970,Z970⟩,⟨(R u68 Z1857 68),(R (R Z5787 u106 106) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2894 120),Z7259,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z275 u78 78),Z4416,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1155,Z5192,Z1155,Z1155⟩,⟨(R Z2053 u56 56),Z6246,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3074 u64 64),(R Z7463 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4775 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1367,(R Z5380 u106 106),Z1367,Z1367⟩,⟨Z2348,Z6655,Z2348,Z2348⟩,⟨Z3441,(R Z7791 u111 111),Z3441,Z3441⟩⟩,⟨⟨Z725,(R Z4893 u78 78),Z725,Z725⟩,⟨Z1595,(R Z5542 u106 106),Z1595,Z1595⟩,⟨Z2665,(R Z7021 u64 64),Z2665,Z2665⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4143,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z5062,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5872 u124 124),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u120 Z2910 120),(R Z7298 u16 16),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z327,(R Z4583 u106 106),Z327,Z327⟩,⟨Z1177,(R Z5232 u124 124),Z1177,Z1177⟩,⟨Z2147,(R (R Z6346 u16 16) u64 64),Z2147,Z2147⟩,⟨(R (R Z3209 u94 94) u125 125),(R (R Z7483 u16 16) u111 111),(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4798 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1484,(R Z5426 u91 91),Z1484,Z1484⟩,⟨(R u48 Z2409 48),Z6760,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3543,(R Z7843 u111 111),Z3543,Z3543⟩⟩,⟨⟨(R Z755 u111 111),(R Z4922 u91 91),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u65 Z1694 65),(R Z5584 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2736 53),(R Z7074 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4258,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),Z5106,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,Z6034,Z1965,Z1965⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7400 u16 16),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4726 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),Z5301,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,(R Z6446 u64 64),Z2217,Z2217⟩,⟨(R u120 Z3292 120),(R Z7604 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z599,(R Z4821 u78 78),Z599,Z599⟩,⟨(R u30 Z1510 30),(R Z5463 u91 91),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6820,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3633⟩,⟨⟨Z864,Z4950,Z864,Z864⟩,⟨Z1765,Z5679,Z1765,Z1765⟩,⟨(R u53 Z2761 53),Z7139,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3992 u78 78) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R Z4999 u124 124),Z940,Z940⟩,⟨(R u4 Z1827 4),Z5752,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7221,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4366 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1128 u94 94),(R Z5156 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2010,Z6182,Z2010,Z2010⟩,⟨(R u57 Z3012 57),(R Z7440 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4758 u78 78) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1337 u94 94),Z5339,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6606,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3385,(R Z7711 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u30 Z671 30),(R (R Z4862 u78 78) u106 106),(R u30 Z671 30),(R u30 Z671 30)⟩,⟨(R u32 Z1563 32),(R Z5522 u106 106),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2637,(R Z6934 u16 16),Z2637,Z2637⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4062 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),Z5027,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z5805,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2898 120),(R Z7269 u111 111),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z281,Z4506,Z281,Z281⟩,⟨Z1160,(R Z5208 u91 91),Z1160,Z1160⟩,⟨(R u120 Z2066 120),(R Z6302 u16 16),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7468 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z514,(R Z4782 u78 78),Z514,Z514⟩,⟨(R u32 Z1401 32),Z5389,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u48 Z2362 48),(R Z6678 u111 111),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3467,(R Z7809 u111 111),Z3467,Z3467⟩⟩,⟨⟨Z732,(R (R Z4901 u78 78) u124 124),Z732,Z732⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5550 u106 106),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2680,(R (R Z7035 u64 64) u111 111),Z2680,Z2680⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4167,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z5082,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1942,Z5966,Z1942,Z1942⟩,⟨(R u57 Z2928 57),(R (R Z7304 u16 16) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z332,Z4604,Z332,Z332⟩,⟨Z1181,Z5249,Z1181,Z1181⟩,⟨Z2157,Z6374,Z2157,Z2157⟩,⟨(R Z3234 u64 64),Z7501,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5443 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2419,(R Z6781 u16 16),Z2419,Z2419⟩,⟨Z3577,(R Z7848 u64 64),Z3577,Z3577⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4928,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1706,Z5658,Z1706,Z1706⟩,⟨(R u117 Z2741 117),(R (R Z7079 u16 16) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4304 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u30 Z1087 30),Z5113,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1971,Z6066,Z1971,Z1971⟩,⟨(R u57 Z2949 57),(R Z7411 u16 16),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4734 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R Z5311 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2236 u111 111),Z6470,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3331,Z7655,Z3331,Z3331⟩⟩,⟨⟨Z637,(R Z4838 u78 78),Z637,Z637⟩,⟨(R u32 (R u30 Z1514 30) 32),(R (R Z5471 u91 91) u106 106),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6834,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3644⟩,⟨⟨Z888,(R (R Z4956 u91 91) u106 106),Z888,Z888⟩,⟨Z1789,(R Z5705 u124 124),Z1789,Z1789⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7144 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4006 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z947,Z5003,Z947,Z947⟩,⟨(R u4 Z1834 4),(R Z5759 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2843 117),(R Z7235 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,(R Z4382 u106 106),Z228,Z228⟩,⟨Z1140,Z5164,Z1140,Z1140⟩,⟨(R Z2024 u111 111),Z6202,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z3036 121),(R Z7453 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z459,(R Z4766 u78 78),Z459,Z459⟩,⟨Z1343,Z5362,Z1343,Z1343⟩,⟨(R u109 Z2328 109),Z6622,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3413,Z7723,Z3413,Z3413⟩⟩,⟨⟨Z717,(R (R Z4867 u78 78) u106 106),Z717,Z717⟩,⟨Z1567,Z5530,Z1567,Z1567⟩,⟨Z2648,(R Z6941 u16 16),Z2648,Z2648⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4085,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),Z5046,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),(R Z5815 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2902 120),Z7283,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z302,Z4546,Z302,Z302⟩,⟨Z1165,(R Z5220 u91 91),Z1165,Z1165⟩,⟨Z2083,(R Z6314 u16 16),Z2083,Z2083⟩,⟨Z3195,(R Z7475 u16 16),Z3195,Z3195⟩⟩,⟨⟨Z523,(R Z4787 u78 78),Z523,Z523⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5415 u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2366,(R Z6710 u64 64),Z2366,Z2366⟩,⟨Z3495,(R Z7824 u111 111),Z3495,Z3495⟩⟩,⟨⟨Z737,Z4910,Z737,Z737⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5557,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u120 Z2704 120),Z7044,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4196 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R Z5088 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1951,Z5986,Z1951,Z1951⟩,⟨(R u121 Z2933 121),Z7364,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4686,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1205 u56 56),Z5259,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2194,(R Z6398 u64 64),Z2194,Z2194⟩,⟨Z3242,(R Z7558 u111 111),Z3242,Z3242⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5449 u91 91),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u48 Z2456 48),(R Z6788 u16 16),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3586⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4935,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1735,(R Z5663 u106 106),Z1735,Z1735⟩,⟨(R u117 Z2747 117),Z7098,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4316 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1103,Z5132,Z1103,Z1103⟩,⟨Z1977,(R Z6110 u16 16),Z1977,Z1977⟩,⟨(R u57 Z2954 57),(R (R Z7422 u16 16) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4740 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1299 30),(R (R Z5317 u91 91) u106 106),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2240 u111 111),Z6502,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3341,(R Z7672 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u109 Z641 109),(R Z4844 u78 78),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u30 Z1518 30),(R (R Z5478 u91 91) u124 124),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2581,Z6851,Z2581,Z2581⟩,Z3671⟩,⟨⟨Z899,(R (R Z4963 u91 91) u124 124),Z899,Z899⟩,⟨Z1802,(R (R Z5714 u106 106) u124 124),Z1802,Z1802⟩,⟨(R u117 Z2785 117),(R Z7173 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4016 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,Z5011,Z966,Z966⟩,⟨(R u68 Z1848 68),(R (R Z5780 u106 106) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2847 117),Z7243,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z250,Z4404,Z250,Z250⟩,⟨Z1151,Z5182,Z1151,Z1151⟩,⟨(R Z2028 u111 111),(R Z6222 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3060,(R (R Z7458 u16 16) u111 111),Z3060,Z3060⟩⟩,⟨⟨Z469,(R Z4770 u78 78),Z469,Z469⟩,⟨Z1358,Z5372,Z1358,Z1358⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z6642 u111 111),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3425,(R Z7729 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z721,(R Z4875 u78 78),Z721,Z721⟩,⟨Z1572,Z5537,Z1572,Z1572⟩,⟨Z2659,(R Z6981 u64 64),Z2659,Z2659⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4126,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5054 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),Z5862,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2906 120),(R Z7290 u111 111),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z316,(R (R Z4578 u106 106) u124 124),Z316,Z316⟩,⟨Z1172,(R Z5225 u106 106),Z1172,Z1172⟩,⟨(R u121 Z2125 121),(R Z6330 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3205 u125 125),(R Z7479 u16 16),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4793 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5420 u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6737,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3503,(R Z7836 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z745,(R Z4918 u124 124),Z745,Z745⟩,⟨Z1659,Z5576,Z1659,Z1659⟩,⟨(R u53 Z2726 53),(R Z7068 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4248,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R Z5100 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1959,Z6006,Z1959,Z1959⟩,⟨(R u121 Z2938 121),(R Z7369 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4706,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1224 120),(R Z5272 u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2207,Z6418,Z2207,Z2207⟩,⟨(R Z3259 u125 125),(R Z7587 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4815 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u30 Z1506 30),(R Z5455 u91 91),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R Z6792 u16 16) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,Z3596⟩,⟨⟨(R u65 Z849 65),Z4940,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R Z5670 u106 106),Z1761,Z1761⟩,⟨Z2753,Z7123,Z2753,Z2753⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4334 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1115,(R Z5145 u124 124),Z1115,Z1115⟩,⟨Z1990,Z6126,Z1990,Z1990⟩,⟨(R u121 Z2981 121),(R Z7429 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4746 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1316,(R Z5325 u91 91),Z1316,Z1316⟩,⟨Z2245,Z6515,Z2245,Z2245⟩,⟨Z3355,(R Z7684 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z657,(R (R Z4849 u78 78) u106 106),Z657,Z657⟩,⟨(R u32 Z1555 32),(R Z5497 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2607,Z6874,Z2607,Z2607⟩,Z3680⟩,⟨⟨Z911,(R Z4969 u106 106),Z911,Z911⟩,⟨Z1813,(R Z5722 u124 124),Z1813,Z1813⟩,⟨(R u117 Z2789 117),(R Z7194 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3987 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z4991,Z917,Z917⟩,⟨Z1818,Z5746,Z1818,Z1818⟩,⟨(R u53 Z2820 53),(R (R Z7199 u16 16) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4359 u91 91) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1125,(R Z5152 u106 106),Z1125,Z1125⟩,⟨Z2003,(R Z6166 u64 64),Z2003,Z2003⟩,⟨(R u57 Z3003 57),(R Z7435 u16 16),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4752 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1330,Z5331,Z1330,Z1330⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6581,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3376,(R Z7704 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u30 Z662 30),(R Z4857 u78 78),(R u30 Z662 30),(R u30 Z662 30)⟩,⟨(R u32 Z1560 32),(R (R Z5507 u91 91) u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2623,Z6906,Z2623,Z2623⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4040 u78 78) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z5020 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R Z5788 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2895 120),Z7260,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z276 u78 78),Z4418,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1156,Z5194,Z1156,Z1156⟩,⟨(R u120 Z2059 120),Z6262,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z3075 u64 64),(R Z7464 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4778 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1394,(R Z5381 u106 106),Z1394,Z1394⟩,⟨(R u48 Z2359 48),(R Z6662 u111 111),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3446,(R (R Z7795 u64 64) u111 111),Z3446,Z3446⟩⟩,⟨⟨(R Z729 u16 16),(R (R Z4895 u78 78) u124 124),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1599,(R Z5546 u106 106),Z1599,Z1599⟩,⟨Z2666,(R Z7026 u64 64),Z2666,Z2666⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4150 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z5067,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z5954,Z1924,Z1924⟩,⟨(R u120 Z2911 120),(R Z7301 u16 16),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z328,(R Z4584 u106 106),Z328,Z328⟩,⟨Z1178,Z5233,Z1178,Z1178⟩,⟨Z2149,Z6350,Z2149,Z2149⟩,⟨Z3211,(R (R Z7485 u16 16) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4799 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1485,(R (R Z5428 u91 91) u124 124),Z1485,Z1485⟩,⟨(R u48 Z2410 48),(R Z6761 u111 111),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3550,Z7844,Z3550,Z3550⟩⟩,⟨⟨(R Z756 u111 111),Z4923,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1698 65),(R Z5585 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),(R Z7076 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4274 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),Z5109,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,(R Z6042 u16 16),Z1966,Z1966⟩,⟨Z2946,(R Z7402 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z371 68),Z4730,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),Z5302,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,Z6458,Z2223,Z2223⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7623,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z602,(R (R Z4823 u78 78) u124 124),Z602,Z602⟩,⟨(R u32 (R u30 Z1511 30) 32),(R (R Z5467 u91 91) u106 106),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6828 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3639⟩,⟨⟨Z882,Z4951,Z882,Z882⟩,⟨Z1782,(R Z5699 u124 124),Z1782,Z1782⟩,⟨(R u53 Z2762 53),Z7140,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3994 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,Z5000,Z941,Z941⟩,⟨(R u4 Z1828 4),(R Z5755 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7224 u111 111),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4368 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1129,Z5159,Z1129,Z1129⟩,⟨Z2013,Z6186,Z2013,Z2013⟩,⟨(R u57 Z3013 57),(R (R Z7441 u16 16) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4759 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,(R Z5353 u106 106),Z1338,Z1338⟩,⟨(R (R Z2293 u112 112) u124 124),Z6610,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3386,Z7713,Z3386,Z3386⟩⟩,⟨⟨(R u30 Z672 30),(R (R Z4863 u78 78) u106 106),(R u30 Z672 30),(R u30 Z672 30)⟩,⟨Z1564,Z5523,Z1564,Z1564⟩,⟨Z2639,(R Z6935 u16 16),Z2639,Z2639⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4064 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),Z5028,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),(R Z5808 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2899 120),(R Z7275 u111 111),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z289,(R Z4514 u106 106),Z289,Z289⟩,⟨Z1161,(R Z5213 u91 91),Z1161,Z1161⟩,⟨(R u120 Z2068 120),(R Z6305 u16 16),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7469 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z515,(R Z4783 u78 78),Z515,Z515⟩,⟨(R u32 Z1407 32),(R Z5405 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u48 Z2363 48),Z6682,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3488,(R Z7811 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z733,(R (R Z4902 u78 78) u124 124),Z733,Z733⟩,⟨(R Z1603 u96 96),Z5553,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u120 Z2693 120),(R Z7038 u16 16),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4178 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R Z5085 u124 124),Z1023,Z1023⟩,⟨Z1945,(R Z5970 u16 16),Z1945,Z1945⟩,⟨(R u57 Z2929 57),(R (R Z7306 u16 16) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z333,(R Z4612 u124 124),Z333,Z333⟩,⟨Z1182,Z5252,Z1182,Z1182⟩,⟨Z2159,Z6378,Z2159,Z2159⟩,⟨(R Z3235 u64 64),(R Z7511 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4804 u78 78) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5444 u91 91) u106 106),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2420,(R Z6782 u16 16),Z2420,Z2420⟩,Z3579⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4931,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1712,(R Z5660 u124 124),Z1712,Z1712⟩,⟨(R u117 Z2742 117),(R Z7080 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4306,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1088,Z5114,Z1088,Z1088⟩,⟨Z1973,Z6070,Z1973,Z1973⟩,⟨(R u57 Z2950 57),(R Z7412 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4735 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),Z5312,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2237 u111 111),Z6474,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3333,(R Z7659 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4839 u78 78) u106 106),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R (R Z5472 u91 91) u106 106),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6836 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3647⟩,⟨⟨Z890,(R Z4957 u91 91),Z890,Z890⟩,⟨Z1790,(R Z5706 u124 124),Z1790,Z1790⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7163,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4008 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z5007,Z950,Z950⟩,⟨(R u4 Z1836 4),(R Z5760 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2844 117),(R Z7237 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z243,Z4386,Z243,Z243⟩,⟨Z1146,Z5178,Z1146,Z1146⟩,⟨(R Z2025 u111 111),Z6206,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z3037 121),(R Z7455 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z461,(R Z4767 u78 78),Z461,Z461⟩,⟨Z1346,(R Z5363 u106 106),Z1346,Z1346⟩,⟨(R u109 Z2330 109),(R Z6626 u64 64),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3417,(R Z7724 u111 111),Z3417,Z3417⟩⟩,⟨⟨Z718,(R Z4871 u78 78),Z718,Z718⟩,⟨Z1568,Z5531,Z1568,Z1568⟩,⟨Z2649,(R Z6942 u16 16),Z2649,Z2649⟩,Z3724⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4112 u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z5048 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),Z5816,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2903 120),(R Z7284 u111 111),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z303,Z4548,Z303,Z303⟩,⟨Z1166,(R Z5221 u91 91),Z1166,Z1166⟩,⟨(R u57 Z2086 57),(R Z6318 u16 16),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3196,(R (R Z7476 u16 16) u111 111),Z3196,Z3196⟩⟩,⟨⟨Z526,(R Z4788 u78 78),Z526,Z526⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5416 u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2367,(R Z6716 u16 16),Z2367,Z2367⟩,⟨Z3498,(R Z7826 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z739,(R Z4911 u106 106),Z739,Z739⟩,⟨(R u32 Z1611 32),Z5558,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2716 u124 124),Z7049,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4198,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1053 117),(R Z5093 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1952,Z5994,Z1952,Z1952⟩,⟨(R u121 Z2934 121),Z7365,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4688,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1211,Z5262,Z1211,Z1211⟩,⟨Z2196,Z6402,Z2196,Z2196⟩,⟨Z3244,(R Z7560 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4811 u78 78) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R (R Z5451 u91 91) u124 124),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u48 Z2459 48),(R Z6789 u16 16),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3591⟩,⟨⟨(R u1 Z814 1),Z4936,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R Z5666 u106 106),Z1744,Z1744⟩,⟨(R u117 Z2748 117),(R Z7117 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4326 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1105,Z5136,Z1105,Z1105⟩,⟨Z1982,Z6114,Z1982,Z1982⟩,⟨(R u57 Z2956 57),(R Z7423 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4741 u78 78) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1300 30),(R Z5318 u91 91),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2241 u111 111),Z6510,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3351,(R Z7677 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4846 u78 78) u124 124),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u30 Z1520 30),(R Z5479 u91 91),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2582,Z6852,Z2582,Z2582⟩,Z3672⟩,⟨⟨Z901,(R Z4964 u91 91),Z901,Z901⟩,⟨Z1803,(R Z5715 u106 106),Z1803,Z1803⟩,⟨(R u117 Z2786 117),(R Z7190 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4026 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),(R Z5012 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),(R Z5781 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2848 117),Z7244,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z254,(R Z4410 u124 124),Z254,Z254⟩,⟨Z1152,Z5186,Z1152,Z1152⟩,⟨(R Z2029 u111 111),Z6226,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3066,(R Z7459 u16 16),Z3066,Z3066⟩⟩,⟨⟨(R Z487 u78 78),(R Z4772 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1363,(R Z5373 u106 106),Z1363,Z1363⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6646,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3427,(R (R Z7731 u64 64) u111 111),Z3427,Z3427⟩⟩,⟨⟨Z722,(R Z4889 u78 78),Z722,Z722⟩,⟨Z1573,(R Z5539 u124 124),Z1573,Z1573⟩,⟨Z2660,Z6983,Z2660,Z2660⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4130 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5055 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5866 u124 124),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u120 Z2907 120),(R (R Z7291 u64 64) u111 111),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z317,(R (R Z4580 u106 106) u124 124),Z317,Z317⟩,⟨Z1174,Z5226,Z1174,Z1174⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6334 u16 16),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R Z3206 u94 94) u125 125),(R (R Z7480 u16 16) u111 111),(R (R Z3206 u94 94) u125 125),(R (R Z3206 u94 94) u125 125)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4794 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5421 u91 91) u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u48 Z2406 48),Z6744,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3505,(R Z7837 u111 111),Z3505,Z3505⟩⟩,⟨⟨Z748,Z4919,Z748,Z748⟩,⟨(R u1 Z1663 1),(R Z5578 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),(R Z7070 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4250,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),(R Z5101 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1961,Z6010,Z1961,Z1961⟩,⟨(R u121 Z2942 121),(R (R Z7396 u64 64) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4708,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),(R Z5275 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2208,Z6426,Z2208,Z2208⟩,⟨(R (R Z3260 u111 111) u125 125),Z7599,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4816 u78 78) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u30 Z1507 30),(R Z5458 u91 91),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),(R Z6805 u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,Z3613⟩,⟨⟨(R u65 Z851 65),Z4941,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),(R Z5671 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2758 53),Z7124,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4336 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1118,Z5146,Z1118,Z1118⟩,⟨Z1995,Z6138,Z1995,Z1995⟩,⟨Z2999,(R Z7430 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4748 u78 78) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,(R Z5326 u91 91),Z1317,Z1317⟩,⟨(R u48 Z2248 48),Z6526,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3357,(R (R Z7686 u64 64) u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u30 Z658 30),(R Z4850 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u32 Z1556 32),(R Z5498 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2608,(R (R Z6882 u64 64) u111 111),Z2608,Z2608⟩,Z3682⟩,⟨⟨Z913,Z4974,Z913,Z913⟩,⟨Z1814,Z5723,Z1814,Z1814⟩,⟨Z2806,(R Z7195 u16 16),Z2806,Z2806⟩,(R Z3976 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z3988 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R Z4992 u106 106),Z935,Z935⟩,⟨(R u4 Z1822 4),(R Z5750 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2821 53),(R (R Z7201 u16 16) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4362 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1126 u94 94),(R (R Z5154 u106 106) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2004,(R Z6174 u16 16),Z2004,Z2004⟩,⟨(R u57 Z3010 57),(R Z7438 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4753 u78 78) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1335 u94 94),(R Z5337 u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6594,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3382,Z7707,Z3382,Z3382⟩⟩,⟨⟨(R u30 Z669 30),(R Z4858 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u32 Z1561 32),(R Z5508 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2634,(R Z6914 u111 111),Z2634,Z2634⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4044 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),Z5024,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z5802,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2896 120),(R Z7262 u111 111),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4474 u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1157,Z5197,Z1157,Z1157⟩,⟨Z2060,(R Z6294 u16 16),Z2060,Z2060⟩,⟨(R Z3078 u64 64),(R (R Z7465 u16 16) u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z493,(R Z4779 u78 78),Z493,Z493⟩,⟨(R u32 Z1395 32),(R Z5387 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u48 Z2360 48),Z6666,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3460,(R Z7807 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R Z730 u16 16),(R Z4896 u78 78),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5548 u106 106) u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2668,(R Z7028 u111 111),Z2668,Z2668⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4152 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),Z5072,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1925,Z5958,Z1925,Z1925⟩,⟨(R u57 Z2918 57),(R Z7302 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z329,(R Z4586 u106 106),Z329,Z329⟩,⟨Z1179,Z5234,Z1179,Z1179⟩,⟨Z2151,Z6358,Z2151,Z2151⟩,⟨(R Z3232 u64 64),(R (R (R Z7487 u16 16) u64 64) u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4801 u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1487,(R Z5429 u91 91),Z1487,Z1487⟩,⟨(R u48 Z2411 48),(R Z6764 u16 16),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3572,(R Z7845 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R Z757 u111 111),Z4926,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1700 65),Z5586,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2738 117),(R Z7077 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4290,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1070,Z5110,Z1070,Z1070⟩,⟨Z1968,Z6054,Z1968,Z1968⟩,⟨(R u57 Z2947 57),(R Z7406 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4732,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z5305,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z6462,Z2224,Z2224⟩,⟨Z3319,(R (R Z7631 u64 64) u111 111),Z3319,Z3319⟩⟩,⟨⟨Z620,(R Z4824 u78 78),Z620,Z620⟩,⟨(R u32 (R u30 Z1512 30) 32),(R (R Z5468 u91 91) u106 106),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6830,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3641⟩,⟨⟨Z885,(R Z4952 u91 91),Z885,Z885⟩,⟨Z1787,Z5700,Z1787,Z1787⟩,⟨(R u53 Z2763 53),Z7141,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3996 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,Z5001,Z942,Z942⟩,⟨(R u4 Z1831 4),(R Z5756 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7226 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z219 65),Z4378,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1134,(R Z5162 u124 124),Z1134,Z1134⟩,⟨Z2016,Z6190,Z2016,Z2016⟩,⟨(R u57 Z3014 57),(R Z7442 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z436,(R Z4762 u78 78),Z436,Z436⟩,⟨(R Z1339 u94 94),Z5354,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6614,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3390,Z7719,Z3390,Z3390⟩⟩,⟨⟨Z705,(R (R (R Z4865 u78 78) u106 106) u124 124),Z705,Z705⟩,⟨Z1565,Z5527,Z1565,Z1565⟩,⟨Z2646,(R Z6937 u16 16),Z2646,Z2646⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4066,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),Z5042,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,Z5809,Z1871,Z1871⟩,⟨(R u120 Z2900 120),(R Z7277 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z291,(R Z4542 u124 124),Z291,Z291⟩,⟨Z1163,(R Z5216 u91 91),Z1163,Z1163⟩,⟨(R u120 Z2072 120),(R Z6306 u16 16),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3158,(R (R Z7471 u16 16) u111 111),Z3158,Z3158⟩⟩,⟨⟨Z517,(R (R Z4784 u78 78) u91 91),Z517,Z517⟩,⟨(R u32 Z1412 32),Z5407,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u48 Z2364 48),(R Z6686 u64 64),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3489,(R (R Z7816 u64 64) u111 111),Z3489,Z3489⟩⟩,⟨⟨Z734,(R Z4903 u78 78),Z734,Z734⟩,⟨(R (R Z1604 u91 91) u96 96),Z5554,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u120 Z2698 120),Z7040,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4182,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z5086,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1948,Z5978,Z1948,Z1948⟩,⟨(R u121 Z2930 121),(R Z7342 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z334,Z4616,Z334,Z334⟩,⟨(R u32 Z1184 32),(R Z5255 u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2162,Z6382,Z2162,Z2162⟩,⟨(R Z3236 u64 64),Z7514,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4807 u78 78) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5445 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2421,(R Z6784 u16 16),Z2421,Z2421⟩,Z3581⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4932,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1729,Z5661,Z1729,Z1729⟩,⟨(R u117 Z2744 117),(R (R Z7081 u16 16) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4310,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u30 Z1090 30),(R Z5128 u106 106),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1974,Z6078,Z1974,Z1974⟩,⟨(R u57 Z2951 57),(R Z7418 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4736 u78 78) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1282 u91 91),(R Z5313 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2238 u111 111),Z6486,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3337,Z7662,Z3337,Z3337⟩⟩,⟨⟨Z639,(R Z4840 u78 78),Z639,Z639⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5475 u91 91),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2560,(R Z6838 u64 64),Z2560,Z2560⟩,Z3649⟩,⟨⟨Z895,(R Z4960 u91 91),Z895,Z895⟩,⟨Z1796,Z5707,Z1796,Z1796⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7166 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4010 u78 78) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z956,(R Z5009 u124 124),Z956,Z956⟩,⟨(R u4 Z1837 4),(R Z5777 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2845 117),Z7239,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z248,Z4398,Z248,Z248⟩,⟨Z1147,(R Z5180 u124 124),Z1147,Z1147⟩,⟨Z2026,Z6210,Z2026,Z2026⟩,⟨(R u121 Z3039 121),(R Z7456 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z462,(R Z4768 u78 78),Z462,Z462⟩,⟨Z1347,Z5364,Z1347,Z1347⟩,⟨(R u109 Z2339 109),Z6630,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3422,(R Z7726 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z719,(R (R Z4873 u78 78) u124 124),Z719,Z719⟩,⟨Z1569,(R Z5532 u106 106),Z1569,Z1569⟩,⟨Z2657,(R (R Z6943 u16 16) u111 111),Z2657,Z2657⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4116,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),Z5049,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5856,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u120 Z2904 120),(R Z7286 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z304,(R Z4554 u106 106),Z304,Z304⟩,⟨Z1167,Z5223,Z1167,Z1167⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6322 u16 16),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3198,(R Z7477 u16 16),Z3198,Z3198⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4789 u78 78) u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5417,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2368,Z6722,Z2368,Z2368⟩,⟨Z3500,(R (R Z7831 u64 64) u111 111),Z3500,Z3500⟩⟩,⟨⟨Z742,Z4912,Z742,Z742⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5572,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u53 Z2721 53),(R Z7053 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4220,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),(R Z5096 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,Z5998,Z1954,Z1954⟩,⟨(R u121 Z2936 121),Z7366,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4702,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1212 120),Z5263,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2198,Z6406,Z2198,Z2198⟩,⟨Z3246,(R Z7577 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4812 u78 78) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z5452 u91 91),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u48 Z2465 48),(R (R Z6790 u16 16) u111 111),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3593⟩,⟨⟨(R u65 Z840 65),(R Z4937 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,(R Z5667 u106 106),Z1750,Z1750⟩,⟨(R u117 Z2751 117),Z7119,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4327 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1108,Z5139,Z1108,Z1108⟩,⟨Z1984,Z6118,Z1984,Z1984⟩,⟨(R u121 Z2977 121),(R Z7425 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4742 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,(R Z5321 u91 91),Z1302,Z1302⟩,⟨Z2242,Z6513,Z2242,Z2242⟩,⟨Z3352,Z7678,Z3352,Z3352⟩⟩,⟨⟨(R u109 Z645 109),(R Z4847 u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1553,(R Z5494 u91 91),Z1553,Z1553⟩,⟨Z2585,(R Z6853 u111 111),Z2585,Z2585⟩,Z3675⟩,⟨⟨Z905,(R Z4965 u91 91),Z905,Z905⟩,⟨Z1805,Z5719,Z1805,Z1805⟩,⟨(R u117 Z2787 117),(R Z7191 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4028 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u91 91),(R Z5016 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1853 68),(R Z5782 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2891 120),(R Z7245 u111 111),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z264,(R Z4412 u124 124),Z264,Z264⟩,⟨Z1153,(R Z5190 u124 124),Z1153,Z1153⟩,⟨Z2030,(R Z6230 u64 64),Z2030,Z2030⟩,⟨Z3072,(R (R Z7460 u16 16) u64 64),Z3072,Z3072⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4773 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1364,(R Z5376 u106 106),Z1364,Z1364⟩,⟨(R (R u109 Z2346 109) u125 125),Z6653,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3428,Z7787,Z3428,Z3428⟩⟩,⟨⟨Z723,(R (R Z4891 u78 78) u124 124),Z723,Z723⟩,⟨Z1593,Z5540,Z1593,Z1593⟩,⟨Z2661,(R Z6991 u64 64),Z2661,Z2661⟩,Z3761⟩⟩,⟨⟨⟨Z88,Z4134,Z88,Z88⟩,⟨(R u68 Z1006 68),Z5056,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1913 117),(R Z5867 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2908 120),(R Z7295 u16 16),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z322,(R Z4581 u106 106),Z322,Z322⟩,⟨Z1175,Z5229,Z1175,Z1175⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6338 u16 16) u111 111),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R Z3207 u94 94) u125 125),(R Z7481 u16 16),(R (R Z3207 u94 94) u125 125),(R (R Z3207 u94 94) u125 125)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4796 u78 78) u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1447,(R Z5422 u91 91),Z1447,Z1447⟩,⟨(R u48 Z2407 48),(R Z6749 u16 16),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3540,Z7838,Z3540,Z3540⟩⟩,⟨⟨(R Z753 u111 111),Z4920,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u65 Z1689 65),Z5579,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),(R Z7071 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4252,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),Z5103,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,(R Z6018 u111 111),Z1963,Z1963⟩,⟨(R u121 Z2943 121),(R Z7398 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4722 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,(R Z5282 u124 124),Z1235,Z1235⟩,⟨Z2210,Z6430,Z2210,Z2210⟩,⟨(R (R Z3261 u111 111) u125 125),Z7600,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4817 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u30 Z1508 30),(R (R Z5461 u91 91) u124 124),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),Z6809,(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,Z3619⟩,⟨⟨(R u65 Z854 65),Z4943,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u106 106),(R Z5677 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2759 53),(R Z7125 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4346 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1121,Z5147,Z1121,Z1121⟩,⟨Z1998,Z6142,Z1998,Z1998⟩,⟨(R u57 Z3000 57),(R (R Z7431 u16 16) u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4749 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z5328,Z1322,Z1322⟩,⟨(R u48 Z2254 48),(R Z6530 u64 64),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3359,Z7699,Z3359,Z3359⟩⟩,⟨⟨Z659,(R Z4853 u78 78),Z659,Z659⟩,⟨(R u32 Z1557 32),(R Z5501 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2609,(R Z6886 u16 16),Z2609,Z2609⟩,Z3684⟩,⟨⟨Z914,(R Z4976 u124 124),Z914,Z914⟩,⟨Z1815,Z5724,Z1815,Z1815⟩,⟨(R u53 Z2817 53),(R Z7196 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z3980 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29400 ok29400)
